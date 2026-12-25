// Package fastfetch implements a high-throughput, parallel multi-range HTTP/WebSeed
// downloader with automatic multi-mirror failover, bounded RAM, and mandatory SHA-256 verification.
// Think of it as OpenFace's built-in hf_transfer equivalent that works across any BEP-19 WebSeed.
package fastfetch

import (
	"context"
	"crypto/tls"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/netip"
	"net/url"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	sha256simd "github.com/minio/sha256-simd"
)

const (
	DefaultConcurrency     = 16
	DefaultChunkSize       = 8 * 1024 * 1024 // 8 MiB per parallel HTTP range request
	DefaultRangeThreshold  = 8 * 1024 * 1024 // Files < 8 MiB use single-stream GET
	DefaultMaxRetries      = 4
	DefaultReadIdleTimeout = 45 * time.Second // Per-read body stall abort timeout
	maxSaneFileBytes       = int64(10) << 40  // 10 TiB hard safety bound

	partMetaVersion     = 1
	maxPartMetaBytes    = 16 << 20 // 16 MiB cap for .part.meta JSON
	metaPersistEveryN   = 4        // Persist .part.meta every 4 newly completed chunks
	metaPersistInterval = 2 * time.Second
)

// ProgressUpdate reports real-time download speed and completion metrics.
type ProgressUpdate struct {
	BytesDone   int64
	TotalBytes  int64
	BytesPerSec float64
}

// Options configures a parallel multi-range verified download.
type Options struct {
	URLs            []string // Ordered or redundant WebSeed URLs (HF, Cloudflare R2, university mirrors)
	DestPath        string
	ExpectedSHA256  string // Optional hex SHA-256; if set, mismatches fail and delete the temp file
	ExpectedSize    int64  // Optional expected byte length; bounds single-stream and range downloads
	HasExpectedSize bool   // When true, enforces ExpectedSize even for genuine 0-byte manifest files
	Concurrency     int    // Default 16
	ChunkSize       int64  // Default 8 MiB
	RangeThreshold  int64  // Default 8 MiB
	MaxRetries      int           // Default 4 per chunk
	ReadIdleTimeout time.Duration // Optional per-read body stall timeout (0 defaults to DefaultReadIdleTimeout; <0 disables)
	Resume          bool          // Enables chunk-level resume via <DestPath>.part + <DestPath>.part.meta (active by default for parallel downloads unless DisableResume is true)
	DisableResume   bool   // Disables resumable .part/.part.meta persistence and uses ephemeral temp files
	AuthToken       string   // Optional Bearer token (e.g. HF_TOKEN)
	ProxyURL        string   // Optional explicit proxy URL (http/https/socks5/socks5h); empty falls back to env
	HFMirrors       []string // Optional Hugging Face mirror base URLs appended for huggingface.co/hf.co URLs
	HTTPClient      *http.Client
	OnProgress      func(ProgressUpdate)
}

// Result reports final verified download metrics.
type Result struct {
	DestPath       string
	BytesWritten   int64
	ResumedBytes   int64 // Bytes restored from a pre-existing <DestPath>.part file
	ResumedChunks  int   // Number of chunks skipped via <DestPath>.part.meta
	SHA256Hex      string
	Duration       time.Duration
	BytesPerSec    float64
	ParallelChunks int
	MirrorUsed     string
}

type partMetadata struct {
	Version         int    `json:"version"`
	TotalSize       int64  `json:"total_size"`
	ChunkSize       int64  `json:"chunk_size"`
	ExpectedSHA256  string `json:"expected_sha256,omitempty"`
	CompletedChunks []int  `json:"completed_chunks"`
}

type probeInfo struct {
	url              string
	resolvedURL      string
	contentLength    int64
	hasContentLength bool
	acceptRanges     bool
	latency          time.Duration
}

// probeRank orders mirror probes so mirrors supporting parallel byte-range downloads with a valid
// positive Content-Length always outrank range-only mirrors omitting Content-Length (which would
// otherwise disable parallel range downloads if they answered HEAD faster).
func probeRank(p *probeInfo) int {
	if p == nil {
		return -1
	}
	if p.acceptRanges && p.hasContentLength && p.contentLength > 0 {
		return 2
	}
	if p.acceptRanges {
		return 1
	}
	return 0
}

type mirrorTarget struct {
	origURL string

	mu          sync.RWMutex
	resolvedURL string
	resolvedGen uint64
}

func (m *mirrorTarget) current() (targetURL string, gen uint64, usingCached bool) {
	m.mu.RLock()
	defer m.mu.RUnlock()
	if m.resolvedURL != "" && m.resolvedURL != m.origURL {
		return m.resolvedURL, m.resolvedGen, true
	}
	return m.origURL, m.resolvedGen, false
}

func (m *mirrorTarget) invalidate(gen uint64) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if m.resolvedGen == gen {
		m.resolvedURL = ""
		m.resolvedGen++
	}
}

func (m *mirrorTarget) updateResolved(finalURL *url.URL) {
	resolved := safeResolvedRedirectURL(m.origURL, finalURL)
	if resolved == "" || resolved == m.origURL {
		return
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	if m.resolvedURL != resolved {
		m.resolvedURL = resolved
		m.resolvedGen++
	}
}

func safeResolvedRedirectURL(origURL string, finalURL *url.URL) string {
	if finalURL == nil || finalURL.Host == "" {
		return ""
	}
	scheme := strings.ToLower(finalURL.Scheme)
	if scheme != "http" && scheme != "https" {
		return ""
	}
	if orig, err := url.Parse(origURL); err == nil && strings.EqualFold(orig.Scheme, "https") && scheme != "https" {
		return ""
	}
	resolved := strings.TrimSpace(finalURL.String())
	if resolved == "" || resolved == origURL {
		return ""
	}
	return resolved
}

// IsBlockedIP reports whether ip falls into a non-public, reserved, tunneling, or metadata IP
// range that must be refused for outbound fetches and SSRF validation.
// IPv4-mapped IPv6 addresses (::ffff:a.b.c.d) are normalized via ip.To4() before evaluation.
// Cloud metadata, link-local, unspecified/this-network (0.0.0.0/8), multicast, reserved/broadcast,
// NAT64 (64:ff9b::/96, 64:ff9b:1::/48), 6to4 (2002::/16), Teredo (2001::/32), RFC 2765 IPv4-translated
// (::ffff:0:0:0/96), and discard-only (100::/64) ranges are ALWAYS blocked even when allowExplicitLocal
// is true; RFC 1918 private, loopback, CGNAT, ULA, and IETF/TEST-NET/benchmarking/documentation ranges
// are blocked whenever allowExplicitLocal is false.
func IsBlockedIP(ip net.IP, allowExplicitLocal bool) bool {
	if ip == nil {
		return true
	}
	if ip4 := ip.To4(); ip4 != nil {
		// Always blocked IPv4 ranges (even when allowExplicitLocal is true):
		// - 0.0.0.0/8 (RFC 1122 "this network", e.g. 0.0.0.0, 0.1.2.3)
		// - 169.254.0.0/16 (RFC 3927 link-local / cloud IMDS metadata)
		// - 100.100.100.200/32 (Alibaba Cloud metadata endpoint)
		// - 224.0.0.0/4 (multicast) and 240.0.0.0/4 (reserved / broadcast incl. 255.255.255.255)
		if ip4[0] == 0 ||
			(ip4[0] == 169 && ip4[1] == 254) ||
			(ip4[0] == 100 && ip4[1] == 100 && ip4[2] == 100 && ip4[3] == 200) ||
			ip4[0] >= 224 {
			return true
		}
		if allowExplicitLocal {
			return false
		}
		// Blocked IPv4 ranges when allowExplicitLocal is false:
		// - 10.0.0.0/8, 172.16.0.0/12, 192.168.0.0/16 (RFC 1918 private)
		// - 127.0.0.0/8 (loopback)
		// - 100.64.0.0/10 (RFC 6598 CGNAT)
		// - 192.0.0.0/24 (IETF protocol assignments)
		// - 192.0.2.0/24, 198.51.100.0/24, 203.0.113.0/24 (TEST-NET-1/2/3)
		// - 198.18.0.0/15 (RFC 2544 benchmarking)
		if ip4[0] == 10 ||
			(ip4[0] == 172 && ip4[1] >= 16 && ip4[1] <= 31) ||
			(ip4[0] == 192 && ip4[1] == 168) ||
			ip4[0] == 127 ||
			(ip4[0] == 100 && ip4[1] >= 64 && ip4[1] <= 127) ||
			(ip4[0] == 192 && ip4[1] == 0 && (ip4[2] == 0 || ip4[2] == 2)) ||
			(ip4[0] == 198 && ip4[1] == 51 && ip4[2] == 100) ||
			(ip4[0] == 203 && ip4[1] == 0 && ip4[2] == 113) ||
			(ip4[0] == 198 && (ip4[1] == 18 || ip4[1] == 19)) {
			return true
		}
		return false
	}

	ip16 := ip.To16()
	if ip16 == nil {
		return true
	}
	// Always blocked IPv6 ranges (even when allowExplicitLocal is true):
	// - ::/96 except ::1 (unspecified :: + deprecated IPv4-compatible ::a.b.c.d such as ::169.254.169.254)
	// - fe80::/10 (link-local)
	// - fec0::/10 (deprecated site-local)
	// - fd00:ec2::/32 (AWS EC2 IPv6 IMDS fd00:ec2::254)
	// - ff00::/8 (multicast)
	// - 64:ff9b::/96 (RFC 6052 NAT64 well-known prefix)
	// - 64:ff9b:1::/48 (RFC 8215 NAT64 local-use prefix)
	// - 2002::/16 (RFC 3056 6to4)
	// - 2001::/32 (RFC 4380 Teredo)
	// - ::ffff:0:0:0/96 (RFC 2765 IPv4-translated)
	// - 100::/64 (RFC 6666 discard-only)
	zeroPrefix96 := ip16[0] == 0 && ip16[1] == 0 && ip16[2] == 0 && ip16[3] == 0 &&
		ip16[4] == 0 && ip16[5] == 0 && ip16[6] == 0 && ip16[7] == 0 &&
		ip16[8] == 0 && ip16[9] == 0 && ip16[10] == 0 && ip16[11] == 0
	if (zeroPrefix96 && !ip16.IsLoopback()) ||
		(ip16[0] == 0xfe && (ip16[1]&0xc0) == 0x80) ||
		(ip16[0] == 0xfe && (ip16[1]&0xc0) == 0xc0) ||
		(ip16[0] == 0xfd && ip16[1] == 0x00 && ip16[2] == 0x0e && ip16[3] == 0xc2) ||
		ip16[0] == 0xff ||
		(ip16[0] == 0x00 && ip16[1] == 0x64 && ip16[2] == 0xff && ip16[3] == 0x9b &&
			ip16[4] == 0 && ip16[5] == 0 && ip16[6] == 0 && ip16[7] == 0 &&
			ip16[8] == 0 && ip16[9] == 0 && ip16[10] == 0 && ip16[11] == 0) ||
		(ip16[0] == 0x00 && ip16[1] == 0x64 && ip16[2] == 0xff && ip16[3] == 0x9b &&
			ip16[4] == 0x00 && ip16[5] == 0x01) ||
		(ip16[0] == 0x20 && ip16[1] == 0x02) ||
		(ip16[0] == 0x20 && ip16[1] == 0x01 && ip16[2] == 0x00 && ip16[3] == 0x00) ||
		(ip16[0] == 0 && ip16[1] == 0 && ip16[2] == 0 && ip16[3] == 0 &&
			ip16[4] == 0 && ip16[5] == 0 && ip16[6] == 0 && ip16[7] == 0 &&
			ip16[8] == 0xff && ip16[9] == 0xff && ip16[10] == 0 && ip16[11] == 0) ||
		(ip16[0] == 0x01 && ip16[1] == 0 && ip16[2] == 0 && ip16[3] == 0 &&
			ip16[4] == 0 && ip16[5] == 0 && ip16[6] == 0 && ip16[7] == 0) {
		return true
	}
	if allowExplicitLocal {
		return false
	}
	// Fail-closed IPv6 global-unicast enforcement when allowExplicitLocal is false:
	// - Anything outside 2000::/3 (covers ::1, fc00::/7 ULA, and all unassigned/reserved prefixes)
	// - Special non-global ranges inside 2000::/3:
	//   - 2001:2::/48 (RFC 5180 benchmarking)
	//   - 2001:10::/28 & 2001:20::/28 (ORCHID / ORCHIDv2)
	//   - 2001:db8::/32 & 3fff::/20 (RFC 3849 / RFC 9637 documentation)
	if (ip16[0]&0xe0) != 0x20 ||
		(ip16[0] == 0x20 && ip16[1] == 0x01 && ip16[2] == 0x00 && ip16[3] == 0x02 && ip16[4] == 0 && ip16[5] == 0) ||
		(ip16[0] == 0x20 && ip16[1] == 0x01 && ip16[2] == 0x00 && ((ip16[3]&0xf0) == 0x10 || (ip16[3]&0xf0) == 0x20)) ||
		(ip16[0] == 0x20 && ip16[1] == 0x01 && ip16[2] == 0x0d && ip16[3] == 0xb8) ||
		(ip16[0] == 0x3f && ip16[1] == 0xff && (ip16[2]&0xf0) == 0x00) {
		return true
	}
	return false
}

func normalizeHostForIPCheck(host string) string {
	h := strings.TrimSpace(host)
	h = strings.TrimRight(h, ".")
	h = strings.TrimPrefix(h, "[")
	h = strings.TrimSuffix(h, "]")
	h = strings.TrimRight(h, ".")
	if idx := strings.IndexByte(h, '%'); idx >= 0 {
		h = h[:idx]
	}
	return strings.TrimRight(h, ".")
}

func isInetAtonPartShape(s string) bool {
	if s == "" {
		return false
	}
	if len(s) > 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X') {
		for i := 2; i < len(s); i++ {
			c := s[i]
			if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')) {
				return false
			}
		}
		return true
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

func parseInetAtonPart(s string) (uint64, bool) {
	if s == "" {
		return 0, false
	}
	if len(s) > 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X') {
		for i := 2; i < len(s); i++ {
			c := s[i]
			if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')) {
				return 0, false
			}
		}
		v, err := strconv.ParseUint(s[2:], 16, 64)
		return v, err == nil
	}
	if len(s) > 1 && s[0] == '0' {
		for i := 1; i < len(s); i++ {
			if s[i] < '0' || s[i] > '7' {
				return 0, false
			}
		}
		v, err := strconv.ParseUint(s[1:], 8, 64)
		return v, err == nil
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return 0, false
		}
	}
	v, err := strconv.ParseUint(s, 10, 64)
	return v, err == nil
}

// parseInetAtonIPv4 decodes 1–4 dot-separated decimal, octal, or hex IPv4 parts using
// strict POSIX inet_aton(3) bit-width bounds (e.g. 0xa9fea9fe, 2852039166,
// 0251.0376.0251.0376, 169.254.43518, 0177.0.0.1, 127.1, 2130706433).
func parseInetAtonIPv4(host string) (net.IP, bool) {
	if host == "" || strings.Contains(host, ":") {
		return nil, false
	}
	parts := strings.Split(host, ".")
	if len(parts) < 1 || len(parts) > 4 {
		return nil, false
	}
	var vals [4]uint64
	for i, p := range parts {
		v, ok := parseInetAtonPart(p)
		if !ok {
			return nil, false
		}
		vals[i] = v
	}
	switch len(parts) {
	case 1:
		if vals[0] > 0xffffffff {
			return nil, false
		}
		v := vals[0]
		return net.IPv4(byte(v>>24), byte(v>>16), byte(v>>8), byte(v)).To4(), true
	case 2:
		if vals[0] > 0xff || vals[1] > 0xffffff {
			return nil, false
		}
		return net.IPv4(byte(vals[0]), byte(vals[1]>>16), byte(vals[1]>>8), byte(vals[1])).To4(), true
	case 3:
		if vals[0] > 0xff || vals[1] > 0xff || vals[2] > 0xffff {
			return nil, false
		}
		return net.IPv4(byte(vals[0]), byte(vals[1]), byte(vals[2]>>8), byte(vals[2])).To4(), true
	case 4:
		if vals[0] > 0xff || vals[1] > 0xff || vals[2] > 0xff || vals[3] > 0xff {
			return nil, false
		}
		return net.IPv4(byte(vals[0]), byte(vals[1]), byte(vals[2]), byte(vals[3])).To4(), true
	default:
		return nil, false
	}
}

// IsNonCanonicalIPv4Literal reports whether host looks like a non-canonical numeric, octal,
// hex, shorthand IPv4, or non-canonical IPv4-embedded IPv6 literal (e.g. 0xa9fea9fe,
// 2852039166, 0177.0.0.1, 127.1, 08.0.0.1, 0177.0.0.09, [::ffff:0169.0254.0169.0254],
// or huge numeric hosts) that is NOT a canonical dotted-quad IPv4 or IPv6 literal.
func IsNonCanonicalIPv4Literal(host string) bool {
	h := normalizeHostForIPCheck(host)
	if h == "" {
		return false
	}
	if _, err := netip.ParseAddr(h); err == nil {
		return false
	}
	if strings.Contains(h, ":") {
		return strings.Count(h, ":") >= 2
	}
	parts := strings.Split(h, ".")
	if len(parts) < 1 || len(parts) > 4 {
		return false
	}
	for _, p := range parts {
		if !isInetAtonPartShape(p) {
			return false
		}
	}
	return true
}

// ParseHostIP normalizes a URL hostname or bracketed IP literal by stripping surrounding
// whitespace/brackets, trailing DNS root dots, and any RFC 6874 IPv6 zone identifier
// (%zone or %25zone), and parses it into a net.IP (including POSIX inet_aton shorthand,
// octal, hex, and integer IPv4 encodings). Returns nil if host is not an IP literal.
func ParseHostIP(host string) net.IP {
	h := normalizeHostForIPCheck(host)
	if h == "" {
		return nil
	}
	if addr, err := netip.ParseAddr(h); err == nil {
		addr = addr.Unmap()
		return net.IP(addr.AsSlice())
	}
	if ip := net.ParseIP(h); ip != nil {
		return ip
	}
	if ip4, ok := parseInetAtonIPv4(h); ok {
		return ip4
	}
	return nil
}

// isAlwaysBlockedMetadataHost reports whether host is a known cloud metadata DNS name
// (e.g. GCP's metadata.google.internal or metadata.goog) that must NEVER be contacted
// even when allowExplicitLocal is true or when traffic is routed through a proxy.
func isAlwaysBlockedMetadataHost(host string) bool {
	h := strings.TrimRight(strings.ToLower(strings.TrimSpace(strings.Trim(host, "[]"))), ".")
	return h == "metadata.google.internal" ||
		strings.HasSuffix(h, ".metadata.google.internal") ||
		h == "metadata.goog" ||
		strings.HasSuffix(h, ".metadata.goog")
}

// isPrivateSuffixHost reports whether host uses a private/internal-only DNS suffix
// (.internal, .local, .home.arpa) that must be blocked whenever allowExplicitLocal is false.
func isPrivateSuffixHost(host string) bool {
	h := strings.TrimRight(strings.ToLower(strings.TrimSpace(strings.Trim(host, "[]"))), ".")
	return h == "internal" || strings.HasSuffix(h, ".internal") ||
		h == "local" || strings.HasSuffix(h, ".local") ||
		h == "home.arpa" || strings.HasSuffix(h, ".home.arpa")
}

// isLocalOrPrivateHost reports whether host is localhost, a cloud metadata hostname,
// a private/internal DNS suffix (.internal/.local/.home.arpa), a non-canonical numeric IPv4 literal,
// or any blocked non-public/reserved IP literal.
func isLocalOrPrivateHost(host string) bool {
	h := strings.TrimRight(strings.ToLower(strings.TrimSpace(strings.Trim(host, "[]"))), ".")
	if h == "" || h == "localhost" || strings.HasSuffix(h, ".localhost") ||
		isAlwaysBlockedMetadataHost(h) || isPrivateSuffixHost(h) {
		return true
	}
	if IsNonCanonicalIPv4Literal(host) {
		return true
	}
	if ip := ParseHostIP(host); ip != nil {
		return IsBlockedIP(ip, false)
	}
	return false
}

// errPartFileRejected marks identity/symlink/hardlink/non-regular partial file rejections
// (as distinct from transient os.Rename errors) so resume metadata is purged only when
// the partial file itself was rejected.
var errPartFileRejected = errors.New("fastfetch: partial file rejected")

// ErrReadIdleTimeout is returned when an HTTP response body stalls without making
// forward progress for longer than the configured per-read idle timeout.
var ErrReadIdleTimeout = errors.New("fastfetch: response body read idle timeout")

// IdleWatchdogReadCloser wraps an HTTP response body with a keep-alive-safe per-read
// stall watchdog. Before each Read it arms a timer for idleTimeout; if a single Read
// stalls past idleTimeout without returning, it calls cancel() to abort the request
// context cleanly without mutating net.Conn deadlines. Close stops the timer, closes the
// underlying body first (preserving HTTP/1.1 keep-alive connection reuse), and then
// invokes cancel() to release context resources.
type IdleWatchdogReadCloser struct {
	body        io.ReadCloser
	cancel      context.CancelFunc
	idleTimeout time.Duration

	mu        sync.Mutex
	gen       uint64
	active    bool
	closed    bool
	timedOut  bool
	timer     *time.Timer
	closeOnce sync.Once
	closeErr  error
}

// NewIdleWatchdogReadCloser wraps body with a per-read idle stall watchdog that invokes
// cancel if a single Read blocks longer than idleTimeout. If idleTimeout <= 0, no timer
// is armed and Reads pass directly through to body while Close still releases cancel.
func NewIdleWatchdogReadCloser(body io.ReadCloser, cancel context.CancelFunc, idleTimeout time.Duration) *IdleWatchdogReadCloser {
	return &IdleWatchdogReadCloser{
		body:        body,
		cancel:      cancel,
		idleTimeout: idleTimeout,
	}
}

func (w *IdleWatchdogReadCloser) fire(gen uint64) {
	w.mu.Lock()
	if w.closed || !w.active || w.gen != gen {
		w.mu.Unlock()
		return
	}
	w.timedOut = true
	cancel := w.cancel
	w.mu.Unlock()
	if cancel != nil {
		cancel()
	}
}

func (w *IdleWatchdogReadCloser) Read(p []byte) (int, error) {
	if w.idleTimeout <= 0 || w.cancel == nil {
		return w.body.Read(p)
	}

	w.mu.Lock()
	if w.timedOut {
		w.mu.Unlock()
		return 0, fmt.Errorf("%w (%s)", ErrReadIdleTimeout, w.idleTimeout)
	}
	if !w.closed {
		w.active = true
		if w.timer == nil {
			w.gen++
			myGen := w.gen
			w.timer = time.AfterFunc(w.idleTimeout, func() {
				w.fire(myGen)
			})
		} else {
			w.timer.Reset(w.idleTimeout)
		}
	}
	w.mu.Unlock()

	n, err := w.body.Read(p)

	w.mu.Lock()
	w.active = false
	if w.timer != nil {
		if !w.timer.Stop() {
			// Timer callback already fired or is queued for w.gen; discard timer and
			// advance generation so a stale callback cannot affect any subsequent Read.
			w.timer = nil
			w.gen++
		}
	}
	timedOut := w.timedOut
	w.mu.Unlock()

	if timedOut && !errors.Is(err, io.EOF) && (err != nil || n == 0) {
		return n, fmt.Errorf("%w (%s)", ErrReadIdleTimeout, w.idleTimeout)
	}
	return n, err
}

func (w *IdleWatchdogReadCloser) Close() error {
	w.closeOnce.Do(func() {
		w.mu.Lock()
		w.closed = true
		w.active = false
		w.gen++
		if w.timer != nil {
			w.timer.Stop()
			w.timer = nil
		}
		cancel := w.cancel
		w.mu.Unlock()

		if w.body != nil {
			w.closeErr = w.body.Close()
		}
		if cancel != nil {
			cancel()
		}
	})
	return w.closeErr
}

func effectiveReadIdleTimeout(d time.Duration) time.Duration {
	if d < 0 {
		return 0
	}
	if d == 0 {
		return DefaultReadIdleTimeout
	}
	return d
}

func isValidURLScheme(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		isAlpha := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
		if i == 0 {
			if !isAlpha {
				return false
			}
			continue
		}
		if !isAlpha && !(c >= '0' && c <= '9') && c != '+' && c != '-' && c != '.' {
			return false
		}
	}
	return true
}

func stripASCIIControlBytes(s string) string {
	hasCtrl := false
	for i := 0; i < len(s); i++ {
		if s[i] < 0x20 || s[i] == 0x7f {
			hasCtrl = true
			break
		}
	}
	if !hasCtrl {
		return s
	}
	var b strings.Builder
	b.Grow(len(s))
	for i := 0; i < len(s); i++ {
		if s[i] < 0x20 || s[i] == 0x7f {
			continue
		}
		b.WriteByte(s[i])
	}
	return b.String()
}

// RedactURLForLog strips userinfo credentials, query parameters (such as presigned
// S3/CDN tokens), and fragments from rawURL so logs and returned errors never leak secrets.
func RedactURLForLog(rawURL string) string {
	s := strings.TrimSpace(rawURL)
	if s == "" {
		return ""
	}
	u, err := url.Parse(s)
	if err != nil || u.Host == "" || (u.Scheme == "" && !strings.HasPrefix(s, "//")) {
		if idx := strings.IndexAny(s, "?#"); idx >= 0 {
			s = s[:idx]
		}
		s = stripASCIIControlBytes(s)
		// Strip embedded userinfo@ from authority even when URL parsing fails or uses
		// extra/single slashes or backslashes.
		authStart := 0
		if strings.HasPrefix(s, "//") {
			authStart = 2
			for authStart < len(s) && (s[authStart] == '/' || s[authStart] == '\\') {
				authStart++
			}
		} else if sep := strings.Index(s, "://"); sep >= 0 {
			authStart = sep + 3
			for authStart < len(s) && (s[authStart] == '/' || s[authStart] == '\\') {
				authStart++
			}
		} else if colon := strings.IndexByte(s, ':'); colon > 0 && colon+1 < len(s) &&
			(s[colon+1] == '/' || s[colon+1] == '\\') && isValidURLScheme(s[:colon]) {
			authStart = colon + 1
			for authStart < len(s) && (s[authStart] == '/' || s[authStart] == '\\') {
				authStart++
			}
		}
		rest := s[authStart:]
		authority := rest
		if sep := strings.IndexAny(rest, "/\\"); sep >= 0 {
			authority = rest[:sep]
		}
		if at := strings.LastIndexByte(authority, '@'); at >= 0 {
			s = s[:authStart] + rest[at+1:]
		}
		return stripASCIIControlBytes(s)
	}
	clean := url.URL{
		Scheme: u.Scheme,
		Host:   u.Host,
		Path:   u.Path,
	}
	return stripASCIIControlBytes(clean.String())
}

func redactURLForLog(rawURL string) string {
	return RedactURLForLog(rawURL)
}

const maxRedactErrorDepth = 16

var errNestedRedacted = errors.New("fastfetch: nested error redacted")

type visitedErrKey struct {
	typ reflect.Type
	ptr uintptr
}

type urlRedaction struct {
	raw   string
	clean string
}

func isTypedNilErrorPtr(err error) bool {
	if err == nil {
		return true
	}
	rv := reflect.ValueOf(err)
	return rv.Kind() == reflect.Pointer && rv.IsNil()
}

func scrubURLRedactions(msg string, pairs []urlRedaction) string {
	if msg == "" || len(pairs) == 0 {
		return msg
	}
	sorted := append([]urlRedaction(nil), pairs...)
	sort.Slice(sorted, func(i, j int) bool {
		return len(sorted[i].raw) > len(sorted[j].raw)
	})
	for _, p := range sorted {
		if p.raw == "" || p.raw == p.clean {
			continue
		}
		msg = strings.ReplaceAll(msg, strconv.Quote(p.raw), strconv.Quote(p.clean))
		msg = strings.ReplaceAll(msg, p.raw, p.clean)
	}
	return msg
}

type redactedWrapError struct {
	msg   string
	inner error
}

func (e *redactedWrapError) Error() string { return e.msg }
func (e *redactedWrapError) Unwrap() error { return e.inner }

type redactedMultiError struct {
	msg  string
	errs []error
}

func (e *redactedMultiError) Error() string   { return e.msg }
func (e *redactedMultiError) Unwrap() []error { return e.errs }

func joinRedactedErrorMessages(errs []error) string {
	var parts []string
	for _, err := range errs {
		if !isTypedNilErrorPtr(err) {
			parts = append(parts, err.Error())
		}
	}
	if len(parts) == 0 {
		return errNestedRedacted.Error()
	}
	return strings.Join(parts, "\n")
}

// RedactURLError recursively strips userinfo, query parameters, and fragments from
// any *url.Error across arbitrarily nested single-unwrap and multi-unwrap error trees,
// preserving outer diagnostic prefixes, sibling errors, and errors.Is / errors.As chains.
// Cycles and chains deeper than 16 levels fail closed so secrets can never leak.
func RedactURLError(err error) error {
	if isTypedNilErrorPtr(err) {
		return nil
	}
	redacted, _, _, _ := redactURLErrorWalk(err, 0, make(map[visitedErrKey]bool))
	return redacted
}

func redactURLErrorWalk(err error, depth int, visited map[visitedErrKey]bool) (out error, changed bool, failClosed bool, urlPairs []urlRedaction) {
	if isTypedNilErrorPtr(err) {
		return nil, false, false, nil
	}
	if depth > maxRedactErrorDepth {
		return errNestedRedacted, true, true, nil
	}

	rv := reflect.ValueOf(err)
	if rv.Kind() == reflect.Pointer {
		key := visitedErrKey{typ: rv.Type(), ptr: rv.Pointer()}
		if visited[key] {
			return errNestedRedacted, true, true, nil
		}
		visited[key] = true
		defer delete(visited, key)
	}

	if ue, ok := err.(*url.Error); ok {
		cleanURL := RedactURLForLog(ue.URL)
		redactedInner, innerChanged, innerFailClosed, innerPairs := redactURLErrorWalk(ue.Err, depth+1, visited)
		pairs := innerPairs
		if ue.URL != "" && cleanURL != ue.URL {
			pairs = append(append([]urlRedaction(nil), innerPairs...), urlRedaction{raw: ue.URL, clean: cleanURL})
		}
		if cleanURL == ue.URL && !innerChanged {
			return ue, false, false, pairs
		}
		return &url.Error{
			Op:  ue.Op,
			URL: cleanURL,
			Err: redactedInner,
		}, true, innerFailClosed, pairs
	}

	if multi, ok := err.(interface{ Unwrap() []error }); ok {
		children := multi.Unwrap()
		redactedChildren := make([]error, len(children))
		childChanged := make([]bool, len(children))
		anyChanged := false
		anyFailClosed := false
		var allPairs []urlRedaction
		for i, child := range children {
			rc, ch, fc, cp := redactURLErrorWalk(child, depth+1, visited)
			redactedChildren[i] = rc
			childChanged[i] = ch
			if ch {
				anyChanged = true
			}
			if fc {
				anyFailClosed = true
			}
			if len(cp) > 0 {
				allPairs = append(allPairs, cp...)
			}
		}
		if !anyChanged {
			return err, false, false, allPairs
		}
		if anyFailClosed {
			return &redactedMultiError{
				msg:  joinRedactedErrorMessages(redactedChildren),
				errs: redactedChildren,
			}, true, true, allPairs
		}
		origMsg := err.Error()
		type repPair struct {
			raw      string
			redacted string
		}
		reps := make([]repPair, 0, len(children))
		allMatched := true
		for i, child := range children {
			if !childChanged[i] || isTypedNilErrorPtr(child) {
				continue
			}
			rawStr := child.Error()
			if rawStr == "" || !strings.Contains(origMsg, rawStr) {
				allMatched = false
				break
			}
			redStr := ""
			if !isTypedNilErrorPtr(redactedChildren[i]) {
				redStr = redactedChildren[i].Error()
			}
			reps = append(reps, repPair{raw: rawStr, redacted: redStr})
		}
		msg := origMsg
		if allMatched && len(reps) > 0 {
			sort.Slice(reps, func(i, j int) bool {
				return len(reps[i].raw) > len(reps[j].raw)
			})
			for _, rp := range reps {
				msg = strings.ReplaceAll(msg, rp.raw, rp.redacted)
			}
		} else {
			msg = joinRedactedErrorMessages(redactedChildren)
		}
		msg = scrubURLRedactions(msg, allPairs)
		return &redactedMultiError{
			msg:  msg,
			errs: redactedChildren,
		}, true, false, allPairs
	}

	if single, ok := err.(interface{ Unwrap() error }); ok {
		inner := single.Unwrap()
		if isTypedNilErrorPtr(inner) {
			return err, false, false, nil
		}
		redactedInner, innerChanged, innerFailClosed, innerPairs := redactURLErrorWalk(inner, depth+1, visited)
		if !innerChanged {
			return err, false, false, innerPairs
		}
		if innerFailClosed {
			if isTypedNilErrorPtr(redactedInner) || redactedInner == errNestedRedacted {
				return errNestedRedacted, true, true, innerPairs
			}
			return &redactedWrapError{
				msg:   redactedInner.Error(),
				inner: redactedInner,
			}, true, true, innerPairs
		}
		origMsg := err.Error()
		rawInnerStr := ""
		if !isTypedNilErrorPtr(inner) {
			rawInnerStr = inner.Error()
		}
		redInnerStr := ""
		if !isTypedNilErrorPtr(redactedInner) {
			redInnerStr = redactedInner.Error()
		}
		msg := redInnerStr
		if rawInnerStr != "" && strings.Contains(origMsg, rawInnerStr) {
			msg = strings.ReplaceAll(origMsg, rawInnerStr, redInnerStr)
		} else if msg == "" {
			msg = errNestedRedacted.Error()
		}
		msg = scrubURLRedactions(msg, innerPairs)
		return &redactedWrapError{
			msg:   msg,
			inner: redactedInner,
		}, true, false, innerPairs
	}

	return err, false, false, nil
}

func redactURLError(err error) error {
	return RedactURLError(err)
}

func firstNonEmptyEnv(names ...string) string {
	for _, n := range names {
		if v := strings.TrimSpace(os.Getenv(n)); v != "" {
			return v
		}
	}
	return ""
}

func isAllNoProxyEnv() bool {
	noProxy := firstNonEmptyEnv("NO_PROXY", "no_proxy")
	if noProxy == "" {
		return false
	}
	for _, entry := range strings.Split(noProxy, ",") {
		if strings.TrimSpace(entry) == "*" {
			return true
		}
	}
	return false
}

// isConfiguredEnvProxyAddr reports whether addr (exact host:port) matches an operator-configured
// HTTP(S)/ALL proxy environment variable (e.g. Tor socks5h://127.0.0.1:9050 or corporate proxy)
// so socket-level SSRF filtering never blocks intentional proxy routing while still blocking
// unrelated ports on the same local host (e.g. 127.0.0.1:6379).
func isConfiguredEnvProxyAddr(addr string) bool {
	if isAllNoProxyEnv() {
		return false
	}
	reqHost, reqPort, err := net.SplitHostPort(strings.TrimSpace(addr))
	if err != nil || reqPort == "" {
		return false
	}
	h := strings.TrimRight(strings.ToLower(strings.TrimSpace(strings.Trim(reqHost, "[]"))), ".")
	if h == "" {
		return false
	}
	reqIP := net.ParseIP(h)
	proxyVals := []string{
		firstNonEmptyEnv("HTTP_PROXY", "http_proxy"),
		firstNonEmptyEnv("HTTPS_PROXY", "https_proxy"),
		firstNonEmptyEnv("ALL_PROXY", "all_proxy"),
	}
	for _, raw := range proxyVals {
		if raw == "" {
			continue
		}
		if !strings.Contains(raw, "://") {
			raw = "http://" + raw
		}
		u, err := url.Parse(raw)
		if err != nil || u.Host == "" || strings.HasSuffix(u.Host, ":") {
			continue
		}
		ph := strings.TrimRight(strings.ToLower(strings.TrimSpace(strings.Trim(u.Hostname(), "[]"))), ".")
		pp := strings.TrimSpace(u.Port())
		scheme := strings.ToLower(u.Scheme)
		switch scheme {
		case "http":
			if pp == "" {
				pp = "80"
			}
		case "https":
			if pp == "" {
				pp = "443"
			}
		case "socks5", "socks5h", "socks4", "socks4a":
			if pp == "" {
				pp = "1080"
			}
		default:
			continue
		}
		if ph == "" || pp == "" || pp != reqPort {
			continue
		}
		proxyIP := net.ParseIP(ph)
		if reqIP != nil && proxyIP != nil {
			if reqIP.Equal(proxyIP) {
				return true
			}
		} else if reqIP == nil && proxyIP == nil && ph == h {
			return true
		}
	}
	return false
}

// isBlockedResolvedIP reports whether a post-DNS resolved IP address must be refused by the socket guard.
func isBlockedResolvedIP(ip net.IP, allowExplicitLocal bool) bool {
	return IsBlockedIP(ip, allowExplicitLocal)
}

// SafeDialContext returns a net.Dialer DialContext enforcing post-DNS IP filtering via Control
// so public hostnames cannot DNS-rebind to loopback, private, or cloud metadata (169.254.169.254)
// addresses. Operator-configured env proxy hosts and any explicitly allowlisted local hosts
// (such as a Docker Compose CatalogAPI hostname) may resolve to private/loopback IPs while
// link-local/metadata/unspecified IPs remain unconditionally blocked.
func SafeDialContext(allowExplicitLocal bool, allowedLocalHosts ...string) func(ctx context.Context, network, addr string) (net.Conn, error) {
	return safeDialContext(allowExplicitLocal, true, allowedLocalHosts...)
}

// SafeDialContextDirect returns a net.Dialer DialContext identical to SafeDialContext EXCEPT
// it never exempts operator-configured env proxy endpoints (HTTP_PROXY/HTTPS_PROXY/ALL_PROXY).
// Use this for direct dialers that do not route through an HTTP/SOCKS env proxy so setting
// HTTP_PROXY=http://127.0.0.1:<port> cannot be abused for direct SSRF to that endpoint.
func SafeDialContextDirect(allowExplicitLocal bool, allowedLocalHosts ...string) func(ctx context.Context, network, addr string) (net.Conn, error) {
	return safeDialContext(allowExplicitLocal, false, allowedLocalHosts...)
}

func safeDialContext(allowExplicitLocal bool, allowEnvProxy bool, allowedLocalHosts ...string) func(ctx context.Context, network, addr string) (net.Conn, error) {
	allowedSet := make(map[string]bool, len(allowedLocalHosts))
	for _, h := range allowedLocalHosts {
		if norm := strings.TrimRight(strings.ToLower(strings.TrimSpace(strings.Trim(h, "[]"))), "."); norm != "" {
			allowedSet[norm] = true
		}
	}
	return func(ctx context.Context, network, addr string) (net.Conn, error) {
		reqHost := addr
		if h, _, err := net.SplitHostPort(addr); err == nil {
			reqHost = h
		}
		normHost := strings.TrimRight(strings.ToLower(strings.TrimSpace(strings.Trim(reqHost, "[]"))), ".")
		if isAlwaysBlockedMetadataHost(normHost) {
			return nil, fmt.Errorf("fastfetch: blocked dial to cloud metadata host %q", reqHost)
		}
		isEnvProxy := allowEnvProxy && isConfiguredEnvProxyAddr(addr)
		if !isEnvProxy {
			if normHost == "onion" || strings.HasSuffix(normHost, ".onion") {
				return nil, fmt.Errorf("fastfetch: blocked direct clearnet dial to .onion host %q (configure ALL_PROXY=socks5h://...)", reqHost)
			}
			if IsNonCanonicalIPv4Literal(normHost) {
				return nil, fmt.Errorf("fastfetch: blocked dial to non-canonical IP literal %q", reqHost)
			}
		}
		hostPermitsLocal := (allowExplicitLocal && !IsNonCanonicalIPv4Literal(normHost) && !isAlwaysBlockedMetadataHost(normHost) && isLocalOrPrivateHost(normHost)) ||
			allowedSet[normHost] ||
			isEnvProxy
		dialer := &net.Dialer{
			Timeout:   30 * time.Second,
			KeepAlive: 30 * time.Second,
			Control: func(netw, resolvedAddr string, _ syscall.RawConn) error {
				ipStr := resolvedAddr
				if h, _, err := net.SplitHostPort(resolvedAddr); err == nil {
					ipStr = h
				}
				ip := ParseHostIP(ipStr)
				if isBlockedResolvedIP(ip, hostPermitsLocal) {
					return fmt.Errorf("fastfetch: blocked connection to private/loopback/metadata IP %s (host %q)", ipStr, reqHost)
				}
				return nil
			},
		}
		return dialer.DialContext(ctx, network, addr)
	}
}

// NewSafeTransport constructs an *http.Transport tuned for high-throughput HTTP/1.1
// multi-socket parallelism (avoiding HTTP/2 single-connection head-of-line blocking),
// with SSRF-guarded HTTP_PROXY/HTTPS_PROXY/ALL_PROXY support and post-DNS IP filtering
// via net.Dialer.Control.
func NewSafeTransport(allowExplicitLocal bool, concurrency int, allowedLocalHosts ...string) *http.Transport {
	if tr, err := NewSafeTransportWithProxyOptions(allowExplicitLocal, concurrency, "", allowedLocalHosts...); err == nil && tr != nil {
		return tr
	}
	if concurrency <= 0 {
		concurrency = DefaultConcurrency
	}
	maxConns := concurrency * 2
	if maxConns < 16 {
		maxConns = 16
	}
	return &http.Transport{
		Proxy:                 http.ProxyFromEnvironment,
		DialContext:           SafeDialContextDirect(allowExplicitLocal, allowedLocalHosts...),
		ForceAttemptHTTP2:     false,
		TLSNextProto:          make(map[string]func(string, *tls.Conn) http.RoundTripper),
		MaxIdleConns:          maxConns,
		MaxIdleConnsPerHost:   maxConns,
		MaxConnsPerHost:       maxConns,
		IdleConnTimeout:       60 * time.Second,
		ResponseHeaderTimeout: 30 * time.Second,
	}
}

// NewSafeClient constructs a reusable *http.Client backed by NewSafeTransport and
// SafeCheckRedirect so callers pulling multiple files can share one connection pool.
func NewSafeClient(allowExplicitLocal bool, concurrency int, allowedLocalHosts ...string) *http.Client {
	return &http.Client{
		Transport:     NewSafeTransport(allowExplicitLocal, concurrency, allowedLocalHosts...),
		Timeout:       0,
		CheckRedirect: SafeCheckRedirect,
	}
}

// SafeCheckRedirect enforces redirect bounds, blocks non-HTTP(S) schemes, HTTPS->HTTP downgrades,
// cloud metadata/link-local/private/loopback SSRF targets (when starting from a public origin),
// and strips Authorization headers whenever a redirect leaves HTTPS huggingface.co.
func SafeCheckRedirect(req *http.Request, via []*http.Request) error {
	if len(via) >= 10 {
		return errors.New("fastfetch: stopped after 10 redirects")
	}
	scheme := strings.ToLower(req.URL.Scheme)
	if scheme != "http" && scheme != "https" {
		return fmt.Errorf("fastfetch: blocked redirect to unsupported scheme %q", req.URL.Scheme)
	}
	if len(via) > 0 && strings.EqualFold(via[0].URL.Scheme, "https") && scheme != "https" {
		return fmt.Errorf("fastfetch: blocked HTTPS-to-HTTP redirect downgrade to %s", req.URL.Host)
	}
	rawHost := req.URL.Hostname()
	host := strings.TrimRight(strings.ToLower(strings.TrimSpace(rawHost)), ".")
	if isAlwaysBlockedMetadataHost(rawHost) {
		return fmt.Errorf("fastfetch: blocked redirect to cloud metadata host %q", host)
	}
	if ip := ParseHostIP(rawHost); ip != nil && IsBlockedIP(ip, true) {
		return fmt.Errorf("fastfetch: blocked redirect to reserved/metadata IP %s", ip)
	}
	if IsNonCanonicalIPv4Literal(rawHost) {
		return fmt.Errorf("fastfetch: blocked redirect to non-canonical IPv4 literal %q", host)
	}
	initialLocal := len(via) > 0 && !IsNonCanonicalIPv4Literal(via[0].URL.Hostname()) && !isAlwaysBlockedMetadataHost(via[0].URL.Hostname()) && isLocalOrPrivateHost(via[0].URL.Hostname())
	if !initialLocal && isLocalOrPrivateHost(rawHost) {
		return fmt.Errorf("fastfetch: blocked redirect to local/private host %q", host)
	}
	// Never carry HF_TOKEN across redirects to non-HuggingFace hosts, cleartext HTTP,
	// or when the original request did not originate from HTTPS huggingface.co.
	origHF := len(via) > 0 && via[0] != nil && via[0].URL != nil && isHTTPSHuggingFaceURL(via[0].URL.String())
	if !origHF || scheme != "https" || (host != "huggingface.co" && !strings.HasSuffix(host, ".huggingface.co")) {
		req.Header.Del("Authorization")
	}
	// Strip Referer, Cookie, and Proxy-Authorization on cross-host redirects so gateway
	// redirects (e.g. openface.co/ws/ -> upstream/mirror) never leak origin URLs or
	// trigger anti-hotlink 403/416 responses (Issue #54).
	if len(via) > 0 && via[len(via)-1] != nil && via[len(via)-1].URL != nil &&
		!strings.EqualFold(via[len(via)-1].URL.Host, req.URL.Host) {
		req.Header.Del("Referer")
		req.Header.Del("Cookie")
		req.Header.Del("Proxy-Authorization")
	}
	return nil
}

// Download fetches a file from one or more WebSeed URLs using parallel byte-range requests
// when supported, verifies SHA-256 integrity, and atomically commits to DestPath.
func Download(ctx context.Context, opts Options) (*Result, error) {
	if len(opts.URLs) == 0 {
		return nil, errors.New("fastfetch: at least one URL is required")
	}
	enforceSize := opts.HasExpectedSize || opts.ExpectedSize > 0
	if enforceSize && opts.ExpectedSize < 0 {
		return nil, fmt.Errorf("fastfetch: invalid negative expected size %d", opts.ExpectedSize)
	}
	if opts.ExpectedSize > maxSaneFileBytes {
		return nil, fmt.Errorf("fastfetch: expected size %d exceeds max safety bound %d", opts.ExpectedSize, maxSaneFileBytes)
	}
	if opts.Concurrency <= 0 {
		opts.Concurrency = DefaultConcurrency
	}
	if opts.ChunkSize <= 0 {
		opts.ChunkSize = DefaultChunkSize
	}
	if opts.RangeThreshold <= 0 {
		opts.RangeThreshold = DefaultRangeThreshold
	}
	if opts.MaxRetries <= 0 {
		opts.MaxRetries = DefaultMaxRetries
	}
	effectiveURLs := opts.URLs
	var probeURLs []string
	// Untrusted Hugging Face mirrors must NEVER serve unhashed bytes without a pinned SHA-256.
	// When configured, place mirror URLs ahead of huggingface.co and openface.co/ws/ redirects
	// and probe only the configured mirror URLs up front so an unreachable/DNS-poisoned
	// huggingface.co never stalls probeMirrors for 10s per file (Issue #49); original URLs
	// remain trailing in effectiveURLs as automatic fallback if all mirrors fail.
	if len(opts.HFMirrors) > 0 && strings.TrimSpace(opts.ExpectedSHA256) != "" {
		expanded := ExpandURLsWithHFMirrorsOrdered(opts.URLs, opts.HFMirrors, true)
		mirrorOnly, fallbackOnly := partitionURLsByHFMirrors(expanded, opts.HFMirrors)
		if len(mirrorOnly) > 0 {
			effectiveURLs = append(append([]string(nil), mirrorOnly...), fallbackOnly...)
			probeURLs = mirrorOnly
		} else {
			effectiveURLs = expanded
		}
	}
	if len(probeURLs) == 0 {
		probeURLs = effectiveURLs
	}
	client := opts.HTTPClient
	if client == nil {
		allowLocal := false
		for _, rawURL := range opts.URLs {
			if u, err := url.Parse(rawURL); err == nil && !IsNonCanonicalIPv4Literal(u.Hostname()) && !isAlwaysBlockedMetadataHost(u.Hostname()) && isLocalOrPrivateHost(u.Hostname()) {
				allowLocal = true
				break
			}
		}
		if strings.TrimSpace(opts.ProxyURL) != "" {
			tr, err := NewSafeTransportWithProxyOptions(allowLocal, opts.Concurrency, opts.ProxyURL)
			if err != nil {
				return nil, err
			}
			defer tr.CloseIdleConnections()
			client = &http.Client{
				Transport:     tr,
				Timeout:       0,
				CheckRedirect: SafeCheckRedirect,
			}
		} else {
			client = NewSafeClient(allowLocal, opts.Concurrency)
			if tr, ok := client.Transport.(*http.Transport); ok {
				defer tr.CloseIdleConnections()
			}
		}
	} else if client.CheckRedirect == nil {
		cp := *client
		cp.CheckRedirect = SafeCheckRedirect
		client = &cp
	}

	if err := os.MkdirAll(filepath.Dir(opts.DestPath), 0o755); err != nil {
		return nil, err
	}

	start := time.Now()
	probes := probeMirrors(ctx, client, probeURLs, opts.AuthToken)
	mirrors := make([]*mirrorTarget, 0, len(effectiveURLs))
	rangeMirrors := make([]*mirrorTarget, 0, len(effectiveURLs))
	var best *probeInfo
	for i := range probes {
		p := &probes[i]
		if enforceSize && p.hasContentLength && p.contentLength != opts.ExpectedSize {
			continue
		}
		mt := &mirrorTarget{
			origURL:     p.url,
			resolvedURL: p.resolvedURL,
		}
		mirrors = append(mirrors, mt)
		if p.acceptRanges {
			rangeMirrors = append(rangeMirrors, mt)
		}
		pRank := probeRank(p)
		if best == nil || pRank > probeRank(best) || (pRank == probeRank(best) && p.latency < best.latency) {
			best = p
		}
	}
	if len(mirrors) == 0 {
		// Probe failed (e.g. HEAD blocked); fall back to trying original URLs directly via GET.
		for _, u := range effectiveURLs {
			mirrors = append(mirrors, &mirrorTarget{origURL: u})
		}
	}

	var bytesWritten int64
	var resumedBytes int64
	var resumedChunks int
	var chunksCount int
	var shaHex string
	mirrorUsed := mirrors[0].origURL

	useParallel := best != nil && best.acceptRanges && best.hasContentLength && len(rangeMirrors) > 0 &&
		best.contentLength >= opts.RangeThreshold && opts.Concurrency > 1 &&
		!(enforceSize && opts.ExpectedSize == 0)
	// Resume requires a cryptographic ExpectedSHA256 so partial chunks are never blindly
	// merged across changed upstream objects without full integrity verification.
	expectedSHA := strings.TrimSpace(opts.ExpectedSHA256)
	enableResume := useParallel && strings.TrimSpace(opts.DestPath) != "" && best.contentLength > 0 && !opts.DisableResume && expectedSHA != ""

	if enableResume {
		mirrorUsed = best.url
		partPath := opts.DestPath + ".part"
		metaPath := opts.DestPath + ".part.meta"

		releaseLock, locked := acquireInProcessPartLock(partPath)
		if !locked {
			return nil, fmt.Errorf("fastfetch: download already in progress for %s (partial file locked)", opts.DestPath)
		}
		defer releaseLock()

		// Fail closed if either .part or .part.meta is a symlink, non-regular, or hardlinked file
		// before opening/creating .part so no empty partial file is left behind on rejection.
		if err := checkPathRegularSingleLink(partPath); err != nil {
			return nil, err
		}
		if err := checkPathRegularSingleLink(metaPath); err != nil {
			return nil, err
		}

		// Acquire and hold the exclusively locked .part descriptor across download, SHA-256
		// verification, optional fresh retry, and atomic commit.
		partFile, err := openAndLockPartFile(partPath, 0o644)
		if err != nil {
			return nil, err
		}
		partFileClosed := false
		defer func() {
			if !partFileClosed && partFile != nil {
				_ = closePartFile(partFile)
			}
		}()

		for attempt := 0; attempt < 2; attempt++ {
			var dlErr error
			var completedAny bool
			resumedBytes, resumedChunks, chunksCount, shaHex, completedAny, dlErr = downloadParallelRanges(
				ctx,
				client,
				rangeMirrors,
				partPath,
				metaPath,
				best.contentLength,
				opts,
				true,
				attempt == 0,
				partFile,
			)
			if dlErr != nil {
				if !completedAny {
					partFileClosed = true
					removeAndClosePartFile(partFile, partPath, metaPath)
				}
				return nil, dlErr
			}
			if !strings.EqualFold(shaHex, expectedSHA) {
				_ = os.Remove(metaPath)
				if attempt == 0 && resumedChunks > 0 && ctx.Err() == nil {
					// Corrupted resumed .part: purge partial metadata and retry fresh once
					// while keeping partFile exclusively locked.
					continue
				}
				partFileClosed = true
				removeAndClosePartFile(partFile, partPath, metaPath)
				return nil, fmt.Errorf("fastfetch: SHA-256 mismatch for %s: got=%s want=%s", opts.DestPath, shaHex, opts.ExpectedSHA256)
			}
			partFileClosed = true
			if err := commitPartFile(partFile, partPath, metaPath, opts.DestPath); err != nil {
				if errors.Is(err, errPartFileRejected) {
					_ = os.Remove(metaPath)
				}
				return nil, err
			}
			bytesWritten = best.contentLength
			break
		}
	} else {
		tmpFile, err := os.CreateTemp(filepath.Dir(opts.DestPath), "."+filepath.Base(opts.DestPath)+"-*.part")
		if err != nil {
			return nil, err
		}
		tmpPath := tmpFile.Name()
		_ = tmpFile.Chmod(0o644)
		_ = tmpFile.Close()
		defer func() { _ = os.Remove(tmpPath) }()

		if useParallel {
			mirrorUsed = best.url
			var dlErr error
			_, _, chunksCount, shaHex, _, dlErr = downloadParallelRanges(
				ctx,
				client,
				rangeMirrors,
				tmpPath,
				"",
				best.contentLength,
				opts,
				false,
				false,
				nil,
			)
			if dlErr != nil {
				return nil, dlErr
			}
			bytesWritten = best.contentLength
		} else {
			var dlErr error
			bytesWritten, shaHex, mirrorUsed, dlErr = downloadSingleStream(ctx, client, mirrors, tmpPath, opts)
			if dlErr != nil {
				return nil, dlErr
			}
			chunksCount = 1
		}

		if opts.ExpectedSHA256 != "" && !strings.EqualFold(shaHex, opts.ExpectedSHA256) {
			return nil, fmt.Errorf("fastfetch: SHA-256 mismatch for %s: got=%s want=%s", opts.DestPath, shaHex, opts.ExpectedSHA256)
		}

		if err := os.Rename(tmpPath, opts.DestPath); err != nil {
			return nil, err
		}
	}

	elapsed := time.Since(start)
	transferred := bytesWritten - resumedBytes
	if transferred < 0 {
		transferred = 0
	}
	bps := float64(transferred)
	if elapsed.Seconds() > 0 {
		bps = float64(transferred) / elapsed.Seconds()
	}

	return &Result{
		DestPath:       opts.DestPath,
		BytesWritten:   bytesWritten,
		ResumedBytes:   resumedBytes,
		ResumedChunks:  resumedChunks,
		SHA256Hex:      shaHex,
		Duration:       elapsed,
		BytesPerSec:    bps,
		ParallelChunks: chunksCount,
		MirrorUsed:     mirrorUsed,
	}, nil
}

var (
	activePartLocksMu sync.Mutex
	activePartLocks   = make(map[string]struct{})
)

func acquireInProcessPartLock(partPath string) (func(), bool) {
	key := filepath.Clean(partPath)
	if abs, err := filepath.Abs(key); err == nil {
		key = abs
	}
	activePartLocksMu.Lock()
	if _, busy := activePartLocks[key]; busy {
		activePartLocksMu.Unlock()
		return nil, false
	}
	activePartLocks[key] = struct{}{}
	activePartLocksMu.Unlock()
	return func() {
		activePartLocksMu.Lock()
		delete(activePartLocks, key)
		activePartLocksMu.Unlock()
	}, true
}

type byteRange struct {
	index int
	start int64
	end   int64 // inclusive
}

func downloadParallelRanges(
	ctx context.Context,
	client *http.Client,
	mirrors []*mirrorTarget,
	partPath string,
	metaPath string,
	totalSize int64,
	opts Options,
	resumable bool,
	allowExistingResume bool,
	lockedFile *os.File,
) (int64, int, int, string, bool, error) {
	var ranges []byteRange
	for offset, idx := int64(0), 0; offset < totalSize; offset, idx = offset+opts.ChunkSize, idx+1 {
		end := offset + opts.ChunkSize - 1
		if end >= totalSize {
			end = totalSize - 1
		}
		ranges = append(ranges, byteRange{index: idx, start: offset, end: end})
	}

	completed := make([]bool, len(ranges))
	var resumedBytes int64
	var resumedChunks int

	var f *os.File
	var err error
	ownsFile := false
	resumed := false

	if resumable {
		// Fail closed if either .part or .part.meta is a symlink, non-regular, or hardlinked file.
		if err := checkPathRegularSingleLink(partPath); err != nil {
			return 0, 0, 0, "", false, err
		}
		if err := checkPathRegularSingleLink(metaPath); err != nil {
			return 0, 0, 0, "", false, err
		}

		f = lockedFile
		if f == nil {
			f, err = openAndLockPartFile(partPath, 0o644)
			if err != nil {
				return 0, 0, 0, "", false, err
			}
			ownsFile = true
		}

		if allowExistingResume {
			if meta, ok := loadValidPartMetadata(metaPath, totalSize, opts.ChunkSize, opts.ExpectedSHA256); ok {
				if fi, serr := f.Stat(); serr == nil && fi.Mode().IsRegular() && fi.Size() == totalSize {
					for _, idx := range meta.CompletedChunks {
						if idx >= 0 && idx < len(ranges) && !completed[idx] {
							completed[idx] = true
							resumedChunks++
							resumedBytes += ranges[idx].end - ranges[idx].start + 1
						}
					}
					if resumedChunks > 0 {
						resumed = true
					}
				}
			}
		}

		if !resumed {
			_ = os.Remove(metaPath)
			if err := f.Truncate(0); err != nil {
				if ownsFile {
					removeAndClosePartFile(f, partPath, metaPath)
				}
				return 0, 0, 0, "", false, err
			}
			if err := f.Truncate(totalSize); err != nil {
				if ownsFile {
					removeAndClosePartFile(f, partPath, metaPath)
				}
				return 0, 0, 0, "", false, err
			}
		}
	} else {
		f, err = openRegularFileNoFollow(partPath, os.O_CREATE|os.O_RDWR|os.O_TRUNC, 0o644)
		if err != nil {
			return 0, 0, 0, "", false, err
		}
		ownsFile = true
		if err := f.Truncate(totalSize); err != nil {
			_ = f.Close()
			return 0, 0, 0, "", false, err
		}
	}

	closed := false
	defer func() {
		if ownsFile && !closed && f != nil {
			if resumable {
				_ = closePartFile(f)
			} else {
				_ = f.Close()
			}
		}
	}()

	pending := make([]byteRange, 0, len(ranges)-resumedChunks)
	for _, r := range ranges {
		if !completed[r.index] {
			pending = append(pending, r)
		}
	}

	workers := opts.Concurrency
	if workers > len(pending) {
		workers = len(pending)
	}

	workCh := make(chan byteRange, len(pending))
	for _, r := range pending {
		workCh <- r
	}
	close(workCh)

	ctx, cancel := context.WithCancel(ctx)
	defer cancel()

	var doneBytes atomic.Int64
	var fetchedBytes atomic.Int64
	doneBytes.Store(resumedBytes)
	if resumedBytes > 0 && opts.OnProgress != nil {
		opts.OnProgress(ProgressUpdate{
			BytesDone:   resumedBytes,
			TotalBytes:  totalSize,
			BytesPerSec: 0,
		})
	}

	start := time.Now()
	var wg sync.WaitGroup

	// Overlap contiguous in-order SHA-256 verification (1 MiB buffer + sha256-simd)
	// with network I/O while each chunk's written bytes are still hot in the OS page cache.
	// Resumed chunks are verified from disk in exact sequential order as well.
	// firstErr is strictly guarded by hashMu and only read after hashWg.Wait().
	var hashMu sync.Mutex
	hashCond := sync.NewCond(&hashMu)
	hashAborted := false
	completedCount := resumedChunks
	dirtyChunks := 0
	lastPersist := time.Now()
	var firstErr error
	var shaHex string

	var persistMu sync.Mutex
	persistMeta := func() {
		if !resumable || metaPath == "" {
			return
		}
		persistMu.Lock()
		defer persistMu.Unlock()

		hashMu.Lock()
		doneIdx := make([]int, 0, completedCount)
		for idx, ok := range completed {
			if ok {
				doneIdx = append(doneIdx, idx)
			}
		}
		hashMu.Unlock()

		if len(doneIdx) == 0 {
			return
		}
		_ = writePartMetadataAtomic(metaPath, partMetadata{
			Version:         partMetaVersion,
			TotalSize:       totalSize,
			ChunkSize:       opts.ChunkSize,
			ExpectedSHA256:  strings.ToLower(strings.TrimSpace(opts.ExpectedSHA256)),
			CompletedChunks: doneIdx,
		})
	}

	abortAll := func(err error) {
		if err == nil {
			return
		}
		hashMu.Lock()
		if firstErr == nil {
			firstErr = err
		}
		hashAborted = true
		hashCond.Broadcast()
		hashMu.Unlock()
		cancel()
	}

	var hashWg sync.WaitGroup
	hashWg.Add(1)
	go func() {
		defer hashWg.Done()
		h := sha256simd.New()
		hBuf := make([]byte, 1<<20) // 1 MiB sequential read buffer
		for idx := 0; idx < len(ranges); idx++ {
			hashMu.Lock()
			for !completed[idx] && !hashAborted {
				hashCond.Wait()
			}
			aborted := hashAborted
			hashMu.Unlock()
			if aborted {
				return
			}
			br := ranges[idx]
			rem := br.end - br.start + 1
			off := br.start
			for rem > 0 {
				toRead := int64(len(hBuf))
				if rem < toRead {
					toRead = rem
				}
				n, rerr := f.ReadAt(hBuf[:toRead], off)
				if n > 0 {
					_, _ = h.Write(hBuf[:n])
					off += int64(n)
					rem -= int64(n)
				}
				if rerr != nil && !(rerr == io.EOF && rem == 0) {
					abortAll(fmt.Errorf("fastfetch: verify chunk %d: %w", idx, rerr))
					return
				}
			}
		}
		shaHex = hex.EncodeToString(h.Sum(nil))
	}()

	readIdleTimeout := effectiveReadIdleTimeout(opts.ReadIdleTimeout)
	for w := 0; w < workers; w++ {
		wg.Add(1)
		workerID := w
		go func() {
			defer wg.Done()
			buf := make([]byte, 128*1024)
			for br := range workCh {
				if err := ctx.Err(); err != nil {
					abortAll(err)
					return
				}
				if err := fetchChunkWithRetries(ctx, client, mirrors, workerID, f, br, buf, opts.AuthToken, opts.MaxRetries, readIdleTimeout, &doneBytes, &fetchedBytes, totalSize, start, opts.OnProgress); err != nil {
					abortAll(err)
					return
				}
				hashMu.Lock()
				if !completed[br.index] {
					completed[br.index] = true
					completedCount++
					dirtyChunks++
				}
				shouldPersist := resumable && (dirtyChunks >= metaPersistEveryN || time.Since(lastPersist) >= metaPersistInterval)
				if shouldPersist {
					dirtyChunks = 0
					lastPersist = time.Now()
				}
				hashCond.Signal()
				hashMu.Unlock()
				if shouldPersist {
					persistMeta()
				}
			}
		}()
	}

	wg.Wait()
	if cerr := ctx.Err(); cerr != nil {
		abortAll(cerr)
	}
	hashMu.Lock()
	if firstErr != nil {
		hashAborted = true
		hashCond.Broadcast()
	}
	hashMu.Unlock()
	hashWg.Wait()

	hashMu.Lock()
	errOut := firstErr
	finalCompleted := completedCount
	hashMu.Unlock()

	if errOut != nil {
		if resumable {
			if finalCompleted > 0 {
				_ = f.Sync()
				persistMeta()
				if ownsFile {
					closed = true
					_ = closePartFile(f)
				}
			} else if ownsFile {
				closed = true
				removeAndClosePartFile(f, partPath, metaPath)
			}
		}
		return resumedBytes, resumedChunks, 0, "", finalCompleted > 0, errOut
	}
	if ownsFile {
		closed = true
		var closeErr error
		if resumable {
			closeErr = closePartFile(f)
		} else {
			closeErr = f.Close()
		}
		if closeErr != nil {
			return resumedBytes, resumedChunks, 0, "", true, fmt.Errorf("fastfetch: close temp file: %w", closeErr)
		}
	}
	return resumedBytes, resumedChunks, len(ranges), shaHex, true, nil
}

func loadValidPartMetadata(metaPath string, totalSize, chunkSize int64, expectedSHA256 string) (*partMetadata, bool) {
	wantSHA := strings.TrimSpace(expectedSHA256)
	if wantSHA == "" {
		// Never resume unchecked partial files when no cryptographic ExpectedSHA256 is supplied.
		return nil, false
	}
	raw, err := readRegularFileNoFollow(metaPath, maxPartMetaBytes)
	if err != nil {
		return nil, false
	}
	var meta partMetadata
	if err := json.Unmarshal(raw, &meta); err != nil {
		return nil, false
	}
	if meta.Version != partMetaVersion || meta.TotalSize != totalSize || meta.ChunkSize != chunkSize {
		return nil, false
	}
	if !strings.EqualFold(strings.TrimSpace(meta.ExpectedSHA256), wantSHA) {
		return nil, false
	}
	if len(meta.CompletedChunks) == 0 {
		return nil, false
	}
	return &meta, true
}

func writePartMetadataAtomic(metaPath string, meta partMetadata) error {
	raw, err := json.Marshal(meta)
	if err != nil {
		return err
	}
	dir := filepath.Dir(metaPath)
	tmpF, err := os.CreateTemp(dir, "."+filepath.Base(metaPath)+".tmp-*")
	if err != nil {
		return err
	}
	tmpPath := tmpF.Name()
	if _, err := tmpF.Write(raw); err != nil {
		_ = tmpF.Close()
		_ = os.Remove(tmpPath)
		return err
	}
	if err := tmpF.Chmod(0o644); err != nil {
		_ = tmpF.Close()
		_ = os.Remove(tmpPath)
		return err
	}
	if err := tmpF.Sync(); err != nil {
		_ = tmpF.Close()
		_ = os.Remove(tmpPath)
		return err
	}
	if err := tmpF.Close(); err != nil {
		_ = os.Remove(tmpPath)
		return err
	}
	if err := os.Rename(tmpPath, metaPath); err != nil {
		_ = os.Remove(tmpPath)
		return err
	}
	return nil
}

func fetchChunkWithRetries(
	ctx context.Context,
	client *http.Client,
	mirrors []*mirrorTarget,
	workerID int,
	f *os.File,
	br byteRange,
	buf []byte,
	authToken string,
	maxRetries int,
	readIdleTimeout time.Duration,
	doneBytes *atomic.Int64,
	fetchedBytes *atomic.Int64,
	totalSize int64,
	start time.Time,
	onProgress func(ProgressUpdate),
) error {
	expectedLen := br.end - br.start + 1
	var lastErr error

	for attempt := 0; attempt < maxRetries; attempt++ {
		if ctx.Err() != nil {
			return ctx.Err()
		}
		// Rotate across mirrors per worker + retry attempt for automatic multi-mirror failover.
		mirror := mirrors[(workerID+attempt)%len(mirrors)]
		targetURL, resolvedGen, usingCached := mirror.current()

		var resp *http.Response
		var reqCancel context.CancelFunc
		var reqErr error
		for fallbackPass := 0; fallbackPass < 2; fallbackPass++ {
			reqCtx, cancelAttempt := context.WithCancel(ctx)
			req, err := http.NewRequestWithContext(reqCtx, http.MethodGet, targetURL, nil)
			if err != nil {
				cancelAttempt()
				reqErr = err
				break
			}
			req.Header.Set("Range", fmt.Sprintf("bytes=%d-%d", br.start, br.end))
			req.Header.Set("User-Agent", "openface-fastfetch/1.0 (+https://openface.co)")
			attachAuthIfHFForOrigin(req, mirror.origURL, authToken)

			resp, reqErr = client.Do(req)
			if reqErr != nil {
				cancelAttempt()
				if usingCached && ctx.Err() == nil {
					mirror.invalidate(resolvedGen)
					targetURL = mirror.origURL
					usingCached = false
					reqErr = nil
					continue
				}
				break
			}
			// If a cached presigned CDN URL expires, returns a range/status error (400/401/403/404/405/410/416/5xx),
			// returns an unexpected HTTP 200 for a non-zero offset, or returns an invalid Content-Range,
			// invalidate it and immediately fall back to the original WebSeed URL to re-resolve.
			if usingCached && (shouldInvalidateCachedRedirect(resp.StatusCode) ||
				(br.start > 0 && resp.StatusCode == http.StatusOK) ||
				(resp.StatusCode == http.StatusPartialContent && !validateContentRange(resp.Header.Get("Content-Range"), br.start, br.end, totalSize))) {
				resp.Body.Close()
				cancelAttempt()
				resp = nil
				mirror.invalidate(resolvedGen)
				targetURL = mirror.origURL
				usingCached = false
				continue
			}
			reqCancel = cancelAttempt
			break
		}
		if reqErr != nil {
			lastErr = redactURLError(reqErr)
			backoffSleep(ctx, attempt)
			continue
		}
		body := NewIdleWatchdogReadCloser(resp.Body, reqCancel, readIdleTimeout)
		safeOrigURL := redactURLForLog(mirror.origURL)
		if resp.StatusCode != http.StatusPartialContent && !(br.start == 0 && resp.StatusCode == http.StatusOK) {
			code := resp.StatusCode
			body.Close()
			if code == http.StatusUnauthorized || code == http.StatusForbidden {
				lastErr = fmt.Errorf("HTTP %d access denied for range %d-%d from %s (check HF_TOKEN or repository permissions)", code, br.start, br.end, safeOrigURL)
				if attempt+1 >= len(mirrors) {
					return lastErr
				}
				continue
			}
			lastErr = fmt.Errorf("HTTP %d for range %d-%d from %s", code, br.start, br.end, safeOrigURL)
			backoffSleep(ctx, attempt)
			continue
		}
		if resp.StatusCode == http.StatusPartialContent {
			cr := resp.Header.Get("Content-Range")
			if !validateContentRange(cr, br.start, br.end, totalSize) {
				body.Close()
				lastErr = fmt.Errorf("invalid Content-Range %q for range %d-%d/%d from %s", cr, br.start, br.end, totalSize, safeOrigURL)
				backoffSleep(ctx, attempt)
				continue
			}
		}
		if !usingCached && resp.Request != nil && resp.Request.URL != nil {
			mirror.updateResolved(resp.Request.URL)
		}

		var written int64
		var readErr error
		for {
			n, rerr := body.Read(buf)
			if n > 0 {
				if written+int64(n) > expectedLen {
					n = int(expectedLen - written)
				}
				if n > 0 {
					if _, werr := f.WriteAt(buf[:n], br.start+written); werr != nil {
						body.Close()
						return werr
					}
					written += int64(n)
					cur := doneBytes.Add(int64(n))
					curFetched := fetchedBytes.Add(int64(n))
					if onProgress != nil {
						elapsed := time.Since(start).Seconds()
						bps := float64(curFetched)
						if elapsed > 0 {
							bps = float64(curFetched) / elapsed
						}
						onProgress(ProgressUpdate{BytesDone: cur, TotalBytes: totalSize, BytesPerSec: bps})
					}
				}
				// Stop immediately once this chunk's bytes are filled (prevents draining a full
				// multi-GB HTTP 200 body when a mirror ignores Range on Chunk 0).
				if written >= expectedLen {
					break
				}
			}
			if rerr == io.EOF {
				break
			}
			if rerr != nil {
				readErr = rerr
				break
			}
		}
		body.Close()

		if readErr == nil && written == expectedLen {
			return nil
		}
		// Roll back partial counter before retry.
		doneBytes.Add(-written)
		fetchedBytes.Add(-written)
		if readErr != nil {
			lastErr = redactURLError(readErr)
		} else {
			lastErr = fmt.Errorf("short range read: got %d want %d", written, expectedLen)
		}
		backoffSleep(ctx, attempt)
	}
	return fmt.Errorf("chunk %d (%d-%d) failed after %d attempts: %w", br.index, br.start, br.end, maxRetries, lastErr)
}

func downloadSingleStream(ctx context.Context, client *http.Client, mirrors []*mirrorTarget, tmpPath string, opts Options) (int64, string, string, error) {
	enforceSize := opts.HasExpectedSize || opts.ExpectedSize > 0
	if enforceSize && opts.ExpectedSize < 0 {
		return 0, "", "", fmt.Errorf("fastfetch: invalid negative expected size %d", opts.ExpectedSize)
	}
	if opts.ExpectedSize > maxSaneFileBytes {
		return 0, "", "", fmt.Errorf("fastfetch: expected size %d exceeds max safety bound %d", opts.ExpectedSize, maxSaneFileBytes)
	}
	var lastErr error
	copyBuf := make([]byte, 512*1024)
	readIdleTimeout := effectiveReadIdleTimeout(opts.ReadIdleTimeout)
	for _, mirror := range mirrors {
		u := mirror.origURL
		targetURL, resolvedGen, usingCached := mirror.current()

		var resp *http.Response
		var reqCancel context.CancelFunc
		var reqErr error
		for fallbackPass := 0; fallbackPass < 2; fallbackPass++ {
			reqCtx, cancelAttempt := context.WithCancel(ctx)
			req, err := http.NewRequestWithContext(reqCtx, http.MethodGet, targetURL, nil)
			if err != nil {
				cancelAttempt()
				reqErr = err
				break
			}
			req.Header.Set("User-Agent", "openface-fastfetch/1.0 (+https://openface.co)")
			attachAuthIfHFForOrigin(req, mirror.origURL, opts.AuthToken)
			resp, reqErr = client.Do(req)
			if reqErr != nil {
				cancelAttempt()
				if usingCached && ctx.Err() == nil {
					mirror.invalidate(resolvedGen)
					targetURL = mirror.origURL
					usingCached = false
					reqErr = nil
					continue
				}
				break
			}
			if usingCached && shouldInvalidateCachedRedirect(resp.StatusCode) {
				resp.Body.Close()
				cancelAttempt()
				resp = nil
				mirror.invalidate(resolvedGen)
				targetURL = mirror.origURL
				usingCached = false
				continue
			}
			reqCancel = cancelAttempt
			break
		}
		if reqErr != nil {
			lastErr = redactURLError(reqErr)
			continue
		}
		body := NewIdleWatchdogReadCloser(resp.Body, reqCancel, readIdleTimeout)
		safeU := redactURLForLog(u)
		if resp.StatusCode != http.StatusOK {
			code := resp.StatusCode
			body.Close()
			if code == http.StatusUnauthorized || code == http.StatusForbidden {
				lastErr = fmt.Errorf("HTTP %d access denied from %s (check HF_TOKEN or repository permissions)", code, safeU)
			} else {
				lastErr = fmt.Errorf("HTTP %d from %s", code, safeU)
			}
			continue
		}
		enforceSize := opts.HasExpectedSize || opts.ExpectedSize > 0
		maxBytes := maxSaneFileBytes
		if enforceSize {
			if opts.ExpectedSize < 0 {
				body.Close()
				return 0, "", "", fmt.Errorf("fastfetch: invalid negative expected size %d", opts.ExpectedSize)
			}
			if opts.ExpectedSize > maxSaneFileBytes {
				body.Close()
				return 0, "", "", fmt.Errorf("fastfetch: expected size %d exceeds max safety bound %d", opts.ExpectedSize, maxSaneFileBytes)
			}
			maxBytes = opts.ExpectedSize
			if resp.ContentLength > opts.ExpectedSize {
				body.Close()
				lastErr = fmt.Errorf("content-length %d exceeds expected size %d from %s", resp.ContentLength, opts.ExpectedSize, safeU)
				continue
			}
		} else if resp.ContentLength > maxBytes {
			body.Close()
			lastErr = fmt.Errorf("content-length %d exceeds safety bound from %s", resp.ContentLength, safeU)
			continue
		}

		f, err := openRegularFileNoFollow(tmpPath, os.O_CREATE|os.O_RDWR|os.O_TRUNC, 0o644)
		if err != nil {
			body.Close()
			return 0, "", "", err
		}
		h := sha256simd.New()
		dst := io.MultiWriter(f, h)
		if opts.OnProgress != nil {
			totalHint := opts.ExpectedSize
			if totalHint <= 0 && resp.ContentLength > 0 {
				totalHint = resp.ContentLength
			}
			streamStart := time.Now()
			var done int64
			dst = io.MultiWriter(f, h, progressWriterFunc(func(n int) {
				done += int64(n)
				if done > maxBytes {
					return
				}
				elapsed := time.Since(streamStart).Seconds()
				bps := float64(done)
				if elapsed > 0 {
					bps = float64(done) / elapsed
				}
				tot := totalHint
				if tot < done {
					tot = done
				}
				opts.OnProgress(ProgressUpdate{
					BytesDone:   done,
					TotalBytes:  tot,
					BytesPerSec: bps,
				})
			}))
		}
		n, copyErr := io.CopyBuffer(dst, io.LimitReader(body, maxBytes+1), copyBuf)
		body.Close()
		if copyErr != nil {
			_ = f.Truncate(0)
			closeErr := f.Close()
			if closeErr != nil {
				lastErr = fmt.Errorf("stream error: %w (close: %v)", redactURLError(copyErr), closeErr)
			} else {
				lastErr = fmt.Errorf("stream error: %w", redactURLError(copyErr))
			}
			continue
		}
		if n > maxBytes {
			_ = f.Truncate(0)
			_ = f.Close()
			lastErr = fmt.Errorf("stream exceeded max allowed size (%d bytes) from %s", maxBytes, safeU)
			continue
		}
		if enforceSize && n != opts.ExpectedSize {
			_ = f.Truncate(0)
			_ = f.Close()
			lastErr = fmt.Errorf("size mismatch from %s: got %d want %d", safeU, n, opts.ExpectedSize)
			continue
		}
		if closeErr := f.Close(); closeErr != nil {
			lastErr = fmt.Errorf("stream error: %v", closeErr)
			continue
		}
		return n, hex.EncodeToString(h.Sum(nil)), u, nil
	}
	return 0, "", "", fmt.Errorf("all mirrors failed: %w", lastErr)
}

func probeMirrors(ctx context.Context, client *http.Client, urls []string, authToken string) []probeInfo {
	var mu sync.Mutex
	var out []probeInfo
	var wg sync.WaitGroup

	probeCtx, cancel := context.WithTimeout(ctx, 10*time.Second)
	defer cancel()

	for _, rawURL := range urls {
		parsed, err := url.Parse(rawURL)
		if err != nil || (!strings.EqualFold(parsed.Scheme, "https") && !strings.EqualFold(parsed.Scheme, "http")) {
			continue
		}
		u := rawURL
		wg.Add(1)
		go func() {
			defer wg.Done()
			t0 := time.Now()
			req, err := http.NewRequestWithContext(probeCtx, http.MethodHead, u, nil)
			if err != nil {
				return
			}
			req.Header.Set("User-Agent", "openface-fastfetch/1.0 (+https://openface.co)")
			attachAuthIfHFForOrigin(req, u, authToken)
			resp, err := client.Do(req)
			if err != nil {
				return
			}
			resp.Body.Close()
			if resp.StatusCode != http.StatusOK {
				return
			}
			var cl int64
			hasCL := false
			if clStr := strings.TrimSpace(resp.Header.Get("Content-Length")); clStr != "" {
				parsedCL, perr := strconv.ParseInt(clStr, 10, 64)
				if perr != nil || parsedCL < 0 || parsedCL > maxSaneFileBytes {
					return
				}
				cl = parsedCL
				hasCL = true
			}
			ar := strings.EqualFold(resp.Header.Get("Accept-Ranges"), "bytes")
			var resolvedURL string
			if resp.Request != nil && resp.Request.URL != nil {
				resolvedURL = safeResolvedRedirectURL(u, resp.Request.URL)
			}
			mu.Lock()
			out = append(out, probeInfo{
				url:              u,
				resolvedURL:      resolvedURL,
				contentLength:    cl,
				hasContentLength: hasCL,
				acceptRanges:     ar,
				latency:          time.Since(t0),
			})
			mu.Unlock()
		}()
	}
	wg.Wait()
	return out
}

func hashFileSHA256(path string) (string, error) {
	f, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256simd.New()
	buf := make([]byte, 1<<20) // 1 MiB sequential read buffer
	if _, err := io.CopyBuffer(h, f, buf); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

func backoffSleep(ctx context.Context, attempt int) {
	if attempt < 0 {
		attempt = 0
	}
	if attempt > 6 {
		attempt = 6
	}
	d := time.Duration(100*(1<<uint(attempt))) * time.Millisecond
	if d > 2*time.Second {
		d = 2 * time.Second
	}
	select {
	case <-ctx.Done():
	case <-time.After(d):
	}
}

func shouldInvalidateCachedRedirect(statusCode int) bool {
	return statusCode == http.StatusBadRequest ||
		statusCode == http.StatusUnauthorized ||
		statusCode == http.StatusForbidden ||
		statusCode == http.StatusNotFound ||
		statusCode == http.StatusMethodNotAllowed ||
		statusCode == http.StatusGone ||
		statusCode == http.StatusRequestedRangeNotSatisfiable ||
		(statusCode >= 500 && statusCode <= 599)
}

func parseStrictNonNegInt64(s string) (int64, bool) {
	if s == "" {
		return 0, false
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return 0, false
		}
	}
	v, err := strconv.ParseInt(s, 10, 64)
	if err != nil || v < 0 {
		return 0, false
	}
	return v, true
}

func validateContentRange(hdr string, wantStart, wantEnd, totalSize int64) bool {
	if wantStart < 0 || wantEnd < wantStart {
		return false
	}
	s := strings.TrimSpace(hdr)
	if len(s) < 6 || !strings.EqualFold(s[:6], "bytes ") {
		return false
	}
	rest := strings.TrimSpace(s[6:])
	slash := strings.IndexByte(rest, '/')
	if slash <= 0 || slash >= len(rest)-1 {
		return false
	}
	rangePart := strings.TrimSpace(rest[:slash])
	totalPart := strings.TrimSpace(rest[slash+1:])
	dash := strings.IndexByte(rangePart, '-')
	if dash <= 0 || dash >= len(rangePart)-1 {
		return false
	}
	gotStart, ok1 := parseStrictNonNegInt64(rangePart[:dash])
	gotEnd, ok2 := parseStrictNonNegInt64(rangePart[dash+1:])
	if !ok1 || !ok2 || gotStart != wantStart || gotEnd != wantEnd {
		return false
	}
	if totalPart != "*" {
		gotTotal, ok3 := parseStrictNonNegInt64(totalPart)
		if !ok3 || gotTotal <= gotEnd || (totalSize > 0 && gotTotal != totalSize) {
			return false
		}
	}
	return true
}

func isHTTPSHuggingFaceURL(rawURL string) bool {
	u, err := url.Parse(strings.TrimSpace(rawURL))
	if err != nil || !strings.EqualFold(u.Scheme, "https") || u.Host == "" {
		return false
	}
	host := strings.TrimRight(strings.ToLower(strings.TrimSpace(u.Hostname())), ".")
	return host == "huggingface.co" || strings.HasSuffix(host, ".huggingface.co")
}

type progressWriterFunc func(int)

func (fn progressWriterFunc) Write(p []byte) (int, error) {
	if len(p) > 0 {
		fn(len(p))
	}
	return len(p), nil
}

// attachAuthIfHF only attaches a Hugging Face Bearer token to HTTPS huggingface.co hosts so credentials
// are never leaked over cleartext HTTP or to third-party WebSeeds / presigned object-storage mirrors.
func attachAuthIfHF(req *http.Request, token string) {
	if req == nil || req.URL == nil {
		return
	}
	attachAuthIfHFForOrigin(req, req.URL.String(), token)
}

// attachAuthIfHFForOrigin only attaches HF_TOKEN when BOTH the original mirror URL and the
// target request URL are HTTPS huggingface.co / *.huggingface.co (preventing a third-party
// mirror from redirecting to huggingface.co and harvesting or abusing HF_TOKEN).
func attachAuthIfHFForOrigin(req *http.Request, origURL, token string) {
	if token == "" || req == nil || req.URL == nil {
		return
	}
	if !isHTTPSHuggingFaceURL(origURL) || !isHTTPSHuggingFaceURL(req.URL.String()) {
		return
	}
	req.Header.Set("Authorization", "Bearer "+token)
}

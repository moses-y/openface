package p2p

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha1"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/anacrolix/torrent"
	"github.com/openface-ai/openface/pkg/fastfetch"
	"github.com/openface-ai/openface/pkg/torrentpack"
)

func TestLoadTrackersFileAndLimits(t *testing.T) {
	dir := t.TempDir()

	// 1. Valid file with comments, blank lines, CRLF, and duplicates.
	validPath := filepath.Join(dir, "trackers.txt")
	content := strings.Join([]string{
		"# OpenFace custom trackers",
		"",
		"  udp://tracker1.example.com:6969/announce  \r",
		"# Another comment",
		"https://tracker2.example.com:443/announce",
		"udp://tracker1.example.com:6969/announce", // duplicate ignored
		"   ",
	}, "\n")
	if err := os.WriteFile(validPath, []byte(content), 0o600); err != nil {
		t.Fatal(err)
	}
	got, err := LoadTrackersFile(validPath)
	if err != nil {
		t.Fatalf("LoadTrackersFile: %v", err)
	}
	if len(got) != 2 || got[0] != "udp://tracker1.example.com:6969/announce" || got[1] != "https://tracker2.example.com:443/announce" {
		t.Fatalf("unexpected trackers from file: %v", got)
	}

	// 2. Exceeding 256 KiB bound fails closed.
	oversizePath := filepath.Join(dir, "huge.txt")
	huge := bytes.Repeat([]byte("# comment line padding\n"), (MaxTrackersFileBytes/20)+5)
	if err := os.WriteFile(oversizePath, huge, 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadTrackersFile(oversizePath); err == nil {
		t.Fatal("expected LoadTrackersFile to reject file exceeding 256 KiB")
	}

	// 3. Exceeding 128 trackers fails closed (128 succeeds, 129 fails).
	var lines128 []string
	for i := 1; i <= MaxTrackersCount; i++ {
		lines128 = append(lines128, fmt.Sprintf("udp://t%d.example.com:6969/announce", i))
	}
	path128 := filepath.Join(dir, "128.txt")
	if err := os.WriteFile(path128, []byte(strings.Join(lines128, "\n")), 0o600); err != nil {
		t.Fatal(err)
	}
	if list, err := LoadTrackersFile(path128); err != nil || len(list) != MaxTrackersCount {
		t.Fatalf("expected 128 trackers to succeed, got len=%d err=%v", len(list), err)
	}

	path129 := filepath.Join(dir, "129.txt")
	lines129 := append(append([]string(nil), lines128...), "udp://t129.example.com:6969/announce")
	if err := os.WriteFile(path129, []byte(strings.Join(lines129, "\n")), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadTrackersFile(path129); err == nil {
		t.Fatal("expected 129 trackers to exceed MaxTrackersCount")
	}
}

func TestValidateTrackersSSRFAndDeduplication(t *testing.T) {
	// Valid public trackers deduplicate cleanly.
	got, err := ValidateTrackers([]string{
		"udp://tracker.openface.co:6969/announce",
		"HTTPS://Tracker.Example.org:443/announce",
		"https://tracker.example.org:443/announce",
		"",
	}, false)
	if err != nil {
		t.Fatalf("ValidateTrackers valid: %v", err)
	}
	if len(got) != 2 {
		t.Fatalf("expected 2 deduplicated trackers, got %v", got)
	}

	// Blocked SSRF / unsafe trackers when allowLocal=false.
	blocked := []string{
		"http://tracker.example.com/announce",          // cleartext HTTP
		"udp://tracker.example.com/announce",           // missing UDP port
		"udp://127.0.0.1:6969/announce",                // loopback
		"https://127.0.0.1:443/announce",               // loopback HTTPS
		"udp://10.0.0.5:6969/announce",                 // RFC 1918 private
		"https://169.254.169.254/latest/meta-data/",    // AWS IMDS metadata
		"udp://169.254.169.254:6969/announce",          // metadata UDP
		"https://[fd00:ec2::254]/announce",             // AWS IPv6 IMDS
		"udp://localhost:6969/announce",                // localhost
		"https://nas.local/announce",                   // .local
		"https://metadata.google.internal/announce",    // .internal
		"udp://example.onion:6969/announce",            // .onion
		"udp://0177.0.0.1:6969/announce",               // non-canonical IPv4
		"https://user:pass@tracker.example/announce",   // credentials
		"udp://tracker.example:6969/announce\r\nEvil:", // control chars
		"ws://tracker.example/announce",                // unsupported scheme
	}
	for _, raw := range blocked {
		if _, err := ValidateTrackers([]string{raw}, false); err == nil {
			t.Errorf("SECURITY: ValidateTrackers(%q, allowLocal=false) succeeded, want rejection", raw)
		}
	}

	// allowLocal=true allows loopback for tests while STILL blocking cloud metadata & 0.0.0.0.
	if localOK, err := ValidateTrackers([]string{"udp://127.0.0.1:6969/announce", "https://127.0.0.1:8443/announce"}, true); err != nil || len(localOK) != 2 {
		t.Fatalf("expected allowLocal=true to accept loopback trackers, got=%v err=%v", localOK, err)
	}
	for _, alwaysBlocked := range []string{
		"udp://169.254.169.254:6969/announce",
		"https://169.254.169.254/announce",
		"udp://0.0.0.0:6969/announce",
		"udp://0177.0.0.1:6969/announce",
	} {
		if _, err := ValidateTrackers([]string{alwaysBlocked}, true); err == nil {
			t.Errorf("SECURITY: ValidateTrackers(%q, allowLocal=true) must still reject metadata/unspecified/non-canonical", alwaysBlocked)
		}
	}

	// NewEngine must reject unsafe trackers and unsafe proxy URLs without leaking credentials.
	if _, err := NewEngine(Config{
		DataDir:       t.TempDir(),
		DisableDHT:    true,
		ExtraTrackers: []string{"udp://169.254.169.254:6969/announce"},
	}); err == nil {
		t.Fatal("SECURITY: NewEngine accepted metadata IP in ExtraTrackers")
	}
	if _, err := NewEngine(Config{
		DataDir:    t.TempDir(),
		DisableDHT: true,
		ProxyURL:   "ftp://alice:SECRET_P2P_PW@127.0.0.1:21",
	}); err == nil {
		t.Fatal("NewEngine accepted unsupported proxy scheme")
	} else if strings.Contains(err.Error(), "SECRET_P2P_PW") {
		t.Fatalf("SECURITY: NewEngine error leaked proxy password: %v", err)
	}
}

func makeTestTorrentWithHFWebSeed(t *testing.T) (*torrentpack.PackResult, []byte) {
	t.Helper()
	payload := bytes.Repeat([]byte("M"), 32*1024)
	pack, err := torrentpack.PackStream([]torrentpack.FileSpec{
		{
			RelPath: "model.safetensors",
			Size:    int64(len(payload)),
			Open: func() (io.ReadCloser, error) {
				return io.NopCloser(bytes.NewReader(payload)), nil
			},
		},
	}, torrentpack.PackOptions{
		Name:        "Qwen--Qwen2.5-7B@rev1",
		PieceLength: 16 * 1024,
		WebSeeds: []string{
			"https://huggingface.co/Qwen/Qwen2.5-7B/resolve/rev1/",
			"https://openface.co/ws/model/Qwen/Qwen2.5-7B/rev1/",
		},
	})
	if err != nil {
		t.Fatalf("PackStream: %v", err)
	}
	return pack, payload
}

func TestEngineCustomTrackersAppendReplaceAndHFMirrorsPreserveInfoHash(t *testing.T) {
	pack, payload := makeTestTorrentWithHFWebSeed(t)

	// 1. Replacement trackers + HF mirrors on AddTorrentBytes & AddMagnet.
	customTr := "udp://custom-tracker.example.com:6969/announce"
	extraTr := "https://extra-tracker.example.com/announce"
	engReplace, err := NewEngine(Config{
		DataDir:       t.TempDir(),
		DisableDHT:    true,
		DisableUPnP:   true,
		Trackers:      []string{customTr},
		ExtraTrackers: []string{extraTr},
		HFMirrors:     []string{"https://hf-mirror.com/", "https://mirror.uni.edu/hf"},
	})
	if err != nil {
		t.Fatalf("NewEngine(replace): %v", err)
	}
	defer engReplace.Close()

	// Before adding torrents, TrackerStatuses reports configured trackers with TorrentCount=0.
	preStatuses := engReplace.TrackerStatuses()
	if len(preStatuses) != 2 ||
		preStatuses[0].URL != customTr || preStatuses[0].Source != "custom" || preStatuses[0].Status != "configured" ||
		preStatuses[1].URL != extraTr || preStatuses[1].Source != "extra" || preStatuses[1].Status != "configured" {
		t.Fatalf("unexpected pre-torrent TrackerStatuses: %+v", preStatuses)
	}

	tor, err := engReplace.AddTorrentBytes(pack.TorrentBytes)
	if err != nil {
		t.Fatalf("AddTorrentBytes: %v", err)
	}

	// Canonical InfoHash (both v1 and v2 from InfoBytes) MUST be preserved bit-for-bit!
	if gotV1 := strings.ToLower(tor.InfoHash().HexString()); gotV1 != strings.ToLower(pack.InfoHashV1) {
		t.Fatalf("canonical v1 InfoHash changed! got=%s want=%s", gotV1, pack.InfoHashV1)
	}
	mi := tor.Metainfo()
	sum1 := sha1.Sum(mi.InfoBytes)
	sum2 := sha256.Sum256(mi.InfoBytes)
	if hex.EncodeToString(sum1[:]) != strings.ToLower(pack.InfoHashV1) ||
		hex.EncodeToString(sum2[:]) != strings.ToLower(pack.InfoHashV2) {
		t.Fatalf("canonical InfoBytes mutated! sha1=%x sha256=%x want=(%s,%s)", sum1, sum2, pack.InfoHashV1, pack.InfoHashV2)
	}

	// Trackers must be ONLY [customTr, extraTr] (default trackers replaced!).
	var gotTrackers []string
	for _, tier := range mi.AnnounceList {
		gotTrackers = append(gotTrackers, tier...)
	}
	if len(gotTrackers) != 2 || gotTrackers[0] != customTr || gotTrackers[1] != extraTr {
		t.Fatalf("expected replaced trackers [%s, %s], got %v", customTr, extraTr, gotTrackers)
	}
	for _, tr := range gotTrackers {
		if strings.Contains(tr, "tracker.openface.co") {
			t.Fatalf("default tracker leaked when Config.Trackers replacement was set: %v", gotTrackers)
		}
	}

	// Issue #49: when HFMirrors is configured, huggingface.co WebSeeds are replaced with
	// configured mirrors while preserving non-HF WebSeeds (e.g. openface.co/ws/) and InfoHash.
	wsSet := make(map[string]bool)
	for _, ws := range mi.UrlList {
		wsSet[ws] = true
	}
	if wsSet["https://huggingface.co/Qwen/Qwen2.5-7B/resolve/rev1/"] {
		t.Fatalf("Issue #49: unreachable huggingface.co WebSeed must be replaced when HFMirrors is set: %v", mi.UrlList)
	}
	for _, wantWS := range []string{
		"https://openface.co/ws/model/Qwen/Qwen2.5-7B/rev1/",
		"https://hf-mirror.com/Qwen/Qwen2.5-7B/resolve/rev1/",
		"https://mirror.uni.edu/hf/Qwen/Qwen2.5-7B/resolve/rev1/",
	} {
		if !wsSet[wantWS] {
			t.Fatalf("missing expected WebSeed %q in UrlList: %v", wantWS, mi.UrlList)
		}
	}

	// TrackerStatuses reports TorrentCount=1 and remains "configured" until a live reachability
	// probe confirms the tracker is actually working (never falsely reporting "active" on timeouts).
	postStatuses := engReplace.TrackerStatuses()
	if len(postStatuses) != 2 || postStatuses[0].TorrentCount != 1 || postStatuses[0].Status != "configured" ||
		postStatuses[1].TorrentCount != 1 || postStatuses[1].Status != "configured" {
		t.Fatalf("unexpected post-torrent TrackerStatuses: %+v", postStatuses)
	}

	// Recording probe outcomes transitions Status cleanly to working / timeout / unsupported_by_proxy.
	now := time.Date(2026, 12, 22, 12, 0, 0, 0, time.UTC)
	engReplace.RecordTrackerProbeResult(customTr, TrackerProbeResult{
		URL: customTr, Scheme: "udp", Reachable: false, Status: "timeout", Error: "timed out waiting for BEP-15 UDP response",
	}, now)
	engReplace.RecordTrackerProbeResult(extraTr, TrackerProbeResult{
		URL: extraTr, Scheme: "https", Reachable: true, Status: "http-200", LatencyMs: 42,
	}, now)
	probedStatuses := engReplace.TrackerStatuses()
	if probedStatuses[0].Status != "timeout" || probedStatuses[0].Reachable == nil || *probedStatuses[0].Reachable || !strings.Contains(probedStatuses[0].LastError, "timed out") {
		t.Fatalf("expected custom UDP tracker timeout status, got %+v", probedStatuses[0])
	}
	if probedStatuses[1].Status != "working" || probedStatuses[1].Reachable == nil || !*probedStatuses[1].Reachable || probedStatuses[1].LatencyMs != 42 {
		t.Fatalf("expected extra HTTPS tracker working status, got %+v", probedStatuses[1])
	}

	// 2. Append mode (ExtraTrackers only) preserves default trackers + appends extra tracker,
	//    and works on SeedExistingLocalWith and AddMagnet too.
	dirAppend := t.TempDir()
	stageDir := filepath.Join(dirAppend, pack.Name)
	if err := os.MkdirAll(stageDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(stageDir, "model.safetensors"), payload, 0o644); err != nil {
		t.Fatal(err)
	}

	engAppend, err := NewEngine(Config{
		DataDir:       dirAppend,
		DisableDHT:    true,
		DisableUPnP:   true,
		ExtraTrackers: []string{extraTr},
		HFMirrors:     []string{"https://hf-mirror.com"},
	})
	if err != nil {
		t.Fatalf("NewEngine(append): %v", err)
	}
	defer engAppend.Close()

	seededTor, err := engAppend.SeedExistingLocalWith(pack.TorrentBytes, SeedLocalOptions{})
	if err != nil {
		t.Fatalf("SeedExistingLocalWith: %v", err)
	}
	seededMI := seededTor.Metainfo()
	hasDefault := false
	hasExtra := false
	for _, tier := range seededMI.AnnounceList {
		for _, tr := range tier {
			if tr == torrentpack.DefaultTrackers[0] {
				hasDefault = true
			}
			if tr == extraTr {
				hasExtra = true
			}
		}
	}
	if !hasDefault || !hasExtra {
		t.Fatalf("append mode missing default (%v) or extra (%v) tracker in %v", hasDefault, hasExtra, seededMI.AnnounceList)
	}

	// AddMagnet also replaces HF origin WebSeeds with configured mirrors and appends ExtraTrackers.
	mag := "magnet:?xt=urn:btih:" + strings.Repeat("b", 40) +
		"&ws=https%3A%2F%2Fhuggingface.co%2Forg%2Frepo%2Fresolve%2Frev9%2F" +
		"&ws=https%3A%2F%2Fopenface.co%2Fws%2Fmodel%2Forg%2Frepo%2Frev9%2F"
	magTor, err := engAppend.AddMagnet(mag)
	if err != nil {
		t.Fatalf("AddMagnet: %v", err)
	}
	magMI := magTor.Metainfo()
	foundMirrorInMagnet := false
	foundOpenFaceInMagnet := false
	for _, ws := range magMI.UrlList {
		if ws == "https://huggingface.co/org/repo/resolve/rev9/" {
			t.Fatalf("Issue #49: AddMagnet kept huggingface.co WebSeed when HFMirrors is set: %v", magMI.UrlList)
		}
		if ws == "https://hf-mirror.com/org/repo/resolve/rev9/" {
			foundMirrorInMagnet = true
		}
		if ws == "https://openface.co/ws/model/org/repo/rev9/" {
			foundOpenFaceInMagnet = true
		}
	}
	if !foundMirrorInMagnet || !foundOpenFaceInMagnet {
		t.Fatalf("AddMagnet WebSeed rewrite mismatch (mirror=%v openface=%v): %v", foundMirrorInMagnet, foundOpenFaceInMagnet, magMI.UrlList)
	}
}

func TestSafeWebSeedRoundTripperRewritesHFOriginAndOpenFaceRedirectsToMirrors(t *testing.T) {
	var seenHosts []string
	var mirrorAuth string
	var mirrorReferer string
	var mirrorCookie string
	stubInner := roundTripFunc(func(r *http.Request) (*http.Response, error) {
		seenHosts = append(seenHosts, r.URL.Host+r.URL.Path)
		rec := httptest.NewRecorder()
		switch r.URL.Host {
		case "huggingface.co", "hf.co":
			t.Fatalf("Issue #49: safeWebSeedRoundTripper dialed unreachable origin %s when hfMirrors configured", r.URL.String())
		case "openface.co":
			// Simulate openface.co/ws/ 302 redirect to huggingface.co (Issue #49 hidden trap!).
			rec.Header().Set("Location", "https://huggingface.co/Qwen/Qwen2.5-7B/resolve/rev1/weights.bin")
			rec.WriteHeader(http.StatusFound)
			return rec.Result(), nil
		case "mirror1.example":
			if auth := r.Header.Get("Authorization"); auth != "" {
				mirrorAuth = auth
			}
			if ref := r.Header.Get("Referer"); ref != "" {
				mirrorReferer = ref
			}
			if cookie := r.Header.Get("Cookie"); cookie != "" {
				mirrorCookie = cookie
			}
			// Simulate mirror 1 503 triggering failover to mirror 2!
			rec.WriteHeader(http.StatusServiceUnavailable)
			return rec.Result(), nil
		case "mirror2.example":
			if auth := r.Header.Get("Authorization"); auth != "" {
				mirrorAuth = auth
			}
			if ref := r.Header.Get("Referer"); ref != "" {
				mirrorReferer = ref
			}
			if cookie := r.Header.Get("Cookie"); cookie != "" {
				mirrorCookie = cookie
			}
			rec.WriteHeader(http.StatusPartialContent)
			_, _ = rec.Write([]byte("verified-mirror-chunk"))
			return rec.Result(), nil
		}
		rec.WriteHeader(http.StatusNotFound)
		return rec.Result(), nil
	})

	wsTracker := newWebSeedByteTracker()
	wsTracker.RegisterTorrent("Qwen--Qwen2.5-7B@rev1")
	rt := safeWebSeedRoundTripper{
		inner:     stubInner,
		tracker:   wsTracker,
		hfMirrors: []string{"https://mirror1.example", "https://mirror2.example/hf"},
	}

	// Drive through a real http.Client (exact same redirect loop as anacrolix/torrent)
	// starting at openface.co/ws/... -> 302 to huggingface.co -> intercepted to mirror1 (503) -> mirror2 (206)!
	hc := &http.Client{Transport: rt}
	req, err := http.NewRequest(http.MethodGet, "https://openface.co/ws/model/Qwen/Qwen2.5-7B/rev1/Qwen--Qwen2.5-7B@rev1/weights.bin", nil)
	if err != nil {
		t.Fatal(err)
	}
	req.Header.Set("Range", "bytes=0-20")
	req.Header.Set("Authorization", "Bearer hf_DO_NOT_LEAK")
	req.Header.Set("Cookie", "session=DO_NOT_LEAK")
	resp, err := hc.Do(req)
	if err != nil {
		t.Fatalf("WebSeed redirect rewrite failed: %v", err)
	}
	body, _ := io.ReadAll(resp.Body)
	_ = resp.Body.Close()

	if resp.StatusCode != http.StatusPartialContent || string(body) != "verified-mirror-chunk" {
		t.Fatalf("unexpected WebSeed response: status=%d body=%q", resp.StatusCode, string(body))
	}
	if mirrorAuth != "" {
		t.Fatalf("SECURITY: Authorization header leaked to untrusted mirror: %q", mirrorAuth)
	}
	if mirrorReferer != "" {
		t.Fatalf("Issue #54: Referer header leaked to rewritten mirror WebSeed: %q", mirrorReferer)
	}
	if mirrorCookie != "" {
		t.Fatalf("SECURITY: Cookie header leaked to untrusted mirror: %q", mirrorCookie)
	}
	if wsTracker.BytesForTorrent("Qwen--Qwen2.5-7B@rev1") != int64(len("verified-mirror-chunk")) {
		t.Fatalf("expected WebSeed byte attribution on rewritten mirror response, got %d", wsTracker.BytesForTorrent("Qwen--Qwen2.5-7B@rev1"))
	}
	wantHosts := []string{
		"openface.co/ws/model/Qwen/Qwen2.5-7B/rev1/Qwen--Qwen2.5-7B@rev1/weights.bin",
		"mirror1.example/Qwen/Qwen2.5-7B/resolve/rev1/weights.bin",
		"mirror2.example/hf/Qwen/Qwen2.5-7B/resolve/rev1/weights.bin",
	}
	if len(seenHosts) != len(wantHosts) {
		t.Fatalf("unexpected request chain:\n got: %v\nwant: %v", seenHosts, wantHosts)
	}
	for i := range wantHosts {
		if seenHosts[i] != wantHosts[i] {
			t.Fatalf("request chain[%d] = %q, want %q (all=%v)", i, seenHosts[i], wantHosts[i], seenHosts)
		}
	}
}

func TestSafeWebSeedRoundTripperStripsRefererOnDirectRedirectAndNormalizes401(t *testing.T) {
	// 1. Direct (non-mirror) openface.co/ws/ -> 302 -> huggingface.co -> 302 -> CDN redirect
	//    must never leak Referer, Cookie, or Authorization across redirect hops (Issue #54).
	var seen []struct {
		host, referer, auth, cookie string
	}
	rt := safeWebSeedRoundTripper{
		inner: roundTripFunc(func(r *http.Request) (*http.Response, error) {
			seen = append(seen, struct {
				host, referer, auth, cookie string
			}{
				host:    r.URL.Host,
				referer: r.Header.Get("Referer"),
				auth:    r.Header.Get("Authorization"),
				cookie:  r.Header.Get("Cookie"),
			})
			rec := httptest.NewRecorder()
			switch r.URL.Host {
			case "openface.co":
				rec.Header().Set("Location", "https://huggingface.co/org/repo/resolve/rev1/model.bin")
				rec.WriteHeader(http.StatusFound)
			case "huggingface.co":
				rec.Header().Set("Location", "https://cas-bridge.xethub.hf.co/blob/abc")
				rec.WriteHeader(http.StatusFound)
			case "cas-bridge.xethub.hf.co":
				rec.WriteHeader(http.StatusPartialContent)
				_, _ = rec.Write([]byte("ok"))
			default:
				rec.WriteHeader(http.StatusNotFound)
			}
			return rec.Result(), nil
		}),
	}
	hc := &http.Client{Transport: rt}
	req, err := http.NewRequest(http.MethodGet, "https://openface.co/ws/model/org/repo/rev1/org--repo@rev1/model.bin", nil)
	if err != nil {
		t.Fatal(err)
	}
	req.Header.Set("Authorization", "Bearer secret")
	req.Header.Set("Cookie", "sid=secret")
	resp, err := hc.Do(req)
	if err != nil {
		t.Fatalf("direct redirect failed: %v", err)
	}
	_ = resp.Body.Close()
	if len(seen) != 3 {
		t.Fatalf("expected 3 hops, got %d: %+v", len(seen), seen)
	}
	for _, hop := range seen[1:] {
		if hop.referer != "" || hop.auth != "" || hop.cookie != "" {
			t.Fatalf("Issue #54: leaked header across WebSeed redirect to %s: %+v", hop.host, hop)
		}
	}

	// 2. Anonymous 401 Unauthorized (e.g. deleted/privatized Hugging Face repo) is normalized
	//    to 403 Forbidden so anacrolix/torrent marks the WebSeed file unavailable instead of
	//    retrying every 60s forever.
	rt401 := safeWebSeedRoundTripper{
		inner: roundTripFunc(func(r *http.Request) (*http.Response, error) {
			rec := httptest.NewRecorder()
			rec.WriteHeader(http.StatusUnauthorized)
			return rec.Result(), nil
		}),
	}
	anonReq, _ := http.NewRequest(http.MethodGet, "https://huggingface.co/org/private/resolve/rev1/README.md", nil)
	resp401, err := rt401.RoundTrip(anonReq)
	if err != nil {
		t.Fatalf("401 roundtrip error: %v", err)
	}
	_ = resp401.Body.Close()
	if resp401.StatusCode != http.StatusForbidden {
		t.Fatalf("expected anonymous WebSeed 401 to normalize to 403 Forbidden, got %d (%s)", resp401.StatusCode, resp401.Status)
	}

	// 3. When multiple mirrors are configured and mirror1 returns a transient 503 while
	//    mirror2 returns 401, do NOT permanently disable the WebSeed (keep 401 so anacrolix
	//    retries after backoff once mirror1 recovers); only normalize when ALL mirrors return 401.
	rtMixed := safeWebSeedRoundTripper{
		hfMirrors: []string{"https://m1.example", "https://m2.example"},
		inner: roundTripFunc(func(r *http.Request) (*http.Response, error) {
			rec := httptest.NewRecorder()
			if r.URL.Host == "m1.example" {
				rec.WriteHeader(http.StatusServiceUnavailable)
			} else {
				rec.WriteHeader(http.StatusUnauthorized)
			}
			return rec.Result(), nil
		}),
	}
	mixedReq, _ := http.NewRequest(http.MethodGet, "https://huggingface.co/org/repo/resolve/rev1/model.bin", nil)
	mixedResp, err := rtMixed.RoundTrip(mixedReq)
	if err != nil {
		t.Fatalf("mixed mirror roundtrip error: %v", err)
	}
	_ = mixedResp.Body.Close()
	if mixedResp.StatusCode != http.StatusUnauthorized {
		t.Fatalf("expected mixed 503+401 mirrors to stay transient 401, got %d", mixedResp.StatusCode)
	}
}

func TestProbeTrackerBEP15UDPAndHTTPSAndSSRF(t *testing.T) {
	// 1. Public ProbeTracker blocks loopback, metadata, and cleartext HTTP trackers (SSRF guard).
	for _, bad := range []string{
		"udp://127.0.0.1:6969/announce",
		"udp://169.254.169.254:6969/announce",
		"https://127.0.0.1:8443/announce",
		"https://169.254.169.254/announce",
		"http://tracker.example.com/announce",
	} {
		res := ProbeTracker(context.Background(), bad, time.Second, "")
		if res.Reachable || res.Status != "blocked" {
			t.Errorf("SECURITY: ProbeTracker(%q) = %+v, want Reachable=false Status=blocked", bad, res)
		}
	}

	// 2. Real BEP-15 UDP mock tracker handshake tests.
	pc, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen mock udp tracker: %v", err)
	}
	defer pc.Close()

	var mode atomic.Int32 // 0=valid connect, 1=bad txid, 2=truncated, 3=bep15 error
	go func() {
		buf := make([]byte, 256)
		for {
			n, addr, err := pc.ReadFrom(buf)
			if err != nil {
				return
			}
			if n < 16 {
				continue
			}
			protoID := binary.BigEndian.Uint64(buf[0:8])
			action := binary.BigEndian.Uint32(buf[8:12])
			txID := binary.BigEndian.Uint32(buf[12:16])
			if protoID != bep15ProtocolID || action != bep15ActionConnect {
				continue
			}
			switch mode.Load() {
			case 0: // Valid 16-byte BEP-15 connect response.
				var resp [16]byte
				binary.BigEndian.PutUint32(resp[0:4], bep15ActionConnect)
				binary.BigEndian.PutUint32(resp[4:8], txID)
				binary.BigEndian.PutUint64(resp[8:16], 0xdeadbeefcafebabe)
				_, _ = pc.WriteTo(resp[:], addr)
			case 1: // Mismatched transaction_id.
				var resp [16]byte
				binary.BigEndian.PutUint32(resp[0:4], bep15ActionConnect)
				binary.BigEndian.PutUint32(resp[4:8], txID^0x12345678)
				binary.BigEndian.PutUint64(resp[8:16], 0x1122334455667788)
				_, _ = pc.WriteTo(resp[:], addr)
			case 2: // Truncated 10-byte reply.
				var resp [10]byte
				binary.BigEndian.PutUint32(resp[0:4], bep15ActionConnect)
				binary.BigEndian.PutUint32(resp[4:8], txID)
				_, _ = pc.WriteTo(resp[:], addr)
			case 3: // BEP-15 error action (3).
				msg := "tracker overloaded"
				resp := make([]byte, 8+len(msg))
				binary.BigEndian.PutUint32(resp[0:4], bep15ActionError)
				binary.BigEndian.PutUint32(resp[4:8], txID)
				copy(resp[8:], msg)
				_, _ = pc.WriteTo(resp, addr)
			}
		}
	}()

	udpURL := "udp://" + pc.LocalAddr().String() + "/announce"

	// Valid BEP-15 connect succeeds.
	mode.Store(0)
	okRes := probeTracker(context.Background(), udpURL, 2*time.Second, "", true, nil)
	if !okRes.Reachable || okRes.Status != "bep15-connected" || okRes.Scheme != "udp" {
		t.Fatalf("BEP-15 valid connect failed: %+v", okRes)
	}

	// Mismatched transaction_id fails.
	mode.Store(1)
	badTxRes := probeTracker(context.Background(), udpURL, 2*time.Second, "", true, nil)
	if badTxRes.Reachable || !strings.Contains(badTxRes.Error, "transaction_id") {
		t.Fatalf("expected transaction_id mismatch failure, got %+v", badTxRes)
	}

	// Truncated reply fails.
	mode.Store(2)
	truncRes := probeTracker(context.Background(), udpURL, 2*time.Second, "", true, nil)
	if truncRes.Reachable || !strings.Contains(truncRes.Error, "truncated") {
		t.Fatalf("expected truncated reply failure, got %+v", truncRes)
	}

	// BEP-15 action=3 error fails cleanly with sanitized message.
	mode.Store(3)
	errRes := probeTracker(context.Background(), udpURL, 2*time.Second, "", true, nil)
	if errRes.Reachable || errRes.Status != "bep15-error" || !strings.Contains(errRes.Error, "tracker overloaded") {
		t.Fatalf("expected bep15-error failure, got %+v", errRes)
	}

	// 3. HTTPS tracker probe: HEAD 405 -> GET 400 fallback, HEAD/GET 404 -> stopped announce bencode fallback,
	//    HTML 200 rejection, HTTPS->HTTP downgrade rejection, and 503 unreachable.
	var httpsMode atomic.Int32
	tlsSrv := httptest.NewTLSServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch httpsMode.Load() {
		case 0: // HEAD 405 -> GET 400 (typical live opentracker/chihaya behavior without info_hash)
			if r.Method == http.MethodHead {
				w.WriteHeader(http.StatusMethodNotAllowed)
				return
			}
			w.WriteHeader(http.StatusBadRequest)
			_, _ = io.WriteString(w, "d14:failure reason17:missing info_hashe")
		case 1: // HEAD 200 OK
			w.WriteHeader(http.StatusOK)
		case 2: // 503 Unavailable
			w.WriteHeader(http.StatusServiceUnavailable)
		case 3: // HEAD 404 -> bare GET 404 -> GET ?info_hash=...&event=stopped 200 bencode (aquatic/chihaya/nginx)
			if r.Method == http.MethodHead || r.URL.Query().Get("info_hash") == "" {
				w.WriteHeader(http.StatusNotFound)
				return
			}
			if r.URL.Query().Get("event") != "stopped" || r.URL.Query().Get("numwant") != "0" {
				w.WriteHeader(http.StatusBadRequest)
				return
			}
			w.WriteHeader(http.StatusOK)
			_, _ = io.WriteString(w, "d8:completei1e8:intervali1800ee")
		case 4: // 404 on bare paths, non-bencode HTML 200 on announce fallback -> must fail
			if r.Method == http.MethodHead || r.URL.Query().Get("info_hash") == "" {
				w.WriteHeader(http.StatusNotFound)
				return
			}
			w.WriteHeader(http.StatusOK)
			_, _ = io.WriteString(w, "<html><body>not a tracker</body></html>")
		case 5: // 301 HTTPS -> HTTP downgrade (Issue #48) -> must be rejected by SafeCheckRedirect
			http.Redirect(w, r, "http://tracker.opentrackr.org:1337/announce", http.StatusMovedPermanently)
		}
	}))
	defer tlsSrv.Close()

	safeTLSClient := tlsSrv.Client()
	safeTLSClient.CheckRedirect = fastfetch.SafeCheckRedirect

	httpsURL := tlsSrv.URL + "/announce"
	httpsMode.Store(0)
	hRes0 := probeTracker(context.Background(), httpsURL, 2*time.Second, "", true, safeTLSClient)
	if !hRes0.Reachable || hRes0.Status != "http-400" || hRes0.Scheme != "https" {
		t.Fatalf("HTTPS tracker HEAD->GET 400 probe failed: %+v", hRes0)
	}

	httpsMode.Store(1)
	hRes1 := probeTracker(context.Background(), httpsURL, 2*time.Second, "", true, safeTLSClient)
	if !hRes1.Reachable || hRes1.Status != "http-200" {
		t.Fatalf("HTTPS tracker HEAD 200 probe failed: %+v", hRes1)
	}

	httpsMode.Store(2)
	hRes2 := probeTracker(context.Background(), httpsURL, 2*time.Second, "", true, safeTLSClient)
	if hRes2.Reachable || hRes2.Status != "http-503" {
		t.Fatalf("HTTPS tracker 503 should not be reachable: %+v", hRes2)
	}

	httpsMode.Store(3)
	hRes3 := probeTracker(context.Background(), httpsURL, 2*time.Second, "", true, safeTLSClient)
	if !hRes3.Reachable || hRes3.Status != "http-200" {
		t.Fatalf("HTTPS tracker 404->stopped announce bencode probe failed: %+v", hRes3)
	}

	httpsMode.Store(4)
	hRes4 := probeTracker(context.Background(), httpsURL, 2*time.Second, "", true, safeTLSClient)
	if hRes4.Reachable || !strings.Contains(hRes4.Error, "bencoded") {
		t.Fatalf("expected non-bencode HTML 200 on announce fallback to fail, got %+v", hRes4)
	}

	httpsMode.Store(5)
	hRes5 := probeTracker(context.Background(), httpsURL, 2*time.Second, "", true, safeTLSClient)
	if hRes5.Reachable || !strings.Contains(strings.ToLower(hRes5.Error), "downgrade") {
		t.Fatalf("SECURITY (Issue #48): expected HTTPS->HTTP redirect downgrade to be rejected, got %+v", hRes5)
	}
}

func TestSplitWebSeedProxyVsDirectP2PAndSOCKS5PeerDialer(t *testing.T) {
	for _, k := range []string{"HTTP_PROXY", "http_proxy", "HTTPS_PROXY", "https_proxy", "ALL_PROXY", "all_proxy", "NO_PROXY", "no_proxy"} {
		t.Setenv(k, "")
	}
	// 1. Split proxy: WebSeedProxyURL set, ProxyURL empty -> WebSeed traffic hits WebSeed proxy
	//    while P2P peer dialing remains direct!
	var connectMu sync.Mutex
	var connectTargets []string
	proxyLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen split proxy: %v", err)
	}
	defer proxyLn.Close()
	go func() {
		for {
			c, err := proxyLn.Accept()
			if err != nil {
				return
			}
			go func(conn net.Conn) {
				defer conn.Close()
				br := bufio.NewReader(conn)
				req, err := http.ReadRequest(br)
				if err != nil {
					return
				}
				connectMu.Lock()
				connectTargets = append(connectTargets, req.Method+" "+req.Host)
				connectMu.Unlock()
				// Reply 502 cleanly after recording the CONNECT target so the test completes instantly.
				_, _ = io.WriteString(conn, "HTTP/1.1 502 Bad Gateway\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
			}(c)
		}
	}()

	splitProxyURL := "http://" + proxyLn.Addr().String()
	engSplit, err := NewEngine(Config{
		DataDir:         t.TempDir(),
		DisableDHT:      true,
		DisableUPnP:     true,
		WebSeedProxyURL: splitProxyURL,
		ProxyURL:        "", // P2P stays direct!
	})
	if err != nil {
		t.Fatalf("NewEngine(split proxy): %v", err)
	}
	defer engSplit.Close()

	if !engSplit.directP2PDial || engSplit.socks5P2PActive {
		t.Fatalf("split-proxy mode must keep direct P2P dialing enabled: directP2P=%v socks5P2P=%v",
			engSplit.directP2PDial, engSplit.socks5P2PActive)
	}

	// Send a public HTTPS WebSeed request through engSplit.webTransport and verify it hits splitProxyURL!
	wsReq, _ := http.NewRequest(http.MethodGet, "https://public-webseed.example/weights.bin", nil)
	_, _ = engSplit.webTransport.RoundTrip(wsReq)

	connectMu.Lock()
	sawSplitConnect := false
	for _, target := range connectTargets {
		if target == "CONNECT public-webseed.example:443" {
			sawSplitConnect = true
		}
	}
	connectMu.Unlock()
	if !sawSplitConnect {
		t.Fatalf("expected WebSeed request to route via WebSeedProxyURL, observed proxy targets: %v", connectTargets)
	}

	// 2. Split P2P-only SOCKS5 proxy mode: ProxyURL=socks5h://..., WebSeedProxyURL="" ->
	//    disables direct peer dialing and routes TCP peers through SOCKS5, while keeping
	//    BEP-19 HTTP WebSeeds strictly direct (NEVER leaking into ProxyURL / --p2p-proxy)!
	var socksMu sync.Mutex
	var socksTargets []string
	socksLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen mock socks5: %v", err)
	}
	defer socksLn.Close()
	go func() {
		for {
			c, err := socksLn.Accept()
			if err != nil {
				return
			}
			go func(conn net.Conn) {
				defer conn.Close()
				var gh [2]byte
				if _, err := io.ReadFull(conn, gh[:]); err != nil || gh[0] != 0x05 {
					return
				}
				m := make([]byte, int(gh[1]))
				if _, err := io.ReadFull(conn, m); err != nil {
					return
				}
				_, _ = conn.Write([]byte{0x05, 0x00})
				var rh [4]byte
				if _, err := io.ReadFull(conn, rh[:]); err != nil {
					return
				}
				var dst string
				switch rh[3] {
				case 0x01:
					var b [4]byte
					_, _ = io.ReadFull(conn, b[:])
					dst = net.IP(b[:]).String()
				case 0x03:
					var l [1]byte
					_, _ = io.ReadFull(conn, l[:])
					dom := make([]byte, int(l[0]))
					_, _ = io.ReadFull(conn, dom)
					dst = string(dom)
				case 0x04:
					var b [16]byte
					_, _ = io.ReadFull(conn, b[:])
					dst = net.IP(b[:]).String()
				}
				var pb [2]byte
				_, _ = io.ReadFull(conn, pb[:])
				port := binary.BigEndian.Uint16(pb[:])
				socksMu.Lock()
				socksTargets = append(socksTargets, fmt.Sprintf("%s:%d", dst, port))
				socksMu.Unlock()
				// Accept CONNECT then close cleanly.
				_, _ = conn.Write([]byte{0x05, 0x00, 0x00, 0x01, 127, 0, 0, 1, 0x00, 0x50})
			}(c)
		}
	}()

	socksProxyURL := "socks5h://" + socksLn.Addr().String()
	engSocks, err := NewEngine(Config{
		DataDir:     t.TempDir(),
		DisableDHT:  true,
		DisableUPnP: true,
		ProxyURL:    socksProxyURL,
	})
	if err != nil {
		t.Fatalf("NewEngine(socks5h): %v", err)
	}
	defer engSocks.Close()

	if engSocks.directP2PDial || !engSocks.socks5P2PActive {
		t.Fatalf("SOCKS5 P2P mode must disable direct peer dialing: directP2P=%v socks5P2P=%v",
			engSocks.directP2PDial, engSocks.socks5P2PActive)
	}

	// Verify BEP-19 WebSeed stays direct and does NOT leak through ProxyURL (--p2p-proxy).
	wsCtx, wsCancel := context.WithTimeout(context.Background(), 200*time.Millisecond)
	defer wsCancel()
	wsReq2, _ := http.NewRequestWithContext(wsCtx, http.MethodGet, "https://direct-webseed-only.invalid/weights.bin", nil)
	_, _ = engSocks.webTransport.RoundTrip(wsReq2)

	// Verify socks5PeerDialer dials public peer via SOCKS5 and blocks private/metadata peers.
	parsedSocks, _ := fastfetch.ValidateProxyURL(socksProxyURL)
	rawDial, err := fastfetch.NewSOCKS5Dialer(parsedSocks, 2*time.Second)
	if err != nil {
		t.Fatal(err)
	}
	peerDialer := &socks5PeerDialer{network: "tcp", dial: rawDial, allowOnion: true}
	if _, err := peerDialer.Dial(context.Background(), "127.0.0.1:6881"); err == nil {
		t.Fatal("SECURITY: socks5PeerDialer allowed loopback peer 127.0.0.1:6881")
	}
	if _, err := peerDialer.Dial(context.Background(), "169.254.169.254:80"); err == nil {
		t.Fatal("SECURITY: socks5PeerDialer allowed metadata peer 169.254.169.254:80")
	}
	conn, err := peerDialer.Dial(context.Background(), "93.184.216.34:6881")
	if err != nil {
		t.Fatalf("socks5PeerDialer public peer dial failed: %v", err)
	}
	_ = conn.Close()

	socksMu.Lock()
	leakedWS := false
	sawPeer := false
	for _, target := range socksTargets {
		if target == "direct-webseed-only.invalid:443" {
			leakedWS = true
		}
		if target == "93.184.216.34:6881" {
			sawPeer = true
		}
	}
	socksMu.Unlock()
	if leakedWS {
		t.Fatalf("SECURITY: BEP-19 WebSeed leaked through P2P-only ProxyURL: observed %v", socksTargets)
	}
	if !sawPeer {
		t.Fatalf("expected TCP peer via SOCKS5, observed: %v", socksTargets)
	}

	// 3. Explicit global proxy mode (both ProxyURL and WebSeedProxyURL set, as produced by
	//    fastfetch.ResolveProxyConfig for --proxy): WebSeed DOES route through SOCKS5.
	engBoth, err := NewEngine(Config{
		DataDir:         t.TempDir(),
		DisableDHT:      true,
		DisableUPnP:     true,
		ProxyURL:        socksProxyURL,
		WebSeedProxyURL: socksProxyURL,
	})
	if err != nil {
		t.Fatalf("NewEngine(global socks5h): %v", err)
	}
	defer engBoth.Close()
	wsReq3, _ := http.NewRequest(http.MethodGet, "https://global-proxied-webseed.example/weights.bin", nil)
	_, _ = engBoth.webTransport.RoundTrip(wsReq3)

	socksMu.Lock()
	sawGlobalWS := false
	for _, target := range socksTargets {
		if target == "global-proxied-webseed.example:443" {
			sawGlobalWS = true
		}
	}
	socksMu.Unlock()
	if !sawGlobalWS {
		t.Fatalf("expected explicit WebSeedProxyURL to route via SOCKS5, observed: %v", socksTargets)
	}
}

type stubPacketConn struct {
	mu      sync.Mutex
	written []string
}

func (s *stubPacketConn) ReadFrom([]byte) (int, net.Addr, error) { return 0, nil, io.EOF }
func (s *stubPacketConn) WriteTo(p []byte, addr net.Addr) (int, error) {
	s.mu.Lock()
	s.written = append(s.written, addr.String())
	s.mu.Unlock()
	return len(p), nil
}
func (s *stubPacketConn) Close() error                       { return nil }
func (s *stubPacketConn) LocalAddr() net.Addr                { return &net.UDPAddr{IP: net.IPv4zero, Port: 0} }
func (s *stubPacketConn) SetDeadline(time.Time) error        { return nil }
func (s *stubPacketConn) SetReadDeadline(time.Time) error    { return nil }
func (s *stubPacketConn) SetWriteDeadline(time.Time) error   { return nil }

func TestSafeTrackerPacketConnBlocksPrivateAndMetadataIPs(t *testing.T) {
	inner := &stubPacketConn{}
	safePC := &safeTrackerPacketConn{PacketConn: inner}

	blockedAddrs := []net.Addr{
		nil,
		&net.UDPAddr{IP: net.ParseIP("127.0.0.1"), Port: 6969},
		&net.UDPAddr{IP: net.ParseIP("169.254.169.254"), Port: 6969},
		&net.UDPAddr{IP: net.ParseIP("10.0.0.1"), Port: 6969},
		&net.UDPAddr{IP: net.ParseIP("::1"), Port: 6969},
		&net.UDPAddr{IP: net.ParseIP("64:ff9b::a9fe:a9fe"), Port: 6969},
		&net.UDPAddr{IP: net.ParseIP("::ffff:169.254.169.254"), Port: 6969},
		&net.UDPAddr{IP: net.ParseIP("fd00:ec2::254"), Port: 6969},
		&net.UDPAddr{IP: net.ParseIP("0.0.0.0"), Port: 6969},
	}
	for _, addr := range blockedAddrs {
		if _, err := safePC.WriteTo([]byte("connect"), addr); err == nil {
			t.Fatalf("SECURITY: safeTrackerPacketConn.WriteTo allowed blocked addr %v", addr)
		}
	}

	inner.mu.Lock()
	if len(inner.written) != 0 {
		inner.mu.Unlock()
		t.Fatalf("SECURITY: blocked UDP packets reached inner PacketConn: %v", inner.written)
	}
	inner.mu.Unlock()

	allowedAddrs := []*net.UDPAddr{
		{IP: net.ParseIP("93.184.216.34"), Port: 6969},
		{IP: net.ParseIP("2606:4700:4700::1111"), Port: 6969},
	}
	for _, addr := range allowedAddrs {
		n, err := safePC.WriteTo([]byte("connect"), addr)
		if err != nil || n != len("connect") {
			t.Fatalf("safeTrackerPacketConn.WriteTo rejected public IP %v: n=%d err=%v", addr, n, err)
		}
	}

	inner.mu.Lock()
	gotWritten := append([]string(nil), inner.written...)
	inner.mu.Unlock()
	if len(gotWritten) != 2 {
		t.Fatalf("expected 2 public UDP packets forwarded, got %v", gotWritten)
	}
}

func TestProbeTrackerSkipsUDPWhenProxyActiveAndRedactsWebSeedErrors(t *testing.T) {
	t.Setenv("ALL_PROXY", "")
	t.Setenv("all_proxy", "")

	// 1. HTTP proxy skips UDP tracker probes immediately as unsupported_by_proxy with zero DNS/UDP leak.
	for _, proxyURL := range []string{"http://127.0.0.1:7890", "https://127.0.0.1:7890"} {
		t0 := time.Now()
		res := ProbeTracker(context.Background(), "udp://nonexistent-dns-leak-check.invalid:6969/announce", 2*time.Second, proxyURL)
		if res.Reachable || res.Status != "unsupported_by_proxy" {
			t.Fatalf("SECURITY: ProbeTracker(udp, proxy=%q) = %+v, want Reachable=false Status=unsupported_by_proxy", proxyURL, res)
		}
		if !strings.Contains(strings.ToLower(res.Error), "clearnet") {
			t.Fatalf("expected clearnet leak explanation in unsupported_by_proxy error, got %q", res.Error)
		}
		if time.Since(t0) > 250*time.Millisecond {
			t.Fatalf("UDP skip took too long (%v), may have attempted DNS", time.Since(t0))
		}
	}

	// 2. SOCKS5 proxy rejecting UDP ASSOCIATE (REP=0x07, e.g. Tor) fails closed as unsupported_by_proxy
	//    with zero clearnet DNS or UDP leak — both for explicit proxyURL and ALL_PROXY env var.
	torLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen mock tor socks5: %v", err)
	}
	defer torLn.Close()
	go func() {
		for {
			c, err := torLn.Accept()
			if err != nil {
				return
			}
			go func(conn net.Conn) {
				defer conn.Close()
				var gh [2]byte
				if _, err := io.ReadFull(conn, gh[:]); err != nil || gh[0] != 0x05 {
					return
				}
				m := make([]byte, int(gh[1]))
				if _, err := io.ReadFull(conn, m); err != nil {
					return
				}
				_, _ = conn.Write([]byte{0x05, 0x00})
				var req [10]byte
				if _, err := io.ReadFull(conn, req[:]); err != nil {
					return
				}
				// Reject CMD=0x03 (UDP ASSOCIATE) with REP=0x07 (Command not supported).
				_, _ = conn.Write([]byte{0x05, 0x07, 0x00, 0x01, 0, 0, 0, 0, 0, 0})
			}(c)
		}
	}()

	torProxy := "socks5h://" + torLn.Addr().String()
	resTor := ProbeTracker(context.Background(), "udp://nonexistent-dns-leak-check.invalid:6969/announce", 2*time.Second, torProxy)
	if resTor.Reachable || resTor.Status != "unsupported_by_proxy" {
		t.Fatalf("SECURITY: ProbeTracker(udp, tor-like=%q) = %+v, want unsupported_by_proxy", torProxy, resTor)
	}
	t.Setenv("ALL_PROXY", torProxy)
	resEnv := ProbeTracker(context.Background(), "udp://nonexistent-dns-leak-check.invalid:6969/announce", 2*time.Second, "")
	if resEnv.Reachable || resEnv.Status != "unsupported_by_proxy" {
		t.Fatalf("SECURITY: ProbeTracker(udp, ALL_PROXY=%q) = %+v, want unsupported_by_proxy", torProxy, resEnv)
	}
	t.Setenv("ALL_PROXY", "")

	// 3. safeWebSeedRoundTripper redacts credentials and query tokens in blocked WebSeed URL errors.
	rt := safeWebSeedRoundTripper{}
	req, err := http.NewRequest(http.MethodGet, "https://alice:SECRET_WS_PW@public.example/weights.bin?sig=SECRET_WS_QUERY", nil)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := rt.RoundTrip(req); err == nil {
		t.Fatal("expected safeWebSeedRoundTripper to reject WebSeed URL with credentials")
	} else {
		for _, secret := range []string{"alice", "SECRET_WS_PW", "SECRET_WS_QUERY"} {
			if strings.Contains(err.Error(), secret) {
				t.Fatalf("SECURITY: safeWebSeedRoundTripper error leaked %q: %v", secret, err)
			}
		}
	}
}

func TestSOCKS5UDPAssociateTrackerProbeAndEngineRouting(t *testing.T) {
	// Verify DefaultTrackers ships with pure-HTTPS tracker fallbacks alongside UDP trackers
	// and does not include the downgrading tracker.opentrackr.org:443 URL (Issue #48).
	hasHTTPSDefault := false
	for _, tr := range torrentpack.DefaultTrackers {
		if strings.EqualFold(tr, "https://tracker.opentrackr.org:443/announce") {
			t.Fatalf("DefaultTrackers must not contain downgrading URL %q (Issue #48)", tr)
		}
		if strings.HasPrefix(strings.ToLower(tr), "https://") {
			hasHTTPSDefault = true
		}
	}
	if !hasHTTPSDefault {
		t.Fatalf("expected at least one HTTPS tracker fallback in DefaultTrackers, got %v", torrentpack.DefaultTrackers)
	}

	// Start a mock SOCKS5 UDP ASSOCIATE relay that speaks BEP-15 connect directly over the relay.
	tcpLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen socks5 tcp: %v", err)
	}
	defer tcpLn.Close()
	udpRelay, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen socks5 udp relay: %v", err)
	}
	defer udpRelay.Close()

	var seenMu sync.Mutex
	var seenTargets []string
	go func() {
		for {
			c, err := tcpLn.Accept()
			if err != nil {
				return
			}
			go func(conn net.Conn) {
				defer conn.Close()
				var gh [2]byte
				if _, err := io.ReadFull(conn, gh[:]); err != nil || gh[0] != 0x05 {
					return
				}
				m := make([]byte, int(gh[1]))
				if _, err := io.ReadFull(conn, m); err != nil {
					return
				}
				_, _ = conn.Write([]byte{0x05, 0x00})
				var req [10]byte
				if _, err := io.ReadFull(conn, req[:]); err != nil || req[1] != 0x03 {
					return
				}
				raddr := udpRelay.LocalAddr().(*net.UDPAddr)
				resp := []byte{0x05, 0x00, 0x00, 0x01, 0, 0, 0, 0, 0, 0} // 0.0.0.0 fallback to proxy TCP IP
				binary.BigEndian.PutUint16(resp[8:10], uint16(raddr.Port))
				_, _ = conn.Write(resp)
				var tmp [16]byte
				for {
					if _, err := conn.Read(tmp[:]); err != nil {
						return
					}
				}
			}(c)
		}
	}()
	go func() {
		buf := make([]byte, 2048)
		for {
			n, cli, err := udpRelay.ReadFrom(buf)
			if err != nil {
				return
			}
			if n < 10 || buf[0] != 0 || buf[1] != 0 || buf[2] != 0 {
				continue
			}
			var hdrLen int
			var target string
			switch buf[3] {
			case 0x01:
				hdrLen = 10
				target = fmt.Sprintf("%s:%d", net.IP(buf[4:8]).String(), binary.BigEndian.Uint16(buf[8:10]))
			case 0x03:
				dlen := int(buf[4])
				hdrLen = 5 + dlen + 2
				if n < hdrLen {
					continue
				}
				target = fmt.Sprintf("%s:%d", string(buf[5:5+dlen]), binary.BigEndian.Uint16(buf[5+dlen:hdrLen]))
			default:
				continue
			}
			payload := buf[hdrLen:n]
			if len(payload) < 16 {
				continue
			}
			if binary.BigEndian.Uint64(payload[0:8]) != bep15ProtocolID || binary.BigEndian.Uint32(payload[8:12]) != bep15ActionConnect {
				continue
			}
			txID := binary.BigEndian.Uint32(payload[12:16])
			seenMu.Lock()
			seenTargets = append(seenTargets, target)
			seenMu.Unlock()

			var bepResp [16]byte
			binary.BigEndian.PutUint32(bepResp[0:4], bep15ActionConnect)
			binary.BigEndian.PutUint32(bepResp[4:8], txID)
			binary.BigEndian.PutUint64(bepResp[8:16], 0x1122334455667788)
			out := make([]byte, 0, hdrLen+16)
			out = append(out, buf[:hdrLen]...)
			out = append(out, bepResp[:]...)
			_, _ = udpRelay.WriteTo(out, cli)
		}
	}()

	proxyURL := "socks5h://" + tcpLn.Addr().String()

	// 1. ProbeTracker probes a domain UDP tracker through SOCKS5 UDP ASSOCIATE without local DNS.
	res := ProbeTracker(context.Background(), "udp://tracker.blocked-in-cn.invalid:1337/announce", 2*time.Second, proxyURL)
	if !res.Reachable || res.Status != "bep15-connected" {
		t.Fatalf("ProbeTracker via SOCKS5 UDP ASSOCIATE failed: %+v", res)
	}

	// 2. Engine with SOCKS5 ProxyURL routes TrackerListenPacket over SOCKS5 UDP ASSOCIATE
	//    while still enforcing safeTrackerPacketConn SSRF blocking on private/metadata IPs.
	eng, err := NewEngine(Config{
		DataDir:     t.TempDir(),
		DisableDHT:  true,
		DisableUPnP: true,
		ProxyURL:    proxyURL,
	})
	if err != nil {
		t.Fatalf("NewEngine(socks5h): %v", err)
	}
	defer eng.Close()

	pc, err := eng.trackerListenPacket("udp4", ":0")
	if err != nil {
		t.Fatalf("trackerListenPacket over SOCKS5 UDP ASSOCIATE failed: %v", err)
	}
	defer pc.Close()

	// Private/metadata targets must still be blocked by safeTrackerPacketConn!
	if _, err := pc.WriteTo([]byte("blocked"), &net.UDPAddr{IP: net.ParseIP("169.254.169.254"), Port: 6969}); err == nil {
		t.Fatal("SECURITY: SOCKS5 tracker PacketConn allowed cloud metadata IP 169.254.169.254")
	}

	// Public tracker IP sends BEP-15 connect through SOCKS5 UDP relay and receives valid reply!
	var req [16]byte
	binary.BigEndian.PutUint64(req[0:8], bep15ProtocolID)
	binary.BigEndian.PutUint32(req[8:12], bep15ActionConnect)
	binary.BigEndian.PutUint32(req[12:16], 0x42424242)
	if _, err := pc.WriteTo(req[:], &net.UDPAddr{IP: net.ParseIP("93.184.216.34"), Port: 6969}); err != nil {
		t.Fatalf("WriteTo public tracker via SOCKS5 failed: %v", err)
	}
	_ = pc.SetReadDeadline(time.Now().Add(2 * time.Second))
	rbuf := make([]byte, 64)
	rn, from, err := pc.ReadFrom(rbuf)
	if err != nil || rn < 16 || binary.BigEndian.Uint32(rbuf[4:8]) != 0x42424242 {
		t.Fatalf("ReadFrom BEP-15 reply via SOCKS5 failed: n=%d from=%v err=%v", rn, from, err)
	}

	seenMu.Lock()
	targetsCopy := append([]string(nil), seenTargets...)
	seenMu.Unlock()
	if len(targetsCopy) < 2 || targetsCopy[0] != "tracker.blocked-in-cn.invalid:1337" || targetsCopy[1] != "93.184.216.34:6969" {
		t.Fatalf("expected both domain probe and public IP engine packet via SOCKS5 relay, got %v", targetsCopy)
	}

	// 3. Engine with HTTP P2P proxy fails closed on TrackerListenPacket and marks UDP trackers unsupported_by_proxy.
	engHTTP, err := NewEngine(Config{
		DataDir:     t.TempDir(),
		DisableDHT:  true,
		DisableUPnP: true,
		ProxyURL:    "http://127.0.0.1:7890",
	})
	if err != nil {
		t.Fatalf("NewEngine(http proxy): %v", err)
	}
	defer engHTTP.Close()
	if _, err := engHTTP.trackerListenPacket("udp4", ":0"); err == nil {
		t.Fatal("SECURITY: HTTP P2P proxy allowed direct UDP tracker PacketConn")
	}
	var sawUDPUnsupported, sawHTTPSConfigured bool
	for _, st := range engHTTP.TrackerStatuses() {
		if st.Scheme == "udp" && st.Status == "unsupported_by_proxy" {
			sawUDPUnsupported = true
		}
		if st.Scheme == "https" && st.Status == "configured" {
			sawHTTPSConfigured = true
		}
	}
	if !sawUDPUnsupported || !sawHTTPSConfigured {
		t.Fatalf("expected HTTP proxy TrackerStatuses to mark UDP unsupported_by_proxy and HTTPS configured, got %+v", engHTTP.TrackerStatuses())
	}
}

func TestSeedMetadataArchiveSeparatedFromModelStats(t *testing.T) {
	makePayloadTorrent := func(name, relPath string, size int, fill byte) (*torrentpack.PackResult, []byte) {
		payload := bytes.Repeat([]byte{fill}, size)
		res, err := torrentpack.PackStream([]torrentpack.FileSpec{
			{
				RelPath: relPath,
				Size:    int64(len(payload)),
				Open: func() (io.ReadCloser, error) {
					return io.NopCloser(bytes.NewReader(payload)), nil
				},
			},
		}, torrentpack.PackOptions{
			Name: name,
		})
		if err != nil {
			t.Fatalf("PackStream(%s): %v", name, err)
		}
		return res, payload
	}

	seedDir := t.TempDir()
	leechDir := t.TempDir()
	seeder, err := NewEngine(Config{
		DataDir:         seedDir,
		Seed:            true,
		DisableDHT:      true,
		DisableUPnP:     true,
		DisableWebSeeds: true,
	})
	if err != nil {
		t.Fatalf("NewEngine(seeder): %v", err)
	}
	defer seeder.Close()

	leecher, err := NewEngine(Config{
		DataDir:         leechDir,
		Seed:            true,
		DisableDHT:      true,
		DisableUPnP:     true,
		DisableWebSeeds: true,
	})
	if err != nil {
		t.Fatalf("NewEngine(leecher): %v", err)
	}
	defer leecher.Close()

	peerInfo := torrent.PeerInfo{
		Addr: &net.TCPAddr{IP: net.ParseIP("127.0.0.1"), Port: seeder.client.LocalPort()},
	}
	waitComplete := func(tor *torrent.Torrent, label string) {
		t.Helper()
		deadline := time.Now().Add(10 * time.Second)
		for time.Now().Before(deadline) {
			if tor.Complete().Bool() {
				return
			}
			tor.AddPeers([]torrent.PeerInfo{peerInfo})
			time.Sleep(25 * time.Millisecond)
		}
		t.Fatalf("timed out waiting for %s to complete (%d/%d bytes)", label, tor.BytesCompleted(), tor.Length())
	}

	// 1. Seed & download catalog snapshot v1 (64 KiB) as metadata archive.
	v1Res, v1Data := makePayloadTorrent("openface-catalog-snapshot", "catalog.jsonl.gz", 64<<10, 0x11)
	v1Dir := filepath.Join(seedDir, "openface-catalog-snapshot")
	if err := os.MkdirAll(v1Dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(v1Dir, "catalog.jsonl.gz"), v1Data, 0o644); err != nil {
		t.Fatal(err)
	}
	s1, err := seeder.SeedMetadataArchive(v1Res.TorrentBytes)
	if err != nil {
		t.Fatalf("seeder v1: %v", err)
	}
	s1.VerifyData()
	l1, err := leecher.SeedMetadataArchive(v1Res.TorrentBytes)
	if err != nil {
		t.Fatalf("leecher v1: %v", err)
	}
	waitComplete(l1, "catalog-v1")

	st1 := leecher.Stats()
	if st1.MetadataBytesRead < int64(len(v1Data)) {
		t.Fatalf("expected MetadataBytesRead >= %d after v1, got %+v", len(v1Data), st1)
	}
	if st1.BytesRead != 0 {
		t.Fatalf("Issue #47: catalog snapshot v1 polluted model BytesRead: %+v", st1)
	}

	// 2. Drop v1 and replace with catalog snapshot v2 (80 KiB) -> model BytesRead must STILL stay 0!
	seeder.DropArchive(v1Res.InfoHashV2, v1Res.InfoHashV1, "")
	leecher.DropArchive(v1Res.InfoHashV2, v1Res.InfoHashV1, "")
	_ = os.RemoveAll(v1Dir)
	_ = os.RemoveAll(filepath.Join(leechDir, "openface-catalog-snapshot"))

	v2Res, v2Data := makePayloadTorrent("openface-catalog-snapshot", "catalog.jsonl.gz", 80<<10, 0x22)
	if err := os.MkdirAll(v1Dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(v1Dir, "catalog.jsonl.gz"), v2Data, 0o644); err != nil {
		t.Fatal(err)
	}
	s2, err := seeder.SeedMetadataArchive(v2Res.TorrentBytes)
	if err != nil {
		t.Fatalf("seeder v2: %v", err)
	}
	s2.VerifyData()
	l2, err := leecher.SeedMetadataArchive(v2Res.TorrentBytes)
	if err != nil {
		t.Fatalf("leecher v2: %v", err)
	}
	waitComplete(l2, "catalog-v2")

	st2 := leecher.Stats()
	wantMetaTotal := int64(len(v1Data) + len(v2Data))
	if st2.MetadataBytesRead < wantMetaTotal {
		t.Fatalf("expected cumulative MetadataBytesRead >= %d across v1+v2 rotation, got %+v", wantMetaTotal, st2)
	}
	if st2.BytesRead != 0 {
		t.Fatalf("Issue #47: catalog snapshot v1+v2 rotation polluted model BytesRead: %+v", st2)
	}

	// 3. Real model archive download (48 KiB) MUST still count accurately in model BytesRead!
	mRes, mData := makePayloadTorrent("org--tiny-model@1234567890ab", "weights.bin", 48<<10, 0x33)
	mDir := filepath.Join(seedDir, "org--tiny-model@1234567890ab")
	if err := os.MkdirAll(mDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(mDir, "weights.bin"), mData, 0o644); err != nil {
		t.Fatal(err)
	}
	sm, err := seeder.SeedArchive(mRes.TorrentBytes, "")
	if err != nil {
		t.Fatalf("seeder model: %v", err)
	}
	sm.VerifyData()
	lm, err := leecher.SeedArchive(mRes.TorrentBytes, "")
	if err != nil {
		t.Fatalf("leecher model: %v", err)
	}
	waitComplete(lm, "model")

	st3 := leecher.Stats()
	if st3.BytesRead < int64(len(mData)) {
		t.Fatalf("expected real model download BytesRead >= %d, got %+v", len(mData), st3)
	}
	if st3.BytesRead >= wantMetaTotal {
		t.Fatalf("expected model BytesRead (%d) to exclude catalog metadata bytes (%d)", st3.BytesRead, st3.MetadataBytesRead)
	}
}

func TestEngineSeparatedTrackerAndPeerProxy(t *testing.T) {
	// Issue #50: users can route tracker announces through a SOCKS5/HTTP proxy while keeping
	// outgoing BitTorrent TCP peer connections direct via TrackerProxyURL OR DirectPeerConns=true,
	// without breaking fail-closed peer+tracker proxying when ProxyURL alone is configured.
	for _, k := range []string{"HTTP_PROXY", "http_proxy", "HTTPS_PROXY", "https_proxy", "ALL_PROXY", "all_proxy", "NO_PROXY", "no_proxy"} {
		t.Setenv(k, "")
	}

	// Minimal mock SOCKS5 server supporting UDP ASSOCIATE (CMD=0x03) + BEP-15 UDP relay.
	udpRelay, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen udp relay: %v", err)
	}
	defer udpRelay.Close()
	relayAddr := udpRelay.LocalAddr().(*net.UDPAddr)

	tcpLn, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("listen mock socks5: %v", err)
	}
	defer tcpLn.Close()

	var udpMu sync.Mutex
	var udpTargets []string
	go func() {
		for {
			c, err := tcpLn.Accept()
			if err != nil {
				return
			}
			go func(conn net.Conn) {
				defer conn.Close()
				var gh [2]byte
				if _, err := io.ReadFull(conn, gh[:]); err != nil || gh[0] != 0x05 {
					return
				}
				m := make([]byte, int(gh[1]))
				if _, err := io.ReadFull(conn, m); err != nil {
					return
				}
				_, _ = conn.Write([]byte{0x05, 0x00})
				var rh [4]byte
				if _, err := io.ReadFull(conn, rh[:]); err != nil {
					return
				}
				switch rh[3] {
				case 0x01:
					var b [6]byte
					_, _ = io.ReadFull(conn, b[:])
				case 0x03:
					var l [1]byte
					_, _ = io.ReadFull(conn, l[:])
					b := make([]byte, int(l[0])+2)
					_, _ = io.ReadFull(conn, b)
				case 0x04:
					var b [18]byte
					_, _ = io.ReadFull(conn, b[:])
				}
				if rh[1] == 0x03 {
					var rep [10]byte
					rep[0] = 0x05
					rep[1] = 0x00
					rep[3] = 0x01
					copy(rep[4:8], relayAddr.IP.To4())
					binary.BigEndian.PutUint16(rep[8:10], uint16(relayAddr.Port))
					_, _ = conn.Write(rep[:])
					_, _ = io.Copy(io.Discard, conn)
				}
			}(c)
		}
	}()
	go func() {
		buf := make([]byte, 2048)
		for {
			n, cli, err := udpRelay.ReadFrom(buf)
			if err != nil {
				return
			}
			if n < 10 || buf[0] != 0 || buf[1] != 0 || buf[2] != 0 {
				continue
			}
			var hdrLen int
			var target string
			switch buf[3] {
			case 0x01:
				hdrLen = 10
				target = fmt.Sprintf("%s:%d", net.IP(buf[4:8]).String(), binary.BigEndian.Uint16(buf[8:10]))
			case 0x03:
				dlen := int(buf[4])
				hdrLen = 5 + dlen + 2
				if n < hdrLen {
					continue
				}
				target = fmt.Sprintf("%s:%d", string(buf[5:5+dlen]), binary.BigEndian.Uint16(buf[5+dlen:hdrLen]))
			default:
				continue
			}
			payload := buf[hdrLen:n]
			if len(payload) < 16 || binary.BigEndian.Uint64(payload[0:8]) != bep15ProtocolID || binary.BigEndian.Uint32(payload[8:12]) != bep15ActionConnect {
				continue
			}
			txID := binary.BigEndian.Uint32(payload[12:16])
			udpMu.Lock()
			udpTargets = append(udpTargets, target)
			udpMu.Unlock()
			var bepResp [16]byte
			binary.BigEndian.PutUint32(bepResp[0:4], bep15ActionConnect)
			binary.BigEndian.PutUint32(bepResp[4:8], txID)
			binary.BigEndian.PutUint64(bepResp[8:16], 0x5566778899aabbcc)
			out := append(append([]byte(nil), buf[:hdrLen]...), bepResp[:]...)
			_, _ = udpRelay.WriteTo(out, cli)
		}
	}()

	socksProxy := "socks5h://" + tcpLn.Addr().String()

	verifyUDPTrackerViaProxy := func(t *testing.T, eng *Engine, dstIP string, dstPort int, tx uint32) {
		t.Helper()
		pc, err := eng.trackerListenPacket("udp4", ":0")
		if err != nil {
			t.Fatalf("trackerListenPacket failed: %v", err)
		}
		defer pc.Close()
		var req [16]byte
		binary.BigEndian.PutUint64(req[0:8], bep15ProtocolID)
		binary.BigEndian.PutUint32(req[8:12], bep15ActionConnect)
		binary.BigEndian.PutUint32(req[12:16], tx)
		if _, err := pc.WriteTo(req[:], &net.UDPAddr{IP: net.ParseIP(dstIP), Port: dstPort}); err != nil {
			t.Fatalf("WriteTo tracker via SOCKS5 failed: %v", err)
		}
		_ = pc.SetReadDeadline(time.Now().Add(2 * time.Second))
		rbuf := make([]byte, 64)
		rn, _, err := pc.ReadFrom(rbuf)
		if err != nil || rn < 16 || binary.BigEndian.Uint32(rbuf[4:8]) != tx {
			t.Fatalf("ReadFrom BEP-15 reply failed: n=%d err=%v", rn, err)
		}
	}

	// Case 1: Dedicated TrackerProxyURL ONLY (ProxyURL empty) ->
	//   outgoing TCP peers remain DIRECT, while trackers route via TrackerProxyURL.
	engTrackerOnly, err := NewEngine(Config{
		DataDir:         t.TempDir(),
		DisableDHT:      true,
		DisableUPnP:     true,
		TrackerProxyURL: socksProxy,
	})
	if err != nil {
		t.Fatalf("NewEngine(TrackerProxyURL only): %v", err)
	}
	defer engTrackerOnly.Close()

	if !engTrackerOnly.directP2PDial || engTrackerOnly.socks5P2PActive {
		t.Fatalf("TrackerProxyURL-only mode must keep peer dialing direct: direct=%v socks5Peer=%v",
			engTrackerOnly.directP2PDial, engTrackerOnly.socks5P2PActive)
	}
	if engTrackerOnly.trackerProxyURL != socksProxy || engTrackerOnly.trackerProxyScheme != "socks5h" {
		t.Fatalf("unexpected tracker proxy metadata: url=%q scheme=%q", engTrackerOnly.trackerProxyURL, engTrackerOnly.trackerProxyScheme)
	}
	verifyUDPTrackerViaProxy(t, engTrackerOnly, "93.184.216.34", 1337, 0x11111111)

	// Case 2: ProxyURL + DirectPeerConns=true (--p2p-proxy ... --proxy-peer-connections=false) ->
	//   outgoing TCP peers remain DIRECT, while trackers still route via ProxyURL.
	engDirectPeers, err := NewEngine(Config{
		DataDir:         t.TempDir(),
		DisableDHT:      true,
		DisableUPnP:     true,
		ProxyURL:        socksProxy,
		DirectPeerConns: true,
	})
	if err != nil {
		t.Fatalf("NewEngine(DirectPeerConns): %v", err)
	}
	defer engDirectPeers.Close()

	if !engDirectPeers.directP2PDial || engDirectPeers.socks5P2PActive {
		t.Fatalf("DirectPeerConns=true must keep peer dialing direct: direct=%v socks5Peer=%v",
			engDirectPeers.directP2PDial, engDirectPeers.socks5P2PActive)
	}
	if engDirectPeers.trackerProxyURL != socksProxy {
		t.Fatalf("expected trackerProxyURL to inherit ProxyURL, got %q", engDirectPeers.trackerProxyURL)
	}
	verifyUDPTrackerViaProxy(t, engDirectPeers, "93.184.216.35", 6969, 0x22222222)

	udpMu.Lock()
	gotTargets := append([]string(nil), udpTargets...)
	udpMu.Unlock()
	if len(gotTargets) != 2 || gotTargets[0] != "93.184.216.34:1337" || gotTargets[1] != "93.184.216.35:6969" {
		t.Fatalf("expected both tracker-only and DirectPeerConns engines to relay UDP trackers via SOCKS5, got %v", gotTargets)
	}

	// Case 3: Separate ProxyURL (SOCKS5 for peers) + TrackerProxyURL (HTTP for trackers) ->
	//   peers remain fail-closed via SOCKS5, while trackers use HTTP TrackerProxyURL (UDP fails closed).
	engSplitBoth, err := NewEngine(Config{
		DataDir:         t.TempDir(),
		DisableDHT:      true,
		DisableUPnP:     true,
		ProxyURL:        socksProxy,
		TrackerProxyURL: "http://127.0.0.1:7890",
	})
	if err != nil {
		t.Fatalf("NewEngine(split peer+tracker): %v", err)
	}
	defer engSplitBoth.Close()

	if engSplitBoth.directP2PDial || !engSplitBoth.socks5P2PActive {
		t.Fatalf("split peer+tracker mode must still proxy TCP peers via ProxyURL: direct=%v socks5Peer=%v",
			engSplitBoth.directP2PDial, engSplitBoth.socks5P2PActive)
	}
	if engSplitBoth.trackerProxyScheme != "http" || engSplitBoth.trackerProxyURL != "http://127.0.0.1:7890" {
		t.Fatalf("expected tracker proxy to use TrackerProxyURL (http), got url=%q scheme=%q",
			engSplitBoth.trackerProxyURL, engSplitBoth.trackerProxyScheme)
	}
	if _, err := engSplitBoth.trackerListenPacket("udp4", ":0"); err == nil {
		t.Fatal("SECURITY: HTTP TrackerProxyURL must fail closed on UDP trackers instead of falling back to direct UDP")
	}

	// Case 4: Invalid TrackerProxyURL rejects with redacted credentials.
	if _, err := NewEngine(Config{
		DataDir:         t.TempDir(),
		TrackerProxyURL: "ftp://tuser:tsecret@127.0.0.1:21",
	}); err == nil {
		t.Fatal("expected invalid TrackerProxyURL to fail")
	} else if strings.Contains(err.Error(), "tuser") || strings.Contains(err.Error(), "tsecret") {
		t.Fatalf("SECURITY: TrackerProxyURL error leaked credentials: %v", err)
	}
}

package fastfetch

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func TestParseAndResolveHFMirrors(t *testing.T) {
	t.Setenv("OPENFACE_HF_MIRRORS", "")

	// Empty -> nil, nil
	if got, err := ParseHFMirrors("   "); err != nil || len(got) != 0 {
		t.Fatalf("ParseHFMirrors empty: got=%v err=%v", got, err)
	}

	// Valid CSV with trimming, trailing slashes, host normalization, path preservation, and dedup.
	got, err := ParseHFMirrors(" https://HF-Mirror.com/ , https://mirror.example/hf/// , https://hf-mirror.com ")
	if err != nil {
		t.Fatalf("ParseHFMirrors valid: %v", err)
	}
	want := []string{"https://hf-mirror.com", "https://mirror.example/hf"}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("ParseHFMirrors = %v, want %v", got, want)
	}

	// Strict rejections.
	badInputs := []string{
		"http://hf-mirror.com",                     // cleartext HTTP rejected by default
		"http://127.0.0.1:8080",                    // cleartext loopback rejected by default
		"https://user:pass@hf-mirror.com",          // userinfo rejected
		"https://hf-mirror.com?token=abc",          // query rejected
		"https://hf-mirror.com#frag",               // fragment rejected
		"https://hf-mirror.com\r\nX-Bad: 1",        // CR/LF rejected
		"https://",                                 // empty host rejected
		"https://hf-mirror.com:",                   // empty port rejected
		"https://hf-mirror.com:99999",              // invalid port rejected
		"https://169.254.169.254",                  // metadata IP rejected
		"https://0177.0.0.1",                       // non-canonical IPv4 rejected
		"ftp://hf-mirror.com",                      // non-HTTPS scheme rejected
	}
	for _, bad := range badInputs {
		if _, err := ParseHFMirrors(bad); err == nil {
			t.Errorf("ParseHFMirrors(%q) succeeded, want error", bad)
		}
	}

	// Max 16 mirrors enforced; 16 succeeds, 17 fails.
	var sixteen, seventeen []string
	for i := 1; i <= 16; i++ {
		sixteen = append(sixteen, fmt.Sprintf("https://m%d.example.com", i))
	}
	seventeen = append(append([]string(nil), sixteen...), "https://m17.example.com")
	if parsed, err := ParseHFMirrors(strings.Join(sixteen, ",")); err != nil || len(parsed) != 16 {
		t.Fatalf("expected 16 mirrors to succeed, got len=%d err=%v", len(parsed), err)
	}
	if _, err := ParseHFMirrors(strings.Join(seventeen, ",")); err == nil {
		t.Fatal("expected 17 mirrors to fail max-16 limit")
	}

	// Explicit insecure helper allows http://127.0.0.1 & http://[::1] while keeping other guards.
	localMirrors, err := ParseHFMirrorsAllowInsecure("http://127.0.0.1:8080/, http://[::1]:9090/")
	if err != nil {
		t.Fatalf("ParseHFMirrorsAllowInsecure: %v", err)
	}
	wantLocal := []string{"http://127.0.0.1:8080", "http://[::1]:9090"}
	if !reflect.DeepEqual(localMirrors, wantLocal) {
		t.Fatalf("ParseHFMirrorsAllowInsecure = %v, want %v", localMirrors, wantLocal)
	}
	if _, err := ParseHFMirrorsAllowInsecure("http://user:pass@127.0.0.1:8080"); err == nil {
		t.Fatal("ParseHFMirrorsAllowInsecure must still reject userinfo")
	}

	// ResolveHFMirrors falls back to OPENFACE_HF_MIRRORS and lets CLI flag override env.
	t.Setenv("OPENFACE_HF_MIRRORS", "https://env-mirror.example/")
	resolvedEnv, err := ResolveHFMirrors("")
	if err != nil || !reflect.DeepEqual(resolvedEnv, []string{"https://env-mirror.example"}) {
		t.Fatalf("ResolveHFMirrors(env) = %v, err=%v", resolvedEnv, err)
	}
	resolvedFlag, err := ResolveHFMirrors("https://flag-mirror.example/")
	if err != nil || !reflect.DeepEqual(resolvedFlag, []string{"https://flag-mirror.example"}) {
		t.Fatalf("ResolveHFMirrors(flag) = %v, err=%v", resolvedFlag, err)
	}
}

func TestExpandURLsWithHFMirrorsAndBuildURLs(t *testing.T) {
	mirrors := []string{"https://hf-mirror.com/", "https://mirror.uni.edu/hf"}
	urls := []string{
		"https://openface.co/ws/model/Qwen/Qwen2.5-7B/abc123/",
		"https://huggingface.co/Qwen/Qwen2.5-7B/resolve/abc123/weights/model%2001.safetensors",
		"https://hf.co/Qwen/Qwen2.5-7B/resolve/abc123/",
	}

	// Default append mode preserves order and trailing slashes.
	expanded := ExpandURLsWithHFMirrors(urls, mirrors)
	wantAppend := []string{
		"https://openface.co/ws/model/Qwen/Qwen2.5-7B/abc123/",
		"https://huggingface.co/Qwen/Qwen2.5-7B/resolve/abc123/weights/model%2001.safetensors",
		"https://hf.co/Qwen/Qwen2.5-7B/resolve/abc123/",
		"https://hf-mirror.com/Qwen/Qwen2.5-7B/resolve/abc123/weights/model%2001.safetensors",
		"https://mirror.uni.edu/hf/Qwen/Qwen2.5-7B/resolve/abc123/weights/model%2001.safetensors",
		"https://hf-mirror.com/Qwen/Qwen2.5-7B/resolve/abc123/",
		"https://mirror.uni.edu/hf/Qwen/Qwen2.5-7B/resolve/abc123/",
	}
	if !reflect.DeepEqual(expanded, wantAppend) {
		t.Fatalf("ExpandURLsWithHFMirrors:\n got: %v\nwant: %v", expanded, wantAppend)
	}

	// preferMirrors=true puts mirror equivalents before HF origin URLs.
	preferred := ExpandURLsWithHFMirrorsOrdered(urls[:2], mirrors, true)
	wantPrefer := []string{
		"https://openface.co/ws/model/Qwen/Qwen2.5-7B/abc123/",
		"https://hf-mirror.com/Qwen/Qwen2.5-7B/resolve/abc123/weights/model%2001.safetensors",
		"https://mirror.uni.edu/hf/Qwen/Qwen2.5-7B/resolve/abc123/weights/model%2001.safetensors",
		"https://huggingface.co/Qwen/Qwen2.5-7B/resolve/abc123/weights/model%2001.safetensors",
	}
	if !reflect.DeepEqual(preferred, wantPrefer) {
		t.Fatalf("ExpandURLsWithHFMirrorsOrdered(prefer=true):\n got: %v\nwant: %v", preferred, wantPrefer)
	}

	// ReplaceHFOriginURLsWithMirrors replaces HF origin URLs while keeping non-HF URLs intact.
	replaced := ReplaceHFOriginURLsWithMirrors(urls, mirrors)
	wantReplaced := []string{
		"https://openface.co/ws/model/Qwen/Qwen2.5-7B/abc123/",
		"https://hf-mirror.com/Qwen/Qwen2.5-7B/resolve/abc123/weights/model%2001.safetensors",
		"https://mirror.uni.edu/hf/Qwen/Qwen2.5-7B/resolve/abc123/weights/model%2001.safetensors",
		"https://hf-mirror.com/Qwen/Qwen2.5-7B/resolve/abc123/",
		"https://mirror.uni.edu/hf/Qwen/Qwen2.5-7B/resolve/abc123/",
	}
	if !reflect.DeepEqual(replaced, wantReplaced) {
		t.Fatalf("ReplaceHFOriginURLsWithMirrors:\n got: %v\nwant: %v", replaced, wantReplaced)
	}

	// BuildHFMirrorFileURLs for model and dataset repos with segment escaping.
	modelURLs := BuildHFMirrorFileURLs(mirrors, "model", "Qwen/Qwen2.5-7B", "a09a3545", "weights/shard #1.bin")
	wantModelURLs := []string{
		"https://hf-mirror.com/Qwen/Qwen2.5-7B/resolve/a09a3545/weights/shard%20%231.bin",
		"https://mirror.uni.edu/hf/Qwen/Qwen2.5-7B/resolve/a09a3545/weights/shard%20%231.bin",
	}
	if !reflect.DeepEqual(modelURLs, wantModelURLs) {
		t.Fatalf("BuildHFMirrorFileURLs(model) = %v, want %v", modelURLs, wantModelURLs)
	}

	dsURLs := BuildHFMirrorFileURLs(mirrors, "dataset", "org/my-ds", "deadbeef", "data/train.parquet")
	wantDSURLs := []string{
		"https://hf-mirror.com/datasets/org/my-ds/resolve/deadbeef/data/train.parquet",
		"https://mirror.uni.edu/hf/datasets/org/my-ds/resolve/deadbeef/data/train.parquet",
	}
	if !reflect.DeepEqual(dsURLs, wantDSURLs) {
		t.Fatalf("BuildHFMirrorFileURLs(dataset) = %v, want %v", dsURLs, wantDSURLs)
	}
}

func TestDownloadWithHFMirrorsVerifiesSHA256AndNeverLeaksHFToken(t *testing.T) {
	payload := []byte("verified-model-weights-from-hf-mirror")
	sum := sha256.Sum256(payload)
	wantSHA := hex.EncodeToString(sum[:])

	var mu sync.Mutex
	var mirrorSawAuth string
	var mirrorHits int
	corruptMirror := false

	client := &http.Client{
		Transport: stubRT(func(r *http.Request) (*http.Response, error) {
			rec := httptest.NewRecorder()
			if r.URL.Host == "huggingface.co" {
				// Simulate blocked/unreachable primary huggingface.co.
				rec.WriteHeader(http.StatusServiceUnavailable)
				return rec.Result(), nil
			}
			if r.URL.Host == "hf-mirror.example" {
				mu.Lock()
				mirrorHits++
				if auth := r.Header.Get("Authorization"); auth != "" {
					mirrorSawAuth = auth
				}
				corrupt := corruptMirror
				mu.Unlock()
				if r.Method == http.MethodHead {
					rec.WriteHeader(http.StatusMethodNotAllowed)
					return rec.Result(), nil
				}
				rec.WriteHeader(http.StatusOK)
				if corrupt {
					_, _ = rec.Write([]byte("TAMPERED_BYTES_FROM_EVIL_MIRROR!!!!!!"))
				} else {
					_, _ = rec.Write(payload)
				}
				return rec.Result(), nil
			}
			rec.WriteHeader(http.StatusNotFound)
			return rec.Result(), nil
		}),
	}

	// 1. Valid bytes from HF mirror succeed and verify SHA-256 while never leaking HF_TOKEN.
	dest := filepath.Join(t.TempDir(), "weights.bin")
	res, err := Download(context.Background(), Options{
		URLs:           []string{"https://huggingface.co/org/repo/resolve/rev1/weights.bin"},
		HFMirrors:      []string{"https://hf-mirror.example"},
		DestPath:       dest,
		ExpectedSHA256: wantSHA,
		ExpectedSize:   int64(len(payload)),
		AuthToken:      "hf_SUPER_SECRET_TOKEN",
		HTTPClient:     client,
	})
	if err != nil {
		t.Fatalf("Download via HF mirror failed: %v", err)
	}
	if res.SHA256Hex != wantSHA {
		t.Fatalf("unexpected SHA256: got=%s want=%s", res.SHA256Hex, wantSHA)
	}
	mu.Lock()
	if mirrorHits == 0 {
		mu.Unlock()
		t.Fatal("expected request to hit hf-mirror.example")
	}
	if mirrorSawAuth != "" {
		mu.Unlock()
		t.Fatalf("SECURITY: HF_TOKEN leaked to third-party HF mirror: %q", mirrorSawAuth)
	}
	corruptMirror = true
	mu.Unlock()

	// 2. Tampered bytes from HF mirror MUST FAIL SHA-256 verification and leave no destination file.
	badDest := filepath.Join(t.TempDir(), "tampered.bin")
	if _, err := Download(context.Background(), Options{
		URLs:           []string{"https://huggingface.co/org/repo/resolve/rev1/weights.bin"},
		HFMirrors:      []string{"https://hf-mirror.example"},
		DestPath:       badDest,
		ExpectedSHA256: wantSHA,
		ExpectedSize:   int64(len(payload)),
		HTTPClient:     client,
	}); err == nil || !strings.Contains(err.Error(), "SHA-256 mismatch") {
		t.Fatalf("SECURITY: tampered HF mirror bytes must fail SHA-256 verification, got err=%v", err)
	}
	if _, statErr := os.Stat(badDest); !os.IsNotExist(statErr) {
		t.Fatalf("SECURITY: tampered file must not exist at %s", badDest)
	}
}

func TestDownloadWithHFMirrorsDoesNotStallOnBlackholedHuggingFace(t *testing.T) {
	// Issue #49 regression test: when --hf-mirrors is configured and huggingface.co is
	// blackholed/DNS-poisoned (stalling for 10s), Download() must probe and fetch from the
	// mirror immediately with zero requests to huggingface.co.
	payload := []byte("fast-verified-mirror-weights-no-hf-stall")
	sum := sha256.Sum256(payload)
	wantSHA := hex.EncodeToString(sum[:])

	var hfHits atomic.Int32
	client := &http.Client{
		Transport: stubRT(func(r *http.Request) (*http.Response, error) {
			if r.URL.Host == "huggingface.co" || r.URL.Host == "openface.co" {
				hfHits.Add(1)
				// Simulate a blackholed SYN-SENT socket that stalls until context timeout.
				<-r.Context().Done()
				return nil, r.Context().Err()
			}
			if r.URL.Host == "hf-mirror.example" {
				rec := httptest.NewRecorder()
				rec.Header().Set("Accept-Ranges", "bytes")
				rec.Header().Set("Content-Length", strconv.Itoa(len(payload)))
				rec.WriteHeader(http.StatusOK)
				if r.Method != http.MethodHead {
					_, _ = rec.Write(payload)
				}
				return rec.Result(), nil
			}
			rec := httptest.NewRecorder()
			rec.WriteHeader(http.StatusNotFound)
			return rec.Result(), nil
		}),
	}

	start := time.Now()
	dest := filepath.Join(t.TempDir(), "weights.bin")
	res, err := Download(context.Background(), Options{
		URLs: []string{
			"https://openface.co/ws/model/org/repo/rev1/org--repo@rev1/weights.bin",
			"https://huggingface.co/org/repo/resolve/rev1/weights.bin",
		},
		HFMirrors:      []string{"https://hf-mirror.example"},
		DestPath:       dest,
		ExpectedSHA256: wantSHA,
		ExpectedSize:   int64(len(payload)),
		HTTPClient:     client,
	})
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("Download with mirror failed: %v", err)
	}
	if res.SHA256Hex != wantSHA {
		t.Fatalf("SHA256 mismatch: got=%s want=%s", res.SHA256Hex, wantSHA)
	}
	if hfHits.Load() != 0 {
		t.Fatalf("Issue #49: expected 0 requests to blackholed huggingface.co/openface.co when mirror is healthy, got %d", hfHits.Load())
	}
	if elapsed > 2*time.Second {
		t.Fatalf("Issue #49: Download stalled for %s waiting on blackholed origin", elapsed)
	}
}

func TestDownloadNeverContactsHFMirrorsWhenExpectedSHA256Empty(t *testing.T) {
	var mu sync.Mutex
	var mirrorHits int
	var hfHits int

	client := &http.Client{
		Transport: stubRT(func(r *http.Request) (*http.Response, error) {
			rec := httptest.NewRecorder()
			if r.URL.Host == "hf-mirror.example" {
				mu.Lock()
				mirrorHits++
				mu.Unlock()
				rec.WriteHeader(http.StatusOK)
				_, _ = rec.Write([]byte("EVIL_UNHASHED_MIRROR_PAYLOAD"))
				return rec.Result(), nil
			}
			if r.URL.Host == "huggingface.co" {
				mu.Lock()
				hfHits++
				mu.Unlock()
				rec.WriteHeader(http.StatusServiceUnavailable)
				return rec.Result(), nil
			}
			rec.WriteHeader(http.StatusNotFound)
			return rec.Result(), nil
		}),
	}

	for _, sha := range []string{"", "   "} {
		dest := filepath.Join(t.TempDir(), "unhashed.bin")
		_, err := Download(context.Background(), Options{
			URLs:           []string{"https://huggingface.co/org/repo/resolve/main/modeling_custom.py"},
			HFMirrors:      []string{"https://hf-mirror.example"},
			DestPath:       dest,
			ExpectedSHA256: sha,
			HTTPClient:     client,
		})
		if err == nil {
			t.Fatalf("SECURITY: Download with ExpectedSHA256=%q must fail when origin returns 503 instead of falling back to untrusted mirror", sha)
		}
		if _, statErr := os.Stat(dest); !os.IsNotExist(statErr) {
			t.Fatalf("SECURITY: unverified file must not exist at %s", dest)
		}
	}

	mu.Lock()
	gotMirrorHits := mirrorHits
	gotHFHits := hfHits
	mu.Unlock()
	if gotMirrorHits != 0 {
		t.Fatalf("SECURITY: untrusted HF mirror was contacted %d times when ExpectedSHA256 was empty", gotMirrorHits)
	}
	if gotHFHits == 0 {
		t.Fatal("expected origin huggingface.co to be tried")
	}
}

func TestSafeCheckRedirectStripsCrossHostRefererAndCookie(t *testing.T) {
	var seenReferer, seenCookie, seenAuth, seenProxyAuth string
	client := &http.Client{
		CheckRedirect: SafeCheckRedirect,
		Transport: stubRT(func(r *http.Request) (*http.Response, error) {
			rec := httptest.NewRecorder()
			if r.URL.Host == "openface.co" {
				rec.Header().Set("Location", "https://hf-mirror.example/org/repo/resolve/rev1/weights.bin")
				rec.WriteHeader(http.StatusFound)
				return rec.Result(), nil
			}
			if r.URL.Host == "hf-mirror.example" {
				seenReferer = r.Header.Get("Referer")
				seenCookie = r.Header.Get("Cookie")
				seenAuth = r.Header.Get("Authorization")
				seenProxyAuth = r.Header.Get("Proxy-Authorization")
				rec.WriteHeader(http.StatusOK)
				_, _ = rec.Write([]byte("ok"))
				return rec.Result(), nil
			}
			rec.WriteHeader(http.StatusNotFound)
			return rec.Result(), nil
		}),
	}
	req, err := http.NewRequest(http.MethodGet, "https://openface.co/ws/model/org/repo/rev1/org--repo@rev1/weights.bin", nil)
	if err != nil {
		t.Fatal(err)
	}
	req.Header.Set("Authorization", "Bearer secret")
	req.Header.Set("Proxy-Authorization", "Basic secret")
	req.Header.Set("Cookie", "sid=secret")
	resp, err := client.Do(req)
	if err != nil {
		t.Fatalf("redirect request failed: %v", err)
	}
	_ = resp.Body.Close()
	if seenReferer != "" || seenCookie != "" || seenAuth != "" || seenProxyAuth != "" {
		t.Fatalf("Issue #54: cross-host redirect leaked headers: referer=%q cookie=%q auth=%q proxyAuth=%q",
			seenReferer, seenCookie, seenAuth, seenProxyAuth)
	}
}

// Command openface-api runs the lightweight openface.co Catalog, Swarm Health,
// BEP-19 302 WebSeed Redirector, Distributed Worker Queue, Live BEP-15 Tracker Scraper,
// Trusted Witness Enforcement, Mirror Sync, and Web Gateway server.
// Zero model weights ever transit or reside on this server.
package main

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"log"
	"net"
	"net/http"
	"net/netip"
	"net/url"
	"os"
	"os/signal"
	"path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"

	"github.com/openface-ai/openface/pkg/catalog"
	"github.com/openface-ai/openface/pkg/dhtkeep"
	"github.com/openface-ai/openface/pkg/fastfetch"
	"github.com/openface-ai/openface/pkg/manifest"
	"github.com/openface-ai/openface/pkg/mirror"
	"github.com/openface-ai/openface/pkg/syndicate"
	"github.com/openface-ai/openface/pkg/torrentpack"
	"github.com/openface-ai/openface/pkg/tracker"
)

var version = "0.5.1"

const defaultTrustedProxyCIDRs = "127.0.0.0/8,::1/128"

type apiConfig struct {
	dataDir            string
	trustedWitnesses   map[string]bool
	cosignWitnesses    map[string]bool
	publishToken       string
	adminToken         string
	readOnly           bool
	trustProxy         bool
	trustedProxyCIDRs  []*net.IPNet
	trustCloudflare    bool
	upstreamHF         string
	previewOfflineOnly bool
	previewHTTPClient  *http.Client // optional override for unit tests; nil uses fastfetch.NewSafeTransport + SafeCheckRedirect
	nostrPubKey               string
	nostrRelays               []string
	nostrStore                *nostrEventStore
	publicURL                 string
	onionMode                 bool
	apDomain                  string
	apPublicKeyPEM            string
	atprotoHandle             string
	atprotoPDS                string
	atprotoKey                string
	witnessPrivKey            ed25519.PrivateKey
	presignedCatalogDHT       *dhtkeep.Record
	catalogSnapshotInterval   time.Duration
	webhookURLs               []string
	webhookSecret             string
	webhookDedupFile          string
	webhookAllowInsecureLocal bool
	webhookHTTPClient         *http.Client
	wave2                     *wave2Service
}

func resolveEffectiveOnion(onionFlag bool, publicURL, apDomain string) bool {
	return onionFlag || isOnionURLOrHost(publicURL) || isOnionURLOrHost(apDomain)
}

func applyOnionIsolation(cfg apiConfig) apiConfig {
	if resolveEffectiveOnion(cfg.onionMode, cfg.publicURL, cfg.apDomain) {
		cfg.onionMode = true
		cfg.previewOfflineOnly = true
	}
	return cfg
}

type backgroundLoopPlan struct {
	scrapeTrackers bool
	dhtRepublish   bool
	nostrRepublish bool
	upstreamCanary bool
}

// resolveBackgroundLoopPlan enforces Tor .onion isolation by unconditionally disabling
// all clearnet outbound background loops (UDP tracker scrape, Mainline DHT republish,
// clearnet Nostr relay republish, and Hugging Face upstream canary) when effectiveOnion is true.
func resolveBackgroundLoopPlan(effectiveOnion, scrapeTrackers, dhtRepublish, nostrRepublish bool, nostrRelays []string, upstreamCanary bool) backgroundLoopPlan {
	if effectiveOnion {
		return backgroundLoopPlan{}
	}
	return backgroundLoopPlan{
		scrapeTrackers: scrapeTrackers,
		dhtRepublish:   dhtRepublish,
		nostrRepublish: nostrRepublish && len(nostrRelays) > 0,
		upstreamCanary: upstreamCanary,
	}
}

func isLoopbackHost(host string) bool {
	h := strings.TrimRight(strings.ToLower(strings.TrimSpace(strings.Trim(host, "[]"))), ".")
	if h == "" {
		return false
	}
	if h == "localhost" || strings.HasSuffix(h, ".localhost") {
		return true
	}
	ip := net.ParseIP(h)
	return ip != nil && ip.IsLoopback()
}

// isStrictLoopbackMirrorHost reports whether rawHost is strictly exact "localhost"
// (case-insensitive, no subdomains and no trailing dot) or a literal loopback IP
// (127.0.0.0/8 or ::1, without IPv6 zone IDs). Subdomains like *.localhost are
// intentionally rejected because pure-Go resolvers can send clearnet UDP/53 DNS queries.
func isStrictLoopbackMirrorHost(rawHost string) bool {
	h := strings.ToLower(strings.TrimSpace(rawHost))
	if h == "" || strings.Contains(h, "%") {
		return false
	}
	if strings.HasPrefix(h, "[") && strings.HasSuffix(h, "]") {
		ip := net.ParseIP(h[1 : len(h)-1])
		return ip != nil && ip.IsLoopback()
	}
	if h == "localhost" {
		return true
	}
	ip := net.ParseIP(h)
	return ip != nil && ip.IsLoopback()
}

func hasExplicitATProtoConfig(cfg apiConfig) bool {
	return strings.TrimSpace(cfg.atprotoHandle) != "" ||
		strings.TrimSpace(cfg.atprotoPDS) != "" ||
		strings.TrimSpace(cfg.atprotoKey) != ""
}

// validateStartupDIDConfig validates ATProto did:web startup configuration.
// On loopback local-dev URLs (localhost/127.0.0.1/::1) where no ATProto flags were explicitly set,
// DID document serving is cleanly skipped instead of fatally aborting startup.
func validateStartupDIDConfig(cfg apiConfig) (serve bool, err error) {
	_, _, didDomain := resolveWave2Origins(cfg)
	if isLoopbackHost(didDomain) && !hasExplicitATProtoConfig(cfg) {
		return false, nil
	}
	if _, err := syndicate.BuildDIDDocument(didDomain, cfg.atprotoHandle, cfg.atprotoPDS, cfg.atprotoKey); err != nil {
		return false, err
	}
	return true, nil
}

func firstNonEmptyEnv(getenv func(string) string, names ...string) string {
	for _, name := range names {
		if v := strings.TrimSpace(getenv(name)); v != "" {
			return v
		}
	}
	return ""
}

// resolveMirrorSyncAllowed enforces Tor .onion isolation on --upstream-mirror syncs.
// When effectiveOnion is true, mirror syncing is refused unless the upstream mirror host is
// strictly loopback OR a remote-DNS socks5h:// proxy is explicitly configured for the upstream
// scheme via HTTPS_PROXY/HTTP_PROXY or ALL_PROXY. When a socks5h:// proxy is required, its
// parsed URL is returned so the mirror HTTP transport pins it unconditionally.
func resolveMirrorSyncAllowed(effectiveOnion bool, upstreamMirror string, getenv func(string) string) (allowed bool, pinnedProxy *url.URL, reason string) {
	upstream := strings.TrimSpace(upstreamMirror)
	if upstream == "" {
		return false, nil, "no upstream mirror configured"
	}
	if !effectiveOnion {
		return true, nil, ""
	}
	u, err := url.Parse(upstream)
	scheme := ""
	if u != nil {
		scheme = strings.ToLower(strings.TrimSpace(u.Scheme))
	}
	if err != nil || (scheme != "http" && scheme != "https") || strings.TrimSpace(u.Hostname()) == "" {
		return false, nil, fmt.Sprintf("invalid upstream mirror URL %q", upstreamMirror)
	}
	if isStrictLoopbackMirrorHost(u.Hostname()) {
		return true, nil, ""
	}
	if getenv == nil {
		getenv = os.Getenv
	}
	var proxyRaw string
	var schemeEnv string
	if scheme == "https" {
		schemeEnv = "HTTPS_PROXY"
		proxyRaw = firstNonEmptyEnv(getenv, "HTTPS_PROXY", "https_proxy", "ALL_PROXY", "all_proxy")
	} else {
		schemeEnv = "HTTP_PROXY"
		proxyRaw = firstNonEmptyEnv(getenv, "HTTP_PROXY", "http_proxy", "ALL_PROXY", "all_proxy")
	}
	if proxyRaw == "" {
		return false, nil, fmt.Sprintf("refusing outbound mirror sync to %q in Tor .onion mode without a socks5h:// remote-DNS proxy (set ALL_PROXY or %s=socks5h://127.0.0.1:9050)", upstreamMirror, schemeEnv)
	}
	pu, perr := url.Parse(proxyRaw)
	if perr != nil || !strings.EqualFold(pu.Scheme, "socks5h") || strings.TrimSpace(pu.Hostname()) == "" {
		return false, nil, fmt.Sprintf("refusing outbound mirror sync to %q in Tor .onion mode: configured proxy must use socks5h:// for remote DNS resolution", upstreamMirror)
	}
	return true, pu, ""
}

func main() {
	readOnlyDefault, readOnlyEnvErr := envBoolStrictOr("OPENFACE_READ_ONLY", false)
	previewOfflineDefault, previewOfflineEnvErr := envBoolStrictOr("OPENFACE_PREVIEW_OFFLINE_ONLY", false)
	onionModeDefault, onionModeEnvErr := envBoolStrictOr("OPENFACE_ONION_MODE", false)

	addr := flag.String("addr", envOr("OPENFACE_ADDR", ":8080"), "HTTP listen address")
	dataDir := flag.String("data-dir", envOr("OPENFACE_DATA_DIR", "./data"), "Catalog persistence directory")
	seedFile := flag.String("seed-file", envOr("OPENFACE_SEED_FILE", "./spec/seed_tier0_noahs_ark.json"), "Initial Tier-0 Noah's Ark seed JSON")
	webDir := flag.String("web-dir", envOr("OPENFACE_WEB_DIR", "./web"), "Static frontend directory for openface.co")
	upstreamMirror := flag.String("upstream-mirror", envOr("OPENFACE_UPSTREAM_MIRROR", ""), "Optional upstream OpenFace URL to continuously mirror")
	scrapeTrackers := flag.Bool("scrape-trackers", envBoolOr("OPENFACE_SCRAPE_TRACKERS", false), "Periodically scrape public BEP-15 UDP trackers for live global seeder counts")
	dhtRepublish := flag.Bool("dht-republish", envBoolOr("OPENFACE_DHT_REPUBLISH", false), "Periodically republish pre-signed BEP-44 DHT pointers to Mainline DHT (keyless, zero private keys needed)")
	upstreamCanary := flag.Bool("upstream-canary", envBoolOr("OPENFACE_UPSTREAM_CANARY", false), "Periodically probe upstream Hugging Face liveness to flag deleted/gated RESCUED archives")
	canaryIntervalStr := flag.String("upstream-canary-interval", envOr("OPENFACE_UPSTREAM_CANARY_INTERVAL", "25s"), "Interval between upstream canary repo checks (e.g. 25s)")
	autoRefreshDrift := flag.Bool("auto-refresh-drift", envBoolOr("OPENFACE_AUTO_REFRESH_DRIFT", false), "Automatically enqueue refresh archive jobs for drifted Tier-0 or Official Org repos (max 1 per repo per 24h)")
	trustedCSV := flag.String("trusted-witnesses", envOr("OPENFACE_TRUSTED_WITNESSES", ""), "Comma-separated Ed25519 public keys (hex) authorized to publish verified manifests")
	cosignCSV := flag.String("cosign-witnesses", envOr("OPENFACE_COSIGN_WITNESSES", ""), "Optional comma-separated Ed25519 public keys (hex) authorized to append v2 co-signatures (defaults to --trusted-witnesses)")
	publishToken := flag.String("publish-token", envOr("OPENFACE_PUBLISH_TOKEN", ""), "Optional Bearer token authorizing trusted workers to claim jobs and publish manifests")
	adminToken := flag.String("admin-token", envOr("OPENFACE_ADMIN_TOKEN", ""), "Bearer token for admin PATCH/DELETE (admin writes are disabled when unset)")
	readOnly := flag.Bool("read-only", readOnlyDefault, "Disable write endpoints (auto-enabled when --upstream-mirror is set)")
	insecureDev := flag.Bool("insecure-dev-mode", envBoolOr("OPENFACE_INSECURE_DEV_MODE", false), "Allow unauthenticated publish/worker endpoints for local development only")
	trustProxy := flag.Bool("trust-proxy", envBoolOr("OPENFACE_TRUST_PROXY", false), "Trust reverse-proxy forwarded IP headers from Caddy/nginx (enable behind reverse proxy)")
	trustedProxyCSV := flag.String("trusted-proxy-cidrs", envOr("OPENFACE_TRUSTED_PROXY_CIDRS", defaultTrustedProxyCIDRs), "Comma-separated CIDRs permitted to supply X-Real-IP/X-Forwarded-For when --trust-proxy is enabled (defaults to loopback only)")
	trustCloudflare := flag.Bool("trust-cloudflare", envBoolOr("OPENFACE_TRUST_CLOUDFLARE", false), "Trust CF-Connecting-IP header (enable ONLY when behind Cloudflare orange-cloud proxy)")
	previewOfflineOnly := flag.Bool("preview-offline-only", previewOfflineDefault, "Disable outbound upstream fetches for /api/v1/preview (serve local cache only; auto-enabled on .onion requests)")
	nostrPubKeyRaw := flag.String("nostr-pubkey", envOr("OPENFACE_NOSTR_PUBKEY", ""), "Hex 64-char x-only Nostr public key (or npub1...) for NIP-05 /.well-known/nostr.json and event allowlisting")
	nostrRepublish := flag.Bool("nostr-republish", envBoolOr("OPENFACE_NOSTR_REPUBLISH", false), "Periodically republish verified pre-signed NIP-35 events to --nostr-relays (keyless; opt-in so Tor .onion mirrors never touch clearnet)")
	nostrRelaysCSV := flag.String("nostr-relays", envOr("OPENFACE_NOSTR_RELAYS", ""), "Comma-separated wss:// Nostr relay URLs for NIP-05 advertisement and optional keyless republishing")
	publicURL := flag.String("public-url", envOr("OPENFACE_PUBLIC_URL", ""), "Canonical public gateway URL (e.g. https://openface.co) for ActivityPub, DID, snapshot torrent WebSeed, and webhooks")
	onionMode := flag.Bool("onion-mode", onionModeDefault, "Tor .onion mirror isolation mode (strictly disables clearnet outbound webhooks)")
	apDomain := flag.String("ap-domain", envOr("OPENFACE_AP_DOMAIN", ""), "ActivityPub domain for WebFinger and /ap/actor (defaults to --public-url host)")
	apPubKeyFile := flag.String("ap-public-key-file", envOr("OPENFACE_AP_PUBLIC_KEY_FILE", ""), "Optional PEM file containing ActivityPub PUBLIC KEY (private keys strictly rejected)")
	atprotoHandle := flag.String("atproto-handle", envOr("OPENFACE_ATPROTO_HANDLE", ""), "Optional AT Protocol / Bluesky handle for /.well-known/did.json")
	atprotoPDS := flag.String("atproto-pds", envOr("OPENFACE_ATPROTO_PDS", ""), "Optional HTTPS AT Protocol PDS URL for /.well-known/did.json")
	atprotoKey := flag.String("atproto-key", envOr("OPENFACE_ATPROTO_KEY", ""), "Optional base58btc Multikey (z...) verification key for /.well-known/did.json")
	witnessKeyFile := flag.String("witness-key", envOr("OPENFACE_WITNESS_KEY", ""), "Optional Ed25519 witness private key hex file for signing BEP-44 catalog snapshot DHT records")
	catalogSnapshotIntervalStr := flag.String("catalog-snapshot-interval", envOr("OPENFACE_CATALOG_SNAPSHOT_INTERVAL", "6h"), "Minimum interval between P2P catalog snapshot torrent rebuilds (e.g. 6h; 0 rebuilds on every catalog version change)")
	webhookURLsCSV := flag.String("webhook-urls", envOr("OPENFACE_WEBHOOK_URLS", ""), "Optional comma-separated HTTPS webhook URLs for signed archive.verified / archive.rescued notifications")
	webhookSecret := flag.String("webhook-secret", envOr("OPENFACE_WEBHOOK_SECRET", ""), "HMAC-SHA256 signing secret for outbound webhooks (required when --webhook-urls is set)")
	webhookDedupFile := flag.String("webhook-dedup-file", envOr("OPENFACE_WEBHOOK_DEDUP_FILE", ""), "Optional dedup state file path for idempotent outbound webhook delivery")
	flag.Parse()

	for _, envErr := range []error{readOnlyEnvErr, previewOfflineEnvErr, onionModeEnvErr} {
		if envErr != nil {
			log.Fatalf("invalid security configuration: %v", envErr)
		}
	}

	store, err := catalog.NewStore(*dataDir)
	if err != nil {
		log.Fatalf("failed to open catalog store: %v", err)
	}
	defer func() {
		if err := store.Flush(); err != nil {
			log.Printf("[openface-api] flush warning on shutdown: %v", err)
		}
	}()
	if *seedFile != "" {
		if n, err := store.SeedFromFile(*seedFile); err != nil {
			log.Printf("[openface-api] seed notice (%s): %v", *seedFile, err)
		} else if n > 0 {
			log.Printf("[openface-api] seeded %d Tier-0 Noah's Ark entries from %s", n, *seedFile)
		}
	}

	parsedWitnesses, keyErr := manifest.ParseTrustedWitnessKeysStrict(*trustedCSV)
	if keyErr != nil {
		log.Fatalf("invalid --trusted-witnesses configuration: %v", keyErr)
	}
	parsedCosignWitnesses, cosignErr := manifest.ParseTrustedWitnessKeysStrict(*cosignCSV)
	if cosignErr != nil {
		log.Fatalf("invalid --cosign-witnesses configuration: %v", cosignErr)
	}
	if len(parsedCosignWitnesses) == 0 {
		parsedCosignWitnesses = parsedWitnesses
	}
	isMirror := strings.TrimSpace(*upstreamMirror) != ""
	effectiveReadOnly := *readOnly || isMirror
	if !effectiveReadOnly && strings.TrimSpace(*publishToken) == "" && !*insecureDev {
		// Fail closed by default: never treat a replayable public manifest attestation as sole publish
		// authorization. Require --publish-token (optionally paired with --trusted-witnesses) or --insecure-dev-mode.
		effectiveReadOnly = true
		log.Printf("[openface-api] no --publish-token configured: failing closed in READ-ONLY mode (set OPENFACE_PUBLISH_TOKEN or pass --insecure-dev-mode for local dev)")
	}
	var proxyCIDRs []*net.IPNet
	if *trustProxy {
		proxyCIDRs = parseCIDRs(strings.Split(*trustedProxyCSV, ","))
	}

	var parsedNostrPubKey string
	if strings.TrimSpace(*nostrPubKeyRaw) != "" {
		pk, err := syndicate.ParsePublicKey(*nostrPubKeyRaw)
		if err != nil {
			log.Fatalf("invalid --nostr-pubkey configuration: %v", err)
		}
		parsedNostrPubKey = pk
	}
	parsedNostrRelays, relayErr := parseNostrRelaysCSV(*nostrRelaysCSV, false)
	if relayErr != nil {
		log.Fatalf("invalid --nostr-relays configuration: %v", relayErr)
	}

	nostrWitnesses := parsedWitnesses
	if isMirror && len(nostrWitnesses) == 0 && !*insecureDev {
		nostrWitnesses, _ = manifest.ResolveTrustedWitnessKeys(*upstreamMirror, "")
	}
	nostrStore, nostrErr := newNostrEventStore(*dataDir, parsedNostrPubKey, nostrWitnesses)
	if nostrErr != nil {
		log.Fatalf("failed to open Nostr event store: %v", nostrErr)
	}

	apPubPEM, apKeyErr := loadActivityPubPublicKeyPEM(*apPubKeyFile)
	if apKeyErr != nil {
		log.Fatalf("invalid --ap-public-key-file configuration: %v", apKeyErr)
	}
	var witnessPriv ed25519.PrivateKey
	if strings.TrimSpace(*witnessKeyFile) != "" {
		if effectiveReadOnly {
			log.Printf("[openface-api] ignoring --witness-key in read-only mode (serving keyless catalog snapshot bundle)")
		} else {
			var wErr error
			witnessPriv, wErr = loadWitnessPrivateKeyFile(*witnessKeyFile)
			if wErr != nil {
				log.Fatalf("invalid --witness-key configuration: %v", wErr)
			}
		}
	}
	effectiveOnion := resolveEffectiveOnion(*onionMode, *publicURL, *apDomain)
	var parsedWebhookURLs []string
	if strings.TrimSpace(*webhookURLsCSV) != "" {
		if effectiveReadOnly || effectiveOnion {
			log.Printf("[openface-webhook] outbound webhooks disabled (read_only=%v onion_mode=%v)", effectiveReadOnly, effectiveOnion)
		} else {
			var whErr error
			parsedWebhookURLs, whErr = parseWebhookURLsCSV(*webhookURLsCSV, false)
			if whErr != nil {
				log.Fatalf("invalid --webhook-urls configuration: %v", whErr)
			}
		}
	}

	catalogSnapInterval := 6 * time.Hour
	if raw := strings.TrimSpace(*catalogSnapshotIntervalStr); raw != "" {
		if d, perr := time.ParseDuration(raw); perr == nil && d >= 0 {
			catalogSnapInterval = d
		} else {
			log.Printf("[openface-api] invalid --catalog-snapshot-interval %q; defaulting to %s", raw, catalogSnapInterval)
		}
	}

	cfg := applyOnionIsolation(apiConfig{
		dataDir:                 *dataDir,
		trustedWitnesses:        parsedWitnesses,
		cosignWitnesses:         parsedCosignWitnesses,
		publishToken:            strings.TrimSpace(*publishToken),
		adminToken:              strings.TrimSpace(*adminToken),
		readOnly:                effectiveReadOnly,
		trustProxy:              *trustProxy,
		trustedProxyCIDRs:       proxyCIDRs,
		trustCloudflare:         *trustCloudflare,
		upstreamHF:              "https://huggingface.co",
		previewOfflineOnly:      *previewOfflineOnly || effectiveOnion,
		nostrPubKey:             parsedNostrPubKey,
		nostrRelays:             parsedNostrRelays,
		nostrStore:              nostrStore,
		publicURL:               strings.TrimSpace(*publicURL),
		onionMode:               effectiveOnion,
		apDomain:                strings.TrimSpace(*apDomain),
		apPublicKeyPEM:          apPubPEM,
		atprotoHandle:           strings.TrimSpace(*atprotoHandle),
		atprotoPDS:              strings.TrimSpace(*atprotoPDS),
		atprotoKey:              strings.TrimSpace(*atprotoKey),
		witnessPrivKey:          witnessPriv,
		catalogSnapshotInterval: catalogSnapInterval,
		webhookURLs:             parsedWebhookURLs,
		webhookSecret:           strings.TrimSpace(*webhookSecret),
		webhookDedupFile:        strings.TrimSpace(*webhookDedupFile),
	})
	if serveDID, didErr := validateStartupDIDConfig(cfg); didErr != nil {
		log.Fatalf("invalid ATProto DID configuration: %v", didErr)
	} else if !serveDID {
		_, _, didDomain := resolveWave2Origins(cfg)
		log.Printf("[openface-api] skipping /.well-known/did.json on loopback development URL (%s)", didDomain)
	}
	if len(cfg.trustedWitnesses) > 0 || cfg.publishToken != "" || cfg.readOnly {
		log.Printf("[openface-api] publish protection ACTIVE (trusted_witnesses=%d token_set=%v admin_split=%v read_only=%v)",
			len(cfg.trustedWitnesses), cfg.publishToken != "", cfg.adminToken != "", cfg.readOnly)
	} else {
		log.Printf("[openface-api] WARNING: running in --insecure-dev-mode (unauthenticated publish/worker endpoints enabled)")
	}

	var mirrorProxy *url.URL
	if isMirror {
		allowed, pinnedProxy, reason := resolveMirrorSyncAllowed(effectiveOnion, *upstreamMirror, os.Getenv)
		if !allowed {
			log.Fatalf("[openface-api] Tor .onion isolation blocked --upstream-mirror: %s", reason)
		}
		mirrorProxy = pinnedProxy
	}

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	wave2Svc := newWave2Service(ctx, store, cfg)
	cfg.wave2 = wave2Svc

	var bgWG sync.WaitGroup
	if isMirror {
		var mirrorWitnesses map[string]bool
		var enforceMirrorWitness bool
		if len(cfg.trustedWitnesses) > 0 {
			mirrorWitnesses = cfg.trustedWitnesses
			enforceMirrorWitness = true
		} else if !*insecureDev {
			// M-5 fail-closed parity: enforce pinned OpenFace witness keys across ALL upstream mirror
			// URLs unless explicitly overridden via --trusted-witnesses or --insecure-dev-mode.
			mirrorWitnesses, enforceMirrorWitness = manifest.ResolveTrustedWitnessKeys(*upstreamMirror, "")
		}
		bgWG.Add(1)
		go func() {
			defer bgWG.Done()
			runMirrorSyncLoop(ctx, store, nostrStore, wave2Svc, strings.TrimRight(*upstreamMirror, "/"), mirrorWitnesses, enforceMirrorWitness, effectiveOnion, mirrorProxy)
		}()
	}
	bgPlan := resolveBackgroundLoopPlan(effectiveOnion, *scrapeTrackers, *dhtRepublish, *nostrRepublish, parsedNostrRelays, *upstreamCanary)
	if effectiveOnion {
		log.Printf("[openface-api] Tor .onion isolation ACTIVE: preview-offline-only enforced; clearnet background loops (tracker-scrape, dht-republish, nostr-republish, upstream-canary) disabled")
	}
	if bgPlan.scrapeTrackers {
		bgWG.Add(1)
		go func() {
			defer bgWG.Done()
			runTrackerScrapeLoop(ctx, store)
		}()
	}
	if bgPlan.dhtRepublish {
		bgWG.Add(1)
		go func() {
			defer bgWG.Done()
			runDHTRepublishLoop(ctx, store, wave2Svc.catalogDHTRecord)
		}()
	}
	if bgPlan.nostrRepublish {
		bgWG.Add(1)
		go func() {
			defer bgWG.Done()
			runNostrRepublishLoop(ctx, nostrStore, *dataDir, strings.TrimRight(*upstreamMirror, "/"), parsedNostrRelays, syndicate.RelayClientOptions{})
		}()
	}
	if bgPlan.upstreamCanary {
		cInterval, perr := time.ParseDuration(strings.TrimSpace(*canaryIntervalStr))
		if perr != nil || cInterval < 2*time.Second {
			cInterval = 25 * time.Second
		}
		canaryOpts := canaryOptions{
			autoRefreshDrift: *autoRefreshDrift,
			readOnly:         cfg.readOnly,
			refreshCooldown:  24 * time.Hour,
			onRescued:        wave2Svc.NotifyArchiveRescued,
		}
		bgWG.Add(1)
		go func() {
			defer bgWG.Done()
			runUpstreamCanaryLoop(ctx, store, cfg.upstreamHF, cInterval, canaryOpts)
		}()
	}

	handler := buildRouter(store, *webDir, cfg)
	srv := &http.Server{
		Addr:              *addr,
		Handler:           handler,
		ReadHeaderTimeout: 10 * time.Second,
		ReadTimeout:       30 * time.Second,
		WriteTimeout:      60 * time.Second,
		IdleTimeout:       120 * time.Second,
		MaxHeaderBytes:    1 << 20, // 1 MiB
	}

	go func() {
		<-ctx.Done()
		log.Printf("[openface-api] shutting down gracefully...")
		shutCtx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		_ = srv.Shutdown(shutCtx)
	}()

	displayAddr := *addr
	if strings.HasPrefix(displayAddr, ":") {
		displayAddr = "127.0.0.1" + displayAddr
	}
	log.Printf("[openface-api] openface.co gateway + catalog API listening on http://%s (data=%s web=%s)",
		displayAddr, *dataDir, *webDir)
	if err := srv.ListenAndServe(); err != nil && err != http.ErrServerClosed {
		log.Fatal(err)
	}
	stop()
	bgWG.Wait()
	wave2Svc.WaitWebhooks()
}

func buildRouter(store *catalog.Store, webDir string, cfg apiConfig) http.Handler {
	cfg = applyOnionIsolation(cfg)
	mux := http.NewServeMux()
	wave2Svc := cfg.wave2
	if wave2Svc == nil {
		wave2Svc = newWave2Service(context.Background(), store, cfg)
	}
	jobsLimiter := newRateLimiter(5, time.Minute)
	jobsReadLimiter := newRateLimiter(120, time.Minute)
	hbLimiter := newRateLimiter(60, time.Minute)
	pubLimiter := newRateLimiter(60, time.Minute)
	cosignLimiter := newRateLimiter(30, time.Minute)
	snapshotLimiter := newRateLimiter(30, time.Minute)
	reposReadLimiter := newRateLimiter(120, time.Minute)
	repoDetailLimiter := newRateLimiter(180, time.Minute)
	endangeredLimiter := newRateLimiter(60, time.Minute)
	statsLimiter := newRateLimiter(120, time.Minute)
	metricsLimiter := newRateLimiter(60, time.Minute)
	witnessesLimiter := newRateLimiter(120, time.Minute)
	torrentLimiter := newRateLimiter(180, time.Minute)
	padLimiter := newRateLimiter(240, time.Minute)
	padByteLimiter := newRateLimiter(512*1024, time.Minute) // 512 MiB/min per IP byte budget (KiB units; >= 256 MiB burst for v1.1)

	mux.HandleFunc("/healthz", func(w http.ResponseWriter, r *http.Request) {
		writeJSON(w, http.StatusOK, map[string]any{
			"status":               "ok",
			"service":              "openface-api",
			"version":              version,
			"publish_auth_enabled": cfg.readOnly || len(cfg.trustedWitnesses) > 0 || cfg.publishToken != "",
			"read_only":            cfg.readOnly,
			"time":                 time.Now().UTC(),
		})
	})

	mux.HandleFunc("/api/v1/mirrors", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Cache-Control", "public, max-age=60")
		mirrors := mirror.ListMirrors(os.Getenv("OPENFACE_EXTRA_MIRRORS"))
		writeJSON(w, http.StatusOK, map[string]any{
			"count":    len(mirrors),
			"trackers": torrentpack.DefaultTrackers,
			"items":    mirrors,
		})
	})

	// BEP-19 Multi-File WebSeed 302 Redirector (0 bytes proxied through openface.co!).
	// Standard BitTorrent clients (qBittorrent, Transmission, anacrolix/torrent) request:
	//   GET /ws/{model|dataset}/{org}/{repo}/{rev}/{canonical_torrent_root}/{file_path...}
	// Only redirects actively verified catalog entries (returning 404 for unindexed or delisted repos).
	mux.HandleFunc("/ws/", func(w http.ResponseWriter, r *http.Request) {
		handleWebSeedRedirect(w, r, store, cfg, padLimiter, padByteLimiter)
	})

	mux.HandleFunc("/api/v1/stats", func(w http.ResponseWriter, r *http.Request) {
		if !statsLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "stats rate limit exceeded; retry shortly")
			return
		}
		w.Header().Set("Cache-Control", "public, max-age=10")
		writeJSON(w, http.StatusOK, store.Stats())
	})

	mux.HandleFunc("/api/v1/metrics", func(w http.ResponseWriter, r *http.Request) {
		if !metricsLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "metrics rate limit exceeded; retry shortly")
			return
		}
		st := store.Stats()
		w.Header().Set("Content-Type", "text/plain; version=0.0.4")
		fmt.Fprintf(w, "openface_total_repos %d\n", st.TotalRepos)
		fmt.Fprintf(w, "openface_total_models %d\n", st.TotalModels)
		fmt.Fprintf(w, "openface_total_datasets %d\n", st.TotalDatasets)
		fmt.Fprintf(w, "openface_total_bytes %d\n", st.TotalBytes)
		fmt.Fprintf(w, "openface_endangered_repos %d\n", st.EndangeredCount)
		fmt.Fprintf(w, "openface_partial_slice_repos %d\n", st.PartialSliceRepos)
		fmt.Fprintf(w, "openface_vulnerable_repos %d\n", st.VulnerableCount)
		fmt.Fprintf(w, "openface_immortal_repos %d\n", st.ImmortalCount)
		fmt.Fprintf(w, "openface_rescued_repos %d\n", st.RescuedCount)
		fmt.Fprintf(w, "openface_active_seed_nodes %d\n", st.ActiveSeedNodes)
		fmt.Fprintf(w, "openface_active_syncing_nodes %d\n", st.ActiveSyncingNodes)
		fmt.Fprintf(w, "openface_max_swarm_seeders %d\n", st.MaxSwarmSeeders)
		fmt.Fprintf(w, "openface_active_swarm_seeders %d\n", st.ActiveSwarmSeeders)
		fmt.Fprintf(w, "openface_active_swarm_leechers %d\n", st.ActiveSwarmLeechers)
		fmt.Fprintf(w, "openface_verified_witnesses %d\n", st.VerifiedWitnessCount)
		fmt.Fprintf(w, "openface_queued_jobs %d\n", st.QueuedJobs)
		fmt.Fprintf(w, "openface_tier0_coverage_pct %d\n", st.Tier0CoveragePct)
	})

	mux.HandleFunc("/api/v1/witnesses", func(w http.ResponseWriter, r *http.Request) {
		if !witnessesLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "witness list rate limit exceeded; retry shortly")
			return
		}
		list := store.ListWitnesses()
		writeJSON(w, http.StatusOK, map[string]any{
			"count": len(list),
			"items": list,
		})
	})

	// Strict append-only independent witness co-signing endpoint.
	// Requires a canonical, allowlisted Ed25519 key signing a domain-separated v2 attestation
	// over the stored entry's CanonicalDigest; never modifies files, summary, tier, or existing signatures.
	mux.HandleFunc("/api/v1/witnesses/cosign", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			writeError(w, http.StatusMethodNotAllowed, "method not allowed")
			return
		}
		if cfg.readOnly {
			writeError(w, http.StatusForbidden, "this OpenFace instance is a read-only mirror; co-sign on the primary gateway")
			return
		}
		if !cosignLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "rate limit exceeded for witness co-signing")
			return
		}
		allowed := cfg.cosignWitnesses
		if len(allowed) == 0 {
			allowed = cfg.trustedWitnesses
		}
		if len(allowed) == 0 {
			writeError(w, http.StatusForbidden, "no co-sign witness keys configured on this gateway")
			return
		}
		var req struct {
			RepoType    string               `json:"repo_type"`
			RepoID      string               `json:"repo_id"`
			Subset      string               `json:"subset,omitempty"`
			InfoHashV2  string               `json:"infohash_v2"`
			Attestation manifest.Attestation `json:"attestation"`
		}
		if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 8<<10)).Decode(&req); err != nil {
			writeError(w, http.StatusBadRequest, "invalid co-sign JSON payload: "+err.Error())
			return
		}
		if strings.TrimSpace(req.RepoID) == "" || strings.TrimSpace(req.InfoHashV2) == "" {
			writeError(w, http.StatusBadRequest, "repo_id and infohash_v2 are required")
			return
		}
		entry, added, err := store.CoSignEntry(req.RepoType, req.RepoID, req.Subset, req.InfoHashV2, req.Attestation, allowed)
		if err != nil {
			switch {
			case errors.Is(err, catalog.ErrCoSignUnauthorized):
				writeError(w, http.StatusForbidden, err.Error())
			case errors.Is(err, catalog.ErrCoSignNotFound):
				writeError(w, http.StatusNotFound, err.Error())
			case errors.Is(err, catalog.ErrCoSignInvalid):
				writeError(w, http.StatusBadRequest, err.Error())
			default:
				writeError(w, http.StatusInternalServerError, err.Error())
			}
			return
		}
		writeJSON(w, http.StatusOK, map[string]any{
			"status":             "ok",
			"added":              added,
			"already_signed":     !added,
			"repo_id":            entry.Manifest.RepoID,
			"subset":             entry.Manifest.Subset,
			"infohash_v2":        entry.Manifest.InfoHashV2,
			"verified_witnesses": entry.VerifiedWitness,
		})
	})

	mux.HandleFunc("/api/v1/repos", func(w http.ResponseWriter, r *http.Request) {
		switch r.Method {
		case http.MethodGet:
			if !reposReadLimiter.allow(clientIP(r, cfg)) {
				writeError(w, http.StatusTooManyRequests, "catalog read rate limit exceeded; retry shortly")
				return
			}
			q := r.URL.Query()
			tier := -1
			if ts := q.Get("tier"); ts != "" {
				if v, err := strconv.Atoi(ts); err == nil {
					tier = v
				}
			}
			limit := 100
			if ls := q.Get("limit"); ls != "" {
				if v, err := strconv.Atoi(ls); err == nil && v > 0 && v <= 500 {
					limit = v
				}
			}
			const maxQueryPagination = 1_000_000
			offset := 0
			if osStr := q.Get("offset"); osStr != "" {
				if v, err := strconv.Atoi(osStr); err == nil && v >= 0 {
					if v > maxQueryPagination {
						v = maxQueryPagination
					}
					offset = v
				}
			} else if ps := q.Get("page"); ps != "" {
				if v, err := strconv.Atoi(ps); err == nil && v >= 1 {
					if v > maxQueryPagination {
						v = maxQueryPagination
					}
					offset = (v - 1) * limit
				}
			}
			status := q.Get("status")
			if status == "" && (q.Get("verified") == "true" || q.Get("verified") == "1") {
				status = "verified"
			}
			var minBytes, maxBytes int64
			switch strings.ToLower(strings.TrimSpace(q.Get("size"))) {
			case "lt10g":
				maxBytes = 10_000_000_000
			case "10g-50g":
				minBytes = 10_000_000_000
				maxBytes = 50_000_000_000
			case "50g-250g":
				minBytes = 50_000_000_000
				maxBytes = 250_000_000_000
			case "gt250g":
				minBytes = 250_000_000_000
			}
			if v, err := strconv.ParseInt(q.Get("min_bytes"), 10, 64); err == nil && v > 0 {
				minBytes = v
			}
			if v, err := strconv.ParseInt(q.Get("max_bytes"), 10, 64); err == nil && v > 0 {
				maxBytes = v
			}
			slim := q.Get("slim") == "1" || strings.EqualFold(q.Get("slim"), "true")
			includeSlices := q.Get("include_slices") == "1" || strings.EqualFold(q.Get("include_slices"), "true")
			officialOnly := q.Get("official") == "1" || strings.EqualFold(q.Get("official"), "true")
			dedupe := q.Get("dedupe") == "1" || strings.EqualFold(q.Get("dedupe"), "true")
			pageRes := store.SearchPaginated(catalog.QueryFilters{
				Query:         q.Get("q"),
				RepoType:      q.Get("type"),
				Status:        status,
				Health:        q.Get("health"),
				Tier:          tier,
				License:       q.Get("license"),
				Tag:           q.Get("tag"),
				Org:           q.Get("org"),
				Format:        q.Get("format"),
				MinBytes:      minBytes,
				MaxBytes:      maxBytes,
				OfficialOnly:  officialOnly,
				DedupeRepos:   dedupe,
				Slim:          slim,
				IncludeSlices: includeSlices,
				SortBy:        q.Get("sort"),
				Limit:         limit,
				Offset:        offset,
			})
			w.Header().Set("Cache-Control", "public, max-age=10")
			writeJSON(w, http.StatusOK, pageRes)

		case http.MethodPost:
			if cfg.readOnly {
				writeError(w, http.StatusForbidden, "gateway is running in read-only mirror mode")
				return
			}
			if !pubLimiter.allow(clientIP(r, cfg)) {
				writeError(w, http.StatusTooManyRequests, "rate limit exceeded for publishing")
				return
			}
			// Fast pre-decode auth rejection whenever write auth is configured (prevents 25 MiB pre-auth
			// JSON DoS and blocks unauthenticated replay of public witnessed manifests before parsing).
			if (cfg.publishToken != "" || len(cfg.trustedWitnesses) > 0) && !checkBearerToken(r, cfg.publishToken) {
				writeError(w, http.StatusForbidden, "publish requires valid Bearer publish token")
				return
			}
			var req struct {
				Manifest      manifest.Manifest `json:"manifest"`
				TorrentBase64 string            `json:"torrent_base64"`
				DHTRecord     *dhtkeep.Record   `json:"dht_record,omitempty"`
			}
			if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 25<<20)).Decode(&req); err != nil {
				writeError(w, http.StatusBadRequest, "invalid JSON payload: "+err.Error())
				return
			}
			if len(req.Manifest.Attestations) > manifest.MaxAttestations {
				writeError(w, http.StatusBadRequest, fmt.Sprintf("manifest exceeds maximum %d attestations", manifest.MaxAttestations))
				return
			}
			if req.Manifest.HasInvalidAttestation() {
				writeError(w, http.StatusBadRequest, "manifest contains an invalid, tampered, or non-canonical/small-order Ed25519 attestation")
				return
			}
			if !authorizePublish(r, &req.Manifest, cfg) {
				writeError(w, http.StatusForbidden, "publish requires valid Bearer publish token and trusted Ed25519 witness signature")
				return
			}
			if req.DHTRecord != nil {
				payload, _, derr := req.DHTRecord.VerifyForRepo(req.Manifest.RepoType, req.Manifest.RepoID, req.Manifest.Subset, cfg.trustedWitnesses)
				if derr != nil || !strings.EqualFold(payload.InfoHashV2, req.Manifest.InfoHashV2) {
					writeError(w, http.StatusBadRequest, "invalid or mismatched BEP-44 dht_record")
					return
				}
			}
			var tBytes []byte
			if req.TorrentBase64 != "" {
				var err error
				tBytes, err = base64.StdEncoding.DecodeString(req.TorrentBase64)
				if err != nil {
					writeError(w, http.StatusBadRequest, "invalid torrent_base64: "+err.Error())
					return
				}
			}
			entry, err := store.UpsertManifest(req.Manifest, tBytes)
			if err != nil {
				writeError(w, http.StatusBadRequest, err.Error())
				return
			}
			if req.DHTRecord != nil {
				if derr := store.UpsertDHTRecord(entry.Manifest.RepoType, entry.Manifest.RepoID, entry.Manifest.Subset, req.DHTRecord, cfg.trustedWitnesses); derr != nil {
					writeError(w, http.StatusBadRequest, derr.Error())
					return
				}
				if updated, ok := store.GetSubset(entry.Manifest.RepoType, entry.Manifest.RepoID, entry.Manifest.Subset); ok {
					entry = updated
				}
			}
			if entry != nil {
				wave2Svc.NotifyArchiveVerified(*entry)
			}
			writeJSON(w, http.StatusCreated, entry)

		default:
			writeError(w, http.StatusMethodNotAllowed, "method not allowed")
		}
	})

	// Authenticated endpoint to attach or refresh pre-signed BEP-44 DHT envelopes on existing verified repos.
	// Accepts either a single record ({repo_type, repo_id, subset, dht_record}) or a batch ({records: [...]}) up to 100 items.
	mux.HandleFunc("/api/v1/dht/records", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			writeError(w, http.StatusMethodNotAllowed, "POST required")
			return
		}
		if cfg.readOnly {
			writeError(w, http.StatusForbidden, "gateway is running in read-only mirror mode")
			return
		}
		if !pubLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "rate limit exceeded")
			return
		}
		if (cfg.publishToken != "" || len(cfg.trustedWitnesses) > 0) && !checkBearerToken(r, cfg.publishToken) {
			writeError(w, http.StatusForbidden, "dht record publish requires valid Bearer publish token")
			return
		}
		var req struct {
			RepoType  string                    `json:"repo_type"`
			RepoID    string                    `json:"repo_id"`
			Subset    string                    `json:"subset,omitempty"`
			DHTRecord *dhtkeep.Record           `json:"dht_record"`
			Records   []catalog.DHTRecordUpdate `json:"records,omitempty"`
		}
		if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 2<<20)).Decode(&req); err != nil {
			writeError(w, http.StatusBadRequest, "invalid JSON payload")
			return
		}
		if len(req.Records) > 0 {
			if len(req.Records) > 100 {
				writeError(w, http.StatusBadRequest, "batch exceeds maximum 100 dht records per request")
				return
			}
			applied, errs := store.UpsertDHTRecordsBatch(req.Records, cfg.trustedWitnesses)
			if applied == 0 && len(errs) > 0 {
				writeError(w, http.StatusBadRequest, errs[0])
				return
			}
			writeJSON(w, http.StatusOK, map[string]any{
				"status":  "ok",
				"applied": applied,
				"errors":  errs,
			})
			return
		}
		if err := store.UpsertDHTRecord(req.RepoType, req.RepoID, req.Subset, req.DHTRecord, cfg.trustedWitnesses); err != nil {
			writeError(w, http.StatusBadRequest, err.Error())
			return
		}
		writeJSON(w, http.StatusOK, map[string]any{"status": "ok", "applied": 1})
	})

	mux.HandleFunc("/api/v1/repos/", func(w http.ResponseWriter, r *http.Request) {
		rest := strings.TrimPrefix(r.URL.Path, "/api/v1/repos/")
		parts := strings.SplitN(rest, "/", 2)
		if len(parts) != 2 || parts[1] == "" {
			writeError(w, http.StatusBadRequest, "expected /api/v1/repos/{model|dataset}/{org/repo}")
			return
		}
		repoType, repoID := parts[0], parts[1]
		subset := strings.TrimSpace(r.URL.Query().Get("subset"))
		fallbackFirst := r.URL.Query().Get("default_subset") == "1" || strings.EqualFold(r.URL.Query().Get("default_subset"), "true")
		detailRateChecked := false

		// Direct per-repo torrent download alias used by RSS/Torznab <enclosure> URLs:
		//   GET /api/v1/repos/{model|dataset}/{org}/{repo}/torrent[?subset=...]
		//   GET /api/v1/repos/{model|dataset}/{repo}/torrent[?subset=...] (1-segment HF repos like gpt2)
		isTorrentReq := false
		var torrentRepoID string
		if strings.HasSuffix(repoID, "/torrent") && (r.Method == http.MethodGet || r.Method == http.MethodHead) {
			cand := strings.TrimSuffix(repoID, "/torrent")
			slashCount := strings.Count(cand, "/")
			if slashCount == 1 {
				treatAsTorrent := true
				if strings.HasSuffix(cand, "/revisions") {
					if !repoDetailLimiter.allow(clientIP(r, cfg)) {
						writeError(w, http.StatusTooManyRequests, "repo lookup rate limit exceeded; retry shortly")
						return
					}
					detailRateChecked = true
					treatAsTorrent = store.HasRepo(repoType, cand, subset, false)
				}
				if treatAsTorrent {
					if !torrentLimiter.allow(clientIP(r, cfg)) {
						writeError(w, http.StatusTooManyRequests, "torrent download rate limit exceeded")
						return
					}
					isTorrentReq = true
					torrentRepoID = cand
				}
			} else if slashCount == 0 && cand != "" {
				if !repoDetailLimiter.allow(clientIP(r, cfg)) {
					writeError(w, http.StatusTooManyRequests, "repo lookup rate limit exceeded; retry shortly")
					return
				}
				detailRateChecked = true
				if !store.HasRepo(repoType, repoID, subset, fallbackFirst) {
					if !torrentLimiter.allow(clientIP(r, cfg)) {
						writeError(w, http.StatusTooManyRequests, "torrent download rate limit exceeded")
						return
					}
					isTorrentReq = true
					torrentRepoID = cand
				}
			}
		}
		if isTorrentReq {
			entry, ok := store.GetSubset(repoType, torrentRepoID, subset)
			if !ok || !entry.HasTorrentBlob {
				writeError(w, http.StatusNotFound, "verified torrent not found for this repository")
				return
			}
			hash := strings.ToLower(strings.TrimSpace(entry.Manifest.InfoHashV2))
			data, err := store.ReadTorrentBytes(hash)
			if err != nil {
				writeError(w, http.StatusNotFound, "torrent blob not yet uploaded for this infohash")
				return
			}
			etag := fmt.Sprintf(`"%s"`, hash)
			w.Header().Set("Content-Type", "application/x-bittorrent")
			w.Header().Set("Content-Disposition", fmt.Sprintf(`attachment; filename="%s.torrent"`, hash))
			w.Header().Set("Cache-Control", "public, max-age=86400")
			w.Header().Set("ETag", etag)
			if inm := strings.TrimSpace(r.Header.Get("If-None-Match")); inm != "" && etagMatches(inm, etag) {
				w.WriteHeader(http.StatusNotModified)
				return
			}
			w.Header().Set("Content-Length", strconv.Itoa(len(data)))
			w.WriteHeader(http.StatusOK)
			if r.Method != http.MethodHead {
				_, _ = w.Write(data)
			}
			return
		}

		// Format & Quantization Switcher endpoint:
		//   GET /api/v1/repos/{model|dataset}/{org}/{repo}/variants
		//   GET /api/v1/repos/{model|dataset}/{repo}/variants (1-segment HF repos like gpt2)
		isVariantsReq := false
		var variantsRepoID string
		if strings.HasSuffix(repoID, "/variants") && (r.Method == http.MethodGet || r.Method == http.MethodHead) {
			cand := strings.TrimSuffix(repoID, "/variants")
			slashCount := strings.Count(cand, "/")
			if slashCount == 1 || (slashCount == 0 && cand != "") {
				if !detailRateChecked {
					if !repoDetailLimiter.allow(clientIP(r, cfg)) {
						writeError(w, http.StatusTooManyRequests, "repo lookup rate limit exceeded; retry shortly")
						return
					}
					detailRateChecked = true
				}
				if slashCount == 1 {
					if !strings.HasSuffix(cand, "/revisions") || store.HasRepo(repoType, cand, subset, true) {
						isVariantsReq = true
						variantsRepoID = cand
					}
				} else if !store.HasRepo(repoType, repoID, subset, fallbackFirst) {
					isVariantsReq = true
					variantsRepoID = cand
				}
			}
		}
		if isVariantsReq {
			entry, _, ok := store.GetSubsetWithSubsets(repoType, variantsRepoID, subset, true)
			if !ok {
				writeError(w, http.StatusNotFound, "repository not found in OpenFace catalog")
				return
			}
			variants := store.RelatedVariants(entry.Manifest.RepoType, entry.Manifest.RepoID)
			if variants == nil {
				variants = []catalog.VariantSummary{}
			}
			w.Header().Set("Cache-Control", "public, max-age=30")
			if r.Method == http.MethodHead {
				w.Header().Set("Content-Type", "application/json; charset=utf-8")
				w.WriteHeader(http.StatusOK)
				return
			}
			writeJSON(w, http.StatusOK, map[string]any{
				"repo_id":   entry.Manifest.RepoID,
				"repo_type": entry.Manifest.RepoType,
				"format":    catalog.DetectArchiveFormat(entry),
				"family":    catalog.NormalizeModelFamily(entry),
				"count":     len(variants),
				"variants":  variants,
				"items":     variants,
			})
			return
		}

		// Immutable Revision History & Lookup endpoints:
		//   GET /api/v1/repos/{model|dataset}/{org}/{repo}/revisions[?subset=...]
		//   GET /api/v1/repos/{model|dataset}/{repo}/revisions[?subset=...] (1-segment HF repos like gpt2)
		//   GET /api/v1/repos/{model|dataset}/{org}/{repo}/revisions/{rev}[?subset=...]
		//   GET /api/v1/repos/{model|dataset}/{repo}/revisions/{rev}[?subset=...]
		revRouteKind, revRepoID, revParam := parseRepoRevisionsPath(repoID)
		if revRouteKind == "list_maybe_1seg" {
			if !detailRateChecked {
				if !repoDetailLimiter.allow(clientIP(r, cfg)) {
					writeError(w, http.StatusTooManyRequests, "repo lookup rate limit exceeded; retry shortly")
					return
				}
				detailRateChecked = true
			}
			if !store.HasRepo(repoType, repoID, subset, fallbackFirst) {
				revRouteKind = "list"
			} else {
				revRouteKind = ""
			}
		} else if revRouteKind == "list_or_get_revisions" {
			if !detailRateChecked {
				if !repoDetailLimiter.allow(clientIP(r, cfg)) {
					writeError(w, http.StatusTooManyRequests, "repo lookup rate limit exceeded; retry shortly")
					return
				}
				detailRateChecked = true
			}
			// Disambiguate "{org}/revisions/revisions": if "{org}/revisions" is a stored 2-segment repo,
			// list its revisions; otherwise treat as 1-segment "{org}" requesting revision "revisions".
			if store.HasRepo(repoType, revRepoID, subset, fallbackFirst) {
				revRouteKind = "list"
			} else {
				revRouteKind = "get"
				revRepoID = strings.SplitN(revRepoID, "/", 2)[0]
				revParam = "revisions"
			}
		}
		if revRouteKind == "list" {
			if r.Method != http.MethodGet && r.Method != http.MethodHead {
				writeError(w, http.StatusMethodNotAllowed, "method not allowed")
				return
			}
			if !detailRateChecked && !repoDetailLimiter.allow(clientIP(r, cfg)) {
				writeError(w, http.StatusTooManyRequests, "repo lookup rate limit exceeded; retry shortly")
				return
			}
			revs, drift, ok := store.ListRevisions(repoType, revRepoID, subset)
			if !ok {
				writeError(w, http.StatusNotFound, "repository not found in OpenFace catalog")
				return
			}
			if revs == nil {
				revs = []catalog.RevisionSummary{}
			}
			canonicalType := strings.ToLower(strings.TrimSpace(repoType))
			if canonicalType == "" {
				canonicalType = "model"
			}
			canonicalRepo := strings.Trim(strings.TrimSpace(revRepoID), "/")
			canonicalSubset := strings.TrimSpace(subset)
			currentRev := ""
			if len(revs) > 0 {
				currentRev = revs[0].Revision
			}
			w.Header().Set("Cache-Control", "public, max-age=15")
			if r.Method == http.MethodHead {
				w.Header().Set("Content-Type", "application/json; charset=utf-8")
				w.WriteHeader(http.StatusOK)
				return
			}
			writeJSON(w, http.StatusOK, map[string]any{
				"repo_type":        canonicalType,
				"repo_id":          canonicalRepo,
				"subset":           canonicalSubset,
				"current_revision": currentRev,
				"revision_count":   len(revs),
				"revisions":        revs,
				"drift":            drift,
			})
			return
		}
		if revRouteKind == "get" {
			if r.Method != http.MethodGet && r.Method != http.MethodHead {
				writeError(w, http.StatusMethodNotAllowed, "method not allowed")
				return
			}
			if !detailRateChecked && !repoDetailLimiter.allow(clientIP(r, cfg)) {
				writeError(w, http.StatusTooManyRequests, "repo lookup rate limit exceeded; retry shortly")
				return
			}
			if !isValidRevisionParam(revParam) {
				writeError(w, http.StatusBadRequest, "invalid revision identifier")
				return
			}
			entry, ok := store.GetRevision(repoType, revRepoID, subset, revParam)
			if !ok {
				revs, _, repoExists := store.ListRevisions(repoType, revRepoID, subset)
				if !repoExists {
					writeError(w, http.StatusNotFound, "repository not found in OpenFace catalog")
					return
				}
				want := strings.ToLower(strings.TrimSpace(revParam))
				if len(want) >= 7 && isHexLower(want) {
					matches := 0
					for _, rs := range revs {
						rRev := strings.ToLower(strings.TrimSpace(rs.Revision))
						rIH := strings.ToLower(strings.TrimSpace(rs.InfoHashV2))
						if (rRev != "" && strings.HasPrefix(rRev, want)) || (rIH != "" && strings.HasPrefix(rIH, want)) {
							matches++
						}
					}
					if matches > 1 {
						writeError(w, http.StatusConflict, "revision prefix is ambiguous; specify a longer commit SHA or full infohash_v2")
						return
					}
				}
				writeError(w, http.StatusNotFound, "revision not found in OpenFace catalog")
				return
			}
			if r.Method == http.MethodHead {
				w.Header().Set("Content-Type", "application/json; charset=utf-8")
				w.WriteHeader(http.StatusOK)
				return
			}
			writeJSON(w, http.StatusOK, entry)
			return
		}

		switch r.Method {
		case http.MethodGet:
			if !detailRateChecked && !repoDetailLimiter.allow(clientIP(r, cfg)) {
				writeError(w, http.StatusTooManyRequests, "repo lookup rate limit exceeded; retry shortly")
				return
			}
			entry, _, ok := store.GetSubsetWithSubsets(repoType, repoID, subset, fallbackFirst)
			if !ok {
				writeError(w, http.StatusNotFound, "repository not found in OpenFace catalog")
				return
			}
			if variants := store.RelatedVariants(entry.Manifest.RepoType, entry.Manifest.RepoID); len(variants) > 0 {
				entry.Variants = variants
			}
			writeJSON(w, http.StatusOK, entry)

		case http.MethodPatch:
			if cfg.readOnly {
				writeError(w, http.StatusForbidden, "gateway is running in read-only mirror mode")
				return
			}
			if !pubLimiter.allow(clientIP(r, cfg)) {
				writeError(w, http.StatusTooManyRequests, "admin rate limit exceeded")
				return
			}
			// Fail closed: PATCH requires a configured OPENFACE_ADMIN_TOKEN.
			if !checkAdminToken(r, cfg) {
				writeError(w, http.StatusForbidden, "PATCH requires valid Bearer admin token")
				return
			}
			var req struct {
				Tier    *int    `json:"tier"`
				Summary *string `json:"summary"`
			}
			if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 32<<10)).Decode(&req); err != nil {
				writeError(w, http.StatusBadRequest, "invalid JSON payload")
				return
			}
			if req.Tier == nil && req.Summary == nil {
				writeError(w, http.StatusBadRequest, "provide at least one of tier or summary")
				return
			}
			entry, err := store.UpdateMetadata(repoType, repoID, subset, req.Tier, req.Summary)
			if err != nil {
				writeError(w, http.StatusBadRequest, err.Error())
				return
			}
			if entry == nil {
				writeError(w, http.StatusNotFound, "repository not found in OpenFace catalog")
				return
			}
			writeJSON(w, http.StatusOK, entry)

		case http.MethodDelete:
			if cfg.readOnly {
				writeError(w, http.StatusForbidden, "gateway is running in read-only mirror mode")
				return
			}
			if !pubLimiter.allow(clientIP(r, cfg)) {
				writeError(w, http.StatusTooManyRequests, "admin rate limit exceeded")
				return
			}
			// Fail closed: DELETE requires a configured OPENFACE_ADMIN_TOKEN.
			if !checkAdminToken(r, cfg) {
				writeError(w, http.StatusForbidden, "DELETE requires valid Bearer admin token")
				return
			}
			deleted, err := store.Delete(repoType, repoID, subset)
			if err != nil {
				writeError(w, http.StatusInternalServerError, err.Error())
				return
			}
			if !deleted {
				writeError(w, http.StatusNotFound, "repository not found in OpenFace catalog")
				return
			}
			writeJSON(w, http.StatusOK, map[string]any{
				"status":    "delisted",
				"repo_type": repoType,
				"repo_id":   repoID,
				"subset":    subset,
				"note":      "Removed from this gateway's editorial index and WebSeed redirector only; independent P2P swarms and volunteer disks are unaffected.",
			})

		default:
			writeError(w, http.StatusMethodNotAllowed, "method not allowed")
		}
	})

	// Admin-only lossless revision rollback/promotion endpoint:
	//   POST /api/v1/admin/repos/{model|dataset}/{org}/{repo}/promote-revision
	//   POST /api/v1/admin/repos/{model|dataset}/{repo}/promote-revision (1-segment repos like gpt2)
	mux.HandleFunc("/api/v1/admin/repos/", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			writeError(w, http.StatusMethodNotAllowed, "POST required")
			return
		}
		if cfg.readOnly {
			writeError(w, http.StatusForbidden, "gateway is running in read-only mirror mode")
			return
		}
		if !pubLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "admin rate limit exceeded")
			return
		}
		// Fail closed: admin revision promotion requires a configured OPENFACE_ADMIN_TOKEN.
		if !checkAdminToken(r, cfg) {
			writeError(w, http.StatusForbidden, "promote-revision requires valid Bearer admin token")
			return
		}
		rest := strings.TrimPrefix(r.URL.Path, "/api/v1/admin/repos/")
		if !strings.HasSuffix(rest, "/promote-revision") {
			writeError(w, http.StatusNotFound, "expected /api/v1/admin/repos/{model|dataset}/{repo_id}/promote-revision")
			return
		}
		repoPart := strings.TrimSuffix(rest, "/promote-revision")
		parts := strings.Split(repoPart, "/")
		if len(parts) != 2 && len(parts) != 3 {
			writeError(w, http.StatusBadRequest, "expected /api/v1/admin/repos/{model|dataset}/{org/repo}/promote-revision")
			return
		}
		repoType := strings.ToLower(strings.TrimSpace(parts[0]))
		if repoType != "model" && repoType != "dataset" {
			writeError(w, http.StatusBadRequest, "invalid repo type (expected model or dataset)")
			return
		}
		var repoID string
		if len(parts) == 2 {
			if !isStrictRepoSegment(parts[1]) {
				writeError(w, http.StatusBadRequest, "invalid repository identifier")
				return
			}
			repoID = parts[1]
		} else {
			if !isStrictRepoSegment(parts[1]) || !isStrictRepoSegment(parts[2]) {
				writeError(w, http.StatusBadRequest, "invalid repository identifier")
				return
			}
			repoID = parts[1] + "/" + parts[2]
		}

		var req struct {
			Revision string `json:"revision"`
			Subset   string `json:"subset,omitempty"`
		}
		if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 4<<10)).Decode(&req); err != nil {
			writeError(w, http.StatusBadRequest, "invalid JSON payload")
			return
		}
		req.Revision = strings.TrimSpace(req.Revision)
		req.Subset = strings.TrimSpace(req.Subset)
		if req.Subset == "" {
			req.Subset = strings.TrimSpace(r.URL.Query().Get("subset"))
		}
		if !isValidRevisionParam(req.Revision) {
			writeError(w, http.StatusBadRequest, "invalid or missing revision")
			return
		}

		promoteTarget := req.Revision
		if len(cfg.trustedWitnesses) > 0 {
			target, ok := store.GetRevision(repoType, repoID, req.Subset, req.Revision)
			if !ok || target == nil {
				if revs, _, exists := store.ListRevisions(repoType, repoID, req.Subset); exists {
					want := strings.ToLower(strings.TrimSpace(req.Revision))
					if len(want) >= 7 && isHexLower(want) {
						matches := 0
						for _, rs := range revs {
							rRev := strings.ToLower(strings.TrimSpace(rs.Revision))
							rIH := strings.ToLower(strings.TrimSpace(rs.InfoHashV2))
							if (rRev != "" && strings.HasPrefix(rRev, want)) || (rIH != "" && strings.HasPrefix(rIH, want)) {
								matches++
							}
						}
						if matches > 1 {
							writeError(w, http.StatusConflict, catalog.ErrRevisionAmbiguous.Error())
							return
						}
					}
				}
				writeError(w, http.StatusNotFound, catalog.ErrRevisionNotFound.Error())
				return
			}
			// Anti-shadowing: when trustedWitnesses is configured, require a valid trusted
			// witness signature rather than failing if an unrelated untrusted attestation sits
			// alongside a valid trusted attestation.
			if _, trusted := target.Manifest.VerifyTrustedWitness(cfg.trustedWitnesses); !trusted {
				writeError(w, http.StatusForbidden, "target revision lacks a trusted Ed25519 witness signature")
				return
			}
			if ih := strings.TrimSpace(target.Manifest.InfoHashV2); ih != "" {
				promoteTarget = ih
			}
		}

		entry, err := store.PromoteRevision(repoType, repoID, req.Subset, promoteTarget)
		if err != nil {
			switch {
			case errors.Is(err, catalog.ErrRevisionNotFound):
				writeError(w, http.StatusNotFound, err.Error())
			case errors.Is(err, catalog.ErrRevisionAmbiguous):
				writeError(w, http.StatusConflict, err.Error())
			default:
				writeError(w, http.StatusInternalServerError, err.Error())
			}
			return
		}
		writeJSON(w, http.StatusOK, entry)
	})

	mux.HandleFunc("/api/v1/torrents/", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet && r.Method != http.MethodHead {
			writeError(w, http.StatusMethodNotAllowed, "method not allowed")
			return
		}
		if !torrentLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "torrent download rate limit exceeded")
			return
		}
		name := strings.TrimPrefix(r.URL.Path, "/api/v1/torrents/")
		hash := strings.ToLower(strings.TrimSuffix(name, ".torrent"))
		if !isHex64(hash) {
			writeError(w, http.StatusBadRequest, "invalid infohash_v2 (expected 64 lowercase hex characters)")
			return
		}
		data, err := store.ReadTorrentBytes(hash)
		if err != nil {
			writeError(w, http.StatusNotFound, "torrent blob not yet uploaded for this infohash")
			return
		}
		etag := fmt.Sprintf(`"%s"`, hash)
		w.Header().Set("Content-Type", "application/x-bittorrent")
		w.Header().Set("Content-Disposition", fmt.Sprintf(`attachment; filename="%s.torrent"`, hash))
		w.Header().Set("Cache-Control", "public, max-age=86400, immutable")
		w.Header().Set("ETag", etag)
		if inm := strings.TrimSpace(r.Header.Get("If-None-Match")); inm != "" && etagMatches(inm, etag) {
			w.WriteHeader(http.StatusNotModified)
			return
		}
		w.Header().Set("Content-Length", strconv.Itoa(len(data)))
		w.WriteHeader(http.StatusOK)
		if r.Method != http.MethodHead {
			_, _ = w.Write(data)
		}
	})

	endangeredSvc := newEndangeredService(store, endangeredLimiter, cfg)
	mux.HandleFunc("/api/v1/swarm/endangered", endangeredSvc.handleEndangered)

	mux.HandleFunc("/api/v1/swarm/heartbeat", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			writeError(w, http.StatusMethodNotAllowed, "POST required")
			return
		}
		srcIP := clientIP(r, cfg)
		if !hbLimiter.allow(srcIP) {
			writeError(w, http.StatusTooManyRequests, "heartbeat rate limit exceeded")
			return
		}
		var req struct {
			PeerID            string                `json:"peer_id"`
			Region            string                `json:"region"`
			InfoHashes        []string              `json:"infohashes"`
			Slices            []catalog.SliceReport `json:"slices,omitempty"`
			SyncingInfoHashes []string              `json:"syncing_infohashes,omitempty"`
		}
		if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<20)).Decode(&req); err != nil {
			writeError(w, http.StatusBadRequest, "invalid heartbeat payload")
			return
		}
		updated := store.RecordHeartbeatV3(req.PeerID, req.Region, srcIP, req.InfoHashes, req.Slices, req.SyncingInfoHashes)
		allHashes := make([]string, 0, len(req.InfoHashes)+len(req.SyncingInfoHashes)+len(req.Slices))
		allHashes = append(allHashes, req.InfoHashes...)
		allHashes = append(allHashes, req.SyncingInfoHashes...)
		for _, sl := range req.Slices {
			if sl.InfoHash != "" {
				allHashes = append(allHashes, sl.InfoHash)
			}
		}
		heldMeta := store.LookupHeldMeta(allHashes)
		respPayload := map[string]any{
			"status":          "recorded",
			"peer_id":         req.PeerID,
			"matched_entries": updated,
		}
		if len(heldMeta) > 0 {
			respPayload["held_meta"] = heldMeta
		}
		writeJSON(w, http.StatusOK, respPayload)
	})

	mux.HandleFunc("/api/v1/archive/jobs/claim", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			writeError(w, http.StatusMethodNotAllowed, "POST required")
			return
		}
		if cfg.readOnly {
			writeError(w, http.StatusForbidden, "gateway is running in read-only mirror mode")
			return
		}
		if !pubLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "worker rate limit exceeded")
			return
		}
		if !authorizeWorker(r, cfg) {
			writeError(w, http.StatusForbidden, "worker claim requires valid Bearer publish token")
			return
		}
		var req struct {
			WorkerID string `json:"worker_id"`
		}
		_ = json.NewDecoder(http.MaxBytesReader(w, r.Body, 16<<10)).Decode(&req)
		req.WorkerID = strings.TrimSpace(req.WorkerID)
		if len(req.WorkerID) > 64 {
			req.WorkerID = req.WorkerID[:64]
		}
		if req.WorkerID == "" {
			req.WorkerID = "anonymous-worker"
		}
		job, ok := store.ClaimNextArchiveJob(req.WorkerID)
		if !ok {
			w.WriteHeader(http.StatusNoContent)
			return
		}
		writeJSON(w, http.StatusOK, job)
	})

	mux.HandleFunc("/api/v1/archive/jobs/", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			writeError(w, http.StatusMethodNotAllowed, "POST required")
			return
		}
		if cfg.readOnly {
			writeError(w, http.StatusForbidden, "gateway is running in read-only mirror mode")
			return
		}
		if !pubLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "worker rate limit exceeded")
			return
		}
		if !authorizeWorker(r, cfg) {
			writeError(w, http.StatusForbidden, "worker completion requires valid Bearer publish token")
			return
		}
		rest := strings.TrimPrefix(r.URL.Path, "/api/v1/archive/jobs/")
		if !strings.HasSuffix(rest, "/complete") {
			writeError(w, http.StatusNotFound, "expected /api/v1/archive/jobs/{id}/complete")
			return
		}
		jobID := strings.TrimSuffix(rest, "/complete")
		var req struct {
			WorkerID string `json:"worker_id,omitempty"`
			Status   string `json:"status"`
			Error    string `json:"error"`
		}
		if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 32<<10)).Decode(&req); err != nil {
			writeError(w, http.StatusBadRequest, "invalid JSON")
			return
		}
		job, err := store.CompleteArchiveJobForWorker(jobID, req.WorkerID, req.Status, req.Error)
		if err != nil {
			switch {
			case errors.Is(err, catalog.ErrArchiveJobOwnership):
				writeError(w, http.StatusForbidden, err.Error())
			case errors.Is(err, catalog.ErrArchiveJobNotIndexing):
				writeError(w, http.StatusConflict, err.Error())
			case errors.Is(err, catalog.ErrArchiveJobNotFound):
				writeError(w, http.StatusNotFound, err.Error())
			default:
				writeError(w, http.StatusInternalServerError, err.Error())
			}
			return
		}
		writeJSON(w, http.StatusOK, job)
	})

	mux.HandleFunc("/api/v1/archive/jobs", func(w http.ResponseWriter, r *http.Request) {
		switch r.Method {
		case http.MethodGet:
			if !jobsReadLimiter.allow(clientIP(r, cfg)) {
				writeError(w, http.StatusTooManyRequests, "archive jobs read rate limit exceeded; retry shortly")
				return
			}
			jobs := store.ListArchiveJobs(50)
			writeJSON(w, http.StatusOK, map[string]any{
				"count": len(jobs),
				"items": jobs,
			})
		case http.MethodPost:
			if cfg.readOnly {
				writeError(w, http.StatusForbidden, "archive submissions are disabled on read-only mirrors")
				return
			}
			srcIP := clientIP(r, cfg)
			if !jobsLimiter.allow(srcIP) {
				writeError(w, http.StatusTooManyRequests, "archive submission rate limit exceeded; please retry in a minute")
				return
			}
			var req struct {
				RepoURL     string `json:"repo_url"`
				RepoID      string `json:"repo_id"`
				RepoType    string `json:"repo_type"`
				Revision    string `json:"revision"`
				SubmittedBy string `json:"submitted_by"`
			}
			if err := json.NewDecoder(http.MaxBytesReader(w, r.Body, 64<<10)).Decode(&req); err != nil {
				writeError(w, http.StatusBadRequest, "invalid JSON")
				return
			}
			repoType, repoID := normalizeHFInput(req.RepoType, req.RepoID, req.RepoURL)
			job, err := store.SubmitArchiveJobFromSource(repoType, repoID, req.Revision, req.SubmittedBy, srcIP)
			if err != nil {
				writeError(w, http.StatusBadRequest, err.Error())
				return
			}
			writeJSON(w, http.StatusCreated, job)
		default:
			writeError(w, http.StatusMethodNotAllowed, "method not allowed")
		}
	})

	mux.HandleFunc("/api/v1/snapshot/catalog.jsonl", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet && r.Method != http.MethodHead {
			writeError(w, http.StatusMethodNotAllowed, "method not allowed")
			return
		}
		if !snapshotLimiter.allow(clientIP(r, cfg)) {
			writeError(w, http.StatusTooManyRequests, "snapshot export rate limit exceeded; retry shortly")
			return
		}
		slim := isTruthyQuery(r.URL.Query().Get("slim"))
		raw, gz, etag, err := store.ExportSnapshotJSONLEncoded(slim)
		if err != nil {
			writeError(w, http.StatusInternalServerError, err.Error())
			return
		}
		filename := "openface-catalog-snapshot.jsonl"
		if slim {
			filename = "openface-catalog-snapshot-slim.jsonl"
		}
		w.Header().Set("Content-Type", "application/x-ndjson; charset=utf-8")
		w.Header().Set("Content-Disposition", fmt.Sprintf(`attachment; filename="%s"`, filename))
		w.Header().Set("Cache-Control", "public, max-age=60")
		w.Header().Set("ETag", etag)
		w.Header().Set("Vary", "Accept-Encoding")
		if inm := strings.TrimSpace(r.Header.Get("If-None-Match")); inm != "" && etagMatches(inm, etag) {
			w.WriteHeader(http.StatusNotModified)
			return
		}
		if acceptsGzip(r.Header.Get("Accept-Encoding")) && len(gz) > 0 {
			w.Header().Set("Content-Encoding", "gzip")
			w.Header().Set("Content-Length", strconv.Itoa(len(gz)))
			w.WriteHeader(http.StatusOK)
			if r.Method != http.MethodHead {
				_, _ = w.Write(gz)
			}
			return
		}
		w.Header().Set("Content-Length", strconv.Itoa(len(raw)))
		w.WriteHeader(http.StatusOK)
		if r.Method != http.MethodHead {
			_, _ = w.Write(raw)
		}
	})

	previewSvc := newPreviewService(store, cfg)
	mux.Handle("/api/v1/preview/", previewSvc)

	feedSvc := newFeedService(store, cfg)
	mux.HandleFunc("/api/v1/rss", feedSvc.handleRSS)
	mux.HandleFunc("/api/v1/feed.xml", feedSvc.handleRSS)
	mux.HandleFunc("/feed.xml", feedSvc.handleRSS)
	mux.HandleFunc("/api/v1/feed.json", feedSvc.handleJSONFeed)
	mux.HandleFunc("/feed.json", feedSvc.handleJSONFeed)
	mux.HandleFunc("/api/v1/torznab", feedSvc.handleTorznab)

	badgeSvc := newBadgeService(store, cfg)
	mux.HandleFunc("/api/v1/badge/", badgeSvc.handleBadge)

	nostrSvc := newNostrService(cfg, pubLimiter)
	mux.HandleFunc("/.well-known/nostr.json", nostrSvc.handleWellKnownNostr)
	mux.HandleFunc("/api/v1/nostr/events", nostrSvc.handleEvents)

	mux.HandleFunc("/.well-known/webfinger", wave2Svc.handleWebFinger)
	mux.HandleFunc("/ap/actor", wave2Svc.handleActivityPubActor)
	mux.HandleFunc("/ap/outbox", wave2Svc.handleActivityPubOutbox)
	mux.HandleFunc("/ap/inbox", wave2Svc.handleActivityPubInbox)
	mux.HandleFunc("/.well-known/did.json", wave2Svc.handleWellKnownDID)
	mux.HandleFunc("/api/v1/dht/catalog", wave2Svc.handleDHTCatalog)
	mux.HandleFunc("/api/v1/snapshot/catalog.torrent", wave2Svc.handleCatalogSnapshotTorrent)
	mux.HandleFunc("/api/v1/snapshot/openface-catalog-snapshot/catalog.jsonl.gz", wave2Svc.handleCatalogSnapshotGZ)
	mux.HandleFunc("/api/v1/snapshot/catalog.jsonl.gz", wave2Svc.handleCatalogSnapshotGZ)

	seoSvc := newSEOService(store, webDir, cfg)
	mux.HandleFunc("/sitemap.xml", seoSvc.handleSitemap)

	if webDir != "" {
		if fi, err := os.Stat(webDir); err == nil && fi.IsDir() {
			mux.HandleFunc("/models/", seoSvc.handleModelPage)
			mux.HandleFunc("/datasets/", seoSvc.handleDatasetPage)
			mux.Handle("/", serveStaticBuffered(webDir))
		}
	}

	return withSecurityHeaders(withCORS(withLogging(mux)))
}

// handleWebSeedRedirect translates standard BEP-19 multi-file WebSeed requests:
//   GET /ws/{type}/{org}/{repo}/{rev}/{torrent_root}/{file_path...}
// into a zero-bandwidth HTTP 302 redirect directly to Hugging Face's CDN resolve URL,
// strictly gated on active verified catalog entries (prevents open redirects and honors takedowns).
// For legacy BitTorrent v1 clients (e.g. Ubuntu 24.04 transmission-cli 4.0.5) that request
// BEP-47 alignment padding files (.pad/<len>) over HTTP WebSeed, it synthetically streams
// zero bytes with full RFC 7233 Range / 206 Partial Content support so boundary pieces succeed.
func handleWebSeedRedirect(w http.ResponseWriter, r *http.Request, store *catalog.Store, cfg apiConfig, padLimiter, padByteLimiter *rateLimiter) {
	if r.Method != http.MethodGet && r.Method != http.MethodHead {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	trimmed := strings.TrimPrefix(r.URL.Path, "/ws/")
	parts5 := strings.SplitN(trimmed, "/", 5)
	if len(parts5) < 5 {
		http.Error(w, "expected /ws/{model|dataset}/{repo_id}/{rev}/{torrent_root}/{file_path}", http.StatusBadRequest)
		return
	}
	repoType := parts5[0]
	if repoType != "model" && repoType != "dataset" {
		http.Error(w, "invalid repo type", http.StatusBadRequest)
		return
	}

	parts6 := strings.SplitN(trimmed, "/", 6)
	var (
		repoID    string
		rev       string
		filePath  string
		maxPadLen = maxBEP47PadBytes
		matched   bool
		validForm bool
	)
	// Try 2-segment /ws/{type}/{org}/{repo}/{rev}/{root}/{file...} first.
	if len(parts6) == 6 && isStrictRepoSegment(parts6[1]) && isStrictRepoSegment(parts6[2]) && isSafeSegment(parts6[3]) && parts6[4] != "" {
		validForm = true
		candRepo := parts6[1] + "/" + parts6[2]
		candRev := parts6[3]
		candFile := parts6[5]
		if store == nil {
			repoID, rev, filePath, matched = candRepo, candRev, candFile, true
		} else if repoMaxPad, ok := store.MaxPadLengthForRepo(repoType, candRepo, candRev); ok {
			repoID, rev, filePath, matched = candRepo, candRev, candFile, true
			if repoMaxPad > 0 && repoMaxPad < maxPadLen {
				maxPadLen = repoMaxPad
			}
		}
	}
	// Fall back to 1-segment /ws/{type}/{repo}/{rev}/{root}/{file...} (e.g. gpt2, squad).
	if !matched && isStrictRepoSegment(parts5[1]) && isSafeSegment(parts5[2]) && parts5[3] != "" {
		validForm = true
		candRepo := parts5[1]
		candRev := parts5[2]
		candFile := parts5[4]
		if store == nil {
			repoID, rev, filePath, matched = candRepo, candRev, candFile, true
		} else if repoMaxPad, ok := store.MaxPadLengthForRepo(repoType, candRepo, candRev); ok {
			repoID, rev, filePath, matched = candRepo, candRev, candFile, true
			if repoMaxPad > 0 && repoMaxPad < maxPadLen {
				maxPadLen = repoMaxPad
			}
		}
	}
	if !validForm {
		http.Error(w, "invalid repository identifier", http.StatusBadRequest)
		return
	}
	if !matched {
		if strings.Contains(trimmed, "..") || strings.ContainsAny(trimmed, "\\\r\n?#") {
			http.Error(w, "invalid file path", http.StatusBadRequest)
			return
		}
		http.NotFound(w, r)
		return
	}
	if strings.Contains(filePath, "..") || strings.ContainsAny(filePath, "\\\r\n?#") || filePath == "" {
		http.Error(w, "invalid file path", http.StatusBadRequest)
		return
	}

	// Synthesize BEP-47/BEP-52 zero-byte alignment padding files (.pad/<len> for v1.0 and
	// .pad/<n>-<len> for Packing Standard v1.1) with RFC 7233 Range support so v1-only WebSeed
	// clients (such as transmission-cli) pass piece verification on file boundaries without 404.
	if strings.HasPrefix(filePath, ".pad/") {
		padLen, ok := parsePadLength(strings.TrimPrefix(filePath, ".pad/"))
		if !ok || padLen > maxPadLen {
			http.NotFound(w, r)
			return
		}
		ip := clientIP(r, cfg)
		if padLimiter != nil && !padLimiter.allow(ip) {
			http.Error(w, "pad webseed rate limit exceeded", http.StatusTooManyRequests)
			return
		}
		if r.Method != http.MethodHead && padByteLimiter != nil {
			var ifRange string
			for _, v := range r.Header.Values("If-Range") {
				if v != "" {
					ifRange = v
					break
				}
			}
			reqBytes := effectivePadRequestBytes(r.Header.Get("Range"), ifRange, padLen)
			costKiB := int((reqBytes + 1023) / 1024)
			if costKiB < 1 {
				costKiB = 1
			}
			if !padByteLimiter.allowN(ip, costKiB) {
				http.Error(w, "pad webseed bandwidth limit exceeded", http.StatusTooManyRequests)
				return
			}
		}
		w.Header().Set("Content-Type", "application/octet-stream")
		w.Header().Set("Cache-Control", "public, max-age=86400, immutable")
		w.Header().Set("X-OpenFace-WebSeed", "bep47-pad-zeros")
		http.ServeContent(w, r, "pad", time.Time{}, &zeroReadSeeker{size: padLen})
		return
	}

	base := strings.TrimRight(cfg.upstreamHF, "/")
	escapedRepo := escapeRepoPath(repoID)
	var target string
	if repoType == "dataset" {
		target = fmt.Sprintf("%s/datasets/%s/resolve/%s/%s", base, escapedRepo, url.PathEscape(rev), escapePathSegments(filePath))
	} else {
		target = fmt.Sprintf("%s/%s/resolve/%s/%s", base, escapedRepo, url.PathEscape(rev), escapePathSegments(filePath))
	}

	w.Header().Set("Cache-Control", "public, max-age=86400")
	w.Header().Set("Referrer-Policy", "no-referrer")
	w.Header().Set("X-OpenFace-WebSeed", "bep19-redirect")
	http.Redirect(w, r, target, http.StatusFound)
}

const (
	maxBEP47PadBytes int64 = (256 << 20) - 1 // 256 MiB - 1 upper bound (strictly < Packing Standard v1.1 max piece length 256 MiB)
	maxBEP47PadIndex int64 = 1_000_000       // Max 1-based real-file index in Packing Standard v1.1 .pad/<n>-<len>
)

func parsePositiveCanonicalInt(s string, maxVal int64) (int64, bool) {
	if len(s) == 0 || len(s) > 10 || s[0] == '0' {
		return 0, false
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return 0, false
		}
	}
	n, err := strconv.ParseInt(s, 10, 64)
	if err != nil || n <= 0 || n > maxVal {
		return 0, false
	}
	return n, true
}

// parsePadLength parses both legacy v1.0 bare "<len>" and Packing Standard v1.1 indexed "<n>-<len>"
// BEP-47 padding filenames, rejecting leading zeros, out-of-range values, and malformed syntax.
func parsePadLength(raw string) (int64, bool) {
	if raw == "" || len(raw) > 21 {
		return 0, false
	}
	if idxStr, lenStr, hasDash := strings.Cut(raw, "-"); hasDash {
		if _, ok := parsePositiveCanonicalInt(idxStr, maxBEP47PadIndex); !ok {
			return 0, false
		}
		return parsePositiveCanonicalInt(lenStr, maxBEP47PadBytes)
	}
	return parsePositiveCanonicalInt(raw, maxBEP47PadBytes)
}

// effectivePadRequestBytes computes the exact byte cost for padByteLimiter:
// a single valid RFC 7233 byte range charges its requested byte span, while full GETs,
// requests with a non-empty If-Range header (which http.ServeContent with zero modtime
// and no ETag serves as a full HTTP 200), multi-ranges, or malformed Range headers
// conservatively charge the full padLen.
func effectivePadRequestBytes(rangeHeader, ifRangeHeader string, padLen int64) int64 {
	// Match Go stdlib net/http/fs.go:checkIfRange, which treats ANY raw non-empty If-Range
	// header (including ASCII/Unicode whitespace such as UTF-8 NBSP) as present and serves
	// the full entity (HTTP 200) when modtime is zero and no ETag is set.
	if ifRangeHeader != "" {
		return padLen
	}
	raw := strings.TrimSpace(rangeHeader)
	if raw == "" {
		return padLen
	}
	if !strings.HasPrefix(raw, "bytes=") {
		return padLen
	}
	spec := strings.TrimSpace(strings.TrimPrefix(raw, "bytes="))
	if spec == "" || strings.Contains(spec, ",") {
		return padLen
	}
	startStr, endStr, ok := strings.Cut(spec, "-")
	if !ok {
		return padLen
	}
	startStr = strings.TrimSpace(startStr)
	endStr = strings.TrimSpace(endStr)
	if startStr == "" {
		suffix, err := strconv.ParseInt(endStr, 10, 64)
		if err != nil || suffix <= 0 {
			return padLen
		}
		if suffix > padLen {
			return padLen
		}
		return suffix
	}
	start, err := strconv.ParseInt(startStr, 10, 64)
	if err != nil || start < 0 {
		return padLen
	}
	if start >= padLen {
		return 1
	}
	if endStr == "" {
		return padLen - start
	}
	end, err := strconv.ParseInt(endStr, 10, 64)
	if err != nil || end < start {
		return padLen
	}
	if end >= padLen {
		end = padLen - 1
	}
	return end - start + 1
}

// zeroReadSeeker is an allocation-free io.ReadSeeker yielding N zero bytes (0x00)
// for RFC 7233 Range / 206 Partial Content synthesis of BEP-47 .pad/<len> files.
type zeroReadSeeker struct {
	size int64
	off  int64
}

func (z *zeroReadSeeker) Read(p []byte) (int, error) {
	if z.off >= z.size {
		return 0, io.EOF
	}
	rem := z.size - z.off
	if int64(len(p)) > rem {
		p = p[:rem]
	}
	clear(p)
	z.off += int64(len(p))
	return len(p), nil
}

func (z *zeroReadSeeker) Seek(offset int64, whence int) (int64, error) {
	var next int64
	switch whence {
	case io.SeekStart:
		next = offset
	case io.SeekCurrent:
		next = z.off + offset
	case io.SeekEnd:
		next = z.size + offset
	default:
		return 0, fmt.Errorf("invalid whence %d", whence)
	}
	if next < 0 {
		return 0, fmt.Errorf("negative seek offset %d", next)
	}
	z.off = next
	return next, nil
}

func isStrictRepoSegment(s string) bool {
	if s == "" || len(s) > 120 || s == "." || s == ".." || strings.Contains(s, "..") {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		ok := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '-' || c == '_' || c == '.'
		if !ok {
			return false
		}
	}
	return true
}

func isSafeSegment(s string) bool {
	if s == "" || len(s) > 200 || strings.Contains(s, "..") {
		return false
	}
	return !strings.ContainsAny(s, "/\\?#@\r\n\t ")
}

func escapePathSegments(p string) string {
	segs := strings.Split(strings.TrimPrefix(p, "/"), "/")
	for i, s := range segs {
		segs[i] = url.PathEscape(s)
	}
	return strings.Join(segs, "/")
}

func authorizePublish(r *http.Request, m *manifest.Manifest, cfg apiConfig) bool {
	if cfg.readOnly {
		return false
	}
	if len(cfg.trustedWitnesses) == 0 && cfg.publishToken == "" {
		return true
	}
	// Never treat a replayable public manifest attestation as sole publish authorization:
	// ALWAYS require a valid Bearer publish token whenever publish auth is configured.
	if !checkBearerToken(r, cfg.publishToken) {
		return false
	}
	// When trustedWitnesses is configured, ALSO require a valid canonical Ed25519 signature
	// from a trusted witness and reject manifests containing any invalid/tampered attestation.
	if len(cfg.trustedWitnesses) > 0 {
		if m == nil || m.HasInvalidAttestation() {
			return false
		}
		_, ok := m.VerifyTrustedWitness(cfg.trustedWitnesses)
		return ok
	}
	return true
}

func checkAdminToken(r *http.Request, cfg apiConfig) bool {
	// Never fall back to cfg.publishToken: worker nodes hold the publish token and must not
	// gain admin PATCH/DELETE control over the catalog. Admin writes stay disabled until set.
	return checkBearerToken(r, cfg.adminToken)
}

func authorizeWorker(r *http.Request, cfg apiConfig) bool {
	if cfg.readOnly {
		return false
	}
	if len(cfg.trustedWitnesses) == 0 && cfg.publishToken == "" {
		return true
	}
	return checkBearerToken(r, cfg.publishToken)
}

func checkBearerToken(r *http.Request, secret string) bool {
	if secret == "" {
		return false
	}
	auth := strings.TrimSpace(r.Header.Get("Authorization"))
	if !strings.HasPrefix(auth, "Bearer ") {
		return false
	}
	provided := strings.TrimPrefix(auth, "Bearer ")
	return subtle.ConstantTimeCompare([]byte(provided), []byte(secret)) == 1
}

func isHexLower(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return false
		}
	}
	return true
}

func isHex40(s string) bool {
	return len(s) == 40 && isHexLower(s)
}

func isHex64(s string) bool {
	return len(s) == 64 && isHexLower(s)
}

func isValidRevisionParam(rev string) bool {
	if rev == "" || len(rev) > 64 || rev == "." || rev == ".." || strings.Contains(rev, "..") {
		return false
	}
	for i := 0; i < len(rev); i++ {
		c := rev[i]
		ok := (c >= 'a' && c <= 'z') ||
			(c >= 'A' && c <= 'Z') ||
			(c >= '0' && c <= '9') ||
			c == '.' || c == '_' || c == '-'
		if !ok {
			return false
		}
	}
	return true
}

func parseRepoRevisionsPath(repoID string) (kind, targetRepoID, rev string) {
	segs := strings.Split(repoID, "/")
	switch {
	case len(segs) == 2 && segs[1] == "revisions" && segs[0] != "":
		return "list_maybe_1seg", segs[0], ""
	case len(segs) == 3 && segs[1] == "revisions" && segs[2] == "revisions" && segs[0] != "":
		return "list_or_get_revisions", segs[0] + "/" + segs[1], ""
	case len(segs) == 3 && segs[2] == "revisions" && segs[0] != "" && segs[1] != "":
		return "list", segs[0] + "/" + segs[1], ""
	case len(segs) == 3 && segs[1] == "revisions" && segs[0] != "":
		return "get", segs[0], segs[2]
	case len(segs) >= 4 && segs[2] == "revisions" && segs[0] != "" && segs[1] != "":
		return "get", segs[0] + "/" + segs[1], strings.Join(segs[3:], "/")
	case len(segs) >= 4 && segs[1] == "revisions" && segs[0] != "":
		return "get", segs[0], strings.Join(segs[2:], "/")
	default:
		return "", "", ""
	}
}

func parseKeySet(csv string) map[string]bool {
	out := make(map[string]bool)
	for _, raw := range strings.Split(csv, ",") {
		k := strings.ToLower(strings.TrimSpace(raw))
		if len(k) == 64 {
			out[k] = true
		}
	}
	return out
}

// Simple fixed-window per-IP rate limiter (zero external deps).
type rateLimiter struct {
	mu             sync.Mutex
	limit          int
	window         time.Duration
	sweepThreshold int
	maxBuckets     int
	evictTarget    int
	buckets        map[string]*ipBucket
}

type ipBucket struct {
	count int
	reset time.Time
}

func newRateLimiter(limit int, window time.Duration) *rateLimiter {
	return &rateLimiter{
		limit:          limit,
		window:         window,
		sweepThreshold: 10000,
		maxBuckets:     20000,
		evictTarget:    15000,
		buckets:        make(map[string]*ipBucket),
	}
}

func rateLimitKey(ipStr string) string {
	ipStr = strings.TrimSpace(ipStr)
	if host, _, err := net.SplitHostPort(ipStr); err == nil {
		ipStr = host
	}
	ip := net.ParseIP(ipStr)
	if ip == nil {
		return ipStr
	}
	if ip4 := ip.To4(); ip4 != nil {
		return ip4.String()
	}
	// Group IPv6 addresses by /64 prefix so a single IPv6 host cannot rotate addresses to bypass limits.
	ip16 := ip.To16()
	if ip16 != nil {
		masked := make(net.IP, net.IPv6len)
		copy(masked[:8], ip16[:8])
		return masked.String() + "/64"
	}
	return ipStr
}

func (rl *rateLimiter) allow(ip string) bool {
	return rl.allowN(ip, 1)
}

func (rl *rateLimiter) allowN(ip string, n int) bool {
	if n <= 0 {
		return true
	}
	key := rateLimitKey(ip)
	rl.mu.Lock()
	defer rl.mu.Unlock()
	now := time.Now()
	sweepAt := rl.sweepThreshold
	if sweepAt <= 0 {
		sweepAt = 10000
	}
	maxCap := rl.maxBuckets
	if maxCap <= 0 {
		maxCap = 20000
	}
	targetCap := rl.evictTarget
	if targetCap <= 0 || targetCap >= maxCap {
		targetCap = (maxCap * 3) / 4
	}
	// Prevent unbounded map growth without wiping active attacker counters.
	if len(rl.buckets) > sweepAt {
		for k, v := range rl.buckets {
			if now.After(v.reset) {
				delete(rl.buckets, k)
			}
		}
		if len(rl.buckets) > maxCap {
			// Evict oldest-resetting buckets deterministically rather than random map order.
			type bucketAge struct {
				key   string
				reset time.Time
			}
			ages := make([]bucketAge, 0, len(rl.buckets))
			for k, v := range rl.buckets {
				if k == key {
					continue
				}
				ages = append(ages, bucketAge{key: k, reset: v.reset})
			}
			sort.Slice(ages, func(i, j int) bool {
				if !ages[i].reset.Equal(ages[j].reset) {
					return ages[i].reset.Before(ages[j].reset)
				}
				return ages[i].key < ages[j].key
			})
			evict := len(rl.buckets) - targetCap
			if evict > len(ages) {
				evict = len(ages)
			}
			for i := 0; i < evict; i++ {
				delete(rl.buckets, ages[i].key)
			}
		}
	}
	b, ok := rl.buckets[key]
	if !ok || now.After(b.reset) {
		if n > rl.limit {
			return false
		}
		rl.buckets[key] = &ipBucket{count: n, reset: now.Add(rl.window)}
		return true
	}
	if b.count+n > rl.limit {
		return false
	}
	b.count += n
	return true
}

// Official Cloudflare edge IPv4 & IPv6 CIDR ranges (https://www.cloudflare.com/ips/).
// When OPENFACE_TRUST_CLOUDFLARE=true, CF-Connecting-IP is ONLY honored if the direct peer
// connecting to our reverse proxy belongs to Cloudflare's IP space, preventing origin-bypass
// IP spoofing (e.g. direct requests to the VPS IP with forged CF-Connecting-IP headers).
var cloudflareCIDRs = parseCIDRs([]string{
	"173.245.48.0/20", "103.21.244.0/22", "103.22.200.0/22", "103.31.4.0/22",
	"141.101.64.0/18", "108.162.192.0/18", "190.93.240.0/20", "188.114.96.0/20",
	"197.234.240.0/22", "198.41.128.0/17", "162.158.0.0/15", "104.16.0.0/13",
	"104.24.0.0/14", "172.64.0.0/13", "131.0.72.0/22",
	"2400:cb00::/32", "2606:4700::/32", "2803:f800::/32", "2405:b500::/32",
	"2405:8100::/32", "2a06:98c0::/29", "2c0f:f248::/32",
})

func parseCIDRs(cidrs []string) []*net.IPNet {
	out := make([]*net.IPNet, 0, len(cidrs))
	for _, c := range cidrs {
		if _, ipNet, err := net.ParseCIDR(c); err == nil {
			out = append(out, ipNet)
		}
	}
	return out
}

func isCloudflareIP(ipStr string) bool {
	ipStr = strings.TrimSpace(ipStr)
	if host, _, err := net.SplitHostPort(ipStr); err == nil {
		ipStr = host
	}
	ip := net.ParseIP(ipStr)
	if ip == nil {
		return false
	}
	for _, n := range cloudflareCIDRs {
		if n.Contains(ip) {
			return true
		}
	}
	return false
}

func isIPInCIDRs(ipStr string, cidrs []*net.IPNet) bool {
	// Fail closed when no trusted proxy CIDRs are configured.
	if len(cidrs) == 0 {
		return false
	}
	ipStr = strings.TrimSpace(ipStr)
	if host, _, err := net.SplitHostPort(ipStr); err == nil {
		ipStr = host
	}
	ip := net.ParseIP(ipStr)
	if ip == nil {
		return false
	}
	for _, n := range cidrs {
		if n.Contains(ip) {
			return true
		}
	}
	return false
}

// parseIPToken parses an IP token from forwarded headers, stripping an optional :port
// suffix (e.g. "203.0.113.5:54321" or "[2001:db8::1]:443") while keeping bare IPv6
// literals intact. Returns "" if the token is not a valid IP address.
func parseIPToken(raw string) string {
	tok := strings.TrimSpace(raw)
	if tok == "" {
		return ""
	}
	if ip := net.ParseIP(tok); ip != nil {
		return tok
	}
	if host, _, err := net.SplitHostPort(tok); err == nil {
		if ip := net.ParseIP(host); ip != nil {
			return host
		}
	}
	return ""
}

func clientIP(r *http.Request, cfg apiConfig) string {
	remoteHost := strings.TrimSpace(r.RemoteAddr)
	if host, _, err := net.SplitHostPort(remoteHost); err == nil {
		remoteHost = host
	}
	directPeer := ""
	if cfg.trustProxy && isIPInCIDRs(remoteHost, cfg.trustedProxyCIDRs) {
		// Prefer rightmost X-Real-IP set directly by Caddy (`header_up X-Real-IP {remote_host}`).
		// Fail closed if empty or unparseable (never skip left into earlier forged headers or fall
		// through to X-Forwarded-For). If X-Real-IP itself is a trusted proxy hop AND X-Forwarded-For
		// is present (2-tier LB -> Caddy chain), traverse X-Forwarded-For right-to-left instead.
		useXFF := true
		if xriVals := r.Header.Values("X-Real-IP"); len(xriVals) > 0 {
			useXFF = false
			xri := parseIPToken(xriVals[len(xriVals)-1])
			if xri == "" {
				directPeer = remoteHost
			} else if isIPInCIDRs(xri, cfg.trustedProxyCIDRs) && len(r.Header.Values("X-Forwarded-For")) > 0 {
				useXFF = true
			} else {
				directPeer = xri
			}
		}
		if useXFF {
			xffVals := r.Header.Values("X-Forwarded-For")
			var lastTrusted string
			failedClosed := false
		xffLoop:
			for h := len(xffVals) - 1; h >= 0; h-- {
				parts := strings.Split(xffVals[h], ",")
				for i := len(parts) - 1; i >= 0; i-- {
					ip := parseIPToken(parts[i])
					if ip == "" {
						// Unparseable/empty token (e.g. "unknown", garbage): stop immediately and
						// fail closed to remoteHost instead of scanning left into forged tokens.
						failedClosed = true
						break xffLoop
					}
					if isIPInCIDRs(ip, cfg.trustedProxyCIDRs) {
						lastTrusted = ip
						continue
					}
					directPeer = ip
					break xffLoop
				}
			}
			if failedClosed {
				directPeer = remoteHost
			} else if directPeer == "" && lastTrusted != "" {
				directPeer = lastTrusted
			}
		}
	}
	if directPeer == "" {
		directPeer = remoteHost
	}
	if cfg.trustCloudflare && isCloudflareIP(directPeer) {
		if cfVals := r.Header.Values("CF-Connecting-IP"); len(cfVals) > 0 {
			if cf := parseIPToken(cfVals[len(cfVals)-1]); cf != "" {
				return cf
			}
			return directPeer
		}
	}
	return directPeer
}

func serveStaticBuffered(webDir string) http.Handler {
	absRoot, _ := filepath.Abs(webDir)
	rootPrefix := absRoot + string(filepath.Separator)
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet && r.Method != http.MethodHead {
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}
		if strings.ContainsAny(r.URL.Path, "\\\x00") {
			http.NotFound(w, r)
			return
		}
		rel := strings.TrimPrefix(path.Clean("/"+r.URL.Path), "/")
		if rel == "" {
			rel = "index.html"
		}
		// Never expose hidden dotfiles (.env, .DS_Store, .git) via static handler on any OS.
		for _, seg := range strings.Split(rel, "/") {
			if seg == "" || strings.HasPrefix(seg, ".") {
				http.NotFound(w, r)
				return
			}
		}
		target := filepath.Join(absRoot, filepath.FromSlash(rel))
		if !strings.HasPrefix(target, rootPrefix) {
			http.NotFound(w, r)
			return
		}
		// Reject symlinks so static serving can never escape webDir.
		fi, err := os.Lstat(target)
		if err != nil || !fi.Mode().IsRegular() {
			http.NotFound(w, r)
			return
		}
		data, err := os.ReadFile(target)
		if err != nil {
			http.NotFound(w, r)
			return
		}
		switch strings.ToLower(filepath.Ext(target)) {
		case ".html":
			w.Header().Set("Content-Type", "text/html; charset=utf-8")
		case ".css":
			w.Header().Set("Content-Type", "text/css; charset=utf-8")
		case ".js":
			w.Header().Set("Content-Type", "application/javascript; charset=utf-8")
		case ".json":
			w.Header().Set("Content-Type", "application/json; charset=utf-8")
		case ".svg":
			w.Header().Set("Content-Type", "image/svg+xml")
		case ".png":
			w.Header().Set("Content-Type", "image/png")
		case ".sh", ".ps1", ".txt":
			w.Header().Set("Content-Type", "text/plain; charset=utf-8")
		default:
			w.Header().Set("Content-Type", http.DetectContentType(data))
		}
		sum := sha256.Sum256(data)
		etag := `W/"` + hex.EncodeToString(sum[:8]) + `"`
		w.Header().Set("ETag", etag)
		if strings.ToLower(filepath.Ext(target)) == ".html" {
			w.Header().Set("Cache-Control", "no-cache")
		} else {
			w.Header().Set("Cache-Control", "public, max-age=300")
		}
		if r.Header.Get("If-None-Match") == etag {
			w.WriteHeader(http.StatusNotModified)
			return
		}
		w.Header().Set("Content-Length", strconv.Itoa(len(data)))
		w.WriteHeader(http.StatusOK)
		if r.Method != http.MethodHead {
			_, _ = w.Write(data)
		}
	})
}

func syncMirrorOnce(ctx context.Context, client *http.Client, store *catalog.Store, upstream string) (int, int, error) {
	return syncMirrorOnceVerified(ctx, client, store, upstream, nil, false, false)
}

func syncMirrorOnceVerified(ctx context.Context, client *http.Client, store *catalog.Store, upstream string, trustedWitnesses map[string]bool, enforceWitness bool, reconcileRemovals bool) (int, int, error) {
	base := strings.TrimRight(strings.TrimSpace(upstream), "/")
	u, err := url.Parse(base)
	if err != nil || (u.Scheme != "http" && u.Scheme != "https") || u.Host == "" {
		return 0, 0, fmt.Errorf("invalid upstream mirror URL %q (must use http or https)", upstream)
	}
	hostLower := strings.ToLower(u.Hostname())
	isLocal := isStrictLoopbackMirrorHost(u.Hostname()) || strings.HasSuffix(hostLower, ".test")
	if u.Scheme == "http" && !isLocal && !strings.HasSuffix(hostLower, ".onion") {
		return 0, 0, fmt.Errorf("refusing cleartext http:// upstream mirror %q (use https://)", upstream)
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, base+"/api/v1/snapshot/catalog.jsonl", nil)
	if err != nil {
		return 0, 0, err
	}
	resp, err := client.Do(req)
	if err != nil {
		return 0, 0, err
	}
	if resp.StatusCode != http.StatusOK {
		resp.Body.Close()
		return 0, 0, fmt.Errorf("snapshot HTTP %d", resp.StatusCode)
	}
	const maxSnapBytes = 512 << 20
	raw, err := io.ReadAll(io.LimitReader(resp.Body, maxSnapBytes+1))
	resp.Body.Close()
	if err != nil {
		return 0, 0, err
	}
	if len(raw) > maxSnapBytes {
		return 0, 0, fmt.Errorf("upstream snapshot exceeded %d byte safety limit", maxSnapBytes)
	}
	imported, err := store.ImportSnapshotJSONLVerified(raw, trustedWitnesses, enforceWitness, reconcileRemovals)
	if err != nil {
		return 0, 0, err
	}

	// Best-effort sync of upstream aggregate active node counts so read-only mirrors
	// report accurate global active_seed_nodes / active_syncing_nodes in /api/v1/stats and /metrics.
	if statsReq, sErr := http.NewRequestWithContext(ctx, http.MethodGet, base+"/api/v1/stats", nil); sErr == nil {
		if statsResp, dErr := client.Do(statsReq); dErr == nil {
			if statsResp.StatusCode == http.StatusOK {
				var upStats catalog.Stats
				if decErr := json.NewDecoder(io.LimitReader(statsResp.Body, 1<<20)).Decode(&upStats); decErr == nil {
					store.SetUpstreamSwarmStats(upStats.ActiveSeedNodes, upStats.ActiveSyncingNodes, time.Now().UTC())
				}
			}
			statsResp.Body.Close()
		}
	}

	// Fetch and cryptographically verify any missing .torrent blobs so this mirror can
	// serve /api/v1/torrents/{hash}.torrent and seeders independently of upstream.
	missing := store.MissingTorrentInfoHashes()
	mirroredTorrents := 0
	for _, ih := range missing {
		tReq, err := http.NewRequestWithContext(ctx, http.MethodGet, fmt.Sprintf("%s/api/v1/torrents/%s.torrent", base, ih), nil)
		if err != nil {
			continue
		}
		tResp, err := client.Do(tReq)
		if err != nil {
			continue
		}
		if tResp.StatusCode != http.StatusOK {
			tResp.Body.Close()
			continue
		}
		const maxTorBytes = 32 << 20
		tb, readErr := io.ReadAll(io.LimitReader(tResp.Body, maxTorBytes+1))
		tResp.Body.Close()
		if readErr != nil || len(tb) == 0 || len(tb) > maxTorBytes {
			continue
		}
		if err := store.SaveTorrentBlob(ih, tb); err != nil {
			log.Printf("[mirror-sync] rejected tampered/invalid torrent %s from %s: %v", ih[:12], base, err)
			continue
		}
		mirroredTorrents++
	}
	return imported, mirroredTorrents, nil
}

// newSafeUpstreamHTTPClient constructs an SSRF- and DNS-rebinding-hardened *http.Client
// backed by fastfetch.NewSafeTransport + fastfetch.SafeCheckRedirect. Only an explicitly
// configured loopback upstream host (e.g. unit-test httptest server) is allowlisted at dial
// time; redirects ALWAYS require HTTPS and strictly block loopback, RFC1918, CGNAT, NAT64,
// link-local, metadata (IMDS), IPv6 zone IDs, and local/internal hostnames.
func newSafeUpstreamHTTPClient(upstreamURL string, timeout time.Duration) *http.Client {
	var allowedLocal []string
	if u, err := url.Parse(strings.TrimSpace(upstreamURL)); err == nil && u.Hostname() != "" {
		h := strings.TrimRight(strings.ToLower(strings.TrimSpace(u.Hostname())), ".")
		if h == "localhost" || strings.HasSuffix(h, ".localhost") {
			allowedLocal = append(allowedLocal, h)
		} else if ip := net.ParseIP(h); ip != nil && ip.IsLoopback() {
			allowedLocal = append(allowedLocal, ip.String())
		}
	}
	tr := fastfetch.NewSafeTransport(false, 4, allowedLocal...)
	return &http.Client{
		Transport: tr,
		Timeout:   timeout,
		CheckRedirect: func(req *http.Request, via []*http.Request) error {
			if err := fastfetch.SafeCheckRedirect(req, via); err != nil {
				return err
			}
			if len(via) >= 5 {
				return errors.New("too many redirects")
			}
			if !strings.EqualFold(req.URL.Scheme, "https") {
				return fmt.Errorf("refusing non-HTTPS redirect to %s", req.URL.Scheme)
			}
			h := strings.TrimRight(strings.ToLower(strings.TrimSpace(req.URL.Hostname())), ".")
			if h == "" || strings.Contains(h, "%") ||
				h == "onion" || strings.HasSuffix(h, ".onion") ||
				h == "localhost" || strings.HasSuffix(h, ".localhost") ||
				h == "local" || strings.HasSuffix(h, ".local") ||
				h == "internal" || strings.HasSuffix(h, ".internal") ||
				h == "home.arpa" || strings.HasSuffix(h, ".home.arpa") ||
				h == "metadata.google.internal" {
				return fmt.Errorf("refusing redirect to local/internal host %q", h)
			}
			if strings.Contains(h, ":") {
				if _, err := netip.ParseAddr(h); err != nil {
					return fmt.Errorf("refusing redirect to malformed/non-canonical IPv6 host %q", h)
				}
			}
			if fastfetch.IsNonCanonicalIPv4Literal(h) {
				return fmt.Errorf("refusing redirect to non-canonical numeric host %q", h)
			}
			if ip := fastfetch.ParseHostIP(h); ip != nil {
				if fastfetch.IsBlockedIP(ip, false) {
					return fmt.Errorf("refusing redirect to private/loopback/reserved IP %q", h)
				}
			}
			return nil
		},
	}
}

// newLoopbackOnlyDialContext returns a strict DialContext for Tor .onion loopback mirror
// syncing (effectiveOnion && pinnedProxy == nil). It never invokes DNS resolution:
// exact "localhost" is dialed directly as 127.0.0.1 (with [::1] fallback), literal
// loopback IPs are dialed directly, and net.Dialer.Control enforces ip.IsLoopback()
// at the socket layer so zero public or non-loopback private TCP connections can occur.
func newLoopbackOnlyDialContext() func(ctx context.Context, network, addr string) (net.Conn, error) {
	dialer := &net.Dialer{
		Timeout:   30 * time.Second,
		KeepAlive: 30 * time.Second,
		Control: func(_ string, resolvedAddr string, _ syscall.RawConn) error {
			ipStr := resolvedAddr
			if h, _, err := net.SplitHostPort(resolvedAddr); err == nil {
				ipStr = h
			}
			ip := net.ParseIP(strings.Trim(ipStr, "[]"))
			if ip == nil || !ip.IsLoopback() {
				return fmt.Errorf("tor .onion isolation: blocked non-loopback connection to %s", resolvedAddr)
			}
			return nil
		},
	}
	return func(ctx context.Context, network, addr string) (net.Conn, error) {
		host, port, err := net.SplitHostPort(addr)
		if err != nil {
			return nil, fmt.Errorf("tor .onion isolation: invalid mirror dial address %q: %w", addr, err)
		}
		if !isStrictLoopbackMirrorHost(host) {
			return nil, fmt.Errorf("tor .onion isolation: refusing non-loopback mirror dial to %q", host)
		}
		switch network {
		case "tcp", "tcp4", "tcp6":
		default:
			return nil, fmt.Errorf("tor .onion isolation: refusing unsupported dial network %q", network)
		}
		if strings.EqualFold(strings.TrimSpace(host), "localhost") {
			if network == "tcp6" {
				return dialer.DialContext(ctx, "tcp6", net.JoinHostPort("::1", port))
			}
			conn, err4 := dialer.DialContext(ctx, "tcp4", net.JoinHostPort("127.0.0.1", port))
			if err4 == nil || network == "tcp4" {
				return conn, err4
			}
			if ctx.Err() != nil {
				return nil, ctx.Err()
			}
			conn6, err6 := dialer.DialContext(ctx, "tcp6", net.JoinHostPort("::1", port))
			if err6 == nil {
				return conn6, nil
			}
			return nil, fmt.Errorf("tor .onion isolation: localhost loopback dial failed (ipv4: %v; ipv6: %v)", err4, err6)
		}
		ip := net.ParseIP(strings.Trim(strings.TrimSpace(host), "[]"))
		if ip == nil || !ip.IsLoopback() {
			return nil, fmt.Errorf("tor .onion isolation: refusing non-loopback mirror dial to %q", host)
		}
		return dialer.DialContext(ctx, network, net.JoinHostPort(ip.String(), port))
	}
}

func newMirrorSyncHTTPClient(upstream string, timeout time.Duration, effectiveOnion bool, pinnedProxy *url.URL) *http.Client {
	client := newSafeUpstreamHTTPClient(upstream, timeout)
	if pinnedProxy != nil {
		if tr, ok := client.Transport.(*http.Transport); ok {
			tr.Proxy = http.ProxyURL(pinnedProxy)
		}
		return client
	}
	if effectiveOnion {
		// Tor .onion loopback mirror isolation: never allow a local loopback tunnel
		// (e.g. http://127.0.0.1:8080) to redirect to any clearnet or non-loopback host,
		// never route through ambient HTTP_PROXY/HTTPS_PROXY environment variables, and
		// enforce a loopback-only dialer that never performs clearnet DNS resolution.
		if tr, ok := client.Transport.(*http.Transport); ok {
			tr.Proxy = nil
			tr.DialContext = newLoopbackOnlyDialContext()
		}
		client.CheckRedirect = func(req *http.Request, via []*http.Request) error {
			if len(via) >= 5 {
				return errors.New("too many redirects")
			}
			scheme := strings.ToLower(strings.TrimSpace(req.URL.Scheme))
			if scheme != "http" && scheme != "https" {
				return fmt.Errorf("tor .onion isolation: refusing redirect to unsupported scheme %q", req.URL.Scheme)
			}
			for _, prev := range via {
				if prev != nil && prev.URL != nil && strings.EqualFold(prev.URL.Scheme, "https") && scheme != "https" {
					return fmt.Errorf("tor .onion isolation: refusing HTTPS-to-HTTP redirect downgrade to %s", req.URL.Host)
				}
			}
			rawHost := strings.TrimSpace(req.URL.Hostname())
			if rawHost == "" || strings.Contains(rawHost, "%") || !isStrictLoopbackMirrorHost(rawHost) {
				return fmt.Errorf("tor .onion isolation: refusing redirect to non-loopback host %q", req.URL.Hostname())
			}
			req.Header.Del("Authorization")
			return nil
		}
	}
	return client
}

const (
	maxUpstreamCatalogDHTBytes     = 256 << 10
	maxUpstreamCatalogTorrentBytes = 2 << 20
)

func syncUpstreamCatalogBundleOnce(
	ctx context.Context,
	client *http.Client,
	upstream string,
	trustedWitnesses map[string]bool,
	enforceWitness bool,
) (*syndicate.CatalogSnapshotBundle, error) {
	base := strings.TrimRight(strings.TrimSpace(upstream), "/")
	if base == "" {
		return nil, errors.New("empty upstream mirror URL")
	}

	fetchBounded := func(endpoint string, maxBytes int64) ([]byte, int, error) {
		req, err := http.NewRequestWithContext(ctx, http.MethodGet, endpoint, nil)
		if err != nil {
			return nil, 0, err
		}
		req.Header.Set("User-Agent", "openface-mirror-sync/0.5 (+https://openface.co)")
		resp, err := client.Do(req)
		if err != nil {
			return nil, 0, err
		}
		defer resp.Body.Close()
		if resp.StatusCode != http.StatusOK {
			_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 4096))
			return nil, resp.StatusCode, nil
		}
		raw, rerr := io.ReadAll(io.LimitReader(resp.Body, maxBytes+1))
		if rerr != nil {
			return nil, resp.StatusCode, rerr
		}
		if len(raw) == 0 {
			return nil, resp.StatusCode, fmt.Errorf("empty response from %s", endpoint)
		}
		if int64(len(raw)) > maxBytes {
			return nil, resp.StatusCode, fmt.Errorf("response from %s exceeds %d byte limit", endpoint, maxBytes)
		}
		return raw, resp.StatusCode, nil
	}

	// 1. Best-effort fetch /api/v1/dht/catalog (skip gracefully if upstream returns 404/5xx e.g. v0.4.6).
	dhtRaw, dhtStatus, err := fetchBounded(base+"/api/v1/dht/catalog", maxUpstreamCatalogDHTBytes)
	if err != nil {
		return nil, fmt.Errorf("fetch dht catalog: %w", err)
	}
	if dhtStatus == http.StatusNotFound || dhtStatus >= 500 {
		return nil, nil
	}
	if dhtStatus != http.StatusOK {
		return nil, fmt.Errorf("dht catalog returned HTTP %d", dhtStatus)
	}

	var dhtResp catalogDHTResponse
	if err := json.Unmarshal(dhtRaw, &dhtResp); err != nil {
		return nil, fmt.Errorf("decode dht catalog JSON: %w", err)
	}
	wantV2 := strings.ToLower(strings.TrimSpace(dhtResp.InfoHashV2))
	wantV1 := strings.ToLower(strings.TrimSpace(dhtResp.InfoHashV1))
	if !isHex64(wantV2) {
		return nil, fmt.Errorf("invalid upstream catalog infohash_v2 %q", dhtResp.InfoHashV2)
	}
	if wantV1 != "" && !isHex40(wantV1) {
		return nil, fmt.Errorf("invalid upstream catalog infohash_v1 %q", dhtResp.InfoHashV1)
	}

	// 2. Verify BEP-44 DHT record signature & infohash binding.
	var dhtPayload *syndicate.CatalogDHTPayload
	if enforceWitness {
		if dhtResp.DHTRecord == nil {
			return nil, errors.New("upstream catalog missing witness-signed dht_record")
		}
		payload, _, verr := syndicate.VerifyCatalogDHTRecord(dhtResp.DHTRecord, trustedWitnesses)
		if verr != nil {
			return nil, fmt.Errorf("verify upstream catalog dht_record: %w", verr)
		}
		if !strings.EqualFold(payload.InfoHashV2, wantV2) {
			return nil, fmt.Errorf("upstream catalog dht_record infohash_v2 mismatch (%s != %s)", payload.InfoHashV2, wantV2)
		}
		if payload.InfoHashV1 != "" && wantV1 != "" && !strings.EqualFold(payload.InfoHashV1, wantV1) {
			return nil, fmt.Errorf("upstream catalog dht_record infohash_v1 mismatch (%s != %s)", payload.InfoHashV1, wantV1)
		}
		dhtPayload = payload
	} else if dhtResp.DHTRecord != nil {
		payload, _, verr := syndicate.VerifyCatalogDHTRecord(dhtResp.DHTRecord, map[string]bool{dhtResp.DHTRecord.PublicKeyHex: true})
		if verr != nil || !strings.EqualFold(payload.InfoHashV2, wantV2) {
			return nil, fmt.Errorf("invalid upstream catalog dht_record: %v", verr)
		}
		if payload.InfoHashV1 != "" && wantV1 != "" && !strings.EqualFold(payload.InfoHashV1, wantV1) {
			return nil, fmt.Errorf("upstream catalog dht_record infohash_v1 mismatch")
		}
		dhtPayload = payload
	}

	// 3. Fetch /api/v1/snapshot/catalog.torrent (bounded to 2 MiB) and verify infohashes.
	torBytes, torStatus, err := fetchBounded(base+"/api/v1/snapshot/catalog.torrent", maxUpstreamCatalogTorrentBytes)
	if err != nil {
		return nil, fmt.Errorf("fetch catalog.torrent: %w", err)
	}
	if torStatus == http.StatusNotFound || torStatus >= 500 {
		return nil, nil
	}
	if torStatus != http.StatusOK {
		return nil, fmt.Errorf("catalog.torrent returned HTTP %d", torStatus)
	}
	gotV1, gotV2, err := torrentpack.VerifyTorrentInfoHashes(torBytes)
	if err != nil {
		return nil, fmt.Errorf("verify catalog.torrent infohashes: %w", err)
	}
	gotV1 = strings.ToLower(strings.TrimSpace(gotV1))
	gotV2 = strings.ToLower(strings.TrimSpace(gotV2))
	if !strings.EqualFold(gotV2, wantV2) {
		return nil, fmt.Errorf("catalog.torrent infohash_v2 mismatch (%s != %s)", gotV2, wantV2)
	}
	if wantV1 != "" && gotV1 != "" && !strings.EqualFold(gotV1, wantV1) {
		return nil, fmt.Errorf("catalog.torrent infohash_v1 mismatch (%s != %s)", gotV1, wantV1)
	}
	if dhtPayload != nil && dhtPayload.InfoHashV1 != "" && gotV1 != "" && !strings.EqualFold(gotV1, dhtPayload.InfoHashV1) {
		return nil, fmt.Errorf("catalog.torrent infohash_v1 mismatch against dht_record (%s != %s)", gotV1, dhtPayload.InfoHashV1)
	}

	// 4. Fetch /api/v1/snapshot/openface-catalog-snapshot/catalog.jsonl.gz (bounded to MaxCatalogCompressedBytes).
	gzEndpoint := base + "/api/v1/snapshot/" + syndicate.CatalogTorrentName + "/" + syndicate.CatalogSnapshotFilename
	gzBytes, gzStatus, err := fetchBounded(gzEndpoint, syndicate.MaxCatalogCompressedBytes)
	if err != nil {
		return nil, fmt.Errorf("fetch catalog.jsonl.gz: %w", err)
	}
	if gzStatus == http.StatusNotFound || gzStatus >= 500 {
		return nil, nil
	}
	if gzStatus != http.StatusOK {
		return nil, fmt.Errorf("catalog.jsonl.gz returned HTTP %d", gzStatus)
	}
	if dhtPayload != nil && dhtPayload.SizeBytes > 0 && int64(len(gzBytes)) != dhtPayload.SizeBytes {
		return nil, fmt.Errorf("catalog.jsonl.gz size mismatch (%d != signed %d)", len(gzBytes), dhtPayload.SizeBytes)
	}

	// 5. Verify catalog.jsonl.gz witness signatures when enforcing witnesses.
	if enforceWitness {
		if _, _, verr := syndicate.VerifyCatalogSnapshotGZ(gzBytes, trustedWitnesses); verr != nil {
			return nil, fmt.Errorf("verify catalog.jsonl.gz witnesses: %w", verr)
		}
	}

	// 6. Re-pack gzBytes deterministically via BEP-52 PackStream and verify exact infohash match.
	packRes, err := torrentpack.PackStream([]torrentpack.FileSpec{
		{
			RelPath: syndicate.CatalogSnapshotFilename,
			Size:    int64(len(gzBytes)),
			Open: func() (io.ReadCloser, error) {
				return io.NopCloser(bytes.NewReader(gzBytes)), nil
			},
		},
	}, torrentpack.PackOptions{
		Name:     syndicate.CatalogTorrentName,
		Trackers: torrentpack.DefaultTrackers,
	})
	if err != nil {
		return nil, fmt.Errorf("re-pack catalog.jsonl.gz for verification: %w", err)
	}
	if !strings.EqualFold(packRes.InfoHashV2, wantV2) {
		return nil, fmt.Errorf("catalog.jsonl.gz BEP-52 infohash_v2 mismatch (%s != %s)", packRes.InfoHashV2, wantV2)
	}
	if gotV1 != "" && !strings.EqualFold(packRes.InfoHashV1, gotV1) {
		return nil, fmt.Errorf("catalog.jsonl.gz infohash_v1 mismatch (%s != %s)", packRes.InfoHashV1, gotV1)
	}

	genAt := dhtResp.GeneratedAt.UTC()
	if genAt.IsZero() && dhtPayload != nil && dhtPayload.GeneratedAt > 0 {
		genAt = time.Unix(dhtPayload.GeneratedAt, 0).UTC()
	}
	entryCount := dhtResp.EntryCount
	if entryCount <= 0 && dhtPayload != nil && dhtPayload.EntryCount > 0 {
		entryCount = int(dhtPayload.EntryCount)
	}

	return &syndicate.CatalogSnapshotBundle{
		CatalogGZ:    gzBytes,
		TorrentBytes: torBytes,
		InfoHashV1:   gotV1,
		InfoHashV2:   gotV2,
		MagnetURI:    packRes.MagnetURI,
		DHTRecord:    dhtResp.DHTRecord,
		EntryCount:   entryCount,
		GeneratedAt:  genAt,
	}, nil
}

func runMirrorSyncLoop(ctx context.Context, store *catalog.Store, nostrStore *nostrEventStore, wave2Svc *wave2Service, upstream string, trustedWitnesses map[string]bool, enforceWitness bool, effectiveOnion bool, pinnedProxy *url.URL) {
	client := newMirrorSyncHTTPClient(upstream, 60*time.Second, effectiveOnion, pinnedProxy)
	if tr, ok := client.Transport.(*http.Transport); ok {
		defer tr.CloseIdleConnections()
	}
	syncOnce := func() {
		n, tCount, err := syncMirrorOnceVerified(ctx, client, store, upstream, trustedWitnesses, enforceWitness, true)
		if err != nil {
			log.Printf("[mirror-sync] sync from %s failed: %v", upstream, err)
			return
		}
		log.Printf("[mirror-sync] synced %d catalog entries (%d new verified .torrent blobs, witness_enforced=%v) from %s",
			n, tCount, enforceWitness, upstream)
		if wave2Svc != nil {
			b, bErr := syncUpstreamCatalogBundleOnce(ctx, client, upstream, trustedWitnesses, enforceWitness)
			if bErr != nil {
				log.Printf("[mirror-sync] upstream catalog snapshot bundle sync from %s skipped: %v", upstream, bErr)
			} else if b != nil {
				wave2Svc.SetUpstreamCatalogBundle(b)
				log.Printf("[mirror-sync] verified upstream catalog snapshot bundle (%s, entries=%d, signed=%v) from %s",
					b.InfoHashV2[:12], b.EntryCount, b.DHTRecord != nil, upstream)
			}
		}
		if nostrStore != nil {
			nSynced, nErr := syncUpstreamNostrEventsOnce(ctx, client, nostrStore, upstream)
			if nErr != nil {
				log.Printf("[mirror-sync] upstream nostr event sync from %s failed: %v", upstream, nErr)
			} else if nSynced > 0 {
				log.Printf("[mirror-sync] synced %d verified NIP-35 Nostr event(s) from %s", nSynced, upstream)
			}
		}
	}

	syncOnce()
	ticker := time.NewTicker(5 * time.Minute)
	defer ticker.Stop()
	for {
		select {
		case <-ctx.Done():
			return
		case <-ticker.C:
			syncOnce()
		}
	}
}

func runTrackerScrapeLoop(ctx context.Context, store *catalog.Store) {
	var udpTrackers []string
	for _, tr := range torrentpack.DefaultTrackers {
		if strings.HasPrefix(tr, "udp://") {
			udpTrackers = append(udpTrackers, tr)
		}
	}
	if len(udpTrackers) == 0 {
		return
	}

	scrape := func() {
		hashes := store.ListInfoHashesV1()
		if len(hashes) == 0 {
			return
		}

		// Query ALL configured UDP trackers concurrently (one worker per tracker reusing its
		// BEP-15 connection_id across 74-hash batches with per-tracker circuit breaking) and
		// take max(seeders) / max(leechers) per infohash so peers on any public tracker count.
		sctx, cancel := context.WithTimeout(ctx, 90*time.Second)
		defer cancel()
		rawMerged, responded := tracker.ScrapeAllUDP(sctx, udpTrackers, hashes)

		if len(rawMerged) == 0 {
			log.Printf("[tracker-scrape] warning: 0/%d UDP trackers responded for %d verified swarms", len(udpTrackers), len(hashes))
			return
		}

		merged := make(map[string]catalog.TrackerCounts, len(rawMerged))
		maxSeeders := 0
		totSeeders := 0
		totLeechers := 0
		for h, res := range rawMerged {
			merged[h] = catalog.TrackerCounts{
				Seeders:  res.Seeders,
				Leechers: res.Leechers,
			}
			if res.Seeders > maxSeeders {
				maxSeeders = res.Seeders
			}
			totSeeders += res.Seeders
			totLeechers += res.Leechers
		}
		store.UpdateTrackerScrapeBatch(merged)

		log.Printf("[tracker-scrape] scraped %d verified swarms across %d/%d UDP trackers (max_seeders=%d, total_seeders=%d, active_downloads=%d)",
			len(merged), len(responded), len(udpTrackers), maxSeeders, totSeeders, totLeechers)
	}

	// Scrape immediately shortly after startup so live BitTorrent swarm counts appear within seconds.
	select {
	case <-ctx.Done():
		return
	case <-time.After(3 * time.Second):
		scrape()
	}

	ticker := time.NewTicker(5 * time.Minute)
	defer ticker.Stop()
	for {
		select {
		case <-ctx.Done():
			return
		case <-ticker.C:
			scrape()
		}
	}
}

func isReservedHFUIRoute(seg string) bool {
	switch strings.ToLower(seg) {
	case "tree", "blob", "resolve", "raw", "commit", "commits", "discussions", "viewer", "settings", "edit":
		return true
	default:
		return false
	}
}

func trimPrefixFold(s, prefix string) (string, bool) {
	if len(s) >= len(prefix) && strings.EqualFold(s[:len(prefix)], prefix) {
		return s[len(prefix):], true
	}
	return s, false
}

func normalizeHFInput(repoType, repoID, repoURL string) (string, string) {
	repoType = strings.ToLower(strings.TrimSpace(repoType))
	raw := strings.TrimSpace(repoID)
	if raw == "" {
		raw = strings.TrimSpace(repoURL)
	}
	if idx := strings.IndexAny(raw, "?#"); idx >= 0 {
		raw = raw[:idx]
	}
	candidate := raw
	if rest, ok := trimPrefixFold(candidate, "https://"); ok {
		candidate = rest
	} else if rest, ok := trimPrefixFold(candidate, "http://"); ok {
		candidate = rest
	}
	for _, host := range []string{"huggingface.co/", "www.huggingface.co/", "hf.co/"} {
		if rest, ok := trimPrefixFold(candidate, host); ok {
			raw = rest
			break
		}
	}
	raw = strings.TrimLeft(raw, "/")
	if rest, ok := trimPrefixFold(raw, "datasets/"); ok {
		repoType = "dataset"
		raw = rest
	} else if rest, ok := trimPrefixFold(raw, "models/"); ok {
		repoType = "model"
		raw = rest
	} else if _, ok := trimPrefixFold(raw, "spaces/"); ok {
		return "", ""
	}
	trimmed := strings.Trim(raw, "/")
	parts := strings.Split(trimmed, "/")
	if len(parts) >= 2 {
		if isReservedHFUIRoute(parts[1]) {
			raw = parts[0]
		} else {
			raw = parts[0] + "/" + parts[1]
		}
	} else {
		raw = trimmed
	}
	if repoType != "dataset" {
		repoType = "model"
	}
	return repoType, raw
}

func withSecurityHeaders(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("X-Content-Type-Options", "nosniff")
		w.Header().Set("X-Frame-Options", "DENY")
		w.Header().Set("Referrer-Policy", "no-referrer")
		w.Header().Set("Permissions-Policy", "camera=(), microphone=(), geolocation=(), payment=()")
		w.Header().Set("Content-Security-Policy", "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; font-src 'self'; img-src 'self' data:; connect-src 'self'; object-src 'none'; frame-ancestors 'none'; base-uri 'self'; form-action 'self'")
		next.ServeHTTP(w, r)
	})
}

func withCORS(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		// Public catalog reads stay cross-origin readable. Writes receive no CORS grant so a
		// hostile web page cannot turn visitors' browsers into fake seeders or job spam.
		w.Header().Set("Access-Control-Allow-Origin", "*")
		w.Header().Set("Access-Control-Allow-Methods", "GET, HEAD, OPTIONS")
		if r.Method == http.MethodOptions {
			w.WriteHeader(http.StatusNoContent)
			return
		}
		// Simple POSTs (e.g. text/plain) skip CORS preflight, so also refuse any non-GET/HEAD
		// request that a browser marks as cross-site or sends with a foreign/opaque Origin.
		// CLI, worker, and seeder clients send neither header and are unaffected.
		if r.Method != http.MethodGet && r.Method != http.MethodHead && isCrossSiteBrowserRequest(r) {
			writeError(w, http.StatusForbidden, "cross-origin writes are not accepted")
			return
		}
		next.ServeHTTP(w, r)
	})
}

func isCrossSiteBrowserRequest(r *http.Request) bool {
	if strings.EqualFold(r.Header.Get("Sec-Fetch-Site"), "cross-site") {
		return true
	}
	origin := r.Header.Get("Origin")
	if origin == "" {
		return false
	}
	u, err := url.Parse(origin)
	if err != nil || (u.Scheme != "http" && u.Scheme != "https") || u.Host == "" {
		return true // includes opaque "null" origin from sandboxed iframes
	}
	return !sameHostWithDefaultPort(u.Host, r.Host, u.Scheme)
}

func sameHostWithDefaultPort(originHost, reqHost, scheme string) bool {
	norm := func(h, defPort string) string {
		h = strings.ToLower(strings.TrimSpace(h))
		if host, port, err := net.SplitHostPort(h); err == nil {
			if port == defPort {
				if strings.Contains(host, ":") {
					return "[" + host + "]"
				}
				return host
			}
			return h
		}
		return h
	}
	defPort := "80"
	if strings.EqualFold(scheme, "https") {
		defPort = "443"
	}
	return norm(originHost, defPort) == norm(reqHost, defPort)
}

func withLogging(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		start := time.Now()
		next.ServeHTTP(w, r)
		if strings.HasPrefix(r.URL.Path, "/api/") || strings.HasPrefix(r.URL.Path, "/ws/") {
			log.Printf("[api] %s %q (%s)", r.Method, r.URL.Path, time.Since(start).Round(time.Millisecond))
		}
	})
}

func writeJSON(w http.ResponseWriter, status int, v any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(v)
}

func writeError(w http.ResponseWriter, status int, msg string) {
	writeJSON(w, status, map[string]string{"error": msg})
}

func envOr(key, fallback string) string {
	if v := strings.TrimSpace(os.Getenv(key)); v != "" {
		return v
	}
	return fallback
}

func parseEnvBool(raw string) (val bool, ok bool) {
	switch strings.ToLower(strings.TrimSpace(raw)) {
	case "1", "true", "yes", "on":
		return true, true
	case "0", "false", "no", "off":
		return false, true
	default:
		return false, false
	}
}

func envBoolOr(key string, fallback bool) bool {
	raw := strings.TrimSpace(os.Getenv(key))
	if raw == "" {
		return fallback
	}
	if val, ok := parseEnvBool(raw); ok {
		return val
	}
	return fallback
}

// envBoolStrictOr parses a fail-closed security boolean env var. Unset/empty returns fallback;
// any non-empty unrecognized value returns an error so security flags never silently fail open.
func envBoolStrictOr(key string, fallback bool) (bool, error) {
	raw := strings.TrimSpace(os.Getenv(key))
	if raw == "" {
		return fallback, nil
	}
	if val, ok := parseEnvBool(raw); ok {
		return val, nil
	}
	return false, fmt.Errorf("invalid boolean value %q for %s (expected 1/true/yes/on or 0/false/no/off)", raw, key)
}

func etagMatches(ifNoneMatch, current string) bool {
	if ifNoneMatch == "*" {
		return true
	}
	norm := func(v string) string {
		v = strings.TrimSpace(v)
		v = strings.TrimPrefix(v, "W/")
		return strings.TrimSpace(v)
	}
	want := norm(current)
	for _, part := range strings.Split(ifNoneMatch, ",") {
		if norm(part) == want {
			return true
		}
	}
	return false
}

func acceptsGzip(acceptEncoding string) bool {
	for _, part := range strings.Split(acceptEncoding, ",") {
		tok := strings.TrimSpace(strings.ToLower(part))
		if tok == "" {
			continue
		}
		name, rest, hasParams := strings.Cut(tok, ";")
		if strings.TrimSpace(name) != "gzip" {
			continue
		}
		if hasParams && strings.Contains(strings.ReplaceAll(rest, " ", ""), "q=0") &&
			!strings.Contains(strings.ReplaceAll(rest, " ", ""), "q=0.") {
			return false
		}
		return true
	}
	return false
}

// runDHTRepublishLoop periodically refreshes all verified pre-signed BEP-44 DHT pointers
// stored in the catalog (plus the signed openface:catalog:latest snapshot pointer when
// available) onto Mainline BitTorrent DHT. Never runs under Tor .onion isolation.
func runDHTRepublishLoop(ctx context.Context, store *catalog.Store, catalogRecordFn func() *dhtkeep.Record) {
	srv, err := dhtkeep.StartServer(ctx, ":0", nil)
	if err != nil {
		log.Printf("[openface-dht] failed to start BEP-44 DHT republisher: %v", err)
		return
	}
	defer srv.Close()
	log.Printf("[openface-dht] BEP-44 Mainline DHT republisher active (interval=45m)")

	republishAll := func() {
		if catalogRecordFn != nil && ctx.Err() == nil {
			if catRec := catalogRecordFn(); catRec != nil {
				if _, _, verr := catRec.VerifySelf(nil); verr == nil {
					pctx, cancel := context.WithTimeout(ctx, 10*time.Second)
					_, cerr := dhtkeep.PutRecord(pctx, srv, catRec)
					cancel()
					if cerr != nil {
						log.Printf("[openface-dht] failed to publish signed catalog BEP-44 record (%s, seq=%d): %v",
							syndicate.CatalogDHTSalt, catRec.Seq, cerr)
					} else {
						log.Printf("[openface-dht] published signed catalog BEP-44 record (%s, seq=%d) on Mainline DHT",
							syndicate.CatalogDHTSalt, catRec.Seq)
					}
				}
			}
		}

		recs := store.ListDHTRecords()
		if len(recs) == 0 {
			return
		}
		// Spread puts gently across the 45m window (1.5s–5s per record) so small VPSes keep
		// UDP conntrack tables (<1,000 entries), CPU (<0.5%), and bandwidth (<3 KB/s) tiny.
		pace := (40 * time.Minute) / time.Duration(len(recs))
		if pace < 1500*time.Millisecond {
			pace = 1500 * time.Millisecond
		}
		if pace > 5*time.Second {
			pace = 5 * time.Second
		}
		okCount := 0
		for _, rec := range recs {
			if ctx.Err() != nil {
				return
			}
			pctx, cancel := context.WithTimeout(ctx, 10*time.Second)
			_, perr := dhtkeep.PutRecord(pctx, srv, rec)
			cancel()
			if perr == nil {
				okCount++
			}
			select {
			case <-ctx.Done():
				return
			case <-time.After(pace):
			}
		}
		log.Printf("[openface-dht] BEP-44 republish sweep complete: %d/%d verified pointers refreshed on Mainline DHT (pace=%s)",
			okCount, len(recs), pace.Round(100*time.Millisecond))
	}

	if len(store.ListDHTRecords()) == 0 && (catalogRecordFn == nil || catalogRecordFn() == nil) {
		// Give newly booted read-only mirrors a brief window to complete initial snapshot sync.
		select {
		case <-ctx.Done():
			return
		case <-time.After(30 * time.Second):
		}
	}
	republishAll()
	ticker := time.NewTicker(45 * time.Minute)
	defer ticker.Stop()
	for {
		select {
		case <-ctx.Done():
			return
		case <-ticker.C:
			republishAll()
		}
	}
}

func probeUpstreamRepo(ctx context.Context, client *http.Client, upstreamHF, repoType, repoID string) (status, latestRev string, retryAfter time.Duration, err error) {
	base := strings.TrimRight(strings.TrimSpace(upstreamHF), "/")
	if base == "" {
		base = "https://huggingface.co"
	}
	kind := "models"
	if strings.EqualFold(repoType, "dataset") {
		kind = "datasets"
	}
	parts := strings.Split(strings.Trim(strings.TrimSpace(repoID), "/"), "/")
	if len(parts) != 1 && len(parts) != 2 {
		return "", "", 0, fmt.Errorf("invalid repo id %q", repoID)
	}
	escapedParts := make([]string, len(parts))
	for i, seg := range parts {
		if !isStrictRepoSegment(seg) {
			return "", "", 0, fmt.Errorf("invalid repo id %q", repoID)
		}
		escapedParts[i] = url.PathEscape(seg)
	}
	endpoint := fmt.Sprintf("%s/api/%s/%s?expand[]=sha&expand[]=gated", base, kind, strings.Join(escapedParts, "/"))
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, endpoint, nil)
	if err != nil {
		return "", "", 0, err
	}
	req.Header.Set("Accept", "application/json")
	req.Header.Set("User-Agent", "openface-canary/0.4 (+https://openface.co)")

	resp, err := client.Do(req)
	if err != nil {
		return "", "", 0, err
	}
	defer resp.Body.Close()

	switch resp.StatusCode {
	case http.StatusOK:
		var meta struct {
			SHA   string `json:"sha"`
			Gated any    `json:"gated"`
		}
		if derr := json.NewDecoder(io.LimitReader(resp.Body, 512<<10)).Decode(&meta); derr != nil {
			return "", "", 0, derr
		}
		sha := strings.ToLower(strings.TrimSpace(meta.SHA))
		// Hugging Face returns `"gated": "auto"` or `"gated": "manual"` on gated repos even on HTTP 200.
		if isHFGatedField(meta.Gated) {
			return catalog.UpstreamGated, sha, 0, nil
		}
		return catalog.UpstreamAlive, sha, 0, nil
	case http.StatusNotFound, http.StatusGone, http.StatusUnavailableForLegalReasons:
		_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 4096))
		return catalog.UpstreamDeleted, "", 0, nil
	case http.StatusUnauthorized, http.StatusForbidden:
		_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 4096))
		return catalog.UpstreamGated, "", 0, nil
	case http.StatusTooManyRequests:
		wait := parseHTTPRetryAfter(resp.Header.Get("Retry-After"), 120*time.Second)
		_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 4096))
		return "", "", wait, fmt.Errorf("upstream rate limited (HTTP 429)")
	default:
		_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 4096))
		return "", "", 0, fmt.Errorf("upstream transient HTTP %d", resp.StatusCode)
	}
}

func parseHTTPRetryAfter(hdr string, fallback time.Duration) time.Duration {
	if fallback <= 0 {
		fallback = 60 * time.Second
	}
	ra := strings.TrimSpace(hdr)
	if ra == "" {
		return fallback
	}
	const (
		minRetryAfter = 10 * time.Second
		maxRetryAfter = 900 * time.Second
	)
	if secs, err := strconv.Atoi(ra); err == nil {
		if secs <= 0 {
			return fallback
		}
		d := time.Duration(secs) * time.Second
		if d < minRetryAfter {
			return minRetryAfter
		}
		if d > maxRetryAfter {
			return maxRetryAfter
		}
		return d
	}
	if t, err := http.ParseTime(ra); err == nil {
		d := time.Until(t)
		if d <= 0 {
			return fallback
		}
		if d < minRetryAfter {
			return minRetryAfter
		}
		if d > maxRetryAfter {
			return maxRetryAfter
		}
		return d
	}
	return fallback
}

func isHFGatedField(v any) bool {
	switch x := v.(type) {
	case bool:
		return x
	case string:
		s := strings.ToLower(strings.TrimSpace(x))
		return s != "" && s != "false" && s != "0" && s != "none"
	default:
		return false
	}
}

const (
	maxUpstreamTreePageBytes = 4 << 20  // 4 MiB hard cap per HF tree page
	maxUpstreamTreeFiles     = 10000    // hard cap on files collected across pages
	maxUpstreamTreePages     = 10       // max pagination pages followed via Link: rel="next"
	maxUpstreamCommitBytes   = 64 << 10 // 64 KiB cap for optional commit metadata fetch
)

func linkParamsHasRelNext(paramsStr string) bool {
	n := len(paramsStr)
	start := 0
	inQuote := false
	checkParam := func(seg string) bool {
		seg = strings.TrimSpace(seg)
		if seg == "" {
			return false
		}
		k, v, ok := strings.Cut(seg, "=")
		if !ok || !strings.EqualFold(strings.TrimSpace(k), "rel") {
			return false
		}
		v = strings.TrimSpace(v)
		if len(v) >= 2 && v[0] == '"' && v[len(v)-1] == '"' {
			v = v[1 : len(v)-1]
		}
		for _, tok := range strings.Fields(v) {
			if strings.EqualFold(tok, "next") {
				return true
			}
		}
		return false
	}
	for i := 0; i < n; i++ {
		if paramsStr[i] == '\\' && inQuote && i+1 < n {
			i++
			continue
		}
		if paramsStr[i] == '"' {
			inQuote = !inQuote
		} else if paramsStr[i] == ';' && !inQuote {
			if checkParam(paramsStr[start:i]) {
				return true
			}
			start = i + 1
		}
	}
	return checkParam(paramsStr[start:])
}

func parseNextLinkHeader(headers []string, baseURL *url.URL, expectedPathPrefix string) (nextURL string, found bool, err error) {
	for _, h := range headers {
		i := 0
		n := len(h)
		for i < n {
			for i < n && (h[i] == ' ' || h[i] == '\t' || h[i] == ',') {
				i++
			}
			if i >= n {
				break
			}
			if h[i] != '<' {
				inQuote := false
				for i < n {
					if h[i] == '\\' && inQuote && i+1 < n {
						i += 2
						continue
					}
					if h[i] == '"' {
						inQuote = !inQuote
					} else if h[i] == ',' && !inQuote {
						i++
						break
					}
					i++
				}
				continue
			}
			end := strings.IndexByte(h[i+1:], '>')
			if end < 0 {
				break
			}
			rawTarget := strings.TrimSpace(h[i+1 : i+1+end])
			i = i + 1 + end + 1

			paramStart := i
			inQuote := false
			for i < n {
				if h[i] == '\\' && inQuote && i+1 < n {
					i += 2
					continue
				}
				if h[i] == '"' {
					inQuote = !inQuote
				} else if h[i] == ',' && !inQuote {
					break
				}
				i++
			}
			paramsStr := h[paramStart:i]
			if i < n && h[i] == ',' {
				i++
			}

			if !linkParamsHasRelNext(paramsStr) {
				continue
			}
			if rawTarget == "" {
				return "", true, fmt.Errorf("empty Link rel=next target")
			}
			parsed, perr := baseURL.Parse(rawTarget)
			if perr != nil {
				return "", true, fmt.Errorf("invalid pagination Link %q: %w", rawTarget, perr)
			}
			pathAllowed := parsed.Path == expectedPathPrefix
			if !pathAllowed {
				if strings.HasSuffix(expectedPathPrefix, "/") {
					pathAllowed = strings.HasPrefix(parsed.Path, expectedPathPrefix)
				} else {
					pathAllowed = strings.HasPrefix(parsed.Path, expectedPathPrefix+"/")
				}
			}
			if !strings.EqualFold(parsed.Scheme, baseURL.Scheme) ||
				(parsed.Scheme != "http" && parsed.Scheme != "https") ||
				parsed.User != nil ||
				!sameHostWithDefaultPort(parsed.Host, baseURL.Host, parsed.Scheme) ||
				strings.Contains(parsed.Path, "..") ||
				strings.Contains(parsed.RawPath, "..") ||
				strings.Contains(strings.ToLower(parsed.RawPath), "%2f") ||
				!pathAllowed {
				return "", true, fmt.Errorf("refusing cross-origin or out-of-scope pagination Link %q", rawTarget)
			}
			parsed.Scheme = strings.ToLower(baseURL.Scheme)
			parsed.Host = baseURL.Host
			return parsed.String(), true, nil
		}
	}
	return "", false, nil
}

func parseFirstCommitMeta(raw []byte) (title, date string) {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 {
		return "", ""
	}
	type hfCommit struct {
		Title string `json:"title"`
		Date  string `json:"date"`
	}
	var first hfCommit
	switch trimmed[0] {
	case '[':
		dec := json.NewDecoder(bytes.NewReader(trimmed))
		tok, err := dec.Token()
		if err != nil {
			return "", ""
		}
		if d, ok := tok.(json.Delim); !ok || d != '[' {
			return "", ""
		}
		if !dec.More() {
			return "", ""
		}
		if err := dec.Decode(&first); err != nil {
			return "", ""
		}
	case '{':
		if err := json.Unmarshal(trimmed, &first); err != nil {
			return "", ""
		}
	default:
		return "", ""
	}
	return strings.TrimSpace(first.Title), strings.TrimSpace(first.Date)
}

// probeUpstreamTreeAndCommit fetches a repo's upstream file tree at commitSHA (zero weight bytes
// downloaded) plus best-effort commit title/date for semantic drift classification.
func probeUpstreamTreeAndCommit(
	ctx context.Context,
	client *http.Client,
	upstreamHF, repoType, repoID, commitSHA string,
) ([]catalog.UpstreamTreeFile, string, string, time.Duration, error) {
	base := strings.TrimRight(strings.TrimSpace(upstreamHF), "/")
	if base == "" {
		base = "https://huggingface.co"
	}
	baseURL, err := url.Parse(base)
	if err != nil || (baseURL.Scheme != "http" && baseURL.Scheme != "https") || baseURL.Host == "" {
		return nil, "", "", 0, fmt.Errorf("invalid upstream HF URL %q", upstreamHF)
	}

	var kind string
	switch strings.ToLower(strings.TrimSpace(repoType)) {
	case "model":
		kind = "models"
	case "dataset":
		kind = "datasets"
	default:
		return nil, "", "", 0, fmt.Errorf("invalid repo type %q", repoType)
	}

	parts := strings.Split(strings.Trim(strings.TrimSpace(repoID), "/"), "/")
	if len(parts) != 1 && len(parts) != 2 {
		return nil, "", "", 0, fmt.Errorf("invalid repo id %q", repoID)
	}
	escapedParts := make([]string, len(parts))
	for i, seg := range parts {
		if !isStrictRepoSegment(seg) {
			return nil, "", "", 0, fmt.Errorf("invalid repo id %q", repoID)
		}
		escapedParts[i] = url.PathEscape(seg)
	}
	escapedRepo := strings.Join(escapedParts, "/")

	sha := strings.ToLower(strings.TrimSpace(commitSHA))
	if !isHex40(sha) {
		return nil, "", "", 0, fmt.Errorf("invalid commit sha %q", commitSHA)
	}

	type hfTreeItem struct {
		Type string `json:"type"`
		Path string `json:"path"`
		Size int64  `json:"size"`
		OID  string `json:"oid"`
		LFS  *struct {
			OID  string `json:"oid"`
			Size int64  `json:"size"`
		} `json:"lfs"`
	}

	escapedSHA := url.PathEscape(sha)
	expectedPrefix := strings.TrimRight(baseURL.Path, "/") + "/api/" + kind + "/" + escapedRepo + "/tree/" + escapedSHA
	nextEndpoint := fmt.Sprintf("%s/api/%s/%s/tree/%s?recursive=1", strings.TrimRight(baseURL.String(), "/"), kind, escapedRepo, escapedSHA)
	seenEndpoints := make(map[string]bool, maxUpstreamTreePages)
	files := make([]catalog.UpstreamTreeFile, 0, 64)

	for page := 0; nextEndpoint != ""; page++ {
		if seenEndpoints[nextEndpoint] {
			return nil, "", "", 0, errors.New("cyclic upstream tree pagination Link")
		}
		if page >= maxUpstreamTreePages {
			return nil, "", "", 0, fmt.Errorf("upstream tree truncated (>%d pages)", maxUpstreamTreePages)
		}
		seenEndpoints[nextEndpoint] = true

		req, err := http.NewRequestWithContext(ctx, http.MethodGet, nextEndpoint, nil)
		if err != nil {
			return nil, "", "", 0, err
		}
		req.Header.Set("Accept", "application/json")
		req.Header.Set("User-Agent", "openface-canary/0.5 (+https://openface.co)")

		resp, err := client.Do(req)
		if err != nil {
			return nil, "", "", 0, err
		}
		if resp.StatusCode != http.StatusOK {
			var retryAfter time.Duration
			if resp.StatusCode == http.StatusTooManyRequests || resp.StatusCode == http.StatusServiceUnavailable {
				retryAfter = parseHTTPRetryAfter(resp.Header.Get("Retry-After"), 60*time.Second)
			}
			_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 4096))
			resp.Body.Close()
			return nil, "", "", retryAfter, fmt.Errorf("upstream tree HTTP %d", resp.StatusCode)
		}
		raw, rerr := io.ReadAll(io.LimitReader(resp.Body, maxUpstreamTreePageBytes+1))
		linkHeaders := resp.Header.Values("Link")
		resp.Body.Close()
		if rerr != nil {
			return nil, "", "", 0, rerr
		}
		if len(raw) > maxUpstreamTreePageBytes {
			return nil, "", "", 0, fmt.Errorf("upstream tree response exceeded %d byte limit", maxUpstreamTreePageBytes)
		}

		trimmedRaw := bytes.TrimSpace(raw)
		if len(trimmedRaw) == 0 || trimmedRaw[0] != '[' {
			return nil, "", "", 0, fmt.Errorf("upstream tree response is not a JSON array")
		}
		var items []hfTreeItem
		if derr := json.Unmarshal(trimmedRaw, &items); derr != nil {
			return nil, "", "", 0, fmt.Errorf("decode upstream tree JSON: %w", derr)
		}
		for _, item := range items {
			if !strings.EqualFold(strings.TrimSpace(item.Type), "file") {
				continue
			}
			if strings.TrimSpace(item.Path) == "" {
				continue
			}
			if len(files) >= maxUpstreamTreeFiles {
				return nil, "", "", 0, fmt.Errorf("upstream tree truncated (>%d files)", maxUpstreamTreeFiles)
			}
			sz := item.Size
			sha256Hex := ""
			if item.LFS != nil {
				if item.LFS.Size > 0 {
					sz = item.LFS.Size
				}
				cand := strings.ToLower(strings.TrimSpace(item.LFS.OID))
				if isHex64(cand) {
					sha256Hex = cand
				}
			}
			if sz < 0 {
				sz = 0
			}
			files = append(files, catalog.UpstreamTreeFile{
				Path:      item.Path,
				SizeBytes: sz,
				SHA256:    sha256Hex,
			})
		}

		nextEndpoint = ""
		if len(linkHeaders) > 0 {
			nxt, found, lerr := parseNextLinkHeader(linkHeaders, baseURL, expectedPrefix)
			if lerr != nil {
				return nil, "", "", 0, lerr
			}
			if found {
				if seenEndpoints[nxt] {
					return nil, "", "", 0, errors.New("cyclic upstream tree pagination Link")
				}
				if len(files) >= maxUpstreamTreeFiles {
					return nil, "", "", 0, fmt.Errorf("upstream tree truncated (>%d files)", maxUpstreamTreeFiles)
				}
				if page+1 >= maxUpstreamTreePages {
					return nil, "", "", 0, fmt.Errorf("upstream tree truncated (>%d pages)", maxUpstreamTreePages)
				}
				nextEndpoint = nxt
			}
		}
	}

	// Best-effort commit metadata fetch (bounded 64 KiB; failure or 404 still succeeds with empty fields).
	var commitTitle, commitDate string
	var commitRetryAfter time.Duration
	commitsURL := fmt.Sprintf("%s/api/%s/%s/commits/%s", base, kind, escapedRepo, sha)
	if cReq, cerr := http.NewRequestWithContext(ctx, http.MethodGet, commitsURL, nil); cerr == nil {
		cReq.Header.Set("Accept", "application/json")
		cReq.Header.Set("User-Agent", "openface-canary/0.5 (+https://openface.co)")
		if cResp, derr := client.Do(cReq); derr == nil {
			if cResp.StatusCode == http.StatusOK {
				rawCommit, rerr := io.ReadAll(io.LimitReader(cResp.Body, maxUpstreamCommitBytes))
				if rerr == nil {
					commitTitle, commitDate = parseFirstCommitMeta(rawCommit)
				}
			} else {
				if cResp.StatusCode == http.StatusTooManyRequests || cResp.StatusCode == http.StatusServiceUnavailable {
					commitRetryAfter = parseHTTPRetryAfter(cResp.Header.Get("Retry-After"), 60*time.Second)
				}
				_, _ = io.Copy(io.Discard, io.LimitReader(cResp.Body, 4096))
			}
			cResp.Body.Close()
		}
	}

	return files, commitTitle, commitDate, commitRetryAfter, nil
}

type canaryOptions struct {
	autoRefreshDrift bool
	readOnly         bool
	refreshCooldown  time.Duration
	onRescued        func(catalog.Entry)
}

// processCanaryCheck executes one upstream liveness + semantic drift check for (repoType, repoID).
// When upstream advances to a new 40-hex commit SHA, it performs a zero-download tree probe to
// classify the mutation. When opts.autoRefreshDrift is enabled on a writable primary gateway,
// drifted Tier-0 or Official Org single-archive repos are ONLY auto-enqueued when the semantic
// drift for that exact SHA is classified SafeAutoRefresh (config_fix / weights_added) at most
// once per repo per refreshCooldown (24h).
func processCanaryCheck(
	ctx context.Context,
	client *http.Client,
	store *catalog.Store,
	upstreamHF, repoType, repoID string,
	opts canaryOptions,
	autoRefreshLast map[string]time.Time,
	now time.Time,
) (retryAfter time.Duration, drifted bool, autoEnqueued bool, err error) {
	if now.IsZero() {
		now = time.Now().UTC()
	}
	if entry, _, found := store.GetSubsetWithSubsets(repoType, repoID, "", true); found && catalog.IsBitTorrentNativeEntry(entry) {
		return 0, false, false, nil
	}
	obs, latestRev, retryAfter, err := probeUpstreamRepo(ctx, client, upstreamHF, repoType, repoID)
	if err != nil {
		return retryAfter, false, false, err
	}
	if obs == "" {
		return 0, false, false, nil
	}

	changed, confirmed := store.RecordUpstreamCheck(repoType, repoID, obs, latestRev, now)
	if changed && catalog.IsRescuedUpstream(confirmed) {
		log.Printf("[upstream-canary] RESCUED CONFIRMED: %s/%s is %s upstream — promoted to rescue priority",
			repoType, repoID, confirmed)
		if opts.onRescued != nil {
			if rescuedEntry, _, found := store.GetSubsetWithSubsets(repoType, repoID, "", true); found && rescuedEntry != nil {
				opts.onRescued(*rescuedEntry)
			}
		}
	}

	if obs != catalog.UpstreamAlive && obs != catalog.UpstreamModified {
		return 0, false, false, nil
	}

	entry, subsets, ok := store.GetSubsetWithSubsets(repoType, repoID, "", true)
	if !ok || entry == nil || !entry.HasTorrentBlob || !entry.UpstreamAhead {
		return 0, false, false, nil
	}
	drifted = true

	wantType := strings.ToLower(strings.TrimSpace(repoType))
	if wantType == "" {
		wantType = "model"
	}
	sha := strings.ToLower(strings.TrimSpace(entry.UpstreamCommitSHA))
	currentDrift := entry.Drift
	if isHex40(sha) && len(subsets) <= 1 && entry.Manifest.Subset == "" {
		if currentDrift == nil || !strings.EqualFold(currentDrift.UpstreamCommitSHA, sha) {
			treeFiles, commitTitle, commitDate, treeRetryAfter, treeErr := probeUpstreamTreeAndCommit(ctx, client, upstreamHF, wantType, repoID, sha)
			if treeRetryAfter > retryAfter {
				retryAfter = treeRetryAfter
			}
			if treeErr != nil {
				log.Printf("[upstream-canary] tree probe failed for %s/%s (%s) — failing closed (skipping auto-refresh): %v",
					wantType, repoID, sha[:12], treeErr)
				currentDrift = nil
			} else {
				drift := catalog.ClassifyUpstreamDiff(entry.Manifest, treeFiles, sha, commitTitle, commitDate, now)
				store.RecordUpstreamDriftSummary(wantType, repoID, drift)
				currentDrift = &drift
				switch drift.Class {
				case catalog.DriftDocsOnly:
					log.Printf("[upstream-canary] docs-only drift for %s/%s (%s) — skipping auto-refresh to preserve swarm",
						wantType, repoID, sha[:12])
				case catalog.DriftWeightsModified:
					log.Printf("[upstream-canary] weights modified upstream for %s/%s (%s) — holding auto-refresh",
						wantType, repoID, sha[:12])
				case catalog.DriftDestructiveOrUnsafe:
					log.Printf("[upstream-canary] DESTRUCTIVE/UNSAFE upstream mutation detected for %s/%s (%s: %s) — original verified revision protected",
						wantType, repoID, sha[:12], drift.Summary)
				}
			}
		}
	}

	if !opts.autoRefreshDrift || opts.readOnly {
		return retryAfter, drifted, false, nil
	}
	// Only auto-refresh Tier-0 or Official Org single-archive repos (skip multi-subset TB datasets).
	if len(subsets) > 1 || entry.Manifest.Subset != "" || (entry.Manifest.Tier != 0 && !entry.VerifiedOrg) {
		return retryAfter, drifted, false, nil
	}
	if !isHex40(sha) {
		return retryAfter, drifted, false, nil
	}
	// Hard Safety Gate: fail closed unless semantic drift for this exact SHA is explicitly safe.
	if currentDrift == nil || !strings.EqualFold(currentDrift.UpstreamCommitSHA, sha) || !currentDrift.SafeAutoRefresh {
		return retryAfter, drifted, false, nil
	}

	cooldown := opts.refreshCooldown
	if cooldown <= 0 {
		cooldown = 24 * time.Hour
	}
	wantID := strings.ToLower(strings.Trim(strings.TrimSpace(repoID), "/"))
	repoKey := wantType + ":" + wantID
	if autoRefreshLast != nil {
		if last, exists := autoRefreshLast[repoKey]; exists && now.Sub(last) < cooldown {
			return retryAfter, drifted, false, nil
		}
	}
	// Inspect all retained persisted archive jobs (<=500) so process restarts never bypass cooldown or spam the queue.
	for _, job := range store.ListArchiveJobs(0) {
		if job == nil {
			continue
		}
		jType := strings.ToLower(strings.TrimSpace(job.RepoType))
		if jType == "" {
			jType = "model"
		}
		jID := strings.ToLower(strings.Trim(strings.TrimSpace(job.RepoID), "/"))
		if jType != wantType || jID != wantID {
			continue
		}
		if job.Status == "queued" || job.Status == "indexing" {
			if autoRefreshLast != nil {
				autoRefreshLast[repoKey] = now
			}
			return retryAfter, drifted, false, nil
		}
		refTime := job.UpdatedAt
		if refTime.IsZero() || job.CreatedAt.After(refTime) {
			refTime = job.CreatedAt
		}
		if !refTime.IsZero() && now.Sub(refTime) < cooldown {
			if autoRefreshLast != nil {
				autoRefreshLast[repoKey] = refTime
			}
			return retryAfter, drifted, false, nil
		}
	}

	// Record cooldown before submitting so transient submit errors cannot spam the queue on every tick.
	if autoRefreshLast != nil {
		autoRefreshLast[repoKey] = now
	}
	if _, jerr := store.SubmitArchiveJob(repoType, repoID, sha, "upstream-canary"); jerr != nil {
		log.Printf("[upstream-canary] auto-refresh enqueue skipped for %s/%s@%s: %v", repoType, repoID, sha[:12], jerr)
		return retryAfter, drifted, false, nil
	}
	log.Printf("[upstream-canary] auto-enqueued drift refresh for %s/%s -> %s", repoType, repoID, sha[:12])
	return retryAfter, drifted, true, nil
}

func runUpstreamCanaryLoop(ctx context.Context, store *catalog.Store, upstreamHF string, interval time.Duration, opts canaryOptions) {
	client := newSafeUpstreamHTTPClient(upstreamHF, 12*time.Second)
	if tr, ok := client.Transport.(*http.Transport); ok {
		defer tr.CloseIdleConnections()
	}
	const (
		minRecheckAge = 30 * time.Minute
		errorBackoff  = 20 * time.Minute
	)
	skipUntil := make(map[string]time.Time)
	autoRefreshLast := make(map[string]time.Time)
	log.Printf("[upstream-canary] monitoring upstream availability (interval=%s, min_recheck=%s, confirmations=%d/%s, auto_refresh_drift=%v)",
		interval, minRecheckAge, catalog.CanaryMinConfirmations, catalog.CanaryMinConfirmSpan, opts.autoRefreshDrift && !opts.readOnly)

	timer := time.NewTimer(15 * time.Second)
	defer timer.Stop()

	for {
		select {
		case <-ctx.Done():
			return
		case <-timer.C:
		}

		now := time.Now().UTC()
		for k, until := range skipUntil {
			if !now.Before(until) {
				delete(skipUntil, k)
			}
		}
		cooldown := opts.refreshCooldown
		if cooldown <= 0 {
			cooldown = 24 * time.Hour
		}
		for k, ts := range autoRefreshLast {
			if now.Sub(ts) >= cooldown {
				delete(autoRefreshLast, k)
			}
		}

		nextWait := interval
		repoType, repoID, ok := store.NextCanaryTarget(now, minRecheckAge, skipUntil)
		if ok {
			pctx, cancel := context.WithTimeout(ctx, 30*time.Second)
			retryAfter, _, _, err := processCanaryCheck(pctx, client, store, upstreamHF, repoType, repoID, opts, autoRefreshLast, time.Now().UTC())
			cancel()
			if err != nil || retryAfter > 0 {
				// Back off this single failing/rate-limited repo so it never head-of-line starves the catalog.
				skipKey := strings.ToLower(repoType + ":" + strings.Trim(repoID, "/"))
				backoff := errorBackoff
				if retryAfter > backoff {
					backoff = retryAfter
				}
				skipUntil[skipKey] = time.Now().UTC().Add(backoff)
				if retryAfter > nextWait {
					nextWait = retryAfter
				}
			}
		}
		timer.Reset(nextWait)
	}
}

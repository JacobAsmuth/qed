use std::{cell::{Cell, RefCell}, collections::{HashMap, VecDeque}, io::{self, Write}, mem::MaybeUninit, net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr}, str::FromStr, thread, time::{Duration, Instant}};
use std::sync::{atomic::{AtomicBool, AtomicUsize, Ordering}, Arc, Condvar, Mutex, OnceLock, RwLock};

use crate::lean_ffi::*;
use crate::{HandleTable, WakeFd, available_cpus, close_fd, is_wouldblock, last_errno, lock_unpoison, read_fd_uninit, read_unpoison, set_sockopt, wait_unpoison, write_unpoison};

const MAX_REQ_HDR_BYTES: usize = 65536;
const MAX_REQ_HEADERS: usize = 96;
const MAX_REQ_BODY_BYTES: usize = 32 * 1024 * 1024;
const MAX_INLINE_BODY_BYTES: usize = 65536;
const MAX_HDR_PHASE_RX_BYTES: usize = MAX_REQ_HDR_BYTES + MAX_INLINE_BODY_BYTES + 4096;
const MAX_WS_RX_BUF_BYTES: usize = 8 * 1024 * 1024;
const MAX_RX_BUF_BYTES: usize = 34 * 1024 * 1024;
const MAX_TOTAL_RX_BYTES: usize = 128 * 1024 * 1024;
const MAX_TX_BUF_BYTES: usize = 8 * 1024 * 1024;
const MAX_CONNS_PER_WORKER: usize = 4096;
const MAX_TX_SEND_ITERS: usize = 16;
const STACK_COALESCE_MAX: usize = 512;
const POLL_BATCH: usize = 512;
const COMPACT_THRESHOLD: usize = 65536;
const BODY_BLOCKED_BIT: usize = 1 << 29;
const TOKEN_LISTEN: u64 = 1;
const TOKEN_WAKE: u64 = 2;
const MAX_TRUSTED_HOPS: usize = 16;
const RL_SHARDS: usize = 16;
const RL_MAX_ENTRIES_PER_SHARD: usize = 4096;
const RL_EVICT_BATCH: usize = 256;
const MAX_RL_RULES: usize = 8;

#[derive(Copy, Clone)]
struct ServerTimeouts {
    header: Duration,
    body: Duration,
    idle: Duration,
    tx_stall: Duration,
    ws_idle: Duration,
    ws_ping: Duration,
    sweep_interval: Duration,
}
impl Default for ServerTimeouts {
    fn default() -> Self {
        Self {
            header: Duration::from_secs(10),
            body: Duration::from_secs(30),
            idle: Duration::from_secs(30),
            tx_stall: Duration::from_secs(15),
            ws_idle: Duration::from_secs(75),
            ws_ping: Duration::from_secs(25),
            sweep_interval: Duration::from_secs(1),
        }
    }
}

#[inline] fn normalize_ip(ip: IpAddr) -> IpAddr {
    match ip { IpAddr::V6(v6) => v6.to_ipv4_mapped().map_or(IpAddr::V6(v6), IpAddr::V4), v4 => v4 }
}

fn is_trusted_proxy_peer(ip: IpAddr) -> bool {
    match normalize_ip(ip) {
        IpAddr::V4(v4) => v4.is_loopback() || v4.is_private() || v4.is_link_local() || (v4.octets()[0] == 100 && (v4.octets()[1] & 0xC0) == 64),
        IpAddr::V6(v6) => v6.is_loopback() || ((v6.segments()[0] & 0xFE00) == 0xFC00) || ((v6.segments()[0] & 0xFFC0) == 0xFE80),
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
struct ProxyTrust { hops: usize }
impl ProxyTrust {
    fn new(hops: usize) -> Self { Self { hops: hops.min(MAX_TRUSTED_HOPS) } }
    #[inline] fn hops_for(&self, peer_ip: IpAddr) -> usize { if self.hops > 0 && is_trusted_proxy_peer(peer_ip) { self.hops } else { 0 } }
}

fn decode_rate_limit_rules(bytes: &[u8]) -> Vec<(u64, u64, u64)> {
    bytes.chunks_exact(24).take(MAX_RL_RULES).filter_map(|c| {
        let req = u64::from_le_bytes(c[0..8].try_into().ok()?);
        let win = u64::from_le_bytes(c[8..16].try_into().ok()?);
        let burst = u64::from_le_bytes(c[16..24].try_into().ok()?);
        (req > 0 && win > 0).then_some((req, win, burst.max(1)))
    }).collect()
}

/// Resolves compiled-in rate-limit rules and `proxy_hops` (`proxy_hops == u8::MAX` auto-detects Cloud Run `K_SERVICE`).
fn resolve_rate_limit_config(rl_rules: &[(u64, u64, u64)], proxy_hops: u8, k_service: Option<&str>) -> (Vec<(u64, u64, u64)>, ProxyTrust) {
    let hops = if proxy_hops == u8::MAX {
        usize::from(k_service.is_some_and(|s| !s.trim().is_empty()))
    } else {
        (proxy_hops as usize).min(MAX_TRUSTED_HOPS)
    };
    let rules = rl_rules.iter().copied().filter(|&(r, w, _)| r > 0 && w > 0).take(MAX_RL_RULES)
        .map(|(r, w, b)| (r, w, b.max(1))).collect();
    (rules, ProxyTrust::new(hops))
}

// ---- Sharded Per-IP Multi-Scale Token-Bucket Rate Limiter ----

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
struct RlRule { requests: u64, window_ms: u64, burst_units: u64 }
struct IpBucket { last_ms: u64, tokens: [u64; MAX_RL_RULES] }
struct RlShard { map: HashMap<IpAddr, IpBucket>, last_prune_ms: u64 }
/// Multi-scale token bucket using `1 request = window_ms` sub-tokens per scale, so `elapsed_ms` refills
/// `elapsed_ms * requests` sub-tokens with exact integer rational arithmetic. Checks all scales atomically
/// before deducting so a rejection at one time scale never consumes tokens from another.
struct RateLimiter {
    rules: [RlRule; MAX_RL_RULES],
    rule_count: usize,
    init_tokens: [u64; MAX_RL_RULES],
    prune_idle_ms: u64,
    epoch: Instant,
    shards: [Mutex<RlShard>; RL_SHARDS],
}
#[cold] #[inline(never)]
fn evict_oldest(map: &mut HashMap<IpAddr, IpBucket>) {
    let batch = RL_EVICT_BATCH.min(map.len());
    let mut heap: Vec<(u64, IpAddr)> = Vec::with_capacity(batch);
    let sift = |h: &mut [(u64, IpAddr)], mut i: usize| loop {
        let (l, mut m) = (2 * i + 1, i);
        if l < h.len() && h[l].0 > h[m].0 { m = l; }
        if l + 1 < h.len() && h[l + 1].0 > h[m].0 { m = l + 1; }
        if m == i { break; }
        h.swap(i, m); i = m;
    };
    for (&k, b) in map.iter() {
        if heap.len() < batch { heap.push((b.last_ms, k)); if heap.len() == batch { for i in (0..batch / 2).rev() { sift(&mut heap, i); } } }
        else if b.last_ms < heap[0].0 { heap[0] = (b.last_ms, k); sift(&mut heap, 0); }
    }
    for (_, k) in heap { map.remove(&k); }
}

impl RateLimiter {
    fn new_multi(specs: &[(u64, u64, u64)]) -> Self {
        let mut rules = [RlRule { requests: 1, window_ms: 1, burst_units: 1 }; MAX_RL_RULES];
        let mut init_tokens = [0u64; MAX_RL_RULES];
        let mut prune_idle_ms = 60_000u64;
        let rule_count = specs.len().clamp(1, MAX_RL_RULES);
        for (i, &(r, w, b)) in specs.iter().take(MAX_RL_RULES).enumerate() {
            let (requests, window_ms, burst) = (r.max(1), w.max(1), b.max(1));
            let burst_units = (burst as u128).saturating_mul(window_ms as u128).min(u64::MAX as u128) as u64;
            let full_refill_ms = (burst_units as u128).div_ceil(requests as u128).min(86_400_000) as u64;
            rules[i] = RlRule { requests, window_ms, burst_units };
            init_tokens[i] = burst_units;
            if full_refill_ms > prune_idle_ms { prune_idle_ms = full_refill_ms; }
        }
        Self {
            rules, rule_count, init_tokens, prune_idle_ms,
            epoch: Instant::now(), shards: std::array::from_fn(|_| Mutex::new(RlShard { map: HashMap::new(), last_prune_ms: 0 })),
        }
    }
    fn from_config(rl_bytes: &[u8], proxy_hops: u8) -> (Option<Arc<Self>>, ProxyTrust) {
        let ksvc = std::env::var("K_SERVICE").ok();
        let decoded = decode_rate_limit_rules(rl_bytes);
        let (rules, trust) = resolve_rate_limit_config(&decoded, proxy_hops, ksvc.as_deref());
        ((!rules.is_empty()).then(|| Arc::new(Self::new_multi(&rules))), trust)
    }
    #[inline] fn shard_idx(ip: IpAddr) -> usize {
        let fnv = |bs: &[u8]| bs.iter().fold(0xcbf29ce484222325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x100000001b3));
        (match normalize_ip(ip) { IpAddr::V4(v4) => fnv(&v4.octets()), IpAddr::V6(v6) => fnv(&v6.octets()) } as usize) & (RL_SHARDS - 1)
    }
    fn check(&self, ip: IpAddr) -> Result<(), u64> { self.check_at(ip, self.epoch.elapsed().as_millis() as u64) }
    fn check_at(&self, ip: IpAddr, now_ms: u64) -> Result<(), u64> {
        let ip = normalize_ip(ip);
        let mut shard = lock_unpoison(&self.shards[Self::shard_idx(ip)]);
        if !shard.map.contains_key(&ip) && shard.map.len() >= RL_MAX_ENTRIES_PER_SHARD {
            if now_ms >= shard.last_prune_ms.saturating_add(1_000) {
                let cutoff = now_ms.saturating_sub(self.prune_idle_ms);
                shard.map.retain(|_, b| b.last_ms >= cutoff);
                shard.last_prune_ms = now_ms;
            }
            if shard.map.len() >= RL_MAX_ENTRIES_PER_SHARD { evict_oldest(&mut shard.map); }
        }
        let b = shard.map.entry(ip).or_insert(IpBucket { last_ms: now_ms, tokens: self.init_tokens });
        let elapsed = now_ms.saturating_sub(b.last_ms);
        if elapsed > 0 {
            for i in 0..self.rule_count {
                let r = self.rules[i];
                let added = (elapsed as u128).saturating_mul(r.requests as u128);
                b.tokens[i] = (b.tokens[i] as u128).saturating_add(added).min(r.burst_units as u128) as u64;
            }
            b.last_ms = now_ms;
        }
        let mut max_wait_ms: u128 = 0;
        for i in 0..self.rule_count {
            let r = self.rules[i];
            if b.tokens[i] < r.window_ms {
                let wait_ms = ((r.window_ms - b.tokens[i]) as u128).div_ceil(r.requests as u128);
                if wait_ms > max_wait_ms { max_wait_ms = wait_ms; }
            }
        }
        if max_wait_ms > 0 { return Err(max_wait_ms.div_ceil(1000).max(1) as u64); }
        for i in 0..self.rule_count { b.tokens[i] -= self.rules[i].window_ms; }
        Ok(())
    }
}

// ---- Pre-FFI HTTP Head Framing Validation, Health Probes & Anti-Spoof XFF ----

const HTTP_TOKEN: [bool; 256] = {
    let (mut t, mut i) = ([false; 256], 0usize);
    while i < 256 { t[i] = matches!(i as u8, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' | b'-' | b'.' | b'^' | b'_' | b'`' | b'|' | b'~'); i += 1; }
    t
};
#[inline] fn is_http_token_byte(b: u8) -> bool { HTTP_TOKEN[b as usize] }
#[inline] fn is_ows(b: u8) -> bool { b == b' ' || b == b'\t' }
#[inline] fn trim_ows(mut s: &[u8]) -> &[u8] {
    while let Some(&b) = s.first() { if is_ows(b) { s = &s[1..]; } else { break; } }
    while let Some(&b) = s.last() { if is_ows(b) { s = &s[..s.len() - 1]; } else { break; } }
    s
}
fn parse_strict_u64_bytes(s: &[u8]) -> Option<u64> {
    if s.is_empty() { return None; }
    let mut acc = 0u64;
    for &b in s { if !b.is_ascii_digit() { return None; } acc = acc.checked_mul(10)?.checked_add((b - b'0') as u64)?; }
    Some(acc)
}
fn parse_xff_ip(raw: &[u8]) -> Option<IpAddr> {
    let s = std::str::from_utf8(trim_ows(raw)).ok()?; if s.is_empty() { return None; }
    IpAddr::from_str(s).or_else(|_| SocketAddr::from_str(s).map(|sa| sa.ip()))
        .or_else(|_| s.strip_prefix('[').and_then(|x| x.strip_suffix(']')).ok_or(()).and_then(|x| IpAddr::from_str(x).map_err(|_| ()))).ok().map(normalize_ip)
}

#[derive(Debug, Eq, PartialEq)] struct HeadCheck { is_health_probe: bool, client_ip: IpAddr, content_len: usize }
#[derive(Debug, Eq, PartialEq)] enum HeadReject { BadRequest(&'static str), PayloadTooLarge, HeadersTooLarge, NotImplemented(&'static str) }

fn scan_crlf_line(head: &[u8], mut i: usize) -> Result<(&[u8], usize), HeadReject> {
    let pos = i;
    while i < head.len() {
        match head[i] {
            0 => return Err(HeadReject::BadRequest("invalid NUL byte in headers\r\n")),
            b'\n' => return Err(HeadReject::BadRequest("bare LF in headers\r\n")),
            b'\r' => return if i + 1 < head.len() && head[i + 1] == b'\n' { Ok((&head[pos..i], i + 2)) } else { Err(HeadReject::BadRequest("bare CR in headers\r\n")) },
            _ => i += 1,
        }
    }
    Ok((&head[pos..], head.len()))
}

#[cold] #[inline(never)]
fn reject_malformed_header_line(head: &[u8], pos: usize, hdr_count: usize) -> HeadReject {
    let line = match scan_crlf_line(head, pos) { Ok((l, _)) => l, Err(e) => return e };
    if hdr_count >= MAX_REQ_HEADERS { return HeadReject::HeadersTooLarge; }
    if line.first().is_some_and(|&b| is_ows(b)) { return HeadReject::BadRequest("obsolete line folding not allowed\r\n"); }
    let Some(colon) = line.iter().position(|&b| b == b':') else { return HeadReject::BadRequest("malformed header\r\n"); };
    let name = &line[..colon];
    if name.is_empty() || !name.iter().all(|&b| is_http_token_byte(b)) { return HeadReject::BadRequest("invalid header name\r\n"); }
    HeadReject::BadRequest("invalid header value\r\n")
}

fn inspect_request_head(head: &[u8], peer_ip: IpAddr, proxy_trust: ProxyTrust) -> Result<HeadCheck, HeadReject> {
    if head.len() > MAX_REQ_HDR_BYTES { return Err(HeadReject::HeadersTooLarge); }
    if head.is_empty() { return Err(HeadReject::BadRequest("malformed request line\r\n")); }
    let (req_line, mut pos) = scan_crlf_line(head, 0)?;
    let Some(sp1) = req_line.iter().position(|&b| b == b' ') else { return Err(HeadReject::BadRequest("malformed request line\r\n")); };
    let rest1 = &req_line[sp1 + 1..];
    let Some(sp2_rel) = rest1.iter().position(|&b| b == b' ') else { return Err(HeadReject::BadRequest("malformed request line\r\n")); };
    let (method, target, version) = (&req_line[..sp1], &rest1[..sp2_rel], &rest1[sp2_rel + 1..]);
    if method.is_empty() || !method.iter().all(|&b| is_http_token_byte(b)) || target.is_empty() || target.iter().any(|&b| b <= 0x20 || b == 0x7F) {
        return Err(HeadReject::BadRequest("malformed request line\r\n"));
    }
    let is_http11 = match version { b"HTTP/1.1" => true, b"HTTP/1.0" => false, _ => return Err(HeadReject::BadRequest("unsupported HTTP version\r\n")) };
    let is_health_probe = (method == b"GET" || method == b"HEAD") && matches!(target, b"/_qed/health" | b"/healthz" | b"/readyz");
    let (hops, mut xff_ring, mut xff_total) = (proxy_trust.hops_for(peer_ip), [&[][..]; MAX_TRUSTED_HOPS], 0usize);
    let (mut hdr_count, mut host_count, mut auth_count, mut has_te, mut content_len) = (0usize, 0usize, 0usize, false, None::<u64>);

    while pos < head.len() {
        let mut i = pos;
        while i < head.len() && HTTP_TOKEN[head[i] as usize] { i += 1; }
        if i == pos || i >= head.len() || head[i] != b':' { return Err(reject_malformed_header_line(head, pos, hdr_count)); }
        let (name, mut vs) = (&head[pos..i], i + 1);
        while vs < head.len() && is_ows(head[vs]) { vs += 1; }
        let mut ve = vs;
        while ve < head.len() && ((head[ve] >= 0x20 && head[ve] != 0x7F) || head[ve] == b'\t') { ve += 1; }
        pos = if ve == head.len() { ve } else if ve + 1 < head.len() && head[ve] == b'\r' && head[ve + 1] == b'\n' { ve + 2 } else { return Err(reject_malformed_header_line(head, pos, hdr_count)); };
        if hdr_count >= MAX_REQ_HEADERS { return Err(HeadReject::HeadersTooLarge); }
        let mut vt = ve; while vt > vs && is_ows(head[vt - 1]) { vt -= 1; }
        let val = &head[vs..vt]; hdr_count += 1;
        match name.len() {
            4 if name.eq_ignore_ascii_case(b"host") => {
                if val.is_empty() || val.iter().any(|&b| b <= 0x20 || b == 0x7F || matches!(b, b'/' | b'\\' | b'@' | b'?' | b'#')) { return Err(HeadReject::BadRequest("invalid Host header\r\n")); }
                host_count += 1; if host_count > 1 { return Err(HeadReject::BadRequest("duplicate Host header\r\n")); }
            }
            13 if name.eq_ignore_ascii_case(b"authorization") => { auth_count += 1; if auth_count > 1 { return Err(HeadReject::BadRequest("duplicate Authorization header\r\n")); } }
            14 if name.eq_ignore_ascii_case(b"content-length") => {
                let Some(cl) = parse_strict_u64_bytes(val) else { return Err(HeadReject::BadRequest("invalid Content-Length\r\n")); };
                if content_len.is_some_and(|prev| prev != cl) { return Err(HeadReject::BadRequest("conflicting Content-Length headers\r\n")); }
                content_len = Some(cl);
            }
            15 if hops > 0 && name.eq_ignore_ascii_case(b"x-forwarded-for") => for seg in val.split(|&b| b == b',') { xff_ring[xff_total % hops] = trim_ows(seg); xff_total += 1; },
            17 if name.eq_ignore_ascii_case(b"transfer-encoding") => { has_te = true; }
            _ => {}
        }
    }

    if has_te && content_len.is_some() { return Err(HeadReject::BadRequest("conflicting Transfer-Encoding and Content-Length\r\n")); }
    if has_te { return Err(HeadReject::NotImplemented("Transfer-Encoding not supported\r\n")); }
    if content_len.is_some_and(|cl| cl > MAX_REQ_BODY_BYTES as u64) { return Err(HeadReject::PayloadTooLarge); }
    if is_http11 && host_count != 1 { return Err(HeadReject::BadRequest("missing Host header\r\n")); }
    let peer_norm = normalize_ip(peer_ip);
    let client_ip = if hops > 0 && xff_total >= hops { parse_xff_ip(xff_ring[(xff_total - hops) % hops]).unwrap_or(peer_norm) } else { peer_norm };
    Ok(HeadCheck { is_health_probe, client_ip, content_len: content_len.unwrap_or(0) as usize })
}

struct StopFlag { stop: AtomicBool, honor_signal: bool }
impl StopFlag {
    fn new(honor_signal: bool) -> Self { Self { stop: AtomicBool::new(false), honor_signal } }
    #[inline] fn is_stopped(&self) -> bool { self.stop.load(Ordering::Relaxed) || (self.honor_signal && SIGNAL_STOP.load(Ordering::Relaxed)) }
    #[inline] fn trigger(&self) { self.stop.store(true, Ordering::SeqCst); }
}

struct ServerState {
    stop: StopFlag,
    http_blocked: AtomicBool,
    ws_blocked: AtomicBool,
    topic_workers: RwLock<HashMap<String, u64>>,
    inboxes: Vec<Arc<WorkerInbox>>,
}
impl ServerState {
    fn new(num_workers: u32, honor_signal: bool) -> Arc<Self> {
        Arc::new(Self {
            stop: StopFlag::new(honor_signal),
            http_blocked: AtomicBool::new(false), ws_blocked: AtomicBool::new(false),
            topic_workers: RwLock::new(HashMap::new()),
            inboxes: (0..num_workers).map(|_| Arc::new(WorkerInbox::new())).collect(),
        })
    }
    #[inline] fn is_stopped(&self) -> bool { self.stop.is_stopped() }
    fn request_stop(&self) { self.stop.trigger(); for inb in &self.inboxes { inb.wake_fd.wake(); } }
}
struct BgServer { state: Arc<ServerState>, handles: Mutex<Vec<thread::JoinHandle<()>>>, pools: Arc<Vec<Arc<BlockingPool>>> }

static SIGNAL_STOP: AtomicBool = AtomicBool::new(false);
static TOTAL_RX_BYTES: AtomicUsize = AtomicUsize::new(0);
static FOREGROUND_STATE: RwLock<Option<Arc<ServerState>>> = RwLock::new(None);
static BG_SERVERS: HandleTable<Arc<BgServer>> = HandleTable::new();
static IP_LOCAL_V4: OnceLock<LeanRef> = OnceLock::new();
static IP_LOCAL_V6: OnceLock<LeanRef> = OnceLock::new();
extern "C" fn handle_stop_signal(_: libc::c_int) { SIGNAL_STOP.store(true, Ordering::SeqCst); }

thread_local! {
    static CUR_WORKER: Cell<usize> = const { Cell::new(usize::MAX) };
    static LOCAL_BCAST_Q: RefCell<Vec<Arc<BcastMsg>>> = const { RefCell::new(Vec::new()) };
    static LOCAL_STATE: RefCell<Option<Arc<ServerState>>> = const { RefCell::new(None) };
}
struct WorkerTlsGuard;
impl Drop for WorkerTlsGuard { fn drop(&mut self) { CUR_WORKER.set(usize::MAX); LOCAL_BCAST_Q.with(|q| q.borrow_mut().clear()); LOCAL_STATE.with(|s| *s.borrow_mut() = None); } }

// ---- Cursor-Based RX Byte Queue, Incremental Header Scanner & Generational Slab ----

#[derive(Default)]
struct ByteQueue { buf: Vec<u8>, pos: usize }
impl ByteQueue {
    #[inline] fn as_slice(&self) -> &[u8] { &self.buf[self.pos..] }
    #[inline] fn len(&self) -> usize { self.buf.len() - self.pos }
    #[inline] fn is_empty(&self) -> bool { self.pos >= self.buf.len() }
    fn write_spare(&mut self, want: usize, max_len: usize, f: impl FnOnce(&mut [MaybeUninit<u8>]) -> isize) -> (isize, usize) {
        if self.pos >= self.buf.len() { self.buf.clear(); self.pos = 0; }
        let cap = want.min(max_len.saturating_sub(self.len()));
        if cap == 0 { return (0, 0); }
        self.buf.reserve(cap); let spare = self.buf.spare_capacity_mut(); let wlen = spare.len().min(cap);
        let n = f(&mut spare[..wlen]);
        if n > 0 { unsafe { self.buf.set_len(self.buf.len() + (n as usize).min(wlen)); } }
        (n, wlen)
    }
    fn consume(&mut self, n: usize) {
        self.pos += n.min(self.len());
        if self.pos >= self.buf.len() { self.buf.clear(); self.pos = 0; if self.buf.capacity() > COMPACT_THRESHOLD { self.buf.shrink_to(4096); } }
        else if self.pos >= COMPACT_THRESHOLD && self.pos * 2 >= self.buf.len() { let rem = self.buf.len() - self.pos; self.buf.copy_within(self.pos.., 0); self.buf.truncate(rem); self.pos = 0; }
    }
}

#[inline] fn find_header_end(slice: &[u8], scanned: &mut usize) -> Option<usize> {
    const CRLFCRLF: u32 = u32::from_ne_bytes(*b"\r\n\r\n");
    let mut i = (*scanned).saturating_sub(3);
    while i + 3 < slice.len() { match slice[i + 3] { b'\n' if u32::from_ne_bytes(slice[i..i + 4].try_into().unwrap()) == CRLFCRLF => { *scanned = 0; return Some(i); } b'\n' => i += 2, b'\r' => i += 1, _ => i += 4 } }
    *scanned = slice.len(); None
}

struct ConnSlot<T> { gen: u64, val: Option<T> }
struct ConnSlab<T = Conn> { slots: Vec<ConnSlot<T>>, free: Vec<u32>, len: usize }
impl<T> ConnSlab<T> {
    fn new() -> Self { Self { slots: Vec::new(), free: Vec::new(), len: 0 } }
    #[inline] fn len(&self) -> usize { self.len }
    #[inline] fn encode(i: usize, g: u64) -> u64 { (g << 16) | (i as u64) }
    #[inline] fn decode(t: u64) -> Option<(usize, u64)> { let g = t >> 16; (g != 0).then_some(((t & 0xFFFF) as usize, g)) }
    #[inline] fn next_gen(g: u64) -> u64 { (g.wrapping_add(1) & 0x0000_FFFF_FFFF_FFFF).max(1) }
    fn alloc_slot(&mut self) -> Option<(u32, u64)> {
        if let Some(i) = self.free.pop() { Some((i, Self::encode(i as usize, self.slots[i as usize].gen))) }
        else if self.slots.len() < 0xFFFF { let i = self.slots.len() as u32; self.slots.push(ConnSlot { gen: 1, val: None }); Some((i, Self::encode(i as usize, 1))) }
        else { None }
    }
    fn insert_at(&mut self, idx: u32, val: T) { self.slots[idx as usize].val = Some(val); self.len += 1; }
    fn cancel_slot(&mut self, idx: u32) { let s = &mut self.slots[idx as usize]; s.gen = Self::next_gen(s.gen); self.free.push(idx); }
    #[inline] fn get(&self, t: u64) -> Option<&T> { let (i, g) = Self::decode(t)?; self.slots.get(i).filter(|s| s.gen == g).and_then(|s| s.val.as_ref()) }
    #[inline] fn get_mut(&mut self, t: u64) -> Option<&mut T> { let (i, g) = Self::decode(t)?; self.slots.get_mut(i).filter(|s| s.gen == g).and_then(|s| s.val.as_mut()) }
    fn remove(&mut self, t: u64) -> Option<T> { let (i, g) = Self::decode(t)?; let s = self.slots.get_mut(i).filter(|s| s.gen == g)?; let val = s.val.take()?; s.gen = Self::next_gen(s.gen); self.free.push(i as u32); self.len -= 1; Some(val) }
    fn iter_mut(&mut self) -> impl Iterator<Item = (u64, &mut T)> { self.slots.iter_mut().enumerate().filter_map(|(i, s)| s.val.as_mut().map(|v| (Self::encode(i, s.gen), v))) }
}

// ---- Cross-Worker WebSocket Broadcast & Blocking Handler Pool ----

struct BcastMsg { topic: String, payload: LeanRef }
enum SubOp { Add(u32, String, LeanRef, LeanRef, bool), Remove(u32) }
enum DoneEvent {
    Http { token: u64, head: Option<LeanRef>, body: Option<LeanRef>, keep_alive: bool },
    WsUpgrade { token: u64, resp: LeanRef, ws_ctx: LeanRef },
    WsStep { token: u64, ws_ctx: LeanRef, consumed: usize, out_wire: Option<LeanRef>, close: bool, new_frag: Option<LeanRef>, ops: Vec<SubOp> },
}

struct WorkerInbox { done: Mutex<VecDeque<DoneEvent>>, bcast: Mutex<VecDeque<Arc<BcastMsg>>>, done_has: AtomicBool, bcast_has: AtomicBool, wake_fd: WakeFd, wake_pending: AtomicBool }
impl WorkerInbox {
    fn new() -> Self { Self { done: Mutex::new(VecDeque::new()), bcast: Mutex::new(VecDeque::new()), done_has: AtomicBool::new(false), bcast_has: AtomicBool::new(false), wake_fd: WakeFd::new(), wake_pending: AtomicBool::new(false) } }
    fn push_done(&self, ev: DoneEvent) { { lock_unpoison(&self.done).push_back(ev); self.done_has.store(true, Ordering::SeqCst); } self.wake(); }
    fn push_bcast(&self, msg: Arc<BcastMsg>) {
        let was_empty = { let mut q = lock_unpoison(&self.bcast); let e = q.is_empty(); if q.len() >= 16384 { q.pop_front(); } q.push_back(msg); self.bcast_has.store(true, Ordering::SeqCst); e };
        if was_empty { self.wake(); }
    }
    fn wake(&self) { if !self.wake_pending.swap(true, Ordering::SeqCst) { self.wake_fd.wake(); } }
    fn drain_wake(&self) { self.wake_fd.drain(); self.wake_pending.store(false, Ordering::SeqCst); }
}

struct Callbacks { init_frag: LeanRef, on_head: LeanRef, on_body: LeanRef, on_ws_bytes: LeanRef, on_ws_leave: LeanRef, on_ws_project: Option<LeanRef> }
enum PoolJob {
    Head { token: u64, head_ba: LeanRef, ip: LeanRef, inbox: Arc<WorkerInbox> },
    Body { token: u64, req: LeanRef, body: LeanRef, ip: LeanRef, keep_alive: bool, inbox: Arc<WorkerInbox> },
    WsStep { token: u64, ws_ctx: LeanRef, rx_ba: LeanRef, rx_len: usize, frag: LeanRef, subs_arr: LeanRef, inbox: Arc<WorkerInbox> },
    WsLeave { ws_ctx: LeanRef, channel: LeanRef, params: LeanRef },
}

struct BlockingPool { queue: Mutex<(VecDeque<PoolJob>, usize, bool)>, cv: Condvar, idle_hint: AtomicUsize, handles: Mutex<Vec<thread::JoinHandle<()>>> }
impl BlockingPool {
    fn new(num_threads: usize, cbs: Arc<Callbacks>) -> Arc<Self> {
        let pool = Arc::new(Self { queue: Mutex::new((VecDeque::new(), 0, false)), cv: Condvar::new(), idle_hint: AtomicUsize::new(0), handles: Mutex::new(Vec::new()) });
        *lock_unpoison(&pool.handles) = (0..num_threads).map(|_| {
            let (p, c) = (pool.clone(), cbs.clone());
            thread::spawn(move || with_lean_thread(move || loop {
                let mut q = lock_unpoison(&p.queue);
                while q.0.is_empty() && !q.2 { q.1 += 1; p.idle_hint.store(q.1, Ordering::Relaxed); q = wait_unpoison(&p.cv, q); q.1 -= 1; p.idle_hint.store(q.1, Ordering::Relaxed); }
                let Some(job) = q.0.pop_front() else { break }; drop(q); exec_pool_job(&c, job);
            }))
        }).collect(); pool
    }
    fn try_push(&self, job: PoolJob, bounded: bool, idle_only: bool) -> Result<(), PoolJob> {
        let mut q = lock_unpoison(&self.queue);
        if q.2 || if idle_only { q.1 == 0 || !q.0.is_empty() } else { bounded && q.0.len() >= 8192 } { return Err(job); }
        let notify = q.1 > 0; q.0.push_back(job); drop(q); if notify { self.cv.notify_one(); } Ok(())
    }
    fn shutdown(&self) { { lock_unpoison(&self.queue).2 = true; self.cv.notify_all(); } for h in std::mem::take(&mut *lock_unpoison(&self.handles)) { let _ = h.join(); } }
}

fn submit_pool_job(pools: &[Arc<BlockingPool>], idx: usize, mut job: PoolJob, bounded: bool) -> bool {
    if pools.is_empty() { return false; }
    if pools[idx].idle_hint.load(Ordering::Relaxed) == 0 {
        for off in 1..pools.len() { let peer = &pools[(idx + off) % pools.len()]; if peer.idle_hint.load(Ordering::Relaxed) > 0 { match peer.try_push(job, false, true) { Ok(()) => return true, Err(j) => job = j } } }
    }
    pools[idx].try_push(job, bounded, false).is_ok()
}

fn mk_ip_lean(ip: IpAddr) -> LeanRef {
    let ip = normalize_ip(ip);
    if ip == IpAddr::V4(Ipv4Addr::LOCALHOST) { return IP_LOCAL_V4.get_or_init(|| LeanRef::from_str_persistent("127.0.0.1")).clone(); }
    if ip == IpAddr::V6(Ipv6Addr::LOCALHOST) { return IP_LOCAL_V6.get_or_init(|| LeanRef::from_str_persistent("::1")).clone(); }
    let mut buf = [0u8; 64]; let n = { let mut c = io::Cursor::new(&mut buf[..]); let _ = write!(c, "{ip}"); c.position() as usize };
    LeanRef::from_str(std::str::from_utf8(&buf[..n]).unwrap_or(""))
}
fn build_subs_arr(subs: &[WsSub]) -> LeanRef {
    let arr = LeanRef::mk_array(subs.iter().map(|s| LeanRef::mk_prod(LeanRef::from_usize(s.sub_id as usize), LeanRef::mk_prod(s.channel.clone(), s.params.clone()))));
    arr.mark_mt(); arr
}
fn parse_ws_sub_ops(ops_arr: LeanVal<'_>) -> Vec<SubOp> {
    ops_arr.arr_elems().filter_map(|op| {
        let sid = op.field(0).as_usize() as u32;
        match op.tag() { 0 => Some(SubOp::Add(sid, op.field(1).as_str().to_owned(), op.field(2).clone_mt(), op.field(3).clone_mt(), op.field(4).as_usize() != 0)), 1 => Some(SubOp::Remove(sid)), _ => None }
    }).collect()
}
fn clone_parts_mt(head: LeanVal<'_>, body: LeanVal<'_>) -> (Option<LeanRef>, Option<LeanRef>) { (Some(head.clone_mt()), (!body.as_bytes().is_empty()).then(|| body.clone_mt())) }

fn exec_pool_job(cbs: &Callbacks, job: PoolJob) {
    match job {
        PoolJob::Head { token, head_ba, ip, inbox } => inbox.push_done(
            cbs.on_head.apply_io_5(head_ba, LeanRef::from_ba(&[]), ip, 0, |act| match act.tag() {
                t @ (0 | 1) => { let (head, body) = clone_parts_mt(act.field(0), act.field(1)); DoneEvent::Http { token, head, body, keep_alive: t == 1 } }
                4 => DoneEvent::WsUpgrade { token, resp: act.field(0).clone_mt(), ws_ctx: act.field(1).clone_mt() },
                _ => DoneEvent::Http { token, head: None, body: None, keep_alive: false },
            }).unwrap_or(DoneEvent::Http { token, head: None, body: None, keep_alive: false }),
        ),
        PoolJob::Body { token, req, body, ip, keep_alive, inbox } => {
            let (head, resp_body) = cbs.on_body.apply_io_4(req, body, ip, |v| clone_parts_mt(v.field(0), v.field(1))).unwrap_or((None, None));
            inbox.push_done(DoneEvent::Http { token, head, body: resp_body, keep_alive });
        }
        PoolJob::WsStep { token, ws_ctx, rx_ba, rx_len, frag, subs_arr, inbox } => {
            let (consumed, out_wire, close, new_frag, ops) = cbs.on_ws_bytes.apply_io_6(ws_ctx.clone(), rx_ba, frag, subs_arr, 0, |out| {
                let (consumed, wire) = (out.field(0).as_usize().min(rx_len), out.field(1));
                (consumed, (!wire.as_bytes().is_empty()).then(|| wire.clone_mt()), (out.field(2).as_usize() & 3) != 0, Some(out.field(3).clone_mt()), parse_ws_sub_ops(out.field(4)))
            }).unwrap_or((rx_len, None, true, None, Vec::new()));
            inbox.push_done(DoneEvent::WsStep { token, ws_ctx, consumed, out_wire, close, new_frag, ops });
        }
        PoolJob::WsLeave { ws_ctx, channel, params } => cbs.on_ws_leave.apply_io_4_drop(ws_ctx, channel, params),
    }
}

// ---- Platform Event Loop (Linux epoll / macOS kqueue) & Sockets ----

struct PollEvent { token: u64, readable: bool, writable: bool, hangup: bool }
#[cfg(target_os = "linux")] struct Poller { fd: libc::c_int, evs: [libc::epoll_event; POLL_BATCH] }
#[cfg(target_os = "macos")] struct Poller { fd: libc::c_int, evs: [libc::kevent; POLL_BATCH] }
impl Drop for Poller { fn drop(&mut self) { close_fd(self.fd); } }

#[cfg(target_os = "linux")]
impl Poller {
    fn new() -> io::Result<Self> { let fd = unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) }; if fd < 0 { Err(io::Error::last_os_error()) } else { Ok(Self { fd, evs: [libc::epoll_event { events: 0, u64: 0 }; POLL_BATCH] }) } }
    fn ctl(&self, op: libc::c_int, sock: libc::c_int, ev: libc::c_int, token: u64) -> bool { let mut e = libc::epoll_event { events: ev as u32, u64: token }; unsafe { libc::epoll_ctl(self.fd, op, sock, &mut e) == 0 } }
    fn add_read(&self, sock: libc::c_int, token: u64) -> bool { self.ctl(libc::EPOLL_CTL_ADD, sock, libc::EPOLLIN | libc::EPOLLRDHUP, token) }
    fn set_write(&self, sock: libc::c_int, token: u64, w: bool) { let _ = self.ctl(libc::EPOLL_CTL_MOD, sock, libc::EPOLLIN | libc::EPOLLRDHUP | if w { libc::EPOLLOUT } else { 0 }, token); }
    fn remove(&self, sock: libc::c_int) { let _ = self.ctl(libc::EPOLL_CTL_DEL, sock, 0, 0); }
    fn wait(&mut self, out: &mut Vec<PollEvent>, ms: i32) {
        out.clear(); let n = unsafe { libc::epoll_wait(self.fd, self.evs.as_mut_ptr(), POLL_BATCH as libc::c_int, ms) };
        for ev in &self.evs[..n.max(0) as usize] { let f = ev.events as i32; out.push(PollEvent { token: ev.u64, readable: (f & libc::EPOLLIN) != 0, writable: (f & libc::EPOLLOUT) != 0, hangup: (f & (libc::EPOLLERR | libc::EPOLLHUP | libc::EPOLLRDHUP)) != 0 }); }
    }
}
#[cfg(target_os = "macos")]
impl Poller {
    fn new() -> io::Result<Self> { let fd = crate::kqueue_new(); if fd < 0 { Err(io::Error::last_os_error()) } else { Ok(Self { fd, evs: [crate::ZERO_KEV; POLL_BATCH] }) } }
    fn kev(&self, sock: libc::c_int, filter: i16, flags: u16, token: u64) -> bool {
        let k = libc::kevent { ident: sock as usize, filter, flags, fflags: 0, data: 0, udata: token as *mut libc::c_void };
        crate::kevent_call(self.fd, &[k], &mut [], None) == 0
    }
    fn add_read(&self, sock: libc::c_int, token: u64) -> bool { self.kev(sock, libc::EVFILT_READ, libc::EV_ADD | libc::EV_ENABLE, token) }
    fn set_write(&self, sock: libc::c_int, token: u64, w: bool) { let _ = self.kev(sock, libc::EVFILT_WRITE, if w { libc::EV_ADD | libc::EV_ENABLE } else { libc::EV_DELETE }, token); }
    fn remove(&self, _: libc::c_int) {}
    fn wait(&mut self, out: &mut Vec<PollEvent>, ms: i32) {
        out.clear(); let ts = libc::timespec { tv_sec: (ms / 1000) as _, tv_nsec: ((ms % 1000) * 1_000_000) as _ };
        let n = crate::kevent_call(self.fd, &[], &mut self.evs, Some(&ts));
        for ev in &self.evs[..n.max(0) as usize] { out.push(PollEvent { token: ev.udata as u64, readable: ev.filter == libc::EVFILT_READ, writable: ev.filter == libc::EVFILT_WRITE, hangup: (ev.flags & (libc::EV_EOF | libc::EV_ERROR)) != 0 }); }
    }
}

fn parse_bind_ip(host: &str) -> io::Result<IpAddr> {
    let t = host.trim(); if t.is_empty() { return Ok(IpAddr::V4(Ipv4Addr::UNSPECIFIED)); }
    IpAddr::from_str(t.strip_prefix('[').and_then(|s| s.strip_suffix(']')).unwrap_or(t)).map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, format!("invalid bind IP `{host}`")))
}
fn bind_and_listen<T>(fd: libc::c_int, init: impl FnOnce(&mut T)) -> bool {
    unsafe { let mut a: T = std::mem::zeroed(); init(&mut a); libc::bind(fd, &a as *const T as *const _, std::mem::size_of::<T>() as _) == 0 && libc::listen(fd, 4096) == 0 }
}
fn create_listener(bind_ip: IpAddr, port: u16, allow_reuseport: bool) -> io::Result<libc::c_int> {
    #[cfg(target_os = "linux")] let ty = libc::SOCK_STREAM | libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC;
    #[cfg(not(target_os = "linux"))] let ty = libc::SOCK_STREAM;
    let fd = unsafe { libc::socket(if bind_ip.is_ipv4() { libc::AF_INET } else { libc::AF_INET6 }, ty, 0) };
    if fd < 0 { return Err(io::Error::last_os_error()); }
    #[cfg(not(target_os = "linux"))] crate::set_nonblock_cloexec(fd);
    set_sockopt(fd, libc::SOL_SOCKET, libc::SO_REUSEADDR, 1); if allow_reuseport { set_sockopt(fd, libc::SOL_SOCKET, libc::SO_REUSEPORT, 1); }
    set_sockopt(fd, libc::IPPROTO_TCP, libc::TCP_NODELAY, 1);
    if matches!(bind_ip, IpAddr::V6(v6) if v6.is_unspecified()) { set_sockopt(fd, libc::IPPROTO_IPV6, libc::IPV6_V6ONLY, 0); }
    let ok = match bind_ip {
        IpAddr::V4(v4) => bind_and_listen::<libc::sockaddr_in>(fd, |r| { (r.sin_family, r.sin_port, r.sin_addr) = (libc::AF_INET as _, port.to_be(), libc::in_addr { s_addr: u32::from_ne_bytes(v4.octets()) }); }),
        IpAddr::V6(v6) => bind_and_listen::<libc::sockaddr_in6>(fd, |r| { (r.sin6_family, r.sin6_port, r.sin6_addr) = (libc::AF_INET6 as _, port.to_be(), libc::in6_addr { s6_addr: v6.octets() }); }),
    };
    if !ok { let err = io::Error::last_os_error(); close_fd(fd); return Err(err); }
    Ok(fd)
}
fn decode_sockaddr(st: &MaybeUninit<libc::sockaddr_storage>) -> (IpAddr, u16) {
    match unsafe { (*st.as_ptr()).ss_family as libc::c_int } {
        libc::AF_INET => { let a = unsafe { &*(st.as_ptr() as *const libc::sockaddr_in) }; (IpAddr::V4(Ipv4Addr::from(a.sin_addr.s_addr.to_ne_bytes())), u16::from_be(a.sin_port)) }
        libc::AF_INET6 => { let a = unsafe { &*(st.as_ptr() as *const libc::sockaddr_in6) }; let v6 = Ipv6Addr::from(a.sin6_addr.s6_addr); (v6.to_ipv4_mapped().map_or(IpAddr::V6(v6), IpAddr::V4), u16::from_be(a.sin6_port)) }
        _ => (IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0),
    }
}
fn bound_port(fd: libc::c_int) -> u16 {
    let (mut st, mut len) = (MaybeUninit::<libc::sockaddr_storage>::zeroed(), std::mem::size_of::<libc::sockaddr_storage>() as libc::socklen_t);
    if unsafe { libc::getsockname(fd, st.as_mut_ptr() as *mut libc::sockaddr, &mut len) } == 0 { decode_sockaddr(&st).1 } else { 0 }
}
enum AcceptRes { Conn(libc::c_int, IpAddr), Again, Emfile, Err }
fn accept_nonblock(listen_fd: libc::c_int) -> AcceptRes {
    loop {
        let (mut st, mut len) = (MaybeUninit::<libc::sockaddr_storage>::zeroed(), std::mem::size_of::<libc::sockaddr_storage>() as libc::socklen_t);
        #[cfg(target_os = "linux")] let fd = unsafe { libc::accept4(listen_fd, st.as_mut_ptr() as *mut libc::sockaddr, &mut len, libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC) };
        #[cfg(not(target_os = "linux"))] let fd = unsafe { libc::accept(listen_fd, st.as_mut_ptr() as *mut libc::sockaddr, &mut len) };
        if fd >= 0 {
            #[cfg(not(target_os = "linux"))] crate::set_nonblock_cloexec(fd);
            return AcceptRes::Conn(fd, decode_sockaddr(&st).0);
        }
        match last_errno() {
            libc::EINTR => continue,
            e if is_wouldblock(e) => return AcceptRes::Again,
            libc::EMFILE | libc::ENFILE => return AcceptRes::Emfile,
            _ => return AcceptRes::Err,
        }
    }
}

#[cfg(target_os = "linux")] const SEND_FLAGS: libc::c_int = libc::MSG_NOSIGNAL;
#[cfg(not(target_os = "linux"))] const SEND_FLAGS: libc::c_int = 0;

enum SendRes { Done(usize), WouldBlock, Err }
#[inline] fn iov(s: &[u8]) -> libc::iovec { libc::iovec { iov_base: s.as_ptr() as *mut _, iov_len: s.len() } }
#[inline] fn send_loop(mut op: impl FnMut() -> isize) -> SendRes {
    loop { match op() { n if n > 0 => return SendRes::Done(n as usize), 0 => return SendRes::Err, _ => match last_errno() { libc::EINTR => continue, e if is_wouldblock(e) => return SendRes::WouldBlock, _ => return SendRes::Err } } }
}
#[inline] fn send_raw(fd: libc::c_int, ptr: *const libc::c_void, len: usize) -> SendRes { send_loop(|| unsafe { libc::send(fd, ptr, len, SEND_FLAGS) }) }
fn send_iovs(fd: libc::c_int, iovs: &[libc::iovec]) -> SendRes {
    if let [v] = iovs { return send_raw(fd, v.iov_base as *const _, v.iov_len); }
    send_loop(|| unsafe { let mut m: libc::msghdr = std::mem::zeroed(); m.msg_iov = iovs.as_ptr() as *mut _; m.msg_iovlen = iovs.len() as _; libc::sendmsg(fd, &m, SEND_FLAGS) })
}
#[inline] fn send_pair_once(fd: libc::c_int, a: &[u8], b: &[u8]) -> SendRes {
    if b.is_empty() { return send_raw(fd, a.as_ptr() as *const _, a.len()); }
    let total = a.len() + b.len();
    if total <= STACK_COALESCE_MAX { let mut stack = [MaybeUninit::<u8>::uninit(); STACK_COALESCE_MAX]; stack[..a.len()].write_copy_of_slice(a); stack[a.len()..total].write_copy_of_slice(b); return send_raw(fd, stack.as_ptr() as *const _, total); }
    send_iovs(fd, &[iov(a), iov(b)])
}
#[inline] fn encode_ws_mux_hdr(hdr: &mut [u8; 15], sub_id: u32, payload_len: usize) -> (usize, usize) {
    let total = 5 + payload_len; hdr[0] = 0x82;
    let hlen = match total { 0..=125 => { hdr[1] = total as u8; 2 } 126..=65535 => { hdr[1] = 126; hdr[2..4].copy_from_slice(&(total as u16).to_be_bytes()); 4 } _ => { hdr[1] = 127; hdr[2..10].copy_from_slice(&(total as u64).to_be_bytes()); 10 } };
    hdr[hlen] = 0x12; hdr[hlen + 1..hlen + 5].copy_from_slice(&sub_id.to_be_bytes()); (hlen + 5, hlen + 1)
}

// ---- Vectored Zero-Copy TX Chunks & Per-Connection State ----

enum TxBuf { Wire(LeanRef), Owned(Vec<u8>) }
struct TxChunk { buf: TxBuf, off: usize }
impl TxChunk { #[inline] fn as_slice(&self) -> &[u8] { let s = match &self.buf { TxBuf::Wire(w) => w.as_bytes(), TxBuf::Owned(v) => v }; s.get(self.off..).unwrap_or(&[]) } }
struct WsSub { sub_id: u32, topic: String, channel: LeanRef, params: LeanRef }
struct PendingBody { content_len: usize, keep_alive: bool, req: LeanRef, ip_lean: LeanRef, inline: bool, deadline: Instant }
#[derive(Copy, Clone, Eq, PartialEq)] enum ConnStep { Continue, Done, Close }

struct ConnTiming {
    last_active: Instant,
    last_ping: Instant,
    tx_last_progress: Instant,
    hdr_deadline: Option<Instant>,
}
impl ConnTiming {
    fn new(now: Instant, t: &ServerTimeouts) -> Self {
        Self { last_active: now, last_ping: now, tx_last_progress: now, hdr_deadline: Some(now + t.header) }
    }
    #[inline] fn on_rx_bytes(&mut self, now: Instant, is_ws: bool, has_pending_body: bool, t: &ServerTimeouts) {
        self.last_active = now;
        if !is_ws && !has_pending_body && self.hdr_deadline.is_none() { self.hdr_deadline = Some(now + t.header); }
    }
    fn check_timeout(&self, now: Instant, is_ws: bool, has_tx: bool, body_deadline: Option<Instant>, t: &ServerTimeouts) -> Option<bool> {
        if has_tx && now.duration_since(self.tx_last_progress) >= t.tx_stall { return Some(false); }
        if is_ws { return (now.duration_since(self.last_active) > t.ws_idle).then_some(false); }
        if body_deadline.is_some_and(|dl| now >= dl) || self.hdr_deadline.is_some_and(|dl| now >= dl) { return Some(true); }
        if body_deadline.is_none() && self.hdr_deadline.is_none() && now.duration_since(self.last_active) > t.idle { return Some(false); }
        None
    }
}
fn send_408_fd(fd: libc::c_int) {
    const RESP_408: &[u8] = b"HTTP/1.1 408 Request Timeout\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 17\r\nX-Content-Type-Options: nosniff\r\nConnection: close\r\n\r\nrequest timeout\r\n";
    let _ = send_raw(fd, RESP_408.as_ptr() as *const _, RESP_408.len());
}

struct Conn {
    token: u64, fd: libc::c_int, ip_addr: IpAddr, ip_lean: LeanRef, rx: ByteQueue, rx_hdr_scanned: usize, rx_accounted: usize,
    tx: VecDeque<TxChunk>, tx_bytes: usize, tx_armed: bool, peer_eof: bool, close_after_tx: bool, in_flight: bool,
    pending_body: Option<PendingBody>, is_ws: bool, ws_ctx: Option<LeanRef>, frag: Option<LeanRef>,
    subs: Vec<WsSub>, subs_arr: Option<LeanRef>, timing: ConnTiming,
}
impl Drop for Conn {
    fn drop(&mut self) {
        if self.rx_accounted > 0 { TOTAL_RX_BYTES.fetch_sub(self.rx_accounted, Ordering::Relaxed); self.rx_accounted = 0; }
    }
}
impl Conn {
    #[inline] fn sync_rx_accounting(&mut self) {
        let cur = self.rx.len();
        if cur > self.rx_accounted { TOTAL_RX_BYTES.fetch_add(cur - self.rx_accounted, Ordering::Relaxed); }
        else if cur < self.rx_accounted { TOTAL_RX_BYTES.fetch_sub(self.rx_accounted - cur, Ordering::Relaxed); }
        self.rx_accounted = cur;
    }
    #[inline] fn consume_rx(&mut self, n: usize) { self.rx.consume(n); self.rx_hdr_scanned = 0; self.sync_rx_accounting(); }
    #[inline] fn try_send_parts(&self, a: &[u8], b: &[u8]) -> Option<usize> {
        let total = a.len() + b.len(); if total == 0 { return Some(0); }
        if !self.tx.is_empty() { return (self.tx_bytes.saturating_add(total) <= MAX_TX_BUF_BYTES).then_some(0); }
        let mut off = 0;
        for _ in 0..MAX_TX_SEND_ITERS {
            let (s1, s2) = if off < a.len() { (&a[off..], b) } else { (&b[off - a.len()..], &[][..]) };
            match send_pair_once(self.fd, s1, s2) { SendRes::Done(n) => { off += n; if off >= total { return Some(total); } } SendRes::WouldBlock => break, SendRes::Err => return None }
        }
        Some(off)
    }
    #[inline] fn arm_tx(&mut self, poller: &Poller, added: usize, now: Instant) {
        self.tx_bytes += added;
        if !self.tx_armed { self.timing.tx_last_progress = now; poller.set_write(self.fd, self.token, true); self.tx_armed = true; }
    }
    fn enqueue_wire(&mut self, poller: &Poller, now: Instant, off: usize, alen: usize, blen: usize, a: LeanRef, b: Option<LeanRef>) {
        if off < alen { self.tx.push_back(TxChunk { buf: TxBuf::Wire(a), off }); if let Some(br) = b.filter(|_| blen > 0) { self.tx.push_back(TxChunk { buf: TxBuf::Wire(br), off: 0 }); } }
        else if let Some(br) = b { self.tx.push_back(TxChunk { buf: TxBuf::Wire(br), off: off - alen }); }
        self.arm_tx(poller, alen + blen - off, now);
    }
    fn send_wire_pair(&mut self, poller: &Poller, now: Instant, head: LeanRef, body: Option<LeanRef>) -> bool {
        let (a, b) = (head.as_bytes(), body.as_ref().map_or(&[][..], LeanRef::as_bytes));
        let (alen, blen) = (a.len(), b.len());
        let Some(off) = self.try_send_parts(a, b) else { return false };
        if off < alen + blen { self.enqueue_wire(poller, now, off, alen, blen, head, body); } true
    }
    fn send_borrowed_parts(&mut self, poller: &Poller, now: Instant, head: LeanVal<'_>, body: Option<LeanVal<'_>>) -> bool {
        let (a, b) = (head.as_bytes(), body.map_or(&[][..], LeanVal::as_bytes));
        let (alen, blen) = (a.len(), b.len());
        let Some(off) = self.try_send_parts(a, b) else { return false };
        if off < alen + blen { self.enqueue_wire(poller, now, off, alen, blen, head.clone_st(), body.filter(|_| blen > 0).map(LeanVal::clone_st)); } true
    }
    fn send_slice(&mut self, poller: &Poller, now: Instant, data: &[u8]) -> bool {
        let Some(off) = self.try_send_parts(data, &[]) else { return false };
        if off < data.len() { self.tx.push_back(TxChunk { buf: TxBuf::Owned(data[off..].to_vec()), off: 0 }); self.arm_tx(poller, data.len() - off, now); } true
    }
    fn send_ws_event(&mut self, poller: &Poller, now: Instant, sub_id: u32, payload: &[u8]) -> bool {
        let mut hdr = [0u8; 15]; let (hlen, _) = encode_ws_mux_hdr(&mut hdr, sub_id, payload.len()); let h = &hdr[..hlen];
        let Some(off) = self.try_send_parts(h, payload) else { return false };
        if off < h.len() + payload.len() {
            let (rh, rp) = if off < h.len() { (&h[off..], payload) } else { (&[][..], &payload[off - h.len()..]) };
            self.tx.push_back(TxChunk { buf: TxBuf::Owned([rh, rp].concat()), off: 0 }); self.arm_tx(poller, h.len() + payload.len() - off, now);
        } true
    }
    fn flush_tx(&mut self, poller: &Poller, now: Instant) -> bool {
        for _ in 0..MAX_TX_SEND_ITERS {
            let (mut iovs, mut count) = ([libc::iovec { iov_base: std::ptr::null_mut(), iov_len: 0 }; 16], 0usize);
            for s in self.tx.iter().take(16).map(TxChunk::as_slice).filter(|s| !s.is_empty()) { iovs[count] = iov(s); count += 1; }
            if count == 0 { self.tx.clear(); self.tx_bytes = 0; break; }
            match send_iovs(self.fd, &iovs[..count]) {
                SendRes::Done(mut sent) => {
                    self.timing.tx_last_progress = now;
                    self.tx_bytes = self.tx_bytes.saturating_sub(sent);
                    while sent > 0 && !self.tx.is_empty() {
                        let fl = self.tx[0].as_slice().len();
                        if sent >= fl { sent -= fl; self.tx.pop_front(); } else { self.tx[0].off += sent; sent = 0; }
                    }
                }
                SendRes::WouldBlock => break, SendRes::Err => return false,
            }
        }
        if self.tx.is_empty() && self.tx_armed { poller.set_write(self.fd, self.token, false); self.tx_armed = false; } true
    }
    fn ready_to_close(&self, hangup: bool) -> bool { !self.in_flight && self.tx.is_empty() && (self.close_after_tx || ((self.peer_eof || hangup) && (self.rx.is_empty() || self.is_ws))) }
    fn close_step(&mut self, sent: bool) -> ConnStep { self.close_after_tx = true; if !sent || self.tx.is_empty() { ConnStep::Close } else { ConnStep::Done } }
    #[cold] #[inline(never)]
    fn send_error_close(&mut self, poller: &Poller, now: Instant, status: &str, retry: Option<u64>, body: &str) -> ConnStep {
        let mut buf = [0u8; 512];
        let n = { let mut c = io::Cursor::new(&mut buf[..]); let _ = write!(c, "HTTP/1.1 {status}\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: {}\r\n", body.len());
          if let Some(ra) = retry { let _ = write!(c, "Retry-After: {ra}\r\n"); } let _ = write!(c, "X-Content-Type-Options: nosniff\r\nConnection: close\r\n\r\n{body}"); c.position() as usize };
        let s = self.send_slice(poller, now, &buf[..n]); self.close_step(s)
    }
    #[cold] #[inline(never)]
    fn send_head_reject(&mut self, poller: &Poller, now: Instant, rej: HeadReject) -> ConnStep {
        match rej {
            HeadReject::BadRequest(msg) => self.send_error_close(poller, now, "400 Bad Request", None, msg),
            HeadReject::PayloadTooLarge => self.send_error_close(poller, now, "413 Payload Too Large", None, "payload too large\r\n"),
            HeadReject::HeadersTooLarge => self.send_error_close(poller, now, "431 Request Header Fields Too Large", None, "request headers too large\r\n"),
            HeadReject::NotImplemented(msg) => self.send_error_close(poller, now, "501 Not Implemented", None, msg),
        }
    }
    fn send_408_now(&self) {
        if self.tx.is_empty() && !self.close_after_tx { send_408_fd(self.fd); }
    }
    fn finish_write(&mut self, sent: bool, keep_open: bool, can_cont: bool, now: Instant, hdr_timeout: Duration) -> ConnStep {
        if !sent || !keep_open { self.close_step(sent) }
        else if self.ready_to_close(false) { ConnStep::Close }
        else {
            if !self.is_ws && self.pending_body.is_none() && !self.rx.is_empty() && self.timing.hdr_deadline.is_none() { self.timing.hdr_deadline = Some(now + hdr_timeout); }
            if can_cont && !self.rx.is_empty() { ConnStep::Continue } else { ConnStep::Done }
        }
    }
    fn finish_ws_upgrade(&mut self, sent: bool, ws_ctx: LeanRef, init_frag: &LeanRef, now: Instant) -> ConnStep {
        if !sent { return self.close_step(false); }
        (self.is_ws, self.ws_ctx, self.frag, self.subs_arr, self.timing.hdr_deadline, self.pending_body, self.timing.last_active, self.timing.last_ping) =
            (true, Some(ws_ctx), Some(init_frag.clone()), None, None, None, now, now);
        if self.rx.is_empty() { ConnStep::Done } else { ConnStep::Continue }
    }
    fn check_timeout(&self, now: Instant, t: &ServerTimeouts) -> Option<bool> {
        self.timing.check_timeout(now, self.is_ws, !self.tx.is_empty(), self.pending_body.as_ref().map(|pb| pb.deadline), t)
    }
}

// ---- Per-Worker Event Loop ----

struct TopicSubs { subs: Vec<(u64, u32)>, needs_project: bool }
struct Worker {
    poller: Poller, listen_fd: libc::c_int, state: Arc<ServerState>, inbox: Arc<WorkerInbox>, idx: usize, pools: Arc<Vec<Arc<BlockingPool>>>,
    cbs: Arc<Callbacks>, rate_limiter: Option<Arc<RateLimiter>>, proxy_trust: ProxyTrust, timeouts: ServerTimeouts,
    conns: ConnSlab, topics: HashMap<String, TopicSubs>, done_buf: VecDeque<DoneEvent>, bcast_buf: VecDeque<Arc<BcastMsg>>, ws_frame_buf: Vec<u8>, now: Instant,
}

#[inline] fn rx_phase_cap_should_close(is_ws: bool, has_pending_body: bool, in_flight: bool, close_after_tx: bool) -> bool {
    is_ws || has_pending_body || in_flight || close_after_tx
}
fn swap_queue<T>(local: &mut VecDeque<T>, shared: &Mutex<VecDeque<T>>) -> VecDeque<T> { let mut b = std::mem::take(local); std::mem::swap(&mut b, &mut *lock_unpoison(shared)); b }
fn restore_queue<T>(local: &mut VecDeque<T>, mut b: VecDeque<T>) { if b.capacity() > 1024 { b.shrink_to(1024); } *local = b; }

fn topic_remove_from(topics: &mut HashMap<String, TopicSubs>, topic_workers: &RwLock<HashMap<String, u64>>, widx: usize, topic: &str, token: u64, sid: u32) {
    let Some(entry) = topics.get_mut(topic) else { return };
    if let Some(p) = entry.subs.iter().position(|&x| x == (token, sid)) { entry.subs.swap_remove(p); }
    if entry.subs.is_empty() {
        topics.remove(topic);
        let mut tw = write_unpoison(topic_workers); if let Some(m) = tw.get_mut(topic) { *m &= !(1u64 << widx); if *m == 0 { tw.remove(topic); } }
        if topics.is_empty() { LOCAL_BCAST_Q.with(|q| q.borrow_mut().clear()); }
    }
}
fn apply_ws_sub_ops(topics: &mut HashMap<String, TopicSubs>, topic_workers: &RwLock<HashMap<String, u64>>, widx: usize, token: u64, conn: &mut Conn, ops: Vec<SubOp>) {
    if ops.is_empty() { return; }
    for op in ops {
        let sid = match &op { SubOp::Add(s, ..) | SubOp::Remove(s) => *s };
        if let Some(i) = conn.subs.iter().position(|s| s.sub_id == sid) { let ot = conn.subs.swap_remove(i).topic; topic_remove_from(topics, topic_workers, widx, &ot, token, sid); }
        if let SubOp::Add(sid, topic, channel, params, projected) = op {
            if let Some(entry) = topics.get_mut(&topic) {
                entry.needs_project |= projected; entry.subs.push((token, sid));
            } else {
                { let mut tw = write_unpoison(topic_workers); if let Some(m) = tw.get_mut(&topic) { *m |= 1u64 << widx; } else { tw.insert(topic.clone(), 1u64 << widx); } }
                topics.insert(topic.clone(), TopicSubs { subs: vec![(token, sid)], needs_project: projected });
            }
            conn.subs.push(WsSub { sub_id: sid, topic, channel, params });
        }
    }
    conn.subs_arr = None;
}

impl Worker {
    fn spawn_and_run(listen_fd: libc::c_int, state: Arc<ServerState>, idx: usize, pools: Arc<Vec<Arc<BlockingPool>>>, cbs: Arc<Callbacks>, rate_limiter: Option<Arc<RateLimiter>>, proxy_trust: ProxyTrust) {
        let Ok(poller) = Poller::new() else { eprintln!("✗ failed to initialize poller"); close_fd(listen_fd); return; };
        let inbox = state.inboxes[idx].clone(); poller.add_read(listen_fd, TOKEN_LISTEN);
        if inbox.wake_fd.read_fd() >= 0 { poller.add_read(inbox.wake_fd.read_fd(), TOKEN_WAKE); }
        Self { poller, listen_fd, state, inbox, idx, pools, cbs, rate_limiter, proxy_trust, timeouts: ServerTimeouts::default(), conns: ConnSlab::new(), topics: HashMap::new(), done_buf: VecDeque::new(), bcast_buf: VecDeque::new(), ws_frame_buf: Vec::new(), now: Instant::now() }.run();
    }
    fn accept_all(&mut self) {
        loop {
            match accept_nonblock(self.listen_fd) {
                AcceptRes::Conn(fd, ip_addr) => {
                    if self.conns.len() >= MAX_CONNS_PER_WORKER { close_fd(fd); continue; }
                    set_sockopt(fd, libc::IPPROTO_TCP, libc::TCP_NODELAY, 1);
                    let Some((slot_idx, token)) = self.conns.alloc_slot() else { close_fd(fd); continue; };
                    if !self.poller.add_read(fd, token) { self.conns.cancel_slot(slot_idx); close_fd(fd); continue; }
                    let now = self.now;
                    self.conns.insert_at(slot_idx, Conn {
                        token, fd, ip_addr, ip_lean: mk_ip_lean(ip_addr), rx: ByteQueue::default(), rx_hdr_scanned: 0, rx_accounted: 0,
                        tx: VecDeque::new(), tx_bytes: 0, tx_armed: false, peer_eof: false, close_after_tx: false, in_flight: false,
                        pending_body: None, is_ws: false, ws_ctx: None, frag: None, subs: Vec::new(), subs_arr: None, timing: ConnTiming::new(now, &self.timeouts),
                    });
                }
                AcceptRes::Again => break,
                AcceptRes::Emfile => { thread::sleep(Duration::from_millis(10)); break; }
                AcceptRes::Err => break,
            }
        }
    }
    fn close_conn(&mut self, token: u64) {
        let Some(mut conn) = self.conns.remove(token) else { return };
        self.poller.remove(conn.fd); close_fd(conn.fd);
        if let Some(ws_ctx) = conn.ws_ctx.take() {
            for sub in std::mem::take(&mut conn.subs) { topic_remove_from(&mut self.topics, &self.state.topic_workers, self.idx, &sub.topic, token, sub.sub_id); let _ = submit_pool_job(&self.pools, self.idx, PoolJob::WsLeave { ws_ctx: ws_ctx.clone(), channel: sub.channel, params: sub.params }, false); }
        }
    }
    #[inline(never)]
    fn deliver_bcast_batch(&mut self, msgs: &mut dyn Iterator<Item = Arc<BcastMsg>>) {
        let mut to_close = Vec::new();
        for msg in msgs {
            let Some(entry) = self.topics.get(&msg.topic) else { continue };
            let payload = msg.payload.as_bytes();
            if !entry.needs_project || self.cbs.on_ws_project.is_none() {
                let (mut hdr, mut last_sid) = ([0u8; 15], 0u32); let (hlen, sid_off) = encode_ws_mux_hdr(&mut hdr, 0, payload.len());
                self.ws_frame_buf.clear(); self.ws_frame_buf.reserve(hlen + payload.len()); self.ws_frame_buf.extend_from_slice(&hdr[..hlen]); self.ws_frame_buf.extend_from_slice(payload);
                for &(token, sid) in &entry.subs {
                    let Some(c) = self.conns.get_mut(token).filter(|c| c.is_ws && !c.close_after_tx) else { continue };
                    if sid != last_sid { self.ws_frame_buf[sid_off..sid_off + 4].copy_from_slice(&sid.to_be_bytes()); last_sid = sid; }
                    if !c.send_slice(&self.poller, self.now, &self.ws_frame_buf) { c.close_after_tx = true; to_close.push(token); }
                }
            } else if let Some(proj_fn) = &self.cbs.on_ws_project {
                for &(token, sid) in &entry.subs {
                    let Some(c) = self.conns.get_mut(token).filter(|c| c.is_ws && !c.close_after_tx) else { continue };
                    let out_ref = { let (Some(ws_ctx), Some(sub)) = (c.ws_ctx.as_ref(), c.subs.iter().find(|s| s.sub_id == sid)) else { continue }; proj_fn.apply_4_ref(ws_ctx, &sub.channel, &sub.params, &msg.payload) };
                    let out = out_ref.borrow();
                    let sent = match out.tag() { 0 => c.send_ws_event(&self.poller, self.now, sid, payload), _ => { let inner = out.field(0); inner.tag() != 1 || c.send_ws_event(&self.poller, self.now, sid, inner.field(0).as_bytes()) } };
                    if !sent { c.close_after_tx = true; to_close.push(token); }
                }
            }
        }
        if self.ws_frame_buf.capacity() > 65536 { self.ws_frame_buf = Vec::new(); }
        for t in to_close { self.close_conn(t); }
    }
    #[inline] fn drain_local_bcast(&mut self) {
        if self.topics.is_empty() { return; }
        let msgs = LOCAL_BCAST_Q.with(|q| { let mut v = q.borrow_mut(); if v.is_empty() { Vec::new() } else { std::mem::take(&mut *v) } });
        if !msgs.is_empty() { self.deliver_bcast_batch(&mut msgs.into_iter()); }
    }
    fn drain_inbox(&mut self) {
        self.inbox.drain_wake();
        if self.inbox.done_has.swap(false, Ordering::SeqCst) { let mut d = swap_queue(&mut self.done_buf, &self.inbox.done); for ev in d.drain(..) { self.handle_done_event(ev); } restore_queue(&mut self.done_buf, d); }
        if self.inbox.bcast_has.swap(false, Ordering::SeqCst) { let mut b = swap_queue(&mut self.bcast_buf, &self.inbox.bcast); self.deliver_bcast_batch(&mut b.drain(..)); restore_queue(&mut self.bcast_buf, b); }
        self.drain_local_bcast();
    }
    fn handle_done_event(&mut self, ev: DoneEvent) {
        let hdr_t = self.timeouts.header;
        let (token, step) = match ev {
            DoneEvent::Http { token, head, body, keep_alive } => (token, self.conns.get_mut(token).map_or(ConnStep::Done, |c| {
                c.in_flight = false; c.timing.last_active = self.now;
                match head { Some(h) => { let s = c.send_wire_pair(&self.poller, self.now, h, body); c.finish_write(s, keep_alive, true, self.now, hdr_t) } None => c.close_step(true) }
            })),
            DoneEvent::WsUpgrade { token, resp, ws_ctx } => (token, self.conns.get_mut(token).map_or(ConnStep::Done, |c| {
                c.in_flight = false; let s = c.send_wire_pair(&self.poller, self.now, resp, None); c.finish_ws_upgrade(s, ws_ctx, &self.cbs.init_frag, self.now)
            })),
            DoneEvent::WsStep { token, ws_ctx, consumed, out_wire, close, new_frag, ops } => {
                let Worker { conns, topics, state, poller, idx, pools, now, .. } = self;
                let step = if let Some(c) = conns.get_mut(token) {
                    apply_ws_sub_ops(topics, &state.topic_workers, *idx, token, c, ops); c.in_flight = false;
                    if consumed > 0 { c.consume_rx(consumed); c.timing.last_active = *now; }
                    if let Some(f) = new_frag { c.frag = Some(f); }
                    let sent = out_wire.is_none_or(|w| c.send_wire_pair(poller, *now, w, None)); c.finish_write(sent, !close, consumed > 0, *now, hdr_t)
                } else {
                    for op in ops { if let SubOp::Add(_, _, channel, params, _) = op { let _ = pools[*idx].try_push(PoolJob::WsLeave { ws_ctx: ws_ctx.clone(), channel, params }, false, false); } } ConnStep::Done
                }; (token, step)
            }
        };
        self.drive_step(token, step);
    }
    fn sweep_idle(&mut self, now: Instant) {
        let mut to_close = Vec::new();
        for (token, c) in self.conns.iter_mut().filter(|(_, c)| !c.in_flight) {
            if let Some(send_408) = c.check_timeout(now, &self.timeouts) {
                if send_408 { c.send_408_now(); }
                to_close.push(token);
            } else if c.is_ws && !c.close_after_tx && now.duration_since(c.timing.last_ping) >= self.timeouts.ws_ping {
                c.timing.last_ping = now;
                if !c.send_slice(&self.poller, now, &[0x89, 0x00]) { to_close.push(token); }
            }
        }
        for t in to_close { self.close_conn(t); }
    }
    #[inline(never)]
    fn step_rx(&mut self, token: u64) -> ConnStep {
        let Worker { poller, state, inbox, idx, pools, cbs, rate_limiter, proxy_trust, timeouts, conns, topics, now, .. } = self;
        let Some(conn) = conns.get_mut(token).filter(|c| !c.close_after_tx && !c.in_flight) else { return ConnStep::Done };
        let dispatch = |c: &mut Conn, job: PoolJob, send_503: bool| {
            c.in_flight = true;
            if submit_pool_job(pools, *idx, job, true) { ConnStep::Done } else { c.in_flight = false; if send_503 { c.send_error_close(poller, *now, "503 Service Unavailable", None, "server overloaded\r\n") } else { ConnStep::Close } }
        };
        if conn.is_ws {
            if conn.rx.is_empty() { return ConnStep::Done; }
            let (Some(ws_ctx), Some(frag)) = (conn.ws_ctx.clone(), conn.frag.clone()) else { return ConnStep::Close };
            let (rx_len, subs_arr) = (conn.rx.len(), conn.subs_arr.get_or_insert_with(|| build_subs_arr(&conn.subs)).clone());
            if state.ws_blocked.load(Ordering::Relaxed) { frag.mark_mt(); subs_arr.mark_mt(); return dispatch(conn, PoolJob::WsStep { token, ws_ctx, rx_ba: LeanRef::from_ba_mt(conn.rx.as_slice()), rx_len, frag, subs_arr, inbox: inbox.clone() }, false); }
            let inline_step = cbs.on_ws_bytes.apply_io_6(ws_ctx.clone(), LeanRef::from_ba(conn.rx.as_slice()), frag.clone(), subs_arr.clone(), 1, |out| {
                let raw = out.field(2).as_usize(); if (raw & 4) != 0 { state.ws_blocked.store(true, Ordering::Relaxed); }
                let flag = raw & 3; if flag == 2 { return None; }
                let (consumed, wire) = (out.field(0).as_usize().min(rx_len), out.field(1));
                apply_ws_sub_ops(topics, &state.topic_workers, *idx, token, conn, parse_ws_sub_ops(out.field(4)));
                if consumed > 0 { conn.consume_rx(consumed); conn.timing.last_active = *now; }
                conn.frag = Some(out.field(3).clone_st());
                let sent = conn.send_borrowed_parts(poller, *now, wire, None); Some(conn.finish_write(sent, flag == 0, consumed > 0, *now, timeouts.header))
            });
            return match inline_step {
                Some(Some(step)) => step,
                Some(None) => { frag.mark_mt(); subs_arr.mark_mt(); dispatch(conn, PoolJob::WsStep { token, ws_ctx, rx_ba: LeanRef::from_ba_mt(conn.rx.as_slice()), rx_len, frag, subs_arr, inbox: inbox.clone() }, false) }
                None => conn.close_step(true),
            };
        }
        if let Some(pb) = &conn.pending_body {
            if *now >= pb.deadline { conn.send_408_now(); return ConnStep::Close; }
            if conn.rx.len() < pb.content_len { return if conn.peer_eof { ConnStep::Close } else { ConnStep::Done }; }
            let pb = conn.pending_body.take().unwrap();
            let body = if pb.inline { LeanRef::from_ba(&conn.rx.as_slice()[..pb.content_len]) } else { LeanRef::from_ba_mt(&conn.rx.as_slice()[..pb.content_len]) };
            if pb.content_len > 0 { conn.consume_rx(pb.content_len); }
            return if pb.inline { let sent = cbs.on_body.apply_io_4(pb.req, body, pb.ip_lean, |v| conn.send_borrowed_parts(poller, *now, v.field(0), Some(v.field(1)))).unwrap_or(false); conn.finish_write(sent, pb.keep_alive, true, *now, timeouts.header) }
            else { pb.ip_lean.mark_mt(); dispatch(conn, PoolJob::Body { token, req: pb.req, body, ip: pb.ip_lean, keep_alive: pb.keep_alive, inbox: inbox.clone() }, true) };
        }
        if conn.timing.hdr_deadline.is_some_and(|dl| *now >= dl) { conn.send_408_now(); return ConnStep::Close; }
        let (head_end, consume_len) = match find_header_end(conn.rx.as_slice(), &mut conn.rx_hdr_scanned) {
            Some(p) if p > MAX_REQ_HDR_BYTES => return conn.send_head_reject(poller, *now, HeadReject::HeadersTooLarge),
            Some(p) => (p, p + 4),
            None if conn.rx.len() > MAX_REQ_HDR_BYTES => return conn.send_head_reject(poller, *now, HeadReject::HeadersTooLarge),
            None => return if conn.peer_eof { ConnStep::Close } else { ConnStep::Done },
        };
        conn.timing.hdr_deadline = None;
        let rx = conn.rx.as_slice();
        let check = match inspect_request_head(&rx[..head_end], conn.ip_addr, *proxy_trust) {
            Ok(c) => c,
            Err(rej) => return conn.send_head_reject(poller, *now, rej),
        };
        if let Some(rl) = rate_limiter.as_ref().filter(|_| !check.is_health_probe) {
            if let Err(ra) = rl.check(check.client_ip) { return conn.send_error_close(poller, *now, "429 Too Many Requests", Some(ra), "too many requests\r\n"); }
        }
        let req_ip = if check.client_ip == normalize_ip(conn.ip_addr) { conn.ip_lean.clone() } else { mk_ip_lean(check.client_ip) };
        let avail = rx.len().saturating_sub(consume_len);
        let inline_len = if check.content_len > 0 && check.content_len <= avail && check.content_len <= MAX_INLINE_BODY_BYTES { check.content_len } else { 0 };
        let (head_ba, inline_body, inline_mode) = (LeanRef::from_ba(&rx[..head_end]), LeanRef::from_ba(&rx[consume_len..consume_len + inline_len]), if state.http_blocked.load(Ordering::Relaxed) { 2 } else { 1 });
        enum HeadRes { Step(ConnStep), DeferHead, DeferBody { cl: usize, keep_alive: bool, req: LeanRef } }
        let res = cbs.on_head.apply_io_5(head_ba, inline_body, req_ip.clone(), inline_mode, |act| match act.tag() {
            7 => HeadRes::DeferHead,
            t @ (0 | 1) => {
                let raw_bc = act.field(2).as_usize(); if (raw_bc & BODY_BLOCKED_BIT) != 0 { state.http_blocked.store(true, Ordering::Relaxed); }
                conn.consume_rx(consume_len + (raw_bc & !BODY_BLOCKED_BIT).min(avail));
                let s = conn.send_borrowed_parts(poller, *now, act.field(0), Some(act.field(1))); HeadRes::Step(conn.finish_write(s, t == 1, true, *now, timeouts.header))
            }
            t @ (2 | 3) => {
                let cl = act.field(0).as_usize();
                if cl > MAX_REQ_BODY_BYTES { return HeadRes::Step(conn.send_head_reject(poller, *now, HeadReject::PayloadTooLarge)); }
                conn.consume_rx(consume_len);
                conn.pending_body = Some(PendingBody { content_len: cl, keep_alive: t == 3, req: act.field(1).clone_st(), ip_lean: req_ip.clone(), inline: true, deadline: *now + timeouts.body });
                HeadRes::Step(ConnStep::Continue)
            }
            t @ (5 | 6) => HeadRes::DeferBody { cl: act.field(0).as_usize(), keep_alive: t == 6, req: act.field(1).clone_mt() },
            4 => { conn.consume_rx(consume_len); let (ctx, s) = (act.field(1).clone_mt(), conn.send_borrowed_parts(poller, *now, act.field(0), None)); HeadRes::Step(conn.finish_ws_upgrade(s, ctx, &cbs.init_frag, *now)) }
            _ => { conn.consume_rx(consume_len); HeadRes::Step(conn.close_step(true)) }
        }).unwrap_or_else(|| { conn.consume_rx(consume_len); HeadRes::Step(conn.close_step(true)) });
        match res {
            HeadRes::Step(s) => s,
            HeadRes::DeferBody { cl, keep_alive, req } => {
                if cl > MAX_REQ_BODY_BYTES { return conn.send_head_reject(poller, *now, HeadReject::PayloadTooLarge); }
                req_ip.mark_mt();
                if cl <= avail {
                    let body = LeanRef::from_ba_mt(&conn.rx.as_slice()[consume_len..consume_len + cl]);
                    conn.consume_rx(consume_len + cl); dispatch(conn, PoolJob::Body { token, req, body, ip: req_ip, keep_alive, inbox: inbox.clone() }, true)
                } else {
                    conn.consume_rx(consume_len);
                    conn.pending_body = Some(PendingBody { content_len: cl, keep_alive, req, ip_lean: req_ip, inline: false, deadline: *now + timeouts.body });
                    ConnStep::Continue
                }
            }
            HeadRes::DeferHead => {
                let head_mt = LeanRef::from_ba_mt(&conn.rx.as_slice()[..head_end]);
                req_ip.mark_mt(); conn.consume_rx(consume_len);
                dispatch(conn, PoolJob::Head { token, head_ba: head_mt, ip: req_ip, inbox: inbox.clone() }, true)
            }
        }
    }
    fn drive_step(&mut self, token: u64, mut step: ConnStep) { loop { match step { ConnStep::Continue => step = self.step_rx(token), ConnStep::Close => { self.close_conn(token); return; } ConnStep::Done => return } } }
    fn handle_readable(&mut self, token: u64, hangup: bool) {
        let now = self.now;
        loop {
            let (mut closed, mut got_bytes, mut hit_phase_cap) = (false, false, false);
            let was_pending_body = {
                let Some(c) = self.conns.get_mut(token) else { return };
                let phase_cap = if c.is_ws {
                    MAX_WS_RX_BUF_BYTES
                } else if let Some(pb) = &c.pending_body {
                    pb.content_len.saturating_add(65536).min(MAX_RX_BUF_BYTES)
                } else {
                    MAX_HDR_PHASE_RX_BYTES
                };
                let mut want = c.rx.buf.capacity().clamp(4096, 16384);
                loop {
                    if c.rx.len() >= phase_cap {
                        if rx_phase_cap_should_close(c.is_ws, c.pending_body.is_some(), c.in_flight, c.close_after_tx) { closed = true; } else { hit_phase_cap = true; }
                        break;
                    }
                    if c.rx.len() >= 16384 && TOTAL_RX_BYTES.load(Ordering::Relaxed) >= MAX_TOTAL_RX_BYTES { closed = true; break; }
                    let fd = c.fd; let (n, cap) = c.rx.write_spare(want, phase_cap, |spare| read_fd_uninit(fd, spare));
                    if n > 0 { got_bytes = true; c.sync_rx_accounting(); if (n as usize) < cap { break; } want = (want * 2).min(65536); }
                    else if n == 0 { c.peer_eof = true; break; }
                    else { let e = last_errno(); if e == libc::EINTR { continue; } else if !is_wouldblock(e) { closed = true; } break; }
                }
                if got_bytes { c.timing.on_rx_bytes(now, c.is_ws, c.pending_body.is_some(), &self.timeouts); }
                c.pending_body.is_some()
            };
            if closed { self.close_conn(token); return; }
            if got_bytes { self.drive_step(token, ConnStep::Continue); }
            if hit_phase_cap && !was_pending_body && self.conns.get(token).is_some_and(|c| c.pending_body.is_some()) {
                continue;
            }
            if self.conns.get(token).is_some_and(|c| c.ready_to_close(hangup)) { self.close_conn(token); }
            return;
        }
    }
    fn run(mut self) {
        CUR_WORKER.set(self.idx); LOCAL_STATE.with(|s| *s.borrow_mut() = Some(self.state.clone()));
        let (_tls_guard, mut events, mut last_sweep) = (WorkerTlsGuard, Vec::with_capacity(POLL_BATCH), self.now);
        let poll_ms = self.timeouts.sweep_interval.as_millis().clamp(10, 250) as i32;
        while !self.state.is_stopped() {
            self.drain_local_bcast(); self.poller.wait(&mut events, poll_ms); self.now = Instant::now();
            for ev in events.drain(..) {
                match ev.token {
                    TOKEN_LISTEN => self.accept_all(), TOKEN_WAKE => self.drain_inbox(),
                    t => {
                        if ev.readable || ev.hangup { self.handle_readable(t, ev.hangup); }
                        self.drain_local_bcast();
                        if ev.writable && self.conns.get_mut(t).is_some_and(|c| !c.flush_tx(&self.poller, self.now) || c.ready_to_close(false)) { self.close_conn(t); }
                    }
                }
            }
            if self.now.duration_since(last_sweep) >= self.timeouts.sweep_interval { last_sweep = self.now; self.sweep_idle(self.now); }
        }
        for t in self.conns.iter_mut().map(|(t, _)| t).collect::<Vec<_>>() { self.close_conn(t); }
        close_fd(self.listen_fd);
    }
}

fn install_signal_handlers() {
    unsafe { libc::signal(libc::SIGPIPE, libc::SIG_IGN); let mut sa: libc::sigaction = std::mem::zeroed(); sa.sa_sigaction = handle_stop_signal as *const () as usize; for sig in [libc::SIGINT, libc::SIGTERM] { libc::sigaction(sig, &sa, std::ptr::null_mut()); } }
}

struct ServerInit {
    bind_ip: IpAddr, port: u16, first_fd: libc::c_int, num_workers: u32, per_w: usize,
    state: Arc<ServerState>, cbs: Arc<Callbacks>, pools: Arc<Vec<Arc<BlockingPool>>>,
    rl: Option<Arc<RateLimiter>>, proxy_trust: ProxyTrust,
}

fn prepare_server(
    host_obj: *mut LeanObj, port_in: u16, num_workers_in: u32, rl_rules_obj: *mut LeanObj, proxy_hops: u8,
    raw_cbs: [*mut LeanObj; 5], on_ws_project_opt: *mut LeanObj, foreground: bool,
) -> Result<ServerInit, String> {
    let ([init_frag, on_head, on_body, on_ws_bytes, on_ws_leave], opt_ref) = (raw_cbs.map(LeanRef), LeanRef(on_ws_project_opt));
    let num_workers = if num_workers_in == 0 { available_cpus().clamp(1, 16) as u32 } else { num_workers_in.clamp(1, 64) };
    let (bind_ip, first_fd) = parse_bind_ip(val(host_obj).as_str()).map_err(|e| e.to_string())
        .and_then(|ip| create_listener(ip, port_in, cfg!(target_os = "linux") && num_workers > 1).map(|fd| (ip, fd)).map_err(|e| format!("failed to bind {ip}:{port_in}: {e}")))?;
    let per_w = (64usize / (num_workers as usize).max(1)).clamp(2, 4);
    let mark = |r: &LeanRef| if foreground { r.mark_persistent(); } else { r.mark_mt(); };
    let on_ws_project = (opt_ref.borrow().tag() == 1).then(|| { let r = opt_ref.borrow().field(0).clone_st(); mark(&r); r });
    drop(opt_ref);
    for r in [&init_frag, &on_head, &on_body, &on_ws_bytes, &on_ws_leave] { mark(r); }
    let (cbs, port) = (Arc::new(Callbacks { init_frag, on_head, on_body, on_ws_bytes, on_ws_leave, on_ws_project }), if port_in == 0 { bound_port(first_fd) } else { port_in });
    let state = ServerState::new(num_workers, foreground);
    let pools = Arc::new((0..num_workers).map(|_| BlockingPool::new(per_w, cbs.clone())).collect::<Vec<_>>());
    let (rl, proxy_trust) = RateLimiter::from_config(val(rl_rules_obj).as_bytes(), proxy_hops);
    Ok(ServerInit { bind_ip, port, first_fd, num_workers, per_w, state, cbs, pools, rl, proxy_trust })
}

fn spawn_extra_workers(init: &ServerInit) -> Vec<thread::JoinHandle<()>> {
    (1..init.num_workers as usize).map(|idx| {
        let (st, ps, cbs_c, rl_c, proxy_trust) = (init.state.clone(), init.pools.clone(), init.cbs.clone(), init.rl.clone(), init.proxy_trust);
        #[cfg(target_os = "linux")] let (bind_ip, port) = (init.bind_ip, init.port);
        #[cfg(not(target_os = "linux"))] let dup_fd = crate::dup_cloexec(init.first_fd);
        thread::spawn(move || with_lean_thread(move || {
            #[cfg(target_os = "linux")] let fd = create_listener(bind_ip, port, true).map_err(|e| format!("bind {bind_ip}:{port}: {e}"));
            #[cfg(not(target_os = "linux"))] let fd = if dup_fd >= 0 { Ok(dup_fd) } else { Err("dup listener socket") };
            match fd { Ok(lfd) => Worker::spawn_and_run(lfd, st, idx, ps, cbs_c, rl_c, proxy_trust), Err(e) => eprintln!("✗ worker {idx} failed to {e}") }
        }))
    }).collect()
}

ffi_export! {
    qed_server_ws_broadcast(topic_obj: *mut LeanObj, payload_obj: *mut LeanObj) => {
        let Some(state) = LOCAL_STATE.with(|s| s.borrow().clone()).or_else(|| read_unpoison(&FOREGROUND_STATE).clone()) else { return mk_io_unit(); };
        let topic = val(topic_obj).as_str(); let mask = read_unpoison(&state.topic_workers).get(topic).copied().unwrap_or(0);
        if mask == 0 { return mk_io_unit(); }
        let (cur, msg) = (CUR_WORKER.get(), Arc::new(BcastMsg { topic: topic.to_owned(), payload: LeanRef::clone_mt_ptr(payload_obj) }));
        let self_bit = if cur < 64 { 1u64 << cur } else { 0 }; let mut remote = mask & !self_bit;
        while remote != 0 {
            let i = remote.trailing_zeros() as usize; remote &= remote - 1;
            if let Some(inb) = state.inboxes.get(i) { inb.push_bcast(msg.clone()); }
        }
        if (mask & self_bit) != 0 { LOCAL_BCAST_Q.with(|q| q.borrow_mut().push(msg)); } mk_io_unit()
    };
    qed_server_run(
        host_obj: *mut LeanObj, port_in: u16, num_workers_in: u32,
        rl_rules_obj: *mut LeanObj, proxy_hops: u8,
        init_frag: *mut LeanObj, on_head: *mut LeanObj, on_body: *mut LeanObj, on_ws_bytes: *mut LeanObj, on_ws_leave: *mut LeanObj, on_ws_project_opt: *mut LeanObj,
    ) => {
        install_signal_handlers();
        SIGNAL_STOP.store(false, Ordering::SeqCst);
        let init = match prepare_server(host_obj, port_in, num_workers_in, rl_rules_obj, proxy_hops, [init_frag, on_head, on_body, on_ws_bytes, on_ws_leave], on_ws_project_opt, true) {
            Ok(v) => v,
            Err(e) => { eprintln!("✗ {e}"); return mk_io_ok(box_u32(1)); }
        };
        *write_unpoison(&FOREGROUND_STATE) = Some(init.state.clone());
        println!("▸ qed native server listening on http://{}:{} ({} I/O worker{}, {} handler threads)",
            match init.bind_ip { IpAddr::V4(v4) => v4.to_string(), IpAddr::V6(v6) => format!("[{v6}]") },
            init.port, init.num_workers, if init.num_workers == 1 { "" } else { "s" }, init.per_w * (init.num_workers as usize));
        let _ = io::stdout().flush();
        let handles = spawn_extra_workers(&init);
        Worker::spawn_and_run(init.first_fd, init.state.clone(), 0, init.pools.clone(), init.cbs.clone(), init.rl, init.proxy_trust);
        init.state.request_stop();
        for h in handles { let _ = h.join(); }
        for p in init.pools.iter() { p.shutdown(); }
        *write_unpoison(&FOREGROUND_STATE) = None;
        mk_io_ok(box_u32(0))
    };
    qed_server_start(
        host_obj: *mut LeanObj, port_in: u16, num_workers_in: u32,
        rl_rules_obj: *mut LeanObj, proxy_hops: u8,
        init_frag: *mut LeanObj, on_head: *mut LeanObj, on_body: *mut LeanObj, on_ws_bytes: *mut LeanObj, on_ws_leave: *mut LeanObj, on_ws_project_opt: *mut LeanObj,
    ) => {
        unsafe { libc::signal(libc::SIGPIPE, libc::SIG_IGN); }
        let res = prepare_server(host_obj, port_in, num_workers_in, rl_rules_obj, proxy_hops, [init_frag, on_head, on_body, on_ws_bytes, on_ws_leave], on_ws_project_opt, false).map(|init| {
            let mut handles = spawn_extra_workers(&init);
            let (lfd, st, ps, cbs_c, rl_c, proxy_trust) = (init.first_fd, init.state.clone(), init.pools.clone(), init.cbs.clone(), init.rl.clone(), init.proxy_trust);
            handles.push(thread::spawn(move || with_lean_thread(move || Worker::spawn_and_run(lfd, st, 0, ps, cbs_c, rl_c, proxy_trust))));
            let id = BG_SERVERS.insert(Arc::new(BgServer { state: init.state, handles: Mutex::new(handles), pools: init.pools }));
            (id, init.port)
        });
        mk_io_except(res, |(id, port)| mk_prod(box_u64(id), qed_lean_box(port as usize)))
    };
    qed_server_stop(handle: u64) => {
        if let Some(bg) = BG_SERVERS.remove(handle) {
            bg.state.request_stop();
            for h in std::mem::take(&mut *lock_unpoison(&bg.handles)) { let _ = h.join(); }
            for p in bg.pools.iter() { p.shutdown(); }
        }
        mk_io_unit()
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{io::Read, net::{TcpListener, TcpStream}, os::fd::AsRawFd};

    fn push_via_spare(bq: &mut ByteQueue, data: &[u8], max_len: usize) -> isize { bq.write_spare(data.len(), max_len, |spare| { let n = data.len().min(spare.len()); spare[..n].write_copy_of_slice(&data[..n]); n as isize }).0 }

    #[test]
    fn stop_flag_isolates_instances_and_signal_handling() {
        SIGNAL_STOP.store(false, Ordering::SeqCst);
        let (fg, bg1, bg2) = (StopFlag::new(true), StopFlag::new(false), StopFlag::new(false));
        assert!(!fg.is_stopped() && !bg1.is_stopped() && !bg2.is_stopped());
        bg1.trigger();
        assert!(bg1.is_stopped() && !bg2.is_stopped() && !fg.is_stopped());
        SIGNAL_STOP.store(true, Ordering::SeqCst);
        assert!(fg.is_stopped() && !bg2.is_stopped());
        SIGNAL_STOP.store(false, Ordering::SeqCst);
    }

    #[test]
    fn byte_queue_direct_append_compact_and_shrink() {
        let (mut q, big) = (ByteQueue::default(), vec![0xABu8; COMPACT_THRESHOLD + 4096]);
        assert_eq!((push_via_spare(&mut q, &big, MAX_RX_BUF_BYTES) as usize, q.len()), (big.len(), big.len()));
        q.consume(COMPACT_THRESHOLD); assert_eq!((q.pos, q.as_slice()), (0, &[0xABu8; 4096][..]));
        assert_eq!((push_via_spare(&mut q, &[1, 2, 3, 4], 4098), q.len()), (2, 4098));
        q.consume(4098); assert!(q.is_empty() && q.buf.capacity() <= 4096);
    }
    #[test]
    fn conn_slab_insert_aba_and_token_range() {
        let mut slab: ConnSlab<u32> = ConnSlab::new();
        let ins = |s: &mut ConnSlab<u32>, v| { let (i, t) = s.alloc_slot().unwrap(); s.insert_at(i, v); (i, t) };
        let ((i1, t1), (_, t2)) = (ins(&mut slab, 100), ins(&mut slab, 200));
        assert!(t1 >= 16 && t2 >= 16 && t2 != t1 && slab.len() == 2 && slab.get(t1) == Some(&100));
        assert_eq!((slab.remove(t1), slab.get(t1)), (Some(100), None));
        let (i3, t3) = ins(&mut slab, 300);
        assert!(i3 == i1 && t3 != t1 && (slab.get(t1).copied(), slab.remove(t1), slab.get(t3).copied()) == (None, None, Some(300)));
        let (ic, tc) = slab.alloc_slot().unwrap(); slab.cancel_slot(ic); assert_eq!((slab.get(tc), slab.len()), (None, 2));
    }
    #[test]
    fn rate_limiter_burst_429_refill_v4mapped_and_batch_eviction() {
        let rl = RateLimiter::new_multi(&[(10, 1000, 2)]);
        let v4 = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1));
        let v4_mapped = IpAddr::V6(Ipv4Addr::new(192, 0, 2, 1).to_ipv6_mapped());
        assert_eq!((rl.check_at(v4, 0), rl.check_at(v4_mapped, 0), rl.check_at(v4, 0).is_err(), rl.check_at(v4, 100), rl.check_at(v4_mapped, 100).is_err()), (Ok(()), Ok(()), true, Ok(()), true));
        let v6 = IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1));
        assert_eq!((rl.check_at(v6, 0), rl.check_at(v6, 0), rl.check_at(v6, 0).is_err()), (Ok(()), Ok(()), true));

        // Arbitrary duration windows: 10/m (6s/req), 1/h (3600s/req), 5/ms, and 10/500ms (50ms/req)
        let rl_min = RateLimiter::new_multi(&[(10, 60_000, 2)]);
        assert_eq!((rl_min.check_at(v4, 0), rl_min.check_at(v4, 0), rl_min.check_at(v4, 0)), (Ok(()), Ok(()), Err(6)));
        assert_eq!(rl_min.check_at(v4, 5_999), Err(1));
        assert_eq!((rl_min.check_at(v4, 6_000), rl_min.check_at(v4, 6_000)), (Ok(()), Err(6)));
        let rl_hr = RateLimiter::new_multi(&[(1, 3_600_000, 1)]);
        assert_eq!((rl_hr.check_at(v4, 0), rl_hr.check_at(v4, 0), rl_hr.check_at(v4, 1_800_000), rl_hr.check_at(v4, 3_600_000)), (Ok(()), Err(3600), Err(1800), Ok(())));
        let rl_ms = RateLimiter::new_multi(&[(5, 1, 2)]);
        assert_eq!((rl_ms.check_at(v4, 0), rl_ms.check_at(v4, 0), rl_ms.check_at(v4, 0), rl_ms.check_at(v4, 1)), (Ok(()), Ok(()), Err(1), Ok(())));
        let rl_half = RateLimiter::new_multi(&[(10, 500, 1)]);
        assert_eq!((rl_half.check_at(v4, 0), rl_half.check_at(v4, 49), rl_half.check_at(v4, 50)), (Ok(()), Err(1), Ok(())));

        // Multi-scale atomic enforcement: 2/s burst 2 + 3/m burst 3 + 4/h burst 4
        let rl_multi = RateLimiter::new_multi(&[(2, 1000, 2), (3, 60_000, 3), (4, 3_600_000, 4)]);
        assert_eq!((rl_multi.check_at(v4, 0), rl_multi.check_at(v4, 0)), (Ok(()), Ok(())));
        // 3rd req at t=0 rejected by 2/s (wait 500ms -> 1s) and MUST NOT consume /m or /h tokens!
        assert_eq!(rl_multi.check_at(v4, 0), Err(1));
        assert_eq!(rl_multi.check_at(v4, 0), Err(1));
        // After 1s, 2/s refilled to 2; 3rd successful req consumes the last /m token (leaving 1s of refill -> 19s wait); 4th rejected without burning /s or /h
        assert_eq!(rl_multi.check_at(v4, 1_000), Ok(()));
        assert_eq!(rl_multi.check_at(v4, 1_000), Err(19));
        // After 20s total, /m refilled 1 token -> 4th successful req exhausts /h (880s wait); next req returns max wait (880s, not 20s)
        assert_eq!(rl_multi.check_at(v4, 20_000), Ok(()));
        assert_eq!(rl_multi.check_at(v4, 20_000), Err(880));

        // Flood shard 0 beyond cap within <1s and verify bounded size + recent rate-limited attacker is NOT evicted
        let rl_ev = RateLimiter::new_multi(&[(100, 1000, 1)]);
        let mut shard0_ips = (1u32..).map(|n| IpAddr::V4(Ipv4Addr::from(0x0A00_0000 | n))).filter(|&ip| RateLimiter::shard_idx(ip) == 0);
        let first_batch: Vec<IpAddr> = (&mut shard0_ips).take(RL_MAX_ENTRIES_PER_SHARD - 1).collect();
        for (i, &ip) in first_batch.iter().enumerate() { assert_eq!(rl_ev.check_at(ip, i as u64), Ok(())); }
        let attacker = shard0_ips.next().unwrap();
        let atk_t = 50_000u64;
        assert_eq!(rl_ev.check_at(attacker, atk_t), Ok(()));
        assert!(rl_ev.check_at(attacker, atk_t).is_err());
        for (j, ip) in shard0_ips.take(RL_EVICT_BATCH + 20).enumerate() { assert_eq!(rl_ev.check_at(ip, atk_t + 1 + j as u64), Ok(())); }
        assert!(lock_unpoison(&rl_ev.shards[0]).map.len() <= RL_MAX_ENTRIES_PER_SHARD);
        assert!(rl_ev.check_at(attacker, atk_t).is_err(), "recent rate-limited attacker must survive eviction");
    }
    #[test]
    fn rate_limit_config_and_xff_anti_spoofing() {
        assert_eq!(resolve_rate_limit_config(&[], u8::MAX, None), (vec![], ProxyTrust::new(0)));
        assert_eq!(resolve_rate_limit_config(&[(0, 1000, 0)], u8::MAX, Some("my-svc")), (vec![], ProxyTrust::new(1)));
        assert_eq!(resolve_rate_limit_config(&[(10, 0, 20)], u8::MAX, None), (vec![], ProxyTrust::new(0)));
        assert_eq!(resolve_rate_limit_config(&[(10, 1000, 20), (100, 60_000, 100)], u8::MAX, None), (vec![(10, 1000, 20), (100, 60_000, 100)], ProxyTrust::new(0)));
        assert_eq!(resolve_rate_limit_config(&[(5, 1000, 15)], u8::MAX, Some("cr-svc")), (vec![(5, 1000, 15)], ProxyTrust::new(1)));
        assert_eq!(resolve_rate_limit_config(&[(5, 1000, 15)], 2, Some("cr-svc")), (vec![(5, 1000, 15)], ProxyTrust::new(2)));
        assert_eq!(resolve_rate_limit_config(&[(5, 1000, 15)], 0, Some("cr-svc")), (vec![(5, 1000, 15)], ProxyTrust::new(0)));
        assert_eq!(resolve_rate_limit_config(&[(5, 1000, 0)], 99, None), (vec![(5, 1000, 1)], ProxyTrust::new(MAX_TRUSTED_HOPS)));
        let mut raw = Vec::new();
        for (r, w, b) in [(2u64, 1000u64, 2u64), (3, 60_000, 3)] {
            raw.extend_from_slice(&r.to_le_bytes()); raw.extend_from_slice(&w.to_le_bytes()); raw.extend_from_slice(&b.to_le_bytes());
        }
        assert_eq!(decode_rate_limit_rules(&raw), vec![(2, 1000, 2), (3, 60_000, 3)]);

        let proxy_peer = IpAddr::V4(Ipv4Addr::new(169, 254, 1, 1));
        let public_peer = IpAddr::V4(Ipv4Addr::new(203, 0, 113, 9));
        let real_cli = IpAddr::V4(Ipv4Addr::new(198, 51, 100, 42));
        let req_spoof = b"GET /api HTTP/1.1\r\nHost: app.test\r\nX-Forwarded-For: 1.2.3.4, 5.6.7.8, 198.51.100.42";
        // Direct connection (0 trusted hops) ignores XFF completely
        assert_eq!(inspect_request_head(req_spoof, proxy_peer, ProxyTrust::new(0)).unwrap().client_ip, proxy_peer);
        // Public TCP peer CANNOT spoof XFF even when ProxyTrust(1) is configured
        assert_eq!(inspect_request_head(req_spoof, public_peer, ProxyTrust::new(1)).unwrap().client_ip, public_peer);
        // Trusted proxy with 1 hop takes rightmost entry (ignoring spoofed leftmost entries)
        assert_eq!(inspect_request_head(req_spoof, proxy_peer, ProxyTrust::new(1)).unwrap().client_ip, real_cli);
        // Multiple X-Forwarded-For header lines: proxy-appended final header wins
        let req_multi = b"GET /api HTTP/1.1\r\nHost: app.test\r\nX-Forwarded-For: 1.1.1.1, 2.2.2.2\r\nX-Forwarded-For: ::ffff:198.51.100.42";
        assert_eq!(inspect_request_head(req_multi, proxy_peer, ProxyTrust::new(1)).unwrap().client_ip, real_cli);
        // 2-hop proxy (CDN/LB -> GFE): 2nd from right wins, <2 entries falls back to peer
        let req_2hop = b"GET /api HTTP/1.1\r\nHost: app.test\r\nX-Forwarded-For: 9.9.9.9, 198.51.100.42, 34.1.2.3";
        assert_eq!(inspect_request_head(req_2hop, proxy_peer, ProxyTrust::new(2)).unwrap().client_ip, real_cli);
        let req_1entry = b"GET /api HTTP/1.1\r\nHost: app.test\r\nX-Forwarded-For: 198.51.100.42";
        assert_eq!(inspect_request_head(req_1entry, proxy_peer, ProxyTrust::new(2)).unwrap().client_ip, proxy_peer);
        // Malformed rightmost XFF falls back safely to peer IP
        let req_bad_xff = b"GET /api HTTP/1.1\r\nHost: app.test\r\nX-Forwarded-For: 1.2.3.4, not-an-ip";
        assert_eq!(inspect_request_head(req_bad_xff, proxy_peer, ProxyTrust::new(1)).unwrap().client_ip, proxy_peer);
    }
    #[test]
    fn request_head_smuggling_limits_and_health_probes() {
        let (peer, no_proxy) = (IpAddr::V4(Ipv4Addr::LOCALHOST), ProxyTrust::new(0));
        // Health probe exemptions (exact GET/HEAD only)
        for p in ["/_qed/health", "/healthz", "/readyz"] {
            for m in ["GET", "HEAD"] {
                let raw = format!("{m} {p} HTTP/1.1\r\nHost: localhost");
                assert!(inspect_request_head(raw.as_bytes(), peer, no_proxy).unwrap().is_health_probe, "{m} {p}");
            }
            let post = format!("POST {p} HTTP/1.1\r\nHost: localhost");
            assert!(!inspect_request_head(post.as_bytes(), peer, no_proxy).unwrap().is_health_probe);
        }
        for non_probe in ["GET /healthz/sub HTTP/1.1\r\nHost: x", "GET /readyz?x=1 HTTP/1.1\r\nHost: x", "GET / HTTP/1.1\r\nHost: x"] {
            assert!(!inspect_request_head(non_probe.as_bytes(), peer, no_proxy).unwrap().is_health_probe);
        }
        // HTTP/1.0 without Host is allowed; duplicate identical Content-Length is allowed
        assert_eq!(inspect_request_head(b"GET /_qed/health HTTP/1.0", peer, no_proxy).unwrap().content_len, 0);
        assert_eq!(inspect_request_head(b"POST /x HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\nContent-Length: 5", peer, no_proxy).unwrap().content_len, 5);
        // Smuggling: Transfer-Encoding + Content-Length -> 400 Bad Request
        assert!(matches!(inspect_request_head(b"POST /x HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\nContent-Length: 5", peer, no_proxy), Err(HeadReject::BadRequest(_))));
        assert!(matches!(inspect_request_head(b"POST /x HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\nTransfer-Encoding: chunked", peer, no_proxy), Err(HeadReject::BadRequest(_))));
        // Transfer-Encoding alone -> 501 Not Implemented
        assert!(matches!(inspect_request_head(b"POST /x HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked", peer, no_proxy), Err(HeadReject::NotImplemented(_))));
        // Framing & limits matrix (including duplicate Authorization)
        assert!(matches!(inspect_request_head(b"POST /x HTTP/1.1\r\nHost: x\r\nContent-Length: 33554433", peer, no_proxy), Err(HeadReject::PayloadTooLarge)));
        assert!(matches!(inspect_request_head(b"POST /x HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\nContent-Length: 2", peer, no_proxy), Err(HeadReject::BadRequest(_))));
        for bad in [
            &b""[..], b"GET / HTTP/1.1", b"GET / HTTP/1.1\r\nHost: a\r\nHost: b", b"GET / HTTP/2.0\r\nHost: a",
            b"GET / HTTP/1.1\nHost: a", b"GET / HTTP/1.1\rHost: a", b"GET / HTTP/1.1\r\nHost: a\r\nX-Nul: a\0b",
            b"GET / HTTP/1.1\r\nHost: a\r\n folded: 1", b"GET / HTTP/1.1\r\nHost : a", b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: +5",
            b"GET / HTTP/1.1\r\nHost: a\r\nAuthorization: Bearer a\r\nAuthorization: Bearer b",
            b"GET / HTTP/1.1\r\nHost: evil.test/path", b"GET / HTTP/1.1\r\nHost: user@evil.test",
            b"GET / HTTP/1.1\r\nHost: a b", b"GET / HTTP/1.1\r\nHost: a?b", b"GET / HTTP/1.1\r\nHost: a#b", b"GET / HTTP/1.1\r\nHost: a\\b",
        ] {
            assert!(matches!(inspect_request_head(bad, peer, no_proxy), Err(HeadReject::BadRequest(_))), "expected 400 for {:?}", String::from_utf8_lossy(bad));
        }
        // Exact malformed-line error precedence (scan_crlf_line before fold/colon/name/value)
        for (raw, want) in [
            (&b"GET / HTTP/1.1\r\nHost: a\r\nBad Name: v\0x"[..], "invalid NUL byte in headers\r\n"),
            (b"GET / HTTP/1.1\r\nHost: a\r\nX-A: v\x07\nb", "bare LF in headers\r\n"),
            (b"GET / HTTP/1.1\r\nHost: a\r\nX-A: v\rb", "bare CR in headers\r\n"),
            (b"GET / HTTP/1.1\r\nHost: a\r\n fold: 1", "obsolete line folding not allowed\r\n"),
            (b"GET / HTTP/1.1\r\nHost: a\r\nNoColon", "malformed header\r\n"),
            (b"GET / HTTP/1.1\r\nHost: a\r\n: empty", "invalid header name\r\n"),
            (b"GET / HTTP/1.1\r\nHost: a\r\nX-A: v\x07b", "invalid header value\r\n"),
            (b"GET / HTTP/1.1\r\nHost: a\r\nX-A: v\x7fb", "invalid header value\r\n"),
        ] {
            assert_eq!(inspect_request_head(raw, peer, no_proxy), Err(HeadReject::BadRequest(want)), "raw={:?}", String::from_utf8_lossy(raw));
        }
        assert!(inspect_request_head(b"GET / HTTP/1.1\r\nHost: [::1]:8000\r\nX-Empty:  \t ", peer, no_proxy).is_ok());
        assert!(!rx_phase_cap_should_close(false, false, false, false));
        for (ws, pb, inf, cl) in [(true, false, false, false), (false, true, false, false), (false, false, true, false), (false, false, false, true)] {
            assert!(rx_phase_cap_should_close(ws, pb, inf, cl));
        }
        let many = format!("GET / HTTP/1.1\r\nHost: a\r\n{}", "X-H: 1\r\n".repeat(MAX_REQ_HEADERS));
        assert_eq!(inspect_request_head(many.trim_end_matches("\r\n").as_bytes(), peer, no_proxy), Err(HeadReject::HeadersTooLarge));
        let big = format!("GET / HTTP/1.1\r\nHost: a\r\nX-B: {}", "a".repeat(MAX_REQ_HDR_BYTES));
        assert_eq!(inspect_request_head(big.as_bytes(), peer, no_proxy), Err(HeadReject::HeadersTooLarge));
    }
    #[test]
    fn slowloris_header_slow_body_and_tx_stall_deadlines_over_tcp() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let addr = listener.local_addr().unwrap();
        let timeouts = ServerTimeouts { header: Duration::from_millis(90), body: Duration::from_millis(90), idle: Duration::from_secs(5), tx_stall: Duration::from_millis(80), ..ServerTimeouts::default() };

        // 1. Slowloris header trickle: peer sends 1 byte every 20ms (refreshing last_active), total deadline fires at 90ms with 408
        let (mut cli1, srv1) = (TcpStream::connect(addr).unwrap(), listener.accept().unwrap().0);
        srv1.set_nonblocking(true).unwrap(); cli1.set_read_timeout(Some(Duration::from_millis(500))).unwrap();
        let (t0, mut rx1) = (Instant::now(), ByteQueue::default());
        let mut tm1 = ConnTiming::new(t0, &timeouts);
        let mut fired_408 = false;
        for &b in b"GET / HTTP/1.1\r\nHost: slow.test\r\nX-A: 1\r\n" {
            cli1.write_all(&[b]).unwrap();
            std::thread::sleep(Duration::from_millis(20));
            let now = Instant::now();
            let (n, _) = rx1.write_spare(64, MAX_HDR_PHASE_RX_BYTES, |sp| read_fd_uninit(srv1.as_raw_fd(), sp));
            if n > 0 { tm1.on_rx_bytes(now, false, false, &timeouts); }
            assert!(now.duration_since(tm1.last_active) < Duration::from_millis(50));
            if tm1.check_timeout(now, false, false, None, &timeouts) == Some(true) { send_408_fd(srv1.as_raw_fd()); fired_408 = true; break; }
        }
        assert!(fired_408, "Slowloris header trickle must hit total header deadline even while last_active refreshes");
        drop(srv1);
        let mut resp = String::new(); let _ = cli1.read_to_string(&mut resp);
        assert!(resp.starts_with("HTTP/1.1 408 Request Timeout\r\n"), "got: {resp}");

        // 2. Slow-body total deadline: body phase fires 408 at body deadline even while bytes trickle in
        let (mut cli2, srv2) = (TcpStream::connect(addr).unwrap(), listener.accept().unwrap().0);
        srv2.set_nonblocking(true).unwrap(); cli2.set_read_timeout(Some(Duration::from_millis(500))).unwrap();
        let (t1, mut rx2) = (Instant::now(), ByteQueue::default());
        let mut tm2 = ConnTiming::new(t1, &timeouts);
        tm2.hdr_deadline = None;
        let body_dl = Some(t1 + timeouts.body);
        let mut body_timed_out = false;
        for _ in 0..10 {
            cli2.write_all(b"x").unwrap();
            std::thread::sleep(Duration::from_millis(20));
            let now = Instant::now();
            let (n, _) = rx2.write_spare(64, MAX_RX_BUF_BYTES, |sp| read_fd_uninit(srv2.as_raw_fd(), sp));
            if n > 0 { tm2.on_rx_bytes(now, false, true, &timeouts); }
            if tm2.check_timeout(now, false, false, body_dl, &timeouts) == Some(true) { send_408_fd(srv2.as_raw_fd()); body_timed_out = true; break; }
        }
        assert!(body_timed_out, "slow-body trickle must hit total body deadline");
        drop(srv2);
        let mut resp2 = String::new(); let _ = cli2.read_to_string(&mut resp2);
        assert!(resp2.starts_with("HTTP/1.1 408 Request Timeout\r\n"), "got: {resp2}");

        // 3. TX stall deadline fires even if last_active was just updated; idle keep-alive waits for idle timeout
        let t2 = Instant::now();
        let mut tm3 = ConnTiming::new(t2, &timeouts);
        tm3.hdr_deadline = None;
        let t3 = t2 + Duration::from_millis(100);
        tm3.last_active = t3;
        assert_eq!(tm3.check_timeout(t3, false, true, None, &timeouts), Some(false));
        assert_eq!(tm3.check_timeout(t3, false, false, None, &timeouts), None);
        assert_eq!(tm3.check_timeout(t3 + timeouts.idle + Duration::from_millis(1), false, false, None, &timeouts), Some(false));
    }
    #[test]
    fn find_header_end_incremental_and_pipelined() {
        let reqs = b"GET /a HTTP/1.1\r\nHost: x\r\n\r\nGET /b HTTP/1.1\r\nHost: y\r\r\n\r\n";
        let (mut buf, mut scanned, mut found1) = (Vec::new(), 0usize, None);
        for &b in &reqs[..28] { buf.push(b); found1 = find_header_end(&buf, &mut scanned); }
        let mut q = ByteQueue::default(); push_via_spare(&mut q, reqs, MAX_RX_BUF_BYTES);
        let p1 = find_header_end(q.as_slice(), &mut scanned).unwrap(); q.consume(p1 + 4);
        let p2 = find_header_end(q.as_slice(), &mut scanned).unwrap();
        assert_eq!((found1, p1, p2, &q.as_slice()[..p2]), (Some(24), 24, 25, &b"GET /b HTTP/1.1\r\nHost: y\r"[..]));
    }
    #[test]
    fn send_single_and_vectored_loopback() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let (cli, mut srv) = (TcpStream::connect(listener.local_addr().unwrap()).unwrap(), listener.accept().unwrap().0);
        assert!(matches!(send_raw(cli.as_raw_fd(), b"HTTP/1.1 200 OK\r\n".as_ptr() as *const _, 17), SendRes::Done(17)));
        assert!(matches!(send_iovs(cli.as_raw_fd(), &[iov(b"single")]), SendRes::Done(6)));
        assert!(matches!(send_pair_once(cli.as_raw_fd(), b"hdr:", b"body"), SendRes::Done(8)));
        let big = vec![b'X'; STACK_COALESCE_MAX + 64];
        assert!(matches!(send_pair_once(cli.as_raw_fd(), b"big:", &big), SendRes::Done(n) if n > 0));
        drop(cli); let mut got = Vec::new(); srv.read_to_end(&mut got).unwrap();
        assert_eq!((&got[..35], got.len()), (&b"HTTP/1.1 200 OK\r\nsinglehdr:bodybig:"[..], 35 + big.len()));
    }
    #[test]
    fn encode_ws_mux_hdr_lengths() {
        let mut hdr = [0u8; 15];
        assert_eq!(encode_ws_mux_hdr(&mut hdr, 0x01020304, 10), (7, 3)); assert_eq!(&hdr[..7], &[0x82, 15, 0x12, 1, 2, 3, 4]);
        assert_eq!(encode_ws_mux_hdr(&mut hdr, 7, 200), (9, 5)); assert_eq!(&hdr[..9], &[0x82, 126, 0, 205, 0x12, 0, 0, 0, 7]);
        assert_eq!(encode_ws_mux_hdr(&mut hdr, 9, 70000), (15, 11)); assert_eq!((hdr[1], hdr[10]), (127, 0x12));
    }
    #[test]
    fn listener_and_accepted_sockets_are_cloexec_and_rebind_while_child_runs() {
        let check_flags = |fd: libc::c_int, label: &str| {
            assert_ne!(unsafe { libc::fcntl(fd, libc::F_GETFD) } & libc::FD_CLOEXEC, 0, "{label} must set FD_CLOEXEC");
            assert_ne!(unsafe { libc::fcntl(fd, libc::F_GETFL) } & libc::O_NONBLOCK, 0, "{label} must set O_NONBLOCK");
        };
        let ip = IpAddr::V4(Ipv4Addr::LOCALHOST);
        let lfd = create_listener(ip, 0, false).unwrap();
        check_flags(lfd, "listener");
        #[cfg(not(target_os = "linux"))] let dup_fd = { let d = crate::dup_cloexec(lfd); assert!(d >= 0); check_flags(d, "dup listener"); d };
        let port = bound_port(lfd);
        let _cli = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).unwrap();
        let afd = loop { match accept_nonblock(lfd) { AcceptRes::Conn(fd, _) => break fd, AcceptRes::Again => std::thread::sleep(Duration::from_millis(2)), _ => panic!("accept failed") } };
        check_flags(afd, "accepted");
        let mut child = std::process::Command::new("sleep").arg("5").spawn().unwrap();
        close_fd(afd);
        drop(_cli);
        #[cfg(not(target_os = "linux"))] close_fd(dup_fd);
        close_fd(lfd);
        let mut lfd2 = create_listener(ip, port, false).expect("port must rebind immediately while child process is alive");
        for _ in 0..16 {
            let mut cli = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).unwrap();
            let afd2 = loop { match accept_nonblock(lfd2) { AcceptRes::Conn(fd, _) => break fd, AcceptRes::Again => std::thread::sleep(Duration::from_millis(1)), _ => panic!("accept failed") } };
            assert!(matches!(send_raw(afd2, b"ok".as_ptr() as *const _, 2), SendRes::Done(2)));
            close_fd(afd2);
            let mut buf = [0u8; 8];
            let _ = cli.read(&mut buf);
            drop(cli);
            close_fd(lfd2);
            lfd2 = create_listener(ip, port, false).expect("rapid rebind after server-closed HTTP-like conn must succeed");
        }
        close_fd(lfd2);
        let _ = child.kill();
        let _ = child.wait();
    }
}

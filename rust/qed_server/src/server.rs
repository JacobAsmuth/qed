use std::{cell::{Cell, RefCell}, collections::{HashMap, VecDeque}, io::{self, Write}, mem::MaybeUninit, net::{IpAddr, Ipv4Addr, Ipv6Addr}, str::FromStr, thread, time::{Duration, Instant}};
use std::sync::{atomic::{AtomicBool, AtomicUsize, Ordering}, Arc, Condvar, Mutex, OnceLock, RwLock};

use crate::lean_ffi::*;
use crate::{WakeFd, close_fd, is_wouldblock, last_errno, lock_unpoison, read_unpoison, set_sockopt, wait_unpoison, write_unpoison};

const MAX_REQ_HDR_BYTES: usize = 65536;
const MAX_INLINE_BODY_BYTES: usize = 65536;
const MAX_RX_BUF_BYTES: usize = 34 * 1024 * 1024;
const MAX_TX_BUF_BYTES: usize = 8 * 1024 * 1024;
const MAX_TX_SEND_ITERS: usize = 16;
const STACK_COALESCE_MAX: usize = 512;
const POLL_BATCH: usize = 512;
const COMPACT_THRESHOLD: usize = 65536;
const BODY_BLOCKED_BIT: usize = 1 << 29;
const TOKEN_LISTEN: u64 = 1;
const TOKEN_WAKE: u64 = 2;
const RL_SHARDS: usize = 16;
const RL_MAX_ENTRIES_PER_SHARD: usize = 4096;

fn env_parse<T: FromStr>(k: &str) -> Option<T> { std::env::var(k).ok().and_then(|s| s.trim().parse().ok()) }

// ---- Sharded Per-IP Token-Bucket Rate Limiter ----

struct IpBucket { tokens_milli: u64, last_ms: u64 }
struct RateLimiter { rps: u64, burst_milli: u64, epoch: Instant, shards: [Mutex<HashMap<IpAddr, IpBucket>>; RL_SHARDS] }
impl RateLimiter {
    fn new(rps: u64, burst: u64) -> Self { Self { rps, burst_milli: burst.saturating_mul(1000), epoch: Instant::now(), shards: std::array::from_fn(|_| Mutex::new(HashMap::new())) } }
    fn from_env() -> Option<Arc<Self>> {
        let rps = env_parse::<u64>("QED_RATE_LIMIT_RPS").filter(|&r| r > 0)?;
        Some(Arc::new(Self::new(rps, env_parse::<u64>("QED_RATE_LIMIT_BURST").filter(|&b| b > 0).unwrap_or_else(|| rps.saturating_mul(2).max(1)))))
    }
    #[inline] fn shard_idx(ip: IpAddr) -> usize {
        let fnv = |bs: &[u8]| bs.iter().fold(0xcbf29ce484222325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x100000001b3));
        (match ip { IpAddr::V4(v4) => fnv(&v4.octets()), IpAddr::V6(v6) => fnv(&v6.octets()) } as usize) & (RL_SHARDS - 1)
    }
    fn check(&self, ip: IpAddr) -> Result<(), u64> { self.check_at(ip, self.epoch.elapsed().as_millis() as u64) }
    fn check_at(&self, ip: IpAddr, now_ms: u64) -> Result<(), u64> {
        let mut map = lock_unpoison(&self.shards[Self::shard_idx(ip)]);
        if !map.contains_key(&ip) && map.len() >= RL_MAX_ENTRIES_PER_SHARD {
            let cutoff = now_ms.saturating_sub(60_000); map.retain(|_, b| b.last_ms >= cutoff);
            if map.len() >= RL_MAX_ENTRIES_PER_SHARD { if let Some(k) = map.iter().min_by_key(|(_, b)| b.last_ms).map(|(&k, _)| k) { map.remove(&k); } }
        }
        let b = map.entry(ip).or_insert(IpBucket { tokens_milli: self.burst_milli, last_ms: now_ms });
        let elapsed = now_ms.saturating_sub(b.last_ms);
        if elapsed > 0 { b.tokens_milli = b.tokens_milli.saturating_add(elapsed.saturating_mul(self.rps)).min(self.burst_milli); b.last_ms = now_ms; }
        if b.tokens_milli >= 1000 { b.tokens_milli -= 1000; Ok(()) }
        else { Err((1000 - b.tokens_milli).div_ceil(self.rps.saturating_mul(1000).max(1)).max(1)) }
    }
}

static STOP: AtomicBool = AtomicBool::new(false);
static HTTP_BLOCKED: AtomicBool = AtomicBool::new(false);
static WS_BLOCKED: AtomicBool = AtomicBool::new(false);
static INBOXES: RwLock<Option<Arc<Vec<Arc<WorkerInbox>>>>> = RwLock::new(None);
static TOPIC_WORKERS: OnceLock<RwLock<HashMap<String, u64>>> = OnceLock::new();
fn topic_workers() -> &'static RwLock<HashMap<String, u64>> { TOPIC_WORKERS.get_or_init(|| RwLock::new(HashMap::new())) }
extern "C" fn handle_stop_signal(_: libc::c_int) { STOP.store(true, Ordering::SeqCst); }

thread_local! {
    static CUR_WORKER: Cell<usize> = const { Cell::new(usize::MAX) };
    static LOCAL_BCAST_Q: RefCell<Vec<Arc<BcastMsg>>> = const { RefCell::new(Vec::new()) };
    static LOCAL_INBOXES: RefCell<Option<Arc<Vec<Arc<WorkerInbox>>>>> = const { RefCell::new(None) };
}
struct WorkerTlsGuard;
impl Drop for WorkerTlsGuard { fn drop(&mut self) { CUR_WORKER.set(usize::MAX); LOCAL_BCAST_Q.with(|q| q.borrow_mut().clear()); LOCAL_INBOXES.with(|i| *i.borrow_mut() = None); } }

// ---- Cursor-Based RX Byte Queue, Incremental Header Scanner & Generational Slab ----

#[derive(Default)]
struct ByteQueue { buf: Vec<u8>, pos: usize }
impl ByteQueue {
    #[inline] fn as_slice(&self) -> &[u8] { &self.buf[self.pos..] }
    #[inline] fn len(&self) -> usize { self.buf.len() - self.pos }
    #[inline] fn is_empty(&self) -> bool { self.pos >= self.buf.len() }
    fn write_spare(&mut self, want: usize, max_len: usize, f: impl FnOnce(*mut u8, usize) -> isize) -> (isize, usize) {
        if self.pos >= self.buf.len() { self.buf.clear(); self.pos = 0; }
        let cap = want.min(max_len.saturating_sub(self.len()));
        if cap == 0 { return (0, 0); }
        self.buf.reserve(cap);
        let spare = self.buf.spare_capacity_mut();
        let wlen = spare.len().min(cap);
        let n = f(spare.as_mut_ptr() as *mut u8, wlen);
        if n > 0 { unsafe { self.buf.set_len(self.buf.len() + (n as usize).min(wlen)); } }
        (n, wlen)
    }
    fn consume(&mut self, n: usize) {
        self.pos += n.min(self.len());
        if self.pos >= self.buf.len() { self.buf.clear(); self.pos = 0; if self.buf.capacity() > COMPACT_THRESHOLD { self.buf.shrink_to(4096); } }
        else if self.pos >= COMPACT_THRESHOLD && self.pos * 2 >= self.buf.len() { let rem = self.buf.len() - self.pos; self.buf.copy_within(self.pos.., 0); self.buf.truncate(rem); self.pos = 0; }
    }
}

fn find_header_end(slice: &[u8], scanned: &mut usize) -> Option<usize> {
    let mut i = (*scanned).saturating_sub(3);
    while i + 3 < slice.len() {
        match slice[i + 3] { b'\n' if &slice[i..i + 3] == b"\r\n\r" => { *scanned = 0; return Some(i); } b'\n' => i += 2, b'\r' => i += 1, _ => i += 4 }
    }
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
    fn alloc_slot(&mut self) -> (u32, u64) {
        if let Some(i) = self.free.pop() { (i, Self::encode(i as usize, self.slots[i as usize].gen)) }
        else { let i = self.slots.len() as u32; debug_assert!(i <= 0xFFFF); self.slots.push(ConnSlot { gen: 1, val: None }); (i, Self::encode(i as usize, 1)) }
    }
    fn insert_at(&mut self, idx: u32, val: T) { self.slots[idx as usize].val = Some(val); self.len += 1; }
    fn cancel_slot(&mut self, idx: u32) { let s = &mut self.slots[idx as usize]; s.gen = Self::next_gen(s.gen); self.free.push(idx); }
    #[inline] fn get(&self, t: u64) -> Option<&T> { let (i, g) = Self::decode(t)?; self.slots.get(i).filter(|s| s.gen == g).and_then(|s| s.val.as_ref()) }
    #[inline] fn get_mut(&mut self, t: u64) -> Option<&mut T> { let (i, g) = Self::decode(t)?; self.slots.get_mut(i).filter(|s| s.gen == g).and_then(|s| s.val.as_mut()) }
    fn remove(&mut self, t: u64) -> Option<T> {
        let (i, g) = Self::decode(t)?; let s = self.slots.get_mut(i).filter(|s| s.gen == g)?;
        let val = s.val.take()?; s.gen = Self::next_gen(s.gen); self.free.push(i as u32); self.len -= 1; Some(val)
    }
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
impl Callbacks {
    #[inline] fn on_head<R>(&self, head: LeanRef, body: LeanRef, ip: LeanRef, inline_mode: usize, f: impl FnOnce(LeanVal<'_>) -> R) -> Option<R> {
        unsafe { with_io_ok(lean_apply_5(self.on_head.clone_ptr(), head.into_raw(), body.into_raw(), ip.into_raw(), qed_lean_box(inline_mode), qed_lean_box(0)), f) }
    }
    #[inline] fn on_body<R>(&self, req: LeanRef, body: LeanRef, ip: LeanRef, f: impl FnOnce(LeanVal<'_>) -> R) -> Option<R> {
        unsafe { with_io_ok(lean_apply_4(self.on_body.clone_ptr(), req.into_raw(), body.into_raw(), ip.into_raw(), qed_lean_box(0)), f) }
    }
    #[inline] fn on_ws_bytes<R>(&self, ctx: LeanRef, rx: LeanRef, frag: LeanRef, subs: LeanRef, inline: bool, f: impl FnOnce(LeanVal<'_>) -> R) -> Option<R> {
        unsafe { with_io_ok(lean_apply_6(self.on_ws_bytes.clone_ptr(), ctx.into_raw(), rx.into_raw(), frag.into_raw(), subs.into_raw(), qed_lean_box(inline as usize), qed_lean_box(0)), f) }
    }
    #[inline] fn on_ws_leave(&self, ctx: LeanRef, ch: LeanRef, params: LeanRef) {
        unsafe { qed_lean_dec(lean_apply_4(self.on_ws_leave.clone_ptr(), ctx.into_raw(), ch.into_raw(), params.into_raw(), qed_lean_box(0))); }
    }
    #[inline] fn on_ws_project(proj: &LeanRef, ctx: &LeanRef, ch: &LeanRef, params: &LeanRef, pay: &LeanRef) -> LeanRef {
        LeanRef(unsafe { lean_apply_4(proj.clone_ptr(), ctx.clone_ptr(), ch.clone_ptr(), params.clone_ptr(), pay.clone_ptr()) })
    }
}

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
            thread::spawn(move || with_lean_thread(|| loop {
                let mut q = lock_unpoison(&p.queue);
                while q.0.is_empty() && !q.2 { q.1 += 1; p.idle_hint.store(q.1, Ordering::Relaxed); q = wait_unpoison(&p.cv, q); q.1 -= 1; p.idle_hint.store(q.1, Ordering::Relaxed); }
                let Some(job) = q.0.pop_front() else { break };
                drop(q); exec_pool_job(&c, job);
            }))
        }).collect();
        pool
    }
    fn try_push(&self, job: PoolJob, bounded: bool, idle_only: bool) -> Result<(), PoolJob> {
        let mut q = lock_unpoison(&self.queue);
        if q.2 || if idle_only { q.1 == 0 || !q.0.is_empty() } else { bounded && q.0.len() >= 8192 } { return Err(job); }
        let notify = q.1 > 0; q.0.push_back(job); drop(q); if notify { self.cv.notify_one(); } Ok(())
    }
    fn shutdown(&self) { { lock_unpoison(&self.queue).2 = true; self.cv.notify_all(); } for h in std::mem::take(&mut *lock_unpoison(&self.handles)) { let _ = h.join(); } }
}

fn submit_pool_job(pools: &[Arc<BlockingPool>], idx: usize, mut job: PoolJob, bounded: bool) -> bool {
    if pools[idx].idle_hint.load(Ordering::Relaxed) == 0 {
        for off in 1..pools.len() {
            let peer = &pools[(idx + off) % pools.len()];
            if peer.idle_hint.load(Ordering::Relaxed) > 0 { match peer.try_push(job, false, true) { Ok(()) => return true, Err(j) => job = j } }
        }
    }
    pools[idx].try_push(job, bounded, false).is_ok()
}

fn mk_ip_lean(ip: IpAddr) -> LeanRef {
    let mut buf = [0u8; 64];
    let n = { let mut c = io::Cursor::new(&mut buf[..]); let _ = write!(c, "{ip}"); c.position() as usize };
    LeanRef::from_str_mt(std::str::from_utf8(&buf[..n]).unwrap_or(""))
}
fn build_subs_arr(subs: &[WsSub]) -> LeanRef {
    let arr = LeanRef::mk_array(subs.iter().map(|s| LeanRef::mk_prod(LeanRef::from_usize(s.sub_id as usize), LeanRef::mk_prod(s.channel.clone(), s.params.clone()))));
    arr.mark_mt(); arr
}
fn parse_ws_sub_ops(ops_arr: LeanVal<'_>) -> Vec<SubOp> {
    (0..ops_arr.arr_len()).filter_map(|i| {
        let op = ops_arr.arr_get(i); let sid = op.field(0).as_usize() as u32;
        match op.tag() { 0 => Some(SubOp::Add(sid, op.field(1).as_str().to_owned(), op.field(2).clone_mt(), op.field(3).clone_mt(), op.field(4).as_usize() != 0)), 1 => Some(SubOp::Remove(sid)), _ => None }
    }).collect()
}
fn clone_parts_mt(head: LeanVal<'_>, body: LeanVal<'_>) -> (Option<LeanRef>, Option<LeanRef>) { (Some(head.clone_mt()), (!body.as_bytes().is_empty()).then(|| body.clone_mt())) }

fn exec_pool_job(cbs: &Callbacks, job: PoolJob) {
    match job {
        PoolJob::Head { token, head_ba, ip, inbox } => inbox.push_done(
            cbs.on_head(head_ba, LeanRef::from_ba(&[]), ip, 0, |act| match act.tag() {
                t @ (0 | 1) => { let (head, body) = clone_parts_mt(act.field(0), act.field(1)); DoneEvent::Http { token, head, body, keep_alive: t == 1 } }
                4 => DoneEvent::WsUpgrade { token, resp: act.field(0).clone_mt(), ws_ctx: act.field(1).clone_mt() },
                _ => DoneEvent::Http { token, head: None, body: None, keep_alive: false },
            }).unwrap_or(DoneEvent::Http { token, head: None, body: None, keep_alive: false }),
        ),
        PoolJob::Body { token, req, body, ip, keep_alive, inbox } => {
            let (head, resp_body) = cbs.on_body(req, body, ip, |v| clone_parts_mt(v.field(0), v.field(1))).unwrap_or((None, None));
            inbox.push_done(DoneEvent::Http { token, head, body: resp_body, keep_alive });
        }
        PoolJob::WsStep { token, ws_ctx, rx_ba, rx_len, frag, subs_arr, inbox } => {
            let (consumed, out_wire, close, new_frag, ops) = cbs.on_ws_bytes(ws_ctx.clone(), rx_ba, frag, subs_arr, false, |out| {
                let (consumed, wire) = (out.field(0).as_usize().min(rx_len), out.field(1));
                (consumed, (!wire.as_bytes().is_empty()).then(|| wire.clone_mt()), (out.field(2).as_usize() & 3) != 0, Some(out.field(3).clone_mt()), parse_ws_sub_ops(out.field(4)))
            }).unwrap_or((rx_len, None, true, None, Vec::new()));
            inbox.push_done(DoneEvent::WsStep { token, ws_ctx, consumed, out_wire, close, new_frag, ops });
        }
        PoolJob::WsLeave { ws_ctx, channel, params } => cbs.on_ws_leave(ws_ctx, channel, params),
    }
}

// ---- Platform Event Loop (Linux epoll / macOS kqueue) & Sockets ----

struct PollEvent { token: u64, readable: bool, writable: bool, hangup: bool }
struct Poller(libc::c_int);
impl Drop for Poller { fn drop(&mut self) { close_fd(self.0); } }

#[cfg(target_os = "linux")]
impl Poller {
    fn new() -> io::Result<Self> { let fd = unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) }; if fd < 0 { Err(io::Error::last_os_error()) } else { Ok(Self(fd)) } }
    fn ctl(&self, op: libc::c_int, sock: libc::c_int, ev: libc::c_int, token: u64) -> bool { let mut e = libc::epoll_event { events: ev as u32, u64: token }; unsafe { libc::epoll_ctl(self.0, op, sock, &mut e) == 0 } }
    fn add_read(&self, sock: libc::c_int, token: u64) -> bool { self.ctl(libc::EPOLL_CTL_ADD, sock, libc::EPOLLIN | libc::EPOLLRDHUP, token) }
    fn set_write(&self, sock: libc::c_int, token: u64, w: bool) { let _ = self.ctl(libc::EPOLL_CTL_MOD, sock, libc::EPOLLIN | libc::EPOLLRDHUP | if w { libc::EPOLLOUT } else { 0 }, token); }
    fn remove(&self, sock: libc::c_int) { unsafe { let _ = libc::epoll_ctl(self.0, libc::EPOLL_CTL_DEL, sock, std::ptr::null_mut()); } }
    fn wait(&self, out: &mut Vec<PollEvent>, ms: i32) {
        out.clear(); let mut evs = [libc::epoll_event { events: 0, u64: 0 }; POLL_BATCH];
        let n = unsafe { libc::epoll_wait(self.0, evs.as_mut_ptr(), POLL_BATCH as libc::c_int, ms) };
        for ev in &evs[..n.max(0) as usize] { let f = ev.events as i32; out.push(PollEvent { token: ev.u64, readable: (f & libc::EPOLLIN) != 0, writable: (f & libc::EPOLLOUT) != 0, hangup: (f & (libc::EPOLLERR | libc::EPOLLHUP | libc::EPOLLRDHUP)) != 0 }); }
    }
}
#[cfg(target_os = "macos")]
impl Poller {
    fn new() -> io::Result<Self> { let fd = unsafe { libc::kqueue() }; if fd < 0 { Err(io::Error::last_os_error()) } else { Ok(Self(fd)) } }
    fn kev(&self, sock: libc::c_int, filter: i16, flags: u16, token: u64) -> bool {
        let k = libc::kevent { ident: sock as usize, filter, flags, fflags: 0, data: 0, udata: token as *mut libc::c_void };
        unsafe { libc::kevent(self.0, &k, 1, std::ptr::null_mut(), 0, std::ptr::null()) == 0 }
    }
    fn add_read(&self, sock: libc::c_int, token: u64) -> bool { self.kev(sock, libc::EVFILT_READ, libc::EV_ADD | libc::EV_ENABLE, token) }
    fn set_write(&self, sock: libc::c_int, token: u64, w: bool) { let _ = self.kev(sock, libc::EVFILT_WRITE, if w { libc::EV_ADD | libc::EV_ENABLE } else { libc::EV_DELETE }, token); }
    fn remove(&self, _: libc::c_int) {}
    fn wait(&self, out: &mut Vec<PollEvent>, ms: i32) {
        out.clear(); let (mut evs, ts): ([libc::kevent; POLL_BATCH], _) = (unsafe { std::mem::zeroed() }, libc::timespec { tv_sec: (ms / 1000) as _, tv_nsec: ((ms % 1000) * 1_000_000) as _ });
        let n = unsafe { libc::kevent(self.0, std::ptr::null(), 0, evs.as_mut_ptr(), POLL_BATCH as libc::c_int, &ts) };
        for ev in &evs[..n.max(0) as usize] { out.push(PollEvent { token: ev.udata as u64, readable: ev.filter == libc::EVFILT_READ, writable: ev.filter == libc::EVFILT_WRITE, hangup: (ev.flags & (libc::EV_EOF | libc::EV_ERROR)) != 0 }); }
    }
}

fn parse_bind_ip(host: &str) -> io::Result<IpAddr> {
    let t = host.trim();
    if t.is_empty() { return Ok(IpAddr::V4(Ipv4Addr::UNSPECIFIED)); }
    IpAddr::from_str(t.strip_prefix('[').and_then(|s| s.strip_suffix(']')).unwrap_or(t)).map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, format!("invalid bind IP `{host}`")))
}
fn create_listener(bind_ip: IpAddr, port: u16, allow_reuseport: bool) -> io::Result<libc::c_int> {
    #[cfg(target_os = "linux")] let ty = libc::SOCK_STREAM | libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC;
    #[cfg(not(target_os = "linux"))] let ty = libc::SOCK_STREAM;
    let fd = unsafe { libc::socket(if bind_ip.is_ipv4() { libc::AF_INET } else { libc::AF_INET6 }, ty, 0) };
    if fd < 0 { return Err(io::Error::last_os_error()); }
    set_sockopt(fd, libc::SOL_SOCKET, libc::SO_REUSEADDR, 1);
    if allow_reuseport { set_sockopt(fd, libc::SOL_SOCKET, libc::SO_REUSEPORT, 1); }
    set_sockopt(fd, libc::IPPROTO_TCP, libc::TCP_NODELAY, 1);
    let rc = match bind_ip {
        IpAddr::V4(v4) => { let mut a: libc::sockaddr_in = unsafe { std::mem::zeroed() }; (a.sin_family, a.sin_port, a.sin_addr) = (libc::AF_INET as _, port.to_be(), libc::in_addr { s_addr: u32::from_ne_bytes(v4.octets()) }); unsafe { libc::bind(fd, &a as *const _ as *const _, std::mem::size_of_val(&a) as _) } }
        IpAddr::V6(v6) => { if v6.is_unspecified() { set_sockopt(fd, libc::IPPROTO_IPV6, libc::IPV6_V6ONLY, 0); } let mut a: libc::sockaddr_in6 = unsafe { std::mem::zeroed() }; (a.sin6_family, a.sin6_port, a.sin6_addr) = (libc::AF_INET6 as _, port.to_be(), libc::in6_addr { s6_addr: v6.octets() }); unsafe { libc::bind(fd, &a as *const _ as *const _, std::mem::size_of_val(&a) as _) } }
    };
    if rc != 0 || unsafe { libc::listen(fd, 4096) } != 0 { let err = io::Error::last_os_error(); close_fd(fd); return Err(err); }
    #[cfg(not(target_os = "linux"))] crate::set_nonblocking(fd);
    Ok(fd)
}
fn bound_port(fd: libc::c_int) -> u16 { std::mem::ManuallyDrop::new(unsafe { <std::net::TcpListener as std::os::fd::FromRawFd>::from_raw_fd(fd) }).local_addr().map_or(0, |a| a.port()) }
fn peer_ip_addr(st: &libc::sockaddr_storage) -> IpAddr {
    match st.ss_family as libc::c_int {
        libc::AF_INET => IpAddr::V4(Ipv4Addr::from(unsafe { (&*(st as *const _ as *const libc::sockaddr_in)).sin_addr.s_addr }.to_ne_bytes())),
        libc::AF_INET6 => { let v6 = Ipv6Addr::from(unsafe { (&*(st as *const _ as *const libc::sockaddr_in6)).sin6_addr.s6_addr }); v6.to_ipv4_mapped().map_or(IpAddr::V6(v6), IpAddr::V4) }
        _ => IpAddr::V4(Ipv4Addr::UNSPECIFIED),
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
    let mut msg: libc::msghdr = unsafe { std::mem::zeroed() };
    (msg.msg_iov, msg.msg_iovlen) = (iovs.as_ptr() as *mut _, iovs.len() as _);
    send_loop(|| unsafe { libc::sendmsg(fd, &msg, SEND_FLAGS) })
}
#[inline] fn send_pair_once(fd: libc::c_int, a: &[u8], b: &[u8]) -> SendRes {
    if b.is_empty() { return send_raw(fd, a.as_ptr() as *const _, a.len()); }
    let total = a.len() + b.len();
    if total <= STACK_COALESCE_MAX {
        let mut stack = [MaybeUninit::<u8>::uninit(); STACK_COALESCE_MAX];
        stack[..a.len()].write_copy_of_slice(a); stack[a.len()..total].write_copy_of_slice(b);
        return send_raw(fd, stack.as_ptr() as *const _, total);
    }
    send_iovs(fd, &[iov(a), iov(b)])
}
#[inline] fn encode_ws_mux_hdr(hdr: &mut [u8; 15], sub_id: u32, payload_len: usize) -> (usize, usize) {
    let total = 5 + payload_len; hdr[0] = 0x82;
    let hlen = match total {
        0..=125 => { hdr[1] = total as u8; 2 }
        126..=65535 => { hdr[1] = 126; hdr[2..4].copy_from_slice(&(total as u16).to_be_bytes()); 4 }
        _ => { hdr[1] = 127; hdr[2..10].copy_from_slice(&(total as u64).to_be_bytes()); 10 }
    };
    hdr[hlen] = 0x12; hdr[hlen + 1..hlen + 5].copy_from_slice(&sub_id.to_be_bytes()); (hlen + 5, hlen + 1)
}

// ---- Vectored Zero-Copy TX Chunks & Per-Connection State ----

enum TxBuf { Wire(LeanRef), Owned(Vec<u8>) }
struct TxChunk { buf: TxBuf, off: usize }
impl TxChunk { #[inline] fn as_slice(&self) -> &[u8] { let s = match &self.buf { TxBuf::Wire(w) => w.as_bytes(), TxBuf::Owned(v) => v }; &s[self.off..] } }
struct WsSub { sub_id: u32, topic: String, channel: LeanRef, params: LeanRef }
struct PendingBody { content_len: usize, keep_alive: bool, req: LeanRef, inline: bool }
#[derive(Copy, Clone, Eq, PartialEq)] enum ConnStep { Continue, Done, Close }

struct Conn {
    token: u64, fd: libc::c_int, ip_addr: IpAddr, ip_lean: LeanRef, rx: ByteQueue, rx_hdr_scanned: usize,
    tx: VecDeque<TxChunk>, tx_bytes: usize, tx_armed: bool, peer_eof: bool, close_after_tx: bool, in_flight: bool,
    pending_body: Option<PendingBody>, is_ws: bool, ws_ctx: Option<LeanRef>, frag: Option<LeanRef>,
    subs: Vec<WsSub>, subs_arr: Option<LeanRef>, last_active: Instant, last_ping: Instant,
}
impl Conn {
    #[inline] fn consume_rx(&mut self, n: usize) { self.rx.consume(n); self.rx_hdr_scanned = 0; }
    #[inline] fn try_send_parts(&self, a: &[u8], b: &[u8]) -> Option<usize> {
        let total = a.len() + b.len();
        if total == 0 { return Some(0); }
        if !self.tx.is_empty() { return (self.tx_bytes.saturating_add(total) <= MAX_TX_BUF_BYTES).then_some(0); }
        let mut off = 0;
        for _ in 0..MAX_TX_SEND_ITERS {
            let (s1, s2) = if off < a.len() { (&a[off..], b) } else { (&b[off - a.len()..], &[][..]) };
            match send_pair_once(self.fd, s1, s2) { SendRes::Done(n) => { off += n; if off >= total { return Some(total); } } SendRes::WouldBlock => break, SendRes::Err => return None }
        }
        Some(off)
    }
    #[inline] fn arm_tx(&mut self, poller: &Poller, added: usize) { self.tx_bytes += added; if !self.tx_armed { poller.set_write(self.fd, self.token, true); self.tx_armed = true; } }
    fn enqueue_wire(&mut self, poller: &Poller, off: usize, alen: usize, blen: usize, a: LeanRef, b: Option<LeanRef>) {
        if off < alen { self.tx.push_back(TxChunk { buf: TxBuf::Wire(a), off }); if let Some(br) = b.filter(|_| blen > 0) { self.tx.push_back(TxChunk { buf: TxBuf::Wire(br), off: 0 }); } }
        else if let Some(br) = b { self.tx.push_back(TxChunk { buf: TxBuf::Wire(br), off: off - alen }); }
        self.arm_tx(poller, alen + blen - off);
    }
    fn send_wire_pair(&mut self, poller: &Poller, head: LeanRef, body: Option<LeanRef>) -> bool {
        let (alen, blen) = (head.as_bytes().len(), body.as_ref().map_or(0, |b| b.as_bytes().len()));
        let Some(off) = self.try_send_parts(head.as_bytes(), body.as_ref().map_or(&[][..], LeanRef::as_bytes)) else { return false };
        if off < alen + blen { self.enqueue_wire(poller, off, alen, blen, head, body); } true
    }
    /// Inline worker fast path: sends from borrowed `(head, body)`; `clone_st` on partial write since `self.tx` stays on this worker.
    fn send_borrowed_parts(&mut self, poller: &Poller, head: LeanVal<'_>, body: Option<LeanVal<'_>>) -> bool {
        let (a, b) = (head.as_bytes(), body.map_or(&[][..], LeanVal::as_bytes));
        let Some(off) = self.try_send_parts(a, b) else { return false };
        if off < a.len() + b.len() { self.enqueue_wire(poller, off, a.len(), b.len(), head.clone_st(), body.filter(|_| !b.is_empty()).map(LeanVal::clone_st)); } true
    }
    fn send_slice(&mut self, poller: &Poller, data: &[u8]) -> bool {
        let Some(off) = self.try_send_parts(data, &[]) else { return false };
        if off < data.len() { self.tx.push_back(TxChunk { buf: TxBuf::Owned(data[off..].to_vec()), off: 0 }); self.arm_tx(poller, data.len() - off); } true
    }
    fn send_ws_event(&mut self, poller: &Poller, sub_id: u32, payload: &[u8]) -> bool {
        let mut hdr = [0u8; 15]; let (hlen, _) = encode_ws_mux_hdr(&mut hdr, sub_id, payload.len());
        let h = &hdr[..hlen];
        let Some(off) = self.try_send_parts(h, payload) else { return false };
        if off < h.len() + payload.len() {
            let (rh, rp) = if off < h.len() { (&h[off..], payload) } else { (&[][..], &payload[off - h.len()..]) };
            self.tx.push_back(TxChunk { buf: TxBuf::Owned([rh, rp].concat()), off: 0 }); self.arm_tx(poller, h.len() + payload.len() - off);
        } true
    }
    fn flush_tx(&mut self, poller: &Poller) -> bool {
        for _ in 0..MAX_TX_SEND_ITERS {
            let (mut iovs, mut count) = ([libc::iovec { iov_base: std::ptr::null_mut(), iov_len: 0 }; 16], 0usize);
            for s in self.tx.iter().take(16).map(TxChunk::as_slice).filter(|s| !s.is_empty()) { iovs[count] = iov(s); count += 1; }
            if count == 0 { self.tx.clear(); self.tx_bytes = 0; break; }
            match send_iovs(self.fd, &iovs[..count]) {
                SendRes::Done(mut sent) => {
                    self.tx_bytes = self.tx_bytes.saturating_sub(sent);
                    while sent > 0 { let fl = self.tx[0].as_slice().len(); if sent >= fl { sent -= fl; self.tx.pop_front(); } else { self.tx[0].off += sent; sent = 0; } }
                }
                SendRes::WouldBlock => break, SendRes::Err => return false,
            }
        }
        if self.tx.is_empty() && self.tx_armed { poller.set_write(self.fd, self.token, false); self.tx_armed = false; } true
    }
    fn ready_to_close(&self, hangup: bool) -> bool { !self.in_flight && self.tx.is_empty() && (self.close_after_tx || ((self.peer_eof || hangup) && (self.rx.is_empty() || self.is_ws))) }
    fn close_step(&mut self, sent: bool) -> ConnStep { self.close_after_tx = true; if !sent || self.tx.is_empty() { ConnStep::Close } else { ConnStep::Done } }
    fn send_error_close(&mut self, poller: &Poller, status: &str, retry: Option<u64>, body: &str) -> ConnStep {
        let mut buf = [0u8; 256];
        let n = { let mut c = io::Cursor::new(&mut buf[..]); let _ = write!(c, "HTTP/1.1 {status}\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: {}\r\n", body.len());
          if let Some(ra) = retry { let _ = write!(c, "Retry-After: {ra}\r\n"); } let _ = write!(c, "X-Content-Type-Options: nosniff\r\nConnection: close\r\n\r\n{body}"); c.position() as usize };
        let s = self.send_slice(poller, &buf[..n]); self.close_step(s)
    }
    fn finish_write(&mut self, sent: bool, keep_open: bool, can_cont: bool) -> ConnStep {
        if !sent || !keep_open { self.close_step(sent) } else if self.ready_to_close(false) { ConnStep::Close } else if can_cont && !self.rx.is_empty() { ConnStep::Continue } else { ConnStep::Done }
    }
    fn finish_ws_upgrade(&mut self, sent: bool, ws_ctx: LeanRef, init_frag: &LeanRef, now: Instant) -> ConnStep {
        if !sent { return self.close_step(false); }
        (self.is_ws, self.ws_ctx, self.frag, self.subs_arr, self.last_active, self.last_ping) = (true, Some(ws_ctx), Some(init_frag.clone()), None, now, now);
        if self.rx.is_empty() { ConnStep::Done } else { ConnStep::Continue }
    }
}

// ---- Per-Worker Event Loop ----

struct TopicSubs { subs: Vec<(u64, u32)>, needs_project: bool }
struct Worker {
    poller: Poller, listen_fd: libc::c_int, inbox: Arc<WorkerInbox>, idx: usize, pools: Arc<Vec<Arc<BlockingPool>>>,
    cbs: Arc<Callbacks>, rate_limiter: Option<Arc<RateLimiter>>, conns: ConnSlab, topics: HashMap<String, TopicSubs>,
    done_buf: VecDeque<DoneEvent>, bcast_buf: VecDeque<Arc<BcastMsg>>, ws_frame_buf: Vec<u8>, now: Instant,
}

fn swap_queue<T>(local: &mut VecDeque<T>, shared: &Mutex<VecDeque<T>>) -> VecDeque<T> { let mut b = std::mem::take(local); std::mem::swap(&mut b, &mut *lock_unpoison(shared)); b }
fn restore_queue<T>(local: &mut VecDeque<T>, mut b: VecDeque<T>) { if b.capacity() > 1024 { b.shrink_to(1024); } *local = b; }

fn topic_remove_from(topics: &mut HashMap<String, TopicSubs>, widx: usize, topic: &str, token: u64, sid: u32) {
    let Some(entry) = topics.get_mut(topic) else { return };
    if let Some(p) = entry.subs.iter().position(|&x| x == (token, sid)) { entry.subs.swap_remove(p); }
    if entry.subs.is_empty() {
        topics.remove(topic);
        let mut tw = write_unpoison(topic_workers());
        if let Some(m) = tw.get_mut(topic) { *m &= !(1u64 << widx); if *m == 0 { tw.remove(topic); } }
    }
}

fn apply_ws_sub_ops(topics: &mut HashMap<String, TopicSubs>, widx: usize, token: u64, conn: &mut Conn, ops: Vec<SubOp>) {
    if ops.is_empty() { return; }
    for op in ops {
        let sid = match &op { SubOp::Add(s, ..) | SubOp::Remove(s) => *s };
        if let Some(i) = conn.subs.iter().position(|s| s.sub_id == sid) { let ot = conn.subs.swap_remove(i).topic; topic_remove_from(topics, widx, &ot, token, sid); }
        if let SubOp::Add(sid, topic, channel, params, projected) = op {
            conn.subs.push(WsSub { sub_id: sid, topic: topic.clone(), channel, params });
            let entry = topics.entry(topic.clone()).or_insert_with(|| TopicSubs { subs: Vec::new(), needs_project: projected });
            let first = entry.subs.is_empty(); entry.needs_project |= projected; entry.subs.push((token, sid));
            if first { *write_unpoison(topic_workers()).entry(topic).or_insert(0) |= 1u64 << widx; }
        }
    }
    conn.subs_arr = None;
}

impl Worker {
    fn spawn_and_run(listen_fd: libc::c_int, all_inboxes: Arc<Vec<Arc<WorkerInbox>>>, idx: usize, pools: Arc<Vec<Arc<BlockingPool>>>, cbs: Arc<Callbacks>, rate_limiter: Option<Arc<RateLimiter>>) {
        let Ok(poller) = Poller::new() else { eprintln!("✗ failed to initialize poller"); close_fd(listen_fd); return; };
        let inbox = all_inboxes[idx].clone(); poller.add_read(listen_fd, TOKEN_LISTEN);
        if inbox.wake_fd.read_fd() >= 0 { poller.add_read(inbox.wake_fd.read_fd(), TOKEN_WAKE); }
        Self { poller, listen_fd, inbox, idx, pools, cbs, rate_limiter, conns: ConnSlab::new(), topics: HashMap::new(), done_buf: VecDeque::new(), bcast_buf: VecDeque::new(), ws_frame_buf: Vec::new(), now: Instant::now() }.run(all_inboxes);
    }
    fn accept_all(&mut self) {
        loop {
            let (mut st, mut len): (libc::sockaddr_storage, _) = (unsafe { std::mem::zeroed() }, std::mem::size_of::<libc::sockaddr_storage>() as _);
            let sptr = &mut st as *mut _ as *mut libc::sockaddr;
            #[cfg(target_os = "linux")] let fd = unsafe { libc::accept4(self.listen_fd, sptr, &mut len, libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC) };
            #[cfg(not(target_os = "linux"))] let fd = unsafe { libc::accept(self.listen_fd, sptr, &mut len) };
            if fd < 0 { break; }
            if self.conns.len() >= 4096 { close_fd(fd); continue; }
            #[cfg(not(target_os = "linux"))] crate::set_nonblocking(fd);
            set_sockopt(fd, libc::IPPROTO_TCP, libc::TCP_NODELAY, 1);
            let (slot_idx, token) = self.conns.alloc_slot();
            if !self.poller.add_read(fd, token) { self.conns.cancel_slot(slot_idx); close_fd(fd); continue; }
            let (ip_addr, now) = (peer_ip_addr(&st), self.now);
            self.conns.insert_at(slot_idx, Conn {
                token, fd, ip_addr, ip_lean: mk_ip_lean(ip_addr), rx: ByteQueue::default(), rx_hdr_scanned: 0, tx: VecDeque::new(), tx_bytes: 0, tx_armed: false,
                peer_eof: false, close_after_tx: false, in_flight: false, pending_body: None, is_ws: false, ws_ctx: None, frag: None, subs: Vec::new(), subs_arr: None, last_active: now, last_ping: now,
            });
        }
    }
    fn close_conn(&mut self, token: u64) {
        let Some(conn) = self.conns.remove(token) else { return };
        self.poller.remove(conn.fd); close_fd(conn.fd);
        if let Some(ws_ctx) = conn.ws_ctx {
            for sub in conn.subs {
                topic_remove_from(&mut self.topics, self.idx, &sub.topic, token, sub.sub_id);
                let _ = submit_pool_job(&self.pools, self.idx, PoolJob::WsLeave { ws_ctx: ws_ctx.clone(), channel: sub.channel, params: sub.params }, false);
            }
        }
    }
    fn deliver_bcast_batch(&mut self, msgs: impl IntoIterator<Item = Arc<BcastMsg>>) {
        let mut to_close = Vec::new();
        for msg in msgs {
            let Some(entry) = self.topics.get(&msg.topic) else { continue };
            let payload = msg.payload.as_bytes();
            if !entry.needs_project || self.cbs.on_ws_project.is_none() {
                let (mut hdr, mut last_sid) = ([0u8; 15], 0u32);
                let (hlen, sid_off) = encode_ws_mux_hdr(&mut hdr, 0, payload.len());
                self.ws_frame_buf.clear(); self.ws_frame_buf.reserve(hlen + payload.len());
                self.ws_frame_buf.extend_from_slice(&hdr[..hlen]); self.ws_frame_buf.extend_from_slice(payload);
                for &(token, sid) in &entry.subs {
                    let Some(c) = self.conns.get_mut(token).filter(|c| c.is_ws && !c.close_after_tx) else { continue };
                    if sid != last_sid { self.ws_frame_buf[sid_off..sid_off + 4].copy_from_slice(&sid.to_be_bytes()); last_sid = sid; }
                    if !c.send_slice(&self.poller, &self.ws_frame_buf) { c.close_after_tx = true; to_close.push(token); }
                }
            } else if let Some(proj_fn) = &self.cbs.on_ws_project {
                for &(token, sid) in &entry.subs {
                    let Some(c) = self.conns.get_mut(token).filter(|c| c.is_ws && !c.close_after_tx) else { continue };
                    let out_ref = { let (Some(ws_ctx), Some(sub)) = (c.ws_ctx.as_ref(), c.subs.iter().find(|s| s.sub_id == sid)) else { continue }; Callbacks::on_ws_project(proj_fn, ws_ctx, &sub.channel, &sub.params, &msg.payload) };
                    let out = out_ref.borrow();
                    let sent = match out.tag() { 0 => c.send_ws_event(&self.poller, sid, payload), _ => { let inner = out.field(0); inner.tag() != 1 || c.send_ws_event(&self.poller, sid, inner.field(0).as_bytes()) } };
                    if !sent { c.close_after_tx = true; to_close.push(token); }
                }
            }
        }
        if self.ws_frame_buf.capacity() > 65536 { self.ws_frame_buf = Vec::new(); }
        for t in to_close { self.close_conn(t); }
    }
    fn drain_local_bcast(&mut self) {
        let msgs = LOCAL_BCAST_Q.with(|q| { let mut v = q.borrow_mut(); if v.is_empty() { Vec::new() } else { std::mem::take(&mut *v) } });
        if !msgs.is_empty() { self.deliver_bcast_batch(msgs); }
    }
    fn drain_inbox(&mut self) {
        self.inbox.drain_wake();
        if self.inbox.done_has.swap(false, Ordering::SeqCst) {
            let mut done = swap_queue(&mut self.done_buf, &self.inbox.done);
            for ev in done.drain(..) { self.handle_done_event(ev); }
            restore_queue(&mut self.done_buf, done);
        }
        if self.inbox.bcast_has.swap(false, Ordering::SeqCst) {
            let mut bcast = swap_queue(&mut self.bcast_buf, &self.inbox.bcast);
            self.deliver_bcast_batch(bcast.drain(..));
            restore_queue(&mut self.bcast_buf, bcast);
        }
        self.drain_local_bcast();
    }
    fn handle_done_event(&mut self, ev: DoneEvent) {
        let (token, step) = match ev {
            DoneEvent::Http { token, head, body, keep_alive } => (token, self.conns.get_mut(token).map_or(ConnStep::Done, |c| {
                c.in_flight = false; c.last_active = self.now;
                match head { Some(h) => { let s = c.send_wire_pair(&self.poller, h, body); c.finish_write(s, keep_alive, true) } None => c.close_step(true) }
            })),
            DoneEvent::WsUpgrade { token, resp, ws_ctx } => (token, self.conns.get_mut(token).map_or(ConnStep::Done, |c| {
                c.in_flight = false; let s = c.send_wire_pair(&self.poller, resp, None); c.finish_ws_upgrade(s, ws_ctx, &self.cbs.init_frag, self.now)
            })),
            DoneEvent::WsStep { token, ws_ctx, consumed, out_wire, close, new_frag, ops } => {
                let Worker { conns, topics, poller, idx, pools, now, .. } = self;
                let step = if let Some(c) = conns.get_mut(token) {
                    apply_ws_sub_ops(topics, *idx, token, c, ops); c.in_flight = false;
                    if consumed > 0 { c.consume_rx(consumed); c.last_active = *now; }
                    if let Some(f) = new_frag { c.frag = Some(f); }
                    let sent = out_wire.is_none_or(|w| c.send_wire_pair(poller, w, None));
                    c.finish_write(sent, !close, consumed > 0)
                } else {
                    for op in ops { if let SubOp::Add(_, _, channel, params, _) = op { let _ = pools[*idx].try_push(PoolJob::WsLeave { ws_ctx: ws_ctx.clone(), channel, params }, false, false); } }
                    ConnStep::Done
                };
                (token, step)
            }
        };
        self.drive_step(token, step);
    }
    fn sweep_idle(&mut self, now: Instant) {
        let mut to_close = Vec::new();
        for (token, c) in self.conns.iter_mut().filter(|(_, c)| !c.in_flight) {
            if now.duration_since(c.last_active) > Duration::from_secs(if c.is_ws { 75 } else { 30 })
                || (c.is_ws && !c.close_after_tx && now.duration_since(c.last_ping) >= Duration::from_secs(25) && { c.last_ping = now; !c.send_slice(&self.poller, &[0x89, 0x00]) })
            { to_close.push(token); }
        }
        for t in to_close { self.close_conn(t); }
    }
    fn step_rx(&mut self, token: u64) -> ConnStep {
        let Worker { poller, inbox, idx, pools, cbs, rate_limiter, conns, topics, now, .. } = self;
        let Some(conn) = conns.get_mut(token).filter(|c| !c.close_after_tx && !c.in_flight) else { return ConnStep::Done };
        let dispatch = |c: &mut Conn, job: PoolJob, send_503: bool| {
            c.in_flight = true;
            if submit_pool_job(pools, *idx, job, true) { ConnStep::Done } else { c.in_flight = false; if send_503 { c.send_error_close(poller, "503 Service Unavailable", None, "server overloaded\r\n") } else { ConnStep::Close } }
        };
        if conn.is_ws {
            if conn.rx.is_empty() { return ConnStep::Done; }
            let (Some(ws_ctx), Some(frag)) = (conn.ws_ctx.clone(), conn.frag.clone()) else { return ConnStep::Close };
            let (rx_len, subs_arr) = (conn.rx.len(), conn.subs_arr.get_or_insert_with(|| build_subs_arr(&conn.subs)).clone());
            if WS_BLOCKED.load(Ordering::Relaxed) {
                frag.mark_mt(); subs_arr.mark_mt();
                return dispatch(conn, PoolJob::WsStep { token, ws_ctx, rx_ba: LeanRef::from_ba_mt(conn.rx.as_slice()), rx_len, frag, subs_arr, inbox: inbox.clone() }, false);
            }
            let rx_ba = LeanRef::from_ba(conn.rx.as_slice());
            let saved_rx = rx_ba.clone();
            let inline_step = cbs.on_ws_bytes(ws_ctx.clone(), rx_ba, frag.clone(), subs_arr.clone(), true, |out| {
                let raw = out.field(2).as_usize();
                if (raw & 4) != 0 { WS_BLOCKED.store(true, Ordering::Relaxed); }
                let flag = raw & 3;
                if flag == 2 { return None; }
                let (consumed, wire) = (out.field(0).as_usize().min(rx_len), out.field(1));
                apply_ws_sub_ops(topics, *idx, token, conn, parse_ws_sub_ops(out.field(4)));
                if consumed > 0 { conn.consume_rx(consumed); conn.last_active = *now; }
                conn.frag = Some(out.field(3).clone_st());
                let sent = wire.as_bytes().is_empty() || conn.send_borrowed_parts(poller, wire, None);
                Some(conn.finish_write(sent, flag == 0, consumed > 0))
            });
            return match inline_step {
                Some(Some(step)) => step,
                Some(None) => { saved_rx.mark_mt(); frag.mark_mt(); subs_arr.mark_mt(); dispatch(conn, PoolJob::WsStep { token, ws_ctx, rx_ba: saved_rx, rx_len, frag, subs_arr, inbox: inbox.clone() }, false) }
                None => conn.close_step(true),
            };
        }
        if let Some(pb) = &conn.pending_body {
            if conn.rx.len() < pb.content_len { return if conn.peer_eof { ConnStep::Close } else { ConnStep::Done }; }
            let pb = conn.pending_body.take().unwrap();
            let body = if pb.inline { LeanRef::from_ba(&conn.rx.as_slice()[..pb.content_len]) } else { LeanRef::from_ba_mt(&conn.rx.as_slice()[..pb.content_len]) };
            if pb.content_len > 0 { conn.consume_rx(pb.content_len); }
            return if pb.inline {
                let sent = cbs.on_body(pb.req, body, conn.ip_lean.clone(), |v| conn.send_borrowed_parts(poller, v.field(0), Some(v.field(1)))).unwrap_or(false);
                conn.finish_write(sent, pb.keep_alive, true)
            } else { dispatch(conn, PoolJob::Body { token, req: pb.req, body, ip: conn.ip_lean.clone(), keep_alive: pb.keep_alive, inbox: inbox.clone() }, true) };
        }
        let (head_end, consume_len) = match find_header_end(conn.rx.as_slice(), &mut conn.rx_hdr_scanned) {
            Some(p) => (p, p + 4), None if conn.rx.len() > MAX_REQ_HDR_BYTES => (MAX_REQ_HDR_BYTES + 1, conn.rx.len()),
            None => return if conn.peer_eof { ConnStep::Close } else { ConnStep::Done },
        };
        let rx = conn.rx.as_slice();
        if let Some(rl) = rate_limiter.as_ref().filter(|_| !rx[..head_end].starts_with(b"GET /_qed/health ")) {
            if let Err(ra) = rl.check(conn.ip_addr) { return conn.send_error_close(poller, "429 Too Many Requests", Some(ra), "too many requests\r\n"); }
        }
        let avail = rx.len().saturating_sub(consume_len);
        let inline_len = if avail > 0 && !rx[..head_end].starts_with(b"GET ") && !rx[..head_end].starts_with(b"HEAD ") { avail.min(MAX_INLINE_BODY_BYTES) } else { 0 };
        let (head_ba, inline_body) = (LeanRef::from_ba(&rx[..head_end]), LeanRef::from_ba(&rx[consume_len..consume_len + inline_len]));
        let saved_body = (inline_len > 0).then(|| inline_body.clone());
        let inline_mode = if HTTP_BLOCKED.load(Ordering::Relaxed) { 2 } else { 1 };
        enum HeadRes { Step(ConnStep), DeferHead, DeferBody { cl: usize, keep_alive: bool, req: LeanRef } }
        let res = cbs.on_head(head_ba, inline_body, conn.ip_lean.clone(), inline_mode, |act| match act.tag() {
            7 => HeadRes::DeferHead,
            t @ (0 | 1) => {
                let raw_bc = act.field(2).as_usize();
                if (raw_bc & BODY_BLOCKED_BIT) != 0 { HTTP_BLOCKED.store(true, Ordering::Relaxed); }
                conn.consume_rx(consume_len + (raw_bc & !BODY_BLOCKED_BIT).min(avail));
                let s = conn.send_borrowed_parts(poller, act.field(0), Some(act.field(1)));
                HeadRes::Step(conn.finish_write(s, t == 1, true))
            }
            t @ (2 | 3) => { conn.consume_rx(consume_len); conn.pending_body = Some(PendingBody { content_len: act.field(0).as_usize(), keep_alive: t == 3, req: act.field(1).clone_st(), inline: true }); HeadRes::Step(ConnStep::Continue) }
            t @ (5 | 6) => HeadRes::DeferBody { cl: act.field(0).as_usize(), keep_alive: t == 6, req: act.field(1).clone_mt() },
            4 => { conn.consume_rx(consume_len); let (ctx, s) = (act.field(1).clone_mt(), conn.send_borrowed_parts(poller, act.field(0), None)); HeadRes::Step(conn.finish_ws_upgrade(s, ctx, &cbs.init_frag, *now)) }
            _ => { conn.consume_rx(consume_len); HeadRes::Step(conn.close_step(true)) }
        }).unwrap_or_else(|| { conn.consume_rx(consume_len); HeadRes::Step(conn.close_step(true)) });
        match res {
            HeadRes::Step(s) => s,
            HeadRes::DeferBody { cl, keep_alive, req } => if cl <= avail {
                let body = if cl == 0 { LeanRef::from_ba_mt(&[]) } else if cl == inline_len { let b = saved_body.unwrap(); b.mark_mt(); b } else { LeanRef::from_ba_mt(&conn.rx.as_slice()[consume_len..consume_len + cl]) };
                conn.consume_rx(consume_len + cl);
                dispatch(conn, PoolJob::Body { token, req, body, ip: conn.ip_lean.clone(), keep_alive, inbox: inbox.clone() }, true)
            } else { conn.consume_rx(consume_len); conn.pending_body = Some(PendingBody { content_len: cl, keep_alive, req, inline: false }); ConnStep::Continue },
            HeadRes::DeferHead => { let (head_mt, ip) = (LeanRef::from_ba_mt(&conn.rx.as_slice()[..head_end]), conn.ip_lean.clone()); conn.consume_rx(consume_len); dispatch(conn, PoolJob::Head { token, head_ba: head_mt, ip, inbox: inbox.clone() }, true) }
        }
    }
    fn drive_step(&mut self, token: u64, mut step: ConnStep) {
        loop { match step { ConnStep::Continue => step = self.step_rx(token), ConnStep::Close => { self.close_conn(token); return; } ConnStep::Done => return } }
    }
    fn handle_readable(&mut self, token: u64, hangup: bool) {
        let (mut closed, mut got_bytes, now) = (false, false, self.now);
        let Some(c) = self.conns.get_mut(token) else { return };
        let mut want = c.rx.buf.capacity().clamp(4096, 16384);
        loop {
            if c.rx.len() >= MAX_RX_BUF_BYTES { closed = true; break; }
            let (n, cap) = c.rx.write_spare(want, MAX_RX_BUF_BYTES, |ptr, cap| unsafe { libc::read(c.fd, ptr as *mut _, cap) });
            if n > 0 { got_bytes = true; if (n as usize) < cap { break; } want = (want * 2).min(65536); }
            else if n == 0 { c.peer_eof = true; break; }
            else { let e = last_errno(); if e == libc::EINTR { continue; } if !is_wouldblock(e) { closed = true; } break; }
        }
        if got_bytes { c.last_active = now; }
        if closed { self.close_conn(token); return; }
        if got_bytes { self.drive_step(token, ConnStep::Continue); }
        if self.conns.get(token).is_some_and(|c| c.ready_to_close(hangup)) { self.close_conn(token); }
    }
    fn run(mut self, all_inboxes: Arc<Vec<Arc<WorkerInbox>>>) {
        CUR_WORKER.set(self.idx); LOCAL_INBOXES.with(|i| *i.borrow_mut() = Some(all_inboxes));
        let (_tls_guard, mut events, mut last_sweep) = (WorkerTlsGuard, Vec::with_capacity(POLL_BATCH), self.now);
        while !STOP.load(Ordering::Relaxed) {
            self.drain_local_bcast();
            self.poller.wait(&mut events, 250); self.now = Instant::now();
            for ev in events.drain(..) {
                match ev.token {
                    TOKEN_LISTEN => self.accept_all(), TOKEN_WAKE => self.drain_inbox(),
                    t => {
                        if ev.readable || ev.hangup { self.handle_readable(t, ev.hangup); }
                        self.drain_local_bcast();
                        if ev.writable && self.conns.get_mut(t).is_some_and(|c| !c.flush_tx(&self.poller) || c.ready_to_close(false)) { self.close_conn(t); }
                    }
                }
            }
            if self.now.duration_since(last_sweep) >= Duration::from_secs(5) { last_sweep = self.now; self.sweep_idle(self.now); }
        }
        for t in self.conns.iter_mut().map(|(t, _)| t).collect::<Vec<_>>() { self.close_conn(t); }
        close_fd(self.listen_fd);
    }
}

ffi_export! {
    qed_server_ws_broadcast(topic_obj: *mut LeanObj, payload_obj: *mut LeanObj) => {
        let topic = str_slice(topic_obj);
        let mask = read_unpoison(topic_workers()).get(topic).copied().unwrap_or(0);
        if mask == 0 { return mk_io_unit(); }
        let (cur, msg) = (CUR_WORKER.get(), Arc::new(BcastMsg { topic: topic.to_owned(), payload: LeanRef::clone_mt(payload_obj) }));
        let self_bit = if cur < 64 { 1u64 << cur } else { 0 };
        let mut remote = mask & !self_bit;
        if remote != 0 {
            let mut push_remote = |inbs: &[Arc<WorkerInbox>]| while remote != 0 { let i = remote.trailing_zeros() as usize; remote &= remote - 1; if let Some(inb) = inbs.get(i) { inb.push_bcast(msg.clone()); } };
            if !LOCAL_INBOXES.with(|i| i.borrow().as_ref().map(|inbs| push_remote(inbs)).is_some()) { if let Some(inbs) = read_unpoison(&INBOXES).as_ref() { push_remote(inbs); } }
        }
        if (mask & self_bit) != 0 { LOCAL_BCAST_Q.with(|q| q.borrow_mut().push(msg)); }
        mk_io_unit()
    };
    qed_server_run(
        host_obj: *mut LeanObj, port_in: u16, num_workers_in: u32,
        init_frag: *mut LeanObj, on_head: *mut LeanObj, on_body: *mut LeanObj, on_ws_bytes: *mut LeanObj, on_ws_leave: *mut LeanObj, on_ws_project_opt: *mut LeanObj,
    ) => {
        libc::signal(libc::SIGPIPE, libc::SIG_IGN);
        let mut sa: libc::sigaction = std::mem::zeroed(); sa.sa_sigaction = handle_stop_signal as *const () as usize;
        for sig in [libc::SIGINT, libc::SIGTERM] { libc::sigaction(sig, &sa, std::ptr::null_mut()); }
        STOP.store(false, Ordering::SeqCst); HTTP_BLOCKED.store(false, Ordering::Relaxed); WS_BLOCKED.store(false, Ordering::Relaxed);
        let num_workers = if num_workers_in == 0 { thread::available_parallelism().map_or(2, |n| n.get()).clamp(1, 16) as u32 } else { num_workers_in.clamp(1, 64) };
        let (bind_ip, first_fd) = match parse_bind_ip(str_slice(host_obj)).map_err(|e| e.to_string()).and_then(|ip| {
            create_listener(ip, port_in, cfg!(target_os = "linux") && num_workers > 1).map(|fd| (ip, fd)).map_err(|e| format!("failed to bind {ip}:{port_in}: {e}"))
        }) {
            Ok(v) => v,
            Err(e) => { eprintln!("✗ {e}"); for obj in [init_frag, on_head, on_body, on_ws_bytes, on_ws_leave, on_ws_project_opt] { qed_lean_dec(obj); } return qed_lean_io_mk_ok(qed_lean_box_u32(1)); }
        };
        let per_w = env_parse::<usize>("QED_BLOCKING_THREADS").map(|n| n.clamp(1, 256).div_ceil(num_workers as usize).max(1)).unwrap_or_else(|| (64usize / (num_workers as usize).max(1)).clamp(2, 4));
        let on_ws_project = (qed_lean_obj_tag(on_ws_project_opt) == 1).then(|| { let f = qed_lean_ctor_get(on_ws_project_opt, 0); qed_lean_inc(f); LeanRef::new_persistent(f) });
        qed_lean_dec(on_ws_project_opt);
        let [init_frag, on_head, on_body, on_ws_bytes, on_ws_leave] = [init_frag, on_head, on_body, on_ws_bytes, on_ws_leave].map(|p| LeanRef::new_persistent(p));
        let (cbs, port) = (Arc::new(Callbacks { init_frag, on_head, on_body, on_ws_bytes, on_ws_leave, on_ws_project }), if port_in == 0 { bound_port(first_fd) } else { port_in });
        let inboxes = Arc::new((0..num_workers).map(|_| Arc::new(WorkerInbox::new())).collect::<Vec<_>>());
        *write_unpoison(&INBOXES) = Some(inboxes.clone());
        let pools = Arc::new((0..num_workers).map(|_| BlockingPool::new(per_w, cbs.clone())).collect::<Vec<_>>());
        println!("▸ qed native server listening on http://{}:{port} ({num_workers} I/O worker{}, {} handler threads)",
            match bind_ip { IpAddr::V4(v4) => v4.to_string(), IpAddr::V6(v6) => format!("[{v6}]") }, if num_workers == 1 { "" } else { "s" }, per_w * (num_workers as usize));
        let (_fl, rl) = (io::stdout().flush(), RateLimiter::from_env());
        let handles: Vec<_> = (1..num_workers as usize).map(|idx| {
            let (all_inbs, ps, cbs_c, rl_c) = (inboxes.clone(), pools.clone(), cbs.clone(), rl.clone());
            #[cfg(not(target_os = "linux"))] let dup_fd = libc::dup(first_fd);
            thread::spawn(move || with_lean_thread(|| {
                #[cfg(target_os = "linux")] let fd = create_listener(bind_ip, port, true).map_err(|e| format!("bind {bind_ip}:{port}: {e}"));
                #[cfg(not(target_os = "linux"))] let fd = if dup_fd >= 0 { Ok(dup_fd) } else { Err("dup listener socket") };
                match fd { Ok(lfd) => Worker::spawn_and_run(lfd, all_inbs, idx, ps, cbs_c, rl_c), Err(e) => eprintln!("✗ worker {idx} failed to {e}") }
            }))
        }).collect();
        Worker::spawn_and_run(first_fd, inboxes.clone(), 0, pools.clone(), cbs.clone(), rl);
        STOP.store(true, Ordering::SeqCst);
        for inb in inboxes.iter() { inb.wake_fd.wake(); }
        for h in handles { let _ = h.join(); }
        for p in pools.iter() { p.shutdown(); }
        *write_unpoison(&INBOXES) = None; write_unpoison(topic_workers()).clear();
        qed_lean_io_mk_ok(qed_lean_box_u32(0))
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    fn push_via_spare(bq: &mut ByteQueue, data: &[u8], max_len: usize) -> isize {
        bq.write_spare(data.len(), max_len, |ptr, cap| { let n = data.len().min(cap); unsafe { std::ptr::copy_nonoverlapping(data.as_ptr(), ptr, n); } n as isize }).0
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
        let ins = |s: &mut ConnSlab<u32>, v| { let (i, t) = s.alloc_slot(); s.insert_at(i, v); (i, t) };
        let ((i1, t1), (_, t2)) = (ins(&mut slab, 100), ins(&mut slab, 200));
        assert!(t1 >= 16 && t2 >= 16 && t2 != t1 && slab.len() == 2 && slab.get(t1) == Some(&100));
        assert_eq!((slab.remove(t1), slab.get(t1)), (Some(100), None));
        let (i3, t3) = ins(&mut slab, 300);
        assert!(i3 == i1 && t3 != t1 && (slab.get(t1).copied(), slab.remove(t1), slab.get(t3).copied()) == (None, None, Some(300)));
        let (ic, tc) = slab.alloc_slot(); slab.cancel_slot(ic); assert_eq!((slab.get(tc), slab.len()), (None, 2));
    }
    #[test]
    fn rate_limiter_burst_429_refill_and_eviction() {
        let rl = RateLimiter::new(10, 2);
        for ip in [IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)), IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1))] {
            assert_eq!((rl.check_at(ip, 0), rl.check_at(ip, 0), rl.check_at(ip, 0).is_err(), rl.check_at(ip, 100), rl.check_at(ip, 100).is_err()), (Ok(()), Ok(()), true, Ok(()), true));
        }
        let rl_ev = RateLimiter::new(100, 1);
        for (hit, ip) in (1u32..).map(|n| IpAddr::V4(Ipv4Addr::from(0x0A00_0000 | n))).filter(|&ip| RateLimiter::shard_idx(ip) == 0).take(RL_MAX_ENTRIES_PER_SHARD + 9).enumerate() {
            assert_eq!(rl_ev.check_at(ip, hit as u64), Ok(()));
        }
        assert!(lock_unpoison(&rl_ev.shards[0]).len() <= RL_MAX_ENTRIES_PER_SHARD);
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
        use std::{io::Read, net::{TcpListener, TcpStream}, os::fd::AsRawFd};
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
}

use std::{collections::HashMap, ffi::CStr, mem::MaybeUninit, net::TcpListener, sync::{atomic::{AtomicU64, Ordering}, Condvar, Mutex, MutexGuard, OnceLock, RwLock, RwLockReadGuard, RwLockWriteGuard}, time::{Duration, Instant}};

mod crypto; mod gzip; mod lean_ffi; mod outbound; mod server; mod watch;

pub(crate) fn last_errno() -> i32 { std::io::Error::last_os_error().raw_os_error().unwrap_or(0) }
pub(crate) fn is_wouldblock(e: i32) -> bool { e == libc::EAGAIN || e == libc::EWOULDBLOCK }
pub(crate) fn close_fd(fd: libc::c_int) { if fd >= 0 { unsafe { libc::close(fd) }; } }
pub(crate) fn open_cstr(path: &CStr, flags: libc::c_int) -> libc::c_int { unsafe { libc::open(path.as_ptr(), flags) } }
pub(crate) fn read_fd_uninit(fd: libc::c_int, dst: &mut [MaybeUninit<u8>]) -> isize { unsafe { libc::read(fd, dst.as_mut_ptr() as *mut _, dst.len()) } }
pub(crate) fn read_fd(fd: libc::c_int, dst: &mut [u8]) -> isize { unsafe { libc::read(fd, dst.as_mut_ptr() as *mut _, dst.len()) } }
pub(crate) fn available_cpus() -> usize { let n = unsafe { libc::sysconf(libc::_SC_NPROCESSORS_ONLN) }; if n > 0 { n as usize } else { 2 } }
#[inline] pub(crate) fn lock_unpoison<T>(m: &Mutex<T>) -> MutexGuard<'_, T> { m.lock().unwrap_or_else(|e| e.into_inner()) }
#[inline] pub(crate) fn read_unpoison<T>(rw: &RwLock<T>) -> RwLockReadGuard<'_, T> { rw.read().unwrap_or_else(|e| e.into_inner()) }
#[inline] pub(crate) fn write_unpoison<T>(rw: &RwLock<T>) -> RwLockWriteGuard<'_, T> { rw.write().unwrap_or_else(|e| e.into_inner()) }
#[inline] pub(crate) fn wait_unpoison<'a, T>(cv: &Condvar, g: MutexGuard<'a, T>) -> MutexGuard<'a, T> { cv.wait(g).unwrap_or_else(|e| e.into_inner()) }
pub(crate) fn set_sockopt(fd: libc::c_int, level: libc::c_int, name: libc::c_int, val: libc::c_int) { unsafe { let _ = libc::setsockopt(fd, level, name, &val as *const _ as *const _, std::mem::size_of::<libc::c_int>() as _); } }
#[cfg(not(target_os = "linux"))]
fn set_cloexec(fd: libc::c_int) { unsafe { let _ = libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC); } }
#[cfg(not(target_os = "linux"))]
pub(crate) fn set_nonblock_cloexec(fd: libc::c_int) { set_cloexec(fd); unsafe { let f = libc::fcntl(fd, libc::F_GETFL, 0); if f >= 0 { let _ = libc::fcntl(fd, libc::F_SETFL, f | libc::O_NONBLOCK); } } }
#[cfg(not(target_os = "linux"))]
pub(crate) fn dup_cloexec(fd: libc::c_int) -> libc::c_int { unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 0) } }
#[cfg(target_os = "macos")] pub(crate) const ZERO_KEV: libc::kevent = libc::kevent { ident: 0, filter: 0, flags: 0, fflags: 0, data: 0, udata: std::ptr::null_mut() };
#[cfg(target_os = "macos")] pub(crate) fn kqueue_new() -> libc::c_int { let fd = unsafe { libc::kqueue() }; if fd >= 0 { set_cloexec(fd); } fd }
#[cfg(target_os = "macos")] pub(crate) fn kevent_call(kq: libc::c_int, ch: &[libc::kevent], ev: &mut [libc::kevent], ts: Option<&libc::timespec>) -> libc::c_int { unsafe { libc::kevent(kq, ch.as_ptr(), ch.len() as _, ev.as_mut_ptr(), ev.len() as _, ts.map_or(std::ptr::null(), |t| t as *const _)) } }
pub(crate) fn poll_fds(pfds: &mut [libc::pollfd], timeout_ms: libc::c_int) -> libc::c_int { unsafe { libc::poll(pfds.as_mut_ptr(), pfds.len() as libc::nfds_t, timeout_ms) } }
pub(crate) fn poll_in(fd: libc::c_int, timeout_ms: libc::c_int) -> libc::c_int { poll_fds(&mut [libc::pollfd { fd, events: libc::POLLIN, revents: 0 }], timeout_ms) }
#[inline] pub(crate) fn rem_duration(deadline: Instant) -> Option<Duration> { deadline.checked_duration_since(Instant::now()).filter(|d| !d.is_zero()) }
pub(crate) fn rem_timeout_ms(deadline: Instant, min_ms: u128) -> Option<i32> { rem_duration(deadline).map(|d| d.as_millis().clamp(min_ms, i32::MAX as u128) as i32) }
pub(crate) fn bind_loopback_nonblock(port: u16) -> Result<(TcpListener, u16), String> {
    let l = TcpListener::bind(("127.0.0.1", port)).map_err(|e| format!("failed to bind 127.0.0.1:{port}: {e}"))?;
    let p = l.local_addr().map_err(|e| format!("failed to query local TCP address: {e}"))?.port();
    let _ = l.set_nonblocking(true); Ok((l, p))
}

pub(crate) struct WakeFd(libc::c_int, libc::c_int);
impl WakeFd {
    pub(crate) fn new() -> Self {
        #[cfg(target_os = "linux")] { let fd = unsafe { libc::eventfd(0, libc::EFD_NONBLOCK | libc::EFD_CLOEXEC) }; Self(fd, fd) }
        #[cfg(not(target_os = "linux"))] {
            let mut fds = [-1; 2];
            if unsafe { libc::pipe(fds.as_mut_ptr()) } == 0 { for fd in fds { set_nonblock_cloexec(fd); } }
            Self(fds[0], fds[1])
        }
    }
    #[inline] pub(crate) fn read_fd(&self) -> libc::c_int { self.0 }
    pub(crate) fn wake(&self) { if self.1 >= 0 { let _ = unsafe { libc::write(self.1, &1u64 as *const u64 as *const _, 8) }; } }
    pub(crate) fn drain(&self) {
        if self.0 < 0 { return; }
        #[cfg(target_os = "linux")] { let mut b = [0u8; 8]; let _ = read_fd(self.0, &mut b); }
        #[cfg(not(target_os = "linux"))] { let mut b = [0u8; 64]; while read_fd(self.0, &mut b) > 0 {} }
    }
}
impl Drop for WakeFd { fn drop(&mut self) { close_fd(self.0); if self.1 != self.0 { close_fd(self.1); } } }

pub(crate) struct HandleTable<T> { next: AtomicU64, shards: OnceLock<[RwLock<HashMap<u64, T>>; 16]> }
impl<T> HandleTable<T> {
    pub(crate) const fn new() -> Self { Self { next: AtomicU64::new(1), shards: OnceLock::new() } }
    #[inline] fn shard(&self, id: u64) -> &RwLock<HashMap<u64, T>> { &self.shards.get_or_init(|| std::array::from_fn(|_| RwLock::new(HashMap::new())))[(id as usize) & 15] }
    pub(crate) fn insert(&self, val: T) -> u64 { let id = self.next.fetch_add(1, Ordering::Relaxed).max(1); self.insert_at(id, val); id }
    pub(crate) fn insert_at(&self, id: u64, val: T) { write_unpoison(self.shard(id)).insert(id, val); }
    pub(crate) fn remove(&self, id: u64) -> Option<T> { write_unpoison(self.shard(id)).remove(&id) }
}
impl<T: Clone> HandleTable<T> { pub(crate) fn get(&self, id: u64) -> Option<T> { read_unpoison(self.shard(id)).get(&id).cloned() } }

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use std::{path::PathBuf, time::{SystemTime, UNIX_EPOCH}};

    pub(crate) struct TempDir(pub PathBuf);
    impl TempDir { pub(crate) fn new(tag: &str) -> Self { Self(std::env::temp_dir().join(format!("qed_{tag}_{}_{}", std::process::id(), SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()))) } }
    impl Drop for TempDir { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }

    #[test]
    fn handle_table_sharded_crud() {
        let tbl = HandleTable::new();
        let ids: Vec<u64> = (0u64..48).map(|v| tbl.insert(v * 10)).collect();
        for (i, &id) in ids.iter().enumerate() { assert_eq!(tbl.get(id), Some((i as u64) * 10)); }
        tbl.insert_at(ids[3], 999); assert_eq!(tbl.get(ids[3]), Some(999));
        for &id in &ids { assert!(tbl.remove(id).is_some() && tbl.get(id).is_none()); }
    }
    #[test]
    fn wake_fd_signal_and_drain() {
        let w = WakeFd::new();
        assert!(w.read_fd() >= 0 && poll_in(w.read_fd(), 0) == 0);
        w.wake(); w.wake(); assert_eq!(poll_in(w.read_fd(), 50), 1);
        w.drain(); assert_eq!(poll_in(w.read_fd(), 0), 0);
    }
}

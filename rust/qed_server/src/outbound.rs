use std::{cell::RefCell, collections::HashMap, io::{self, Read, Write}, net::{IpAddr, SocketAddr, TcpListener, TcpStream, ToSocketAddrs}, os::fd::AsRawFd, sync::{Arc, Mutex, OnceLock}, time::{Duration, Instant}};
use rustls::{client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier}, crypto::{verify_tls12_signature, verify_tls13_signature, WebPkiSupportedAlgorithms}, pki_types::{CertificateDer, ServerName, UnixTime}, server::ParsedCertificate, ClientConfig, ClientConnection, DigitallySignedStruct, RootCertStore, SignatureScheme};

use crate::lean_ffi::*;
use crate::{HandleTable, bind_loopback_nonblock, is_wouldblock, last_errno, lock_unpoison, poll_in, rem_duration, rem_timeout_ms};

const POOL_TTL: Duration = Duration::from_secs(30);
const DEFAULT_CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
const DEFAULT_IO_TIMEOUT: Duration = Duration::from_secs(30);
const MAX_TIMEOUT_MS: u64 = 300_000;
const MAX_CA_FILE_BYTES: u64 = 16 * 1024 * 1024;
const READ_BUF_CAP: usize = 65536;
const TLS_WRITE_CHUNK: usize = 16384;
const BAD_HANDLE: &str = "invalid outbound connection handle";

const TLS_VERIFY_FULL: u8 = 0;
const TLS_VERIFY_CA: u8 = 1;
const TLS_REQUIRE: u8 = 2;

fn clamp_timeout(ms: u32, default: Duration) -> Duration {
    if ms == 0 { default } else { Duration::from_millis((ms as u64).clamp(1, MAX_TIMEOUT_MS)) }
}

fn parse_tls_verify_mode(mode: u8) -> Result<u8, String> {
    match mode { TLS_VERIFY_FULL | TLS_VERIFY_CA | TLS_REQUIRE => Ok(mode), _ => Err(format!("invalid TLS verify mode: {mode}")) }
}

fn parse_pem_certs(pem: &str) -> Vec<CertificateDer<'static>> {
    let (mut blocks, mut rest) = (Vec::new(), pem);
    while let Some((_, after)) = rest.split_once("-----BEGIN CERTIFICATE-----") {
        let Some((body, tail)) = after.split_once("-----END CERTIFICATE-----") else { break };
        let (mut out, mut buf, mut bits, mut ok) = (Vec::with_capacity(body.len() * 3 / 4), 0u32, 0u8, true);
        for b in body.bytes() {
            let v = match b { b'A'..=b'Z' => b - b'A', b'a'..=b'z' => b - b'a' + 26, b'0'..=b'9' => b - b'0' + 52, b'+' => 62, b'/' => 63, b'=' | b'\r' | b'\n' | b' ' | b'\t' => continue, _ => { ok = false; break; } };
            buf = (buf << 6) | (v as u32); bits += 6;
            if bits >= 8 { bits -= 8; out.push((buf >> bits) as u8); }
        }
        if ok && !out.is_empty() { blocks.push(CertificateDer::from(out)); }
        rest = tail;
    }
    blocks
}

#[derive(Debug)]
struct CustomTlsVerifier { roots: Option<Arc<RootCertStore>>, supported: WebPkiSupportedAlgorithms }
impl ServerCertVerifier for CustomTlsVerifier {
    fn verify_server_cert(&self, end_entity: &CertificateDer<'_>, intermediates: &[CertificateDer<'_>], _: &ServerName<'_>, _: &[u8], now: UnixTime) -> Result<ServerCertVerified, rustls::Error> {
        if let Some(roots) = &self.roots {
            let cert = ParsedCertificate::try_from(end_entity)?;
            rustls::client::verify_server_cert_signed_by_trust_anchor(&cert, roots, intermediates, now, self.supported.all)?;
        }
        Ok(ServerCertVerified::assertion())
    }
    fn verify_tls12_signature(&self, msg: &[u8], cert: &CertificateDer<'_>, dss: &DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> { verify_tls12_signature(msg, cert, dss, &self.supported) }
    fn verify_tls13_signature(&self, msg: &[u8], cert: &CertificateDer<'_>, dss: &DigitallySignedStruct) -> Result<HandshakeSignatureValid, rustls::Error> { verify_tls13_signature(msg, cert, dss, &self.supported) }
    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> { self.supported.supported_schemes() }
}

fn load_root_certs() -> Arc<RootCertStore> {
    let mut roots = RootCertStore::empty();
    roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
    if let Some(p) = std::env::var("SSL_CERT_FILE").ok().filter(|s| !s.trim().is_empty()) {
        match std::fs::metadata(&p) {
            Ok(meta) if meta.len() > MAX_CA_FILE_BYTES => eprintln!("warning: CA bundle `{p}` exceeds {} bytes limit", MAX_CA_FILE_BYTES),
            Ok(_) => match std::fs::read_to_string(&p) {
                Ok(pem) => if let (0, ign) = roots.add_parsable_certificates(parse_pem_certs(&pem)) { eprintln!("warning: no valid CA certificates loaded from `{p}` (ignored: {ign})"); },
                Err(e) => eprintln!("warning: failed to read CA bundle `{p}`: {e}"),
            },
            Err(e) => eprintln!("warning: failed to stat CA bundle `{p}`: {e}"),
        }
    }
    Arc::new(roots)
}

fn build_tls_config(mode: u8, roots: Arc<RootCertStore>) -> Arc<ClientConfig> {
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let supported = provider.signature_verification_algorithms;
    let b = ClientConfig::builder_with_provider(provider).with_safe_default_protocol_versions().expect("TLS versions");
    Arc::new(match mode {
        TLS_VERIFY_FULL => b.with_root_certificates(roots).with_no_client_auth(),
        TLS_VERIFY_CA => b.dangerous().with_custom_certificate_verifier(Arc::new(CustomTlsVerifier { roots: Some(roots), supported })).with_no_client_auth(),
        _ => b.dangerous().with_custom_certificate_verifier(Arc::new(CustomTlsVerifier { roots: None, supported })).with_no_client_auth(),
    })
}

fn tls_config(mode: u8) -> Result<Arc<ClientConfig>, String> {
    let m = parse_tls_verify_mode(mode)? as usize;
    static TLS_CONFIGS: OnceLock<[Arc<ClientConfig>; 3]> = OnceLock::new();
    Ok(TLS_CONFIGS.get_or_init(|| {
        let roots = load_root_certs();
        [build_tls_config(TLS_VERIFY_FULL, roots.clone()), build_tls_config(TLS_VERIFY_CA, roots.clone()), build_tls_config(TLS_REQUIRE, roots)]
    })[m].clone())
}

#[cold] #[inline(never)] fn timeout_err(msg: &str) -> io::Error { io::Error::new(io::ErrorKind::TimedOut, msg) }
fn deadline_io<T>(deadline: Instant, mut initial: Option<Duration>, msg: &str, mut op: impl FnMut(Duration) -> io::Result<T>) -> io::Result<T> {
    loop {
        let rem = match initial.take() { Some(d) if !d.is_zero() => d, _ => rem_duration(deadline).ok_or_else(|| timeout_err(msg))? };
        match op(rem) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut) => return Err(timeout_err(msg)),
            r => return r,
        }
    }
}

struct SockIo { sock: TcpStream, cur_rto: Option<Duration>, cur_wto: Option<Duration> }
impl SockIo {
    fn new(sock: TcpStream) -> Self { let _ = sock.set_nodelay(true); Self { sock, cur_rto: None, cur_wto: None } }
    #[inline] fn set_rto(&mut self, d: Duration) { if self.cur_rto != Some(d) { let _ = self.sock.set_read_timeout(Some(d)); self.cur_rto = Some(d); } }
    #[inline] fn set_wto(&mut self, d: Duration) { if self.cur_wto != Some(d) { let _ = self.sock.set_write_timeout(Some(d)); self.cur_wto = Some(d); } }
}

#[inline(never)]
fn flush_tls_writes(conn: &mut ClientConnection, sock: &mut SockIo, deadline: Instant, mut initial: Option<Duration>, msg: &str) -> io::Result<()> {
    while conn.wants_write() {
        if deadline_io(deadline, initial.take(), msg, |rem| { sock.set_wto(rem); conn.write_tls(&mut sock.sock) })? == 0 {
            return Err(io::Error::new(io::ErrorKind::WriteZero, "TLS socket closed during write"));
        }
    }
    Ok(())
}

fn try_read_tls_plaintext(conn: &mut ClientConnection, buf: &mut [u8]) -> io::Result<Option<usize>> {
    match conn.reader().read(buf) {
        Ok(n) => Ok(Some(n)),
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => Ok(Some(0)),
        Err(e) if e.kind() == io::ErrorKind::WouldBlock => Ok(None),
        Err(e) => Err(e),
    }
}

struct OutStream { sock: SockIo, tls: Option<Box<ClientConnection>> }
impl OutStream {
    fn plain(sock: TcpStream) -> Self { Self { sock: SockIo::new(sock), tls: None } }
    fn raw_fd(&self) -> libc::c_int { self.sock.sock.as_raw_fd() }
    fn write_all(&mut self, mut buf: &[u8], timeout: Duration) -> io::Result<()> {
        let (deadline, mut init_w) = (Instant::now() + timeout, Some(timeout));
        match &mut self.tls {
            None => while !buf.is_empty() {
                let n = deadline_io(deadline, init_w.take(), "TCP write timed out", |rem| { self.sock.set_wto(rem); self.sock.sock.write(buf) })?;
                if n == 0 { return Err(io::Error::new(io::ErrorKind::WriteZero, "TCP socket closed during write")); }
                buf = &buf[n..];
            },
            Some(conn) => while !buf.is_empty() || conn.wants_write() {
                if !buf.is_empty() && !conn.wants_write() {
                    let n = conn.writer().write(&buf[..buf.len().min(TLS_WRITE_CHUNK)])?;
                    if n == 0 { return Err(io::Error::new(io::ErrorKind::WriteZero, "TLS writer returned zero")); }
                    buf = &buf[n..];
                }
                flush_tls_writes(conn, &mut self.sock, deadline, init_w.take(), "TLS write timed out")?;
            },
        }
        Ok(())
    }
    fn read_some(&mut self, buf: &mut [u8], timeout: Duration) -> io::Result<usize> {
        match &mut self.tls {
            None => deadline_io(Instant::now() + timeout, Some(timeout), "TCP read timed out", |rem| { self.sock.set_rto(rem); self.sock.sock.read(buf) }),
            Some(conn) => {
                if let Some(n) = try_read_tls_plaintext(conn, buf)? { return Ok(n); }
                let (deadline, mut init_r) = (Instant::now() + timeout, Some(timeout));
                loop {
                    if conn.wants_write() { flush_tls_writes(conn, &mut self.sock, deadline, None, "TLS read timed out")?; init_r = None; }
                    if deadline_io(deadline, init_r.take(), "TLS read timed out", |rem| { self.sock.set_rto(rem); conn.read_tls(&mut self.sock.sock) })? == 0 { return Ok(0); }
                    conn.process_new_packets().map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
                    if let Some(n) = try_read_tls_plaintext(conn, buf)? { return Ok(n); }
                }
            }
        }
    }
}

type PoolKey = (u8, String, u16, bool);
#[derive(Copy, Clone)] struct OutTimeouts { connect: Duration, read: Duration, write: Duration }
impl Default for OutTimeouts { fn default() -> Self { Self { connect: DEFAULT_CONNECT_TIMEOUT, read: DEFAULT_IO_TIMEOUT, write: DEFAULT_IO_TIMEOUT } } }
struct OutConn { key: PoolKey, peer_addr: SocketAddr, timeouts: OutTimeouts, stream: OutStream }
struct PoolEntry { conn: OutConn, last_used: Instant }
struct OutboundPool { buckets: HashMap<String, Vec<PoolEntry>>, total: usize, max_per_host: usize, max_total: usize }
impl OutboundPool {
    fn new(max_per_host: usize, max_total: usize) -> Self { Self { buckets: HashMap::new(), total: 0, max_per_host, max_total } }
    fn same_slot(k: &PoolKey, mode: u8, port: u16, ssrf: bool) -> bool { k.0 == mode && k.2 == port && k.3 == ssrf }
    fn prune_bucket(v: &mut Vec<PoolEntry>, now: Instant, total: &mut usize) -> bool {
        let before = v.len(); v.retain(|e| now.duration_since(e.last_used) <= POOL_TTL); *total -= before - v.len(); !v.is_empty()
    }
    fn pop_entry(&mut self, mode: u8, host: &str, port: u16, ssrf: bool, now: Instant) -> Option<OutConn> {
        let v = self.buckets.get_mut(host)?;
        let mut i = v.len();
        while i > 0 {
            i -= 1;
            if now.duration_since(v[i].last_used) > POOL_TTL { v.remove(i); self.total -= 1; }
            else if Self::same_slot(&v[i].conn.key, mode, port, ssrf) {
                let conn = v.remove(i).conn; self.total -= 1;
                if v.is_empty() { self.buckets.remove(host); }
                return Some(conn);
            }
        }
        if v.is_empty() { self.buckets.remove(host); }
        None
    }
    fn push(&mut self, conn: OutConn, now: Instant) {
        let (mode, port, ssrf) = (conn.key.0, conn.key.2, conn.key.3);
        if let Some(v) = self.buckets.get_mut(conn.key.1.as_str()) {
            Self::prune_bucket(v, now, &mut self.total);
            let mut same = v.iter().filter(|e| Self::same_slot(&e.conn.key, mode, port, ssrf)).count();
            while same >= self.max_per_host {
                let idx = v.iter().position(|e| Self::same_slot(&e.conn.key, mode, port, ssrf)).unwrap();
                v.remove(idx); self.total -= 1; same -= 1;
            }
            if self.total < self.max_total { v.push(PoolEntry { conn, last_used: now }); self.total += 1; return; }
        }
        if self.total >= self.max_total {
            self.buckets.retain(|_, v| Self::prune_bucket(v, now, &mut self.total));
            if self.total >= self.max_total {
                if let Some(k) = self.buckets.iter().filter_map(|(k, v)| v.first().map(|e| (k, e.last_used))).min_by_key(|(_, t)| *t).map(|(k, _)| k.clone()) {
                    let v = self.buckets.get_mut(&k).unwrap(); v.remove(0); self.total -= 1; if v.is_empty() { self.buckets.remove(&k); }
                }
            }
        }
        if let Some(v) = self.buckets.get_mut(conn.key.1.as_str()) { v.push(PoolEntry { conn, last_used: now }); }
        else { let host = conn.key.1.clone(); self.buckets.insert(host, vec![PoolEntry { conn, last_used: now }]); }
        self.total += 1;
    }
}

static ACTIVE_CONNS: HandleTable<Arc<Mutex<OutConn>>> = HandleTable::new();
static LISTENERS: HandleTable<Arc<TcpListener>> = HandleTable::new();
thread_local! { static READ_SCRATCH: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) }; }

fn global_pool() -> &'static Mutex<OutboundPool> { static POOL: OnceLock<Mutex<OutboundPool>> = OnceLock::new(); POOL.get_or_init(|| Mutex::new(OutboundPool::new(16, 128))) }
fn socket_is_alive(fd: libc::c_int) -> bool {
    let mut b = 0u8;
    loop {
        let n = unsafe { libc::recv(fd, &mut b as *mut u8 as *mut _, 1, libc::MSG_PEEK | libc::MSG_DONTWAIT) };
        if n < 0 { let e = last_errno(); if e == libc::EINTR { continue; } return is_wouldblock(e); }
        return false;
    }
}
fn insert_active(conn: OutConn) -> u64 { ACTIVE_CONNS.insert(Arc::new(Mutex::new(conn))) }
fn remove_active(handle: u64) -> Option<OutConn> { Arc::try_unwrap(ACTIVE_CONNS.remove(handle)?).ok().map(|m| m.into_inner().unwrap_or_else(|e| e.into_inner())) }

fn wrap_tls_with_config(mut sock: SockIo, host: &str, mode: u8, cfg: Arc<ClientConfig>, t: OutTimeouts, label: &str) -> Result<OutStream, String> {
    let sni = match ServerName::try_from(host.to_owned()) {
        Ok(s) => s,
        Err(_) if mode != TLS_VERIFY_FULL => ServerName::try_from("localhost").expect("static server name"),
        Err(_) => return Err(format!("invalid TLS server name: {host}")),
    };
    let mut conn = ClientConnection::new(cfg, sni).map_err(|_| "TLS client init failed".to_owned())?;
    let (deadline, tmsg) = (Instant::now() + t.connect, format!("{label} handshake timed out for {host}"));
    let map_hs_err = |e: io::Error| if e.kind() == io::ErrorKind::TimedOut { tmsg.clone() } else { format!("{label} handshake failed for {host}: {e}") };
    while conn.is_handshaking() {
        if conn.wants_write() {
            flush_tls_writes(&mut conn, &mut sock, deadline, None, &tmsg).map_err(&map_hs_err)?;
        } else if conn.wants_read() {
            let n = deadline_io(deadline, None, &tmsg, |rem| { sock.set_rto(rem); conn.read_tls(&mut sock.sock) }).map_err(&map_hs_err)?;
            if n == 0 { return Err(format!("{label} handshake failed for {host}: unexpected EOF")); }
            conn.process_new_packets().map_err(|e| format!("{label} handshake failed for {host}: {e}"))?;
        } else { break; }
    }
    flush_tls_writes(&mut conn, &mut sock, deadline, None, &tmsg).map_err(&map_hs_err)?;
    Ok(OutStream { sock, tls: Some(Box::new(conn)) })
}

fn wrap_tls(sock: SockIo, host: &str, mode: u8, t: OutTimeouts, label: &str) -> Result<OutStream, String> {
    wrap_tls_with_config(sock, host, mode, tls_config(mode)?, t, label)
}

fn check_ssrf_lean(addrs: &[SocketAddr], is_blocked_fn: *mut LeanObj) -> Result<(), String> {
    if addrs.is_empty() { return Err("SSRF blocked: empty DNS resolution".to_owned()); }
    for addr in addrs {
        let ba = match addr.ip() { IpAddr::V4(v4) => mk_ba(&v4.octets()), IpAddr::V6(v6) => mk_ba(&v6.octets()) };
        if val(is_blocked_fn).apply_bool(ba) { return Err("SSRF blocked: private/internal IP address".to_owned()); }
    }
    Ok(())
}

fn with_active<T>(handle: u64, f: impl FnOnce(&mut OutConn) -> Result<T, String>) -> Result<T, String> {
    ACTIVE_CONNS.get(handle).ok_or_else(|| BAD_HANDLE.to_owned()).and_then(|arc| f(&mut lock_unpoison(&arc)))
}

fn acquire_outbound(is_tls: u8, host_obj: *mut LeanObj, port: u16, ssrf_guard: u8, is_blocked_fn: *mut LeanObj, connect_ms: u32, io_ms: u32) -> *mut LeanObj {
    let (want_tls, want_ssrf, host) = (is_tls != 0, ssrf_guard != 0, val(host_obj).as_str());
    let io_t = clamp_timeout(io_ms, DEFAULT_IO_TIMEOUT);
    let timeouts = OutTimeouts { connect: clamp_timeout(connect_ms, DEFAULT_CONNECT_TIMEOUT), read: io_t, write: io_t };
    let res: Result<(u64, usize), String> = (|| {
        if port == 0 { return Err("invalid outbound port 0".to_owned()); }
        let mode = if want_tls { 1 + TLS_VERIFY_FULL } else { 0 };
        loop {
            let Some(mut conn) = lock_unpoison(global_pool()).pop_entry(mode, host, port, want_ssrf, Instant::now()) else { break };
            if socket_is_alive(conn.stream.raw_fd()) {
                if want_ssrf { check_ssrf_lean(&[conn.peer_addr], is_blocked_fn)?; }
                conn.timeouts = timeouts;
                return Ok((insert_active(conn), 1));
            }
        }
        let addrs: Vec<SocketAddr> = (host, port).to_socket_addrs().map_err(|e| format!("DNS resolution failed for {host}: {e}"))?.collect();
        if want_ssrf { check_ssrf_lean(&addrs, is_blocked_fn)?; }
        let (deadline, multi, mut last_err) = (Instant::now() + timeouts.connect, addrs.len() > 1, None);
        let per_addr_cap = (timeouts.connect / 3).max(Duration::from_millis(250)).min(Duration::from_secs(3));
        let (sock, peer_addr) = addrs.iter().find_map(|&addr| {
            let rem = rem_duration(deadline)?;
            match TcpStream::connect_timeout(&addr, if multi { rem.min(per_addr_cap) } else { rem }) { Ok(s) => Some((s, addr)), Err(e) => { last_err = Some(e); None } }
        }).ok_or_else(|| last_err.map_or_else(|| format!("TCP connect failed for {host}:{port}"), |e| format!("TCP connect failed for {host}:{port}: {e}")))?;
        let sock = SockIo::new(sock);
        let stream = if want_tls { wrap_tls(sock, host, TLS_VERIFY_FULL, timeouts, "TLS")? } else { OutStream { sock, tls: None } };
        Ok((insert_active(OutConn { key: (mode, host.to_owned(), port, want_ssrf), peer_addr, timeouts, stream }), 0))
    })();
    mk_io_except(res, |(id, reused)| mk_prod(usize_to_nat(id as usize), usize_to_nat(reused)))
}

ffi_export! {
    qed_server_outbound_acquire(is_tls: u8, host_obj: *mut LeanObj, port: u16, ssrf_guard: u8, is_blocked_fn: *mut LeanObj) => {
        acquire_outbound(is_tls, host_obj, port, ssrf_guard, is_blocked_fn, 0, 0)
    };
    qed_server_outbound_acquire_timeout(is_tls: u8, host_obj: *mut LeanObj, port: u16, ssrf_guard: u8, is_blocked_fn: *mut LeanObj, connect_ms: u32, io_ms: u32) => {
        acquire_outbound(is_tls, host_obj, port, ssrf_guard, is_blocked_fn, connect_ms, io_ms)
    };
    qed_server_outbound_write_all(handle: u64, data_obj: *mut LeanObj) => mk_io_except_unit(with_active(handle, |c| {
        let t = c.timeouts.write; c.stream.write_all(val(data_obj).as_bytes(), t).map_err(|e| format!("write failed: {e}"))
    }));
    qed_server_outbound_read_some(handle: u64, max_bytes: u32) => {
        let want = (max_bytes as usize).clamp(1, READ_BUF_CAP);
        READ_SCRATCH.with(|cell| {
            let mut buf = cell.borrow_mut(); if buf.len() < want { buf.resize(READ_BUF_CAP, 0); }
            mk_io_except(with_active(handle, |c| { let t = c.timeouts.read; c.stream.read_some(&mut buf[..want], t).map_err(|e| format!("read failed: {e}")) }), |n| mk_ba(&buf[..n]))
        })
    };
    qed_server_outbound_upgrade_tls(handle: u64, host_obj: *mut LeanObj, verify_mode: u8) => mk_io_except_unit((|| -> Result<(), String> {
        let mode = parse_tls_verify_mode(verify_mode)?;
        let OutConn { mut key, peer_addr, timeouts, stream } = remove_active(handle).ok_or_else(|| BAD_HANDLE.to_owned())?;
        if stream.tls.is_some() { return Err("connection is already TLS".to_owned()); }
        key.0 = 4 + mode;
        let stream = wrap_tls(stream.sock, val(host_obj).as_str(), mode, timeouts, "STARTTLS")?;
        ACTIVE_CONNS.insert_at(handle, Arc::new(Mutex::new(OutConn { key, peer_addr, timeouts, stream }))); Ok(())
    })());
    qed_server_outbound_is_alive(handle: u64) => mk_io_bool(ACTIVE_CONNS.get(handle).is_some_and(|arc| socket_is_alive(lock_unpoison(&arc).stream.raw_fd())));
    qed_server_outbound_release(handle: u64, keep_alive: u8) => { if let Some(conn) = remove_active(handle) { if keep_alive != 0 { lock_unpoison(global_pool()).push(conn, Instant::now()); } } mk_io_unit() };
    qed_server_tcp_listen(port: u16) => mk_io_except(bind_loopback_nonblock(port).map(|(l, p)| (LISTENERS.insert(Arc::new(l)), p)), |(id, p)| mk_prod(box_u64(id), qed_lean_box(p as usize)));
    qed_server_tcp_accept(listener_id: u64, timeout_ms: u32) => {
        let deadline = Instant::now() + Duration::from_millis(timeout_ms as u64);
        mk_io_except(loop {
            let Some(l) = LISTENERS.get(listener_id) else { break Err("closed".to_owned()) };
            match l.accept() {
                Ok((sock, peer)) => {
                    let timeouts = OutTimeouts::default();
                    let _ = sock.set_nonblocking(false);
                    break Ok(insert_active(OutConn { key: (0, peer.ip().to_string(), peer.port(), false), peer_addr: peer, timeouts, stream: OutStream::plain(sock) }));
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    let Some(rem) = rem_timeout_ms(deadline, 1) else { break Err("timeout".to_owned()) };
                    if poll_in(l.as_raw_fd(), rem) < 0 && last_errno() != libc::EINTR { break Err(format!("tcp accept failed: {}", io::Error::last_os_error())); }
                }
                Err(e) => break Err(format!("tcp accept failed: {e}")),
            }
        }, box_u64)
    };
    qed_server_tcp_close_listener(listener_id: u64) => { LISTENERS.remove(listener_id); mk_io_unit() };
}

#[cfg(test)]
mod tests {
    use super::*;
    use ring::{rand::SystemRandom, signature::{EcdsaKeyPair, KeyPair, ECDSA_P256_SHA256_ASN1_SIGNING}};
    use rustls::{pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer}, ServerConfig, ServerConnection};

    fn der_tlv(tag: u8, body: &[u8]) -> Vec<u8> {
        let mut out = vec![tag];
        let n = body.len();
        if n < 0x80 { out.push(n as u8); }
        else if n < 0x100 { out.extend_from_slice(&[0x81, n as u8]); }
        else { out.extend_from_slice(&[0x82, (n >> 8) as u8, n as u8]); }
        out.extend_from_slice(body); out
    }
    fn der_seq(parts: &[Vec<u8>]) -> Vec<u8> { let b: Vec<u8> = parts.iter().flat_map(|p| p.iter().copied()).collect(); der_tlv(0x30, &b) }
    fn der_bitstr(bytes: &[u8]) -> Vec<u8> { let mut b = vec![0]; b.extend_from_slice(bytes); der_tlv(0x03, &b) }
    fn der_cn(cn: &str) -> Vec<u8> { der_seq(&[der_tlv(0x31, &der_seq(&[der_tlv(0x06, &[0x55, 0x04, 0x03]), der_tlv(0x0C, cn.as_bytes())]))]) }
    fn der_ext(oid: &[u8], crit: bool, val: &[u8]) -> Vec<u8> {
        let mut ps = vec![der_tlv(0x06, oid)];
        if crit { ps.push(der_tlv(0x01, &[0xFF])); }
        ps.push(der_tlv(0x04, val)); der_seq(&ps)
    }
    fn mk_p256_key() -> (Vec<u8>, EcdsaKeyPair) {
        let rng = SystemRandom::new();
        let pkcs8 = EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_ASN1_SIGNING, &rng).unwrap().as_ref().to_vec();
        let kp = EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_ASN1_SIGNING, &pkcs8, &rng).unwrap();
        (pkcs8, kp)
    }
    fn sign_x509(serial: u8, issuer_cn: &str, subject_cn: &str, not_before: &str, not_after: &str, is_ca: bool, dns_san: Option<&str>, subj_pub: &[u8], signer: &EcdsaKeyPair) -> CertificateDer<'static> {
        let alg = der_seq(&[der_tlv(0x06, &[0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x04, 0x03, 0x02])]); // ecdsa-with-SHA256
        let spki = der_seq(&[der_seq(&[der_tlv(0x06, &[0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01]), der_tlv(0x06, &[0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07])]), der_bitstr(subj_pub)]);
        let mut exts = vec![der_ext(&[0x55, 0x1D, 0x13], true, &if is_ca { der_seq(&[der_tlv(0x01, &[0xFF])]) } else { der_seq(&[]) })];
        if is_ca { exts.push(der_ext(&[0x55, 0x1D, 0x0F], true, &der_tlv(0x03, &[0x02, 0x04]))); } // keyCertSign
        else { exts.push(der_ext(&[0x55, 0x1D, 0x25], false, &der_seq(&[der_tlv(0x06, &[0x2B, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01])]))); } // serverAuth
        if let Some(dns) = dns_san { exts.push(der_ext(&[0x55, 0x1D, 0x11], false, &der_seq(&[der_tlv(0x82, dns.as_bytes())]))); }
        let tbs = der_seq(&[
            der_tlv(0xA0, &der_tlv(0x02, &[2])), der_tlv(0x02, &[serial]), alg.clone(), der_cn(issuer_cn),
            der_seq(&[der_tlv(0x18, not_before.as_bytes()), der_tlv(0x18, not_after.as_bytes())]),
            der_cn(subject_cn), spki, der_tlv(0xA3, &der_seq(&exts)),
        ]);
        let sig = signer.sign(&SystemRandom::new(), &tbs).unwrap();
        CertificateDer::from(der_seq(&[tbs, alg, der_bitstr(sig.as_ref())]))
    }
    fn spawn_tls_echo(chain: Vec<CertificateDer<'static>>, key_pkcs8: Vec<u8>) -> (SocketAddr, std::thread::JoinHandle<()>) {
        let prov = Arc::new(rustls::crypto::ring::default_provider());
        let scfg = Arc::new(ServerConfig::builder_with_provider(prov).with_safe_default_protocol_versions().unwrap().with_no_client_auth().with_single_cert(chain, PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key_pkcs8))).unwrap());
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let addr = listener.local_addr().unwrap();
        let h = std::thread::spawn(move || {
            if let Ok((mut sock, _)) = listener.accept() {
                let _ = (sock.set_read_timeout(Some(Duration::from_secs(2))), sock.set_write_timeout(Some(Duration::from_secs(2))));
                let mut srv = ServerConnection::new(scfg).unwrap();
                if srv.complete_io(&mut sock).is_ok() {
                    let mut st = rustls::Stream::new(&mut srv, &mut sock);
                    let mut buf = [0u8; 64];
                    if let Ok(n @ 1..) = st.read(&mut buf) { let _ = st.write_all(&buf[..n]); let _ = st.flush(); }
                }
            }
        });
        (addr, h)
    }

    #[test]
    fn outbound_pool_lifo_caps_ttl_and_ssrf_isolation() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let (addr, mut accepted, t0, mut pool) = (listener.local_addr().unwrap(), Vec::new(), Instant::now(), OutboundPool::new(2, 3));
        let mut mk = |k: &PoolKey| {
            let cli = TcpStream::connect(addr).unwrap(); accepted.push(listener.accept().unwrap().0); let lp = cli.local_addr().unwrap().port();
            (OutConn { key: k.clone(), peer_addr: addr, timeouts: OutTimeouts::default(), stream: OutStream::plain(cli) }, lp)
        };
        let (at, pop) = (|s| t0 + Duration::from_secs(s), |p: &mut OutboundPool, k: &PoolKey, t| p.pop_entry(k.0, &k.1, k.2, k.3, t).map(|c| c.stream.sock.sock.local_addr().unwrap().port()));
        let (k_u, k_g, k_b, k_tls, k_starttls) = ((0, "a.test".into(), 80, false), (0, "a.test".into(), 80, true), (0, "b.test".into(), 80, false), (1, "a.test".into(), 80, false), (4, "a.test".into(), 80, false));
        let ((c1, _), (c2, p2), (c3, p3)) = (mk(&k_u), mk(&k_u), mk(&k_u));
        for (c, s) in [(c1, 0), (c2, 1), (c3, 2)] { pool.push(c, at(s)); }
        assert_eq!((pool.total, pop(&mut pool, &k_g, at(2)), pop(&mut pool, &k_tls, at(2)), pop(&mut pool, &k_starttls, at(2)), pop(&mut pool, &k_u, at(2)), pop(&mut pool, &k_u, at(2)), pop(&mut pool, &k_u, at(2)), pool.total), (2, None, None, None, Some(p3), Some(p2), None, 0));
        let ((t_direct, pt), (t_start, ps)) = (mk(&k_tls), mk(&k_starttls));
        pool.push(t_direct, at(2)); pool.push(t_start, at(2));
        assert_eq!((pop(&mut pool, &k_tls, at(2)), pop(&mut pool, &k_starttls, at(2)), pool.total), (Some(pt), Some(ps), 0));
        let ((g1, _), (g2, gp2), (b1, _), (b2, bp2)) = (mk(&k_g), mk(&k_g), mk(&k_b), mk(&k_b));
        for (c, s) in [(g1, 0), (g2, 1), (b1, 2), (b2, 3)] { pool.push(c, at(s)); }
        assert_eq!((pool.total, pop(&mut pool, &k_u, at(3)), pop(&mut pool, &k_g, at(3)), pop(&mut pool, &k_g, at(3))), (3, None, Some(gp2), None));
        assert_eq!((pop(&mut pool, &k_b, at(3)), pop(&mut pool, &k_b, t0 + POOL_TTL + Duration::from_secs(10)), pool.total), (Some(bp2), None, 0));
    }

    #[test]
    fn tls_verify_modes_full_ca_require_and_invalid() {
        assert!(parse_tls_verify_mode(3).is_err() && parse_tls_verify_mode(255).is_err());
        let ((_, ca_kp), (_, other_ca_kp), (leaf_p8, leaf_kp), (bad_p8, bad_kp), (exp_p8, exp_kp)) = (mk_p256_key(), mk_p256_key(), mk_p256_key(), mk_p256_key(), mk_p256_key());
        let ca_cert = sign_x509(1, "Test CA", "Test CA", "20200101000000Z", "20350101000000Z", true, None, ca_kp.public_key().as_ref(), &ca_kp);
        let leaf_ok = sign_x509(2, "Test CA", "db.good.test", "20200101000000Z", "20350101000000Z", false, Some("db.good.test"), leaf_kp.public_key().as_ref(), &ca_kp);
        let leaf_untrusted = sign_x509(3, "Rogue CA", "db.good.test", "20200101000000Z", "20350101000000Z", false, Some("db.good.test"), bad_kp.public_key().as_ref(), &other_ca_kp);
        let leaf_expired = sign_x509(4, "Test CA", "db.good.test", "20180101000000Z", "20190101000000Z", false, Some("db.good.test"), exp_kp.public_key().as_ref(), &ca_kp);
        let mut roots = RootCertStore::empty(); roots.add(ca_cert).unwrap(); let roots = Arc::new(roots);
        let try_mode = |chain: Vec<CertificateDer<'static>>, key: Vec<u8>, host: &str, mode: u8| -> Result<Vec<u8>, String> {
            let (addr, h) = spawn_tls_echo(chain, key);
            let t = OutTimeouts { connect: Duration::from_secs(2), read: Duration::from_secs(2), write: Duration::from_secs(2) };
            let res = wrap_tls_with_config(SockIo::new(TcpStream::connect(addr).unwrap()), host, mode, build_tls_config(mode, roots.clone()), t, "TLS").and_then(|mut s| {
                s.write_all(b"ping", t.write).map_err(|e| e.to_string())?;
                let mut out = [0u8; 16]; let n = s.read_some(&mut out, t.read).map_err(|e| e.to_string())?;
                assert!(s.sock.cur_wto == Some(t.write) && s.sock.cur_rto.is_some_and(|d| d <= t.read));
                Ok(out[..n].to_vec())
            });
            let _ = h.join(); res
        };
        // Valid CA + matching host passes all 3 modes
        for m in [TLS_VERIFY_FULL, TLS_VERIFY_CA, TLS_REQUIRE] { assert_eq!(try_mode(vec![leaf_ok.clone()], leaf_p8.clone(), "db.good.test", m).unwrap(), b"ping"); }
        // Valid CA + WRONG host: verify-full rejects, verify-ca & require accept
        assert!(try_mode(vec![leaf_ok.clone()], leaf_p8.clone(), "wrong.host.test", TLS_VERIFY_FULL).is_err());
        assert_eq!(try_mode(vec![leaf_ok.clone()], leaf_p8.clone(), "wrong.host.test", TLS_VERIFY_CA).unwrap(), b"ping");
        assert_eq!(try_mode(vec![leaf_ok.clone()], leaf_p8.clone(), "wrong.host.test", TLS_REQUIRE).unwrap(), b"ping");
        // Untrusted CA: verify-full and verify-ca reject, require encrypts
        assert!(try_mode(vec![leaf_untrusted.clone()], bad_p8.clone(), "db.good.test", TLS_VERIFY_FULL).is_err());
        assert!(try_mode(vec![leaf_untrusted.clone()], bad_p8.clone(), "db.good.test", TLS_VERIFY_CA).is_err());
        assert_eq!(try_mode(vec![leaf_untrusted.clone()], bad_p8.clone(), "db.good.test", TLS_REQUIRE).unwrap(), b"ping");
        // Global tls_config() always rejects untrusted certs (no QED_INSECURE_SKIP_TLS_VERIFY bypass)
        let (addr_g, hg) = spawn_tls_echo(vec![leaf_untrusted], bad_p8);
        let tg = OutTimeouts { connect: Duration::from_secs(2), read: Duration::from_secs(2), write: Duration::from_secs(2) };
        assert!(wrap_tls(SockIo::new(TcpStream::connect(addr_g).unwrap()), "db.good.test", TLS_VERIFY_FULL, tg, "TLS").is_err());
        let _ = hg.join();
        // Expired cert: verify-full and verify-ca both reject
        assert!(try_mode(vec![leaf_expired.clone()], exp_p8.clone(), "db.good.test", TLS_VERIFY_FULL).is_err());
        assert!(try_mode(vec![leaf_expired], exp_p8, "db.good.test", TLS_VERIFY_CA).is_err());
    }

    #[test]
    fn outbound_hard_deadlines_stop_slow_tls_handshake_and_trickle_reads() {
        // 1. Slow TLS handshake trickle (1 byte every 25ms) must fail within hard 120ms deadline
        let l1 = TcpListener::bind(("127.0.0.1", 0)).unwrap(); let a1 = l1.local_addr().unwrap();
        let t1 = std::thread::spawn(move || {
            if let Ok((mut s, _)) = l1.accept() {
                let mut hdr = [0u8; 64]; let _ = s.read(&mut hdr);
                for b in [0x16u8, 0x03, 0x03, 0x00, 0x50, 0x02, 0x00, 0x00, 0x4c, 0x03] { if s.write_all(&[b]).is_err() { break; } std::thread::sleep(Duration::from_millis(25)); }
            }
        });
        let start = Instant::now();
        let ths = OutTimeouts { connect: Duration::from_millis(120), read: Duration::from_secs(2), write: Duration::from_secs(2) };
        let err = wrap_tls_with_config(SockIo::new(TcpStream::connect(a1).unwrap()), "db.test", TLS_REQUIRE, build_tls_config(TLS_REQUIRE, Arc::new(RootCertStore::empty())), ths, "STARTTLS").err().unwrap();
        let elapsed = start.elapsed(); let _ = t1.join();
        assert!(err.contains("timed out") && elapsed < Duration::from_millis(600), "err={err}, elapsed={elapsed:?}");

        // 2. Plain TCP read timeout
        let l2 = TcpListener::bind(("127.0.0.1", 0)).unwrap(); let a2 = l2.local_addr().unwrap();
        let t2 = std::thread::spawn(move || { let _srv = l2.accept().unwrap().0; std::thread::sleep(Duration::from_millis(300)); });
        let mut plain = OutStream::plain(TcpStream::connect(a2).unwrap());
        let mut buf = [0u8; 32]; let s2 = Instant::now();
        let r2 = plain.read_some(&mut buf, Duration::from_millis(90));
        let e2 = s2.elapsed(); let _ = t2.join();
        assert!(r2.is_err() && r2.unwrap_err().kind() == io::ErrorKind::TimedOut && e2 < Duration::from_millis(400));

        // 3. Established TLS stream with server trickling partial TLS record (1 byte/25ms) hits hard 120ms read deadline
        let ((_, ca_kp), (leaf_p8, leaf_kp)) = (mk_p256_key(), mk_p256_key());
        let ca_cert = sign_x509(1, "Test CA", "Test CA", "20200101000000Z", "20350101000000Z", true, None, ca_kp.public_key().as_ref(), &ca_kp);
        let leaf = sign_x509(2, "Test CA", "db.trickle.test", "20200101000000Z", "20350101000000Z", false, Some("db.trickle.test"), leaf_kp.public_key().as_ref(), &ca_kp);
        let mut roots = RootCertStore::empty(); roots.add(ca_cert).unwrap();
        let prov = Arc::new(rustls::crypto::ring::default_provider());
        let scfg = Arc::new(ServerConfig::builder_with_provider(prov).with_safe_default_protocol_versions().unwrap().with_no_client_auth().with_single_cert(vec![leaf], PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_p8))).unwrap());
        let l3 = TcpListener::bind(("127.0.0.1", 0)).unwrap(); let a3 = l3.local_addr().unwrap();
        let t3 = std::thread::spawn(move || {
            let (mut sock, _) = l3.accept().unwrap();
            let mut srv = ServerConnection::new(scfg).unwrap();
            if srv.complete_io(&mut sock).is_ok() {
                for b in [0x17u8, 0x03, 0x03, 0x00, 0x40, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE] { if sock.write_all(&[b]).is_err() { break; } std::thread::sleep(Duration::from_millis(25)); }
            }
        });
        let t3cfg = OutTimeouts { connect: Duration::from_secs(2), read: Duration::from_secs(2), write: Duration::from_secs(2) };
        let mut tls = wrap_tls_with_config(SockIo::new(TcpStream::connect(a3).unwrap()), "db.trickle.test", TLS_VERIFY_FULL, build_tls_config(TLS_VERIFY_FULL, Arc::new(roots)), t3cfg, "TLS").unwrap();
        let s3 = Instant::now(); let r3 = tls.read_some(&mut buf, Duration::from_millis(120));
        let e3 = s3.elapsed(); drop(tls); let _ = t3.join();
        assert!(r3.as_ref().is_err_and(|e| e.kind() == io::ErrorKind::TimedOut) && e3 < Duration::from_millis(600), "r3={r3:?}, elapsed={e3:?}");
    }
}

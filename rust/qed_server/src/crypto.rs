use std::{cell::RefCell, convert::identity, ffi::{c_void, CString}, mem::MaybeUninit, sync::RwLock, thread::LocalKey, time::{SystemTime, UNIX_EPOCH}};
use ring::{aead::{Aad, LessSafeKey, Nonce, UnboundKey, AES_256_GCM, NONCE_LEN}, digest, hmac, rand::{SecureRandom, SystemRandom},
    signature::{EcdsaKeyPair, KeyPair, RsaKeyPair, UnparsedPublicKey, VerificationAlgorithm, ECDSA_P256_SHA256_FIXED, ECDSA_P256_SHA256_FIXED_SIGNING, RSA_PKCS1_2048_8192_SHA256, RSA_PKCS1_SHA256}};

use crate::lean_ffi::*;
use crate::{close_fd, last_errno, open_cstr, read_fd_uninit, read_unpoison, write_unpoison};

const MAX_STATIC_FILE_BYTES: u64 = 256 * 1024 * 1024;
const KEY_CACHE_SLOTS: usize = 4;
const KEY_CACHE_MAX_KEY: usize = 256;

static STATE_BOX_CLASS: ExtClass = ExtClass::new();
static STATIC_DIR_CLASS: ExtClass = ExtClass::new();

extern "C" fn noop_foreach(_: *mut c_void, _: *mut LeanObj) {}
struct StateBoxInner(RwLock<Option<LeanRef>>);
extern "C" fn state_box_foreach(ptr: *mut c_void, f: *mut LeanObj) {
    if !ptr.is_null() { if let Ok(g) = unsafe { &*(ptr as *const StateBoxInner) }.0.read() { if let Some(o) = g.as_ref() { drop(val(f).apply1_inc(o.clone_ptr())); } } }
}
struct OwnedFd(libc::c_int);
impl Drop for OwnedFd { fn drop(&mut self) { close_fd(self.0); } }

fn is_safe_rel_path(rel_path: &str) -> bool {
    !rel_path.is_empty() && !rel_path.starts_with('/') && !rel_path.as_bytes().iter().any(|&b| b == 0 || b == b'\\')
        && rel_path.split('/').all(|seg| !seg.is_empty() && seg != "." && seg != "..")
}

fn open_beneath_nofollow(dirfd: libc::c_int, rel_path: &str) -> Option<OwnedFd> {
    if dirfd < 0 || !is_safe_rel_path(rel_path) { return None; }
    #[cfg(target_os = "linux")]
    {
        #[repr(C)] struct OpenHow { flags: u64, mode: u64, resolve: u64 }
        let bytes = rel_path.as_bytes();
        // O_NONBLOCK prevents blocking on FIFOs/device nodes before fstat verifies S_IFREG.
        // 0x0E = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS.
        let (how, mut stack, heap) = (OpenHow { flags: (libc::O_RDONLY | libc::O_CLOEXEC | libc::O_NONBLOCK) as u64, mode: 0, resolve: 0x0E }, [0u8; 512], (bytes.len() >= 512).then(|| CString::new(bytes).ok()).flatten());
        let cptr = if bytes.len() < 512 { stack[..bytes.len()].copy_from_slice(bytes); stack.as_ptr() as *const libc::c_char } else { heap.as_ref()?.as_ptr() };
        let fd = unsafe { libc::syscall(libc::SYS_openat2, dirfd, cptr, &how as *const OpenHow, std::mem::size_of::<OpenHow>()) };
        if fd >= 0 { return Some(OwnedFd(fd as libc::c_int)); }
        if last_errno() != libc::ENOSYS { return None; }
    }
    let (mut segs, mut cur, mut owned) = (rel_path.split('/').peekable(), dirfd, false);
    while let Some(seg) = segs.next() {
        let Some(cs) = CString::new(seg).ok() else { if owned { close_fd(cur); } return None; };
        let next = unsafe { libc::openat(cur, cs.as_ptr(), libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK | if segs.peek().is_none() { 0 } else { libc::O_DIRECTORY }) };
        if owned { close_fd(cur); }
        if next < 0 { return None; }
        (cur, owned) = (next, true);
    }
    Some(OwnedFd(cur))
}

fn stat_regular(fd: libc::c_int) -> Option<(usize, usize)> {
    let mut st = MaybeUninit::<libc::stat>::uninit();
    let st = if unsafe { libc::fstat(fd, st.as_mut_ptr()) } == 0 { unsafe { st.assume_init() } } else { return None };
    if (st.st_mode & libc::S_IFMT) != libc::S_IFREG || st.st_size < 0 || (st.st_size as u64) > MAX_STATIC_FILE_BYTES { return None; }
    let mtime_ms = if st.st_mtime < 0 { 0 } else { ((st.st_mtime as u128) * 1000 + (st.st_mtime_nsec.max(0) as u128) / 1_000_000).min(usize::MAX as u128) as usize };
    Some((st.st_size as usize, mtime_ms))
}
fn read_static_ba(fd: libc::c_int, meta_len: usize) -> Option<(usize, *mut LeanObj)> {
    enum ReadErr { Io, Grew(Vec<u8>) }
    match alloc_ba_with(meta_len, |dst| {
        let mut filled = 0;
        while filled < dst.len() { match read_fd_uninit(fd, &mut dst[filled..]) { 0 => break, n if n > 0 => filled += n as usize, _ if last_errno() == libc::EINTR => {} _ => return Err(ReadErr::Io) } }
        if filled == meta_len {
            let (mut chunk, mut out) = ([MaybeUninit::<u8>::uninit(); 8192], Vec::new());
            loop {
                match read_fd_uninit(fd, &mut chunk) {
                    0 => break,
                    k if k > 0 => {
                        let k = k as usize;
                        if out.is_empty() {
                            if (filled as u64) + (k as u64) > MAX_STATIC_FILE_BYTES { return Err(ReadErr::Io); }
                            out.reserve(filled + k + 1024); out.extend_from_slice(unsafe { std::slice::from_raw_parts(dst.as_ptr() as *const u8, filled) });
                        }
                        out.extend_from_slice(unsafe { std::slice::from_raw_parts(chunk.as_ptr() as *const u8, k) });
                        if (out.len() as u64) > MAX_STATIC_FILE_BYTES { return Err(ReadErr::Io); }
                    }
                    _ if last_errno() == libc::EINTR => {}
                    _ => return Err(ReadErr::Io),
                }
            }
            if !out.is_empty() { return Err(ReadErr::Grew(out)); }
        }
        Ok(filled)
    }) { Ok((ba, len)) => Some((len, ba)), Err(ReadErr::Grew(out)) => Some((out.len(), mk_ba(&out))), Err(ReadErr::Io) => None }
}

fn ct_eq(a: &[u8], b: &[u8]) -> bool { a.len() == b.len() && a.iter().zip(b).fold(0u8, |d, (&x, &y)| std::hint::black_box(d | (x ^ y))) == 0 }

struct KeyCacheEntry<V> { len: usize, raw: [u8; KEY_CACHE_MAX_KEY], val: V }
struct KeyCache<V> { slots: Vec<KeyCacheEntry<V>>, order: [u8; KEY_CACHE_SLOTS] }
impl<V> KeyCache<V> {
    const fn new() -> Self { Self { slots: Vec::new(), order: [0, 1, 2, 3] } }
    fn promote(o: &mut [u8; KEY_CACHE_SLOTS], rank: usize, idx: u8) { for i in (1..=rank).rev() { o[i] = o[i - 1]; } o[0] = idx; }
    #[inline(never)]
    fn get_or_try_insert<E>(&mut self, kb: &[u8], build: fn(&[u8]) -> Result<V, E>) -> Result<&V, E> {
        if let Some(r) = (0..self.slots.len()).find(|&r| { let s = &self.slots[self.order[r] as usize]; ct_eq(&s.raw[..s.len], kb) }) {
            let idx = self.order[r]; if r > 0 { Self::promote(&mut self.order, r, idx); } return Ok(&self.slots[idx as usize].val);
        }
        let (val, len) = (build(kb)?, self.slots.len());
        let idx = if len < KEY_CACHE_SLOTS { self.slots.push(KeyCacheEntry { len: 0, raw: [0; KEY_CACHE_MAX_KEY], val }); Self::promote(&mut self.order, len, len as u8); len }
        else { let v = self.order[KEY_CACHE_SLOTS - 1]; self.slots[v as usize].val = val; Self::promote(&mut self.order, KEY_CACHE_SLOTS - 1, v); v as usize };
        let s = &mut self.slots[idx]; s.len = kb.len(); s.raw[..kb.len()].copy_from_slice(kb); Ok(&s.val)
    }
    fn with<R, E>(tl: &'static LocalKey<RefCell<Self>>, kb: &[u8], build: fn(&[u8]) -> Result<V, E>, f: impl FnOnce(&V) -> Result<R, E>) -> Result<R, E> {
        if kb.len() > KEY_CACHE_MAX_KEY { f(&build(kb)?) } else { tl.with(|c| f(c.borrow_mut().get_or_try_insert(kb, build)?)) }
    }
}
thread_local! {
    static HMAC_KEY_CACHE: RefCell<KeyCache<hmac::Key>> = const { RefCell::new(KeyCache::new()) };
    static AEAD_KEY_CACHE: RefCell<KeyCache<LessSafeKey>> = const { RefCell::new(KeyCache::new()) };
}

fn with_hmac_key<R>(kb: &[u8], f: impl FnOnce(&hmac::Key) -> R) -> R { KeyCache::with(&HMAC_KEY_CACHE, kb, |k| Ok::<_, std::convert::Infallible>(hmac::Key::new(hmac::HMAC_SHA256, k)), |k| Ok(f(k))).unwrap_or_else(|e| match e {}) }
fn build_aead_key(raw: &[u8]) -> Result<LessSafeKey, &'static str> {
    let mut ctx = digest::Context::new(&digest::SHA256); ctx.update(b"qed-aead-aes256gcm-v1:"); ctx.update(raw);
    Ok(LessSafeKey::new(UnboundKey::new(&AES_256_GCM, ctx.finish().as_ref()).map_err(|_| "AEAD key init failed")?))
}
fn with_aead_key<R>(key: &[u8], f: impl FnOnce(&LessSafeKey) -> Result<R, &'static str>) -> Result<R, &'static str> {
    if key.is_empty() { return Err("encryption key must not be empty"); }
    KeyCache::with(&AEAD_KEY_CACHE, key, build_aead_key, f)
}
fn aead_seal_parts(key: &[u8], aad: &[u8], pt_buf: &mut [u8]) -> Result<([u8; NONCE_LEN], ring::aead::Tag), &'static str> {
    with_aead_key(key, |lsk| {
        let mut nonce = [0u8; NONCE_LEN]; SystemRandom::new().fill(&mut nonce).map_err(|_| "CSPRNG failure")?;
        let tag = lsk.seal_in_place_separate_tag(Nonce::assume_unique_for_key(nonce), Aad::from(aad), pt_buf).map_err(|_| "AEAD encryption failed")?;
        Ok((nonce, tag))
    })
}
fn aead_open_in_place(key: &[u8], aad: &[u8], nonce: [u8; NONCE_LEN], buf: &mut [u8]) -> Result<usize, &'static str> {
    with_aead_key(key, |lsk| Ok(lsk.open_in_place(Nonce::assume_unique_for_key(nonce), Aad::from(aad), buf).map_err(|_| "AEAD decryption failed")?.len()))
}
fn ec_p256_pair(pkcs8: &[u8], rng: &SystemRandom, err: &'static str) -> Result<EcdsaKeyPair, &'static str> { EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, pkcs8, rng).map_err(|_| err) }
fn verify_pub<A: VerificationAlgorithm>(alg: &'static A, key: &[u8], msg: &[u8], sig: &[u8]) -> bool { UnparsedPublicKey::new(alg, key).verify(msg, sig).is_ok() }

ffi_export! {
    qed_server_state_new(init: *mut LeanObj) => { let r = LeanRef(init); r.mark_mt(); STATE_BOX_CLASS.alloc_io(state_box_foreach, StateBoxInner(RwLock::new(Some(r)))) };
    qed_server_state_read(box_obj: *mut LeanObj, f: *mut LeanObj) => { let snap = read_unpoison(&ext_ref::<StateBoxInner>(box_obj).0).as_ref().expect("StateBox empty").clone_ptr(); mk_io_ok(val(f).apply1(snap)) };
    qed_server_state_modify(box_obj: *mut LeanObj, f: *mut LeanObj) => {
        let mut g = write_unpoison(&ext_ref::<StateBoxInner>(box_obj).0);
        let pair = LeanRef(val(f).apply1(g.take().expect("StateBox empty").into_raw()));
        let (new_st, ret_val) = (pair.borrow().field(0).clone_mt(), pair.borrow().field(1).clone_st());
        *g = Some(new_st); drop(g); mk_io_ok(ret_val.into_raw())
    };
    qed_server_open_static_dir(path_obj: *mut LeanObj) => STATIC_DIR_CLASS.alloc_io(noop_foreach, OwnedFd(CString::new(val(path_obj).as_str()).ok().map_or(-1, |cs| open_cstr(&cs, libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC))));
    qed_server_read_static_file(dir_obj: *mut LeanObj, rel_obj: *mut LeanObj, head_only: u8) => {
        let dirfd = ext_ref::<OwnedFd>(dir_obj).0;
        mk_io_ok(mk_opt((|| -> Option<*mut LeanObj> {
            let fd = open_beneath_nofollow(dirfd, val(rel_obj).as_str())?; let (meta_len, mtime_ms) = stat_regular(fd.0)?;
            let (size, ba_obj) = if head_only != 0 { (meta_len, mk_ba(&[])) } else { read_static_ba(fd.0, meta_len)? };
            Some(mk_prod(usize_to_nat(size), mk_prod(usize_to_nat(mtime_ms), ba_obj)))
        })()))
    };
    qed_server_now_ms() => mk_io_ok(box_u64(SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_millis() as u64)));
    qed_server_sha256_pure(data_obj: *mut LeanObj) => mk_ba(digest::digest(&digest::SHA256, val(data_obj).as_bytes()).as_ref());
    qed_server_hmac_sha256_pure(key_obj: *mut LeanObj, msg_obj: *mut LeanObj) => mk_ba(with_hmac_key(val(key_obj).as_bytes(), |k| hmac::sign(k, val(msg_obj).as_bytes())).as_ref());
    qed_server_const_eq_pure(a_obj: *mut LeanObj, b_obj: *mut LeanObj) -> u8 => u8::from(ct_eq(val(a_obj).as_bytes(), val(b_obj).as_bytes()));
    qed_server_pub_verify(alg: u8, key_obj: *mut LeanObj, msg_obj: *mut LeanObj, sig_obj: *mut LeanObj) => {
        let (key, msg, sig) = (val(key_obj).as_bytes(), val(msg_obj).as_bytes(), val(sig_obj).as_bytes());
        mk_io_bool(match alg { 0 => verify_pub(&RSA_PKCS1_2048_8192_SHA256, key, msg, sig), 1 => verify_pub(&ECDSA_P256_SHA256_FIXED, key, msg, sig), _ => false })
    };
    qed_server_priv_sign(alg: u8, key_obj: *mut LeanObj, msg_obj: *mut LeanObj) => {
        let (der, msg, rng) = (val(key_obj).as_bytes(), val(msg_obj).as_bytes(), SystemRandom::new());
        mk_io_except(match alg {
            0 | 1 => (if alg == 0 { RsaKeyPair::from_pkcs8(der) } else { RsaKeyPair::from_der(der) }).map_err(|_| "failed to parse RSA private key").and_then(|kp| alloc_ba_with(kp.public().modulus_len(), |dst| {
                dst.fill(MaybeUninit::new(0));
                let out = unsafe { std::slice::from_raw_parts_mut(dst.as_mut_ptr() as *mut u8, dst.len()) };
                kp.sign(&RSA_PKCS1_SHA256, &rng, msg, out).map_err(|_| "RSA-SHA256 signing failed")?; Ok(out.len())
            }).map(|(ba, _)| ba)),
            2 => ec_p256_pair(der, &rng, "invalid P-256 PKCS#8 private key").and_then(|kp| kp.sign(&rng, msg).map(|s| mk_ba(s.as_ref())).map_err(|_| "ES256 signing failed")),
            _ => Err("unsupported signing algorithm"),
        }, identity)
    };
    qed_server_ec_p256_keygen() => mk_io_except((|| -> Result<_, &'static str> {
        let rng = SystemRandom::new();
        let doc = EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &rng).map_err(|_| "P-256 keygen failed")?;
        let kp = ec_p256_pair(doc.as_ref(), &rng, "P-256 key parse failed")?; let pb = kp.public_key().as_ref();
        if pb.len() != 65 || pb[0] != 0x04 { return Err("unexpected P-256 public key format"); }
        Ok(mk_prod(mk_ba(doc.as_ref()), mk_prod(mk_ba(&pb[1..33]), mk_ba(&pb[33..65]))))
    })(), identity);
    qed_server_aead_crypt(encrypt: u8, key_obj: *mut LeanObj, aad_obj: *mut LeanObj, data_obj: *mut LeanObj) => {
        let (key, aad, data, min_ov) = (val(key_obj).as_bytes(), val(aad_obj).as_bytes(), val(data_obj).as_bytes(), NONCE_LEN + AES_256_GCM.tag_len());
        mk_io_except(if encrypt != 0 {
            data.len().checked_add(min_ov).ok_or("AEAD plaintext too large").and_then(|total| alloc_ba_with(total, |dst| {
                let (n, t) = aead_seal_parts(key, aad, dst[NONCE_LEN..NONCE_LEN + data.len()].write_copy_of_slice(data))?;
                dst[..NONCE_LEN].write_copy_of_slice(&n); dst[NONCE_LEN + data.len()..].write_copy_of_slice(t.as_ref()); Ok(dst.len())
            }).map(|(ba, _)| ba))
        } else if data.len() < min_ov { Err("AEAD ciphertext too short") } else {
            alloc_ba_with(data.len() - NONCE_LEN, |dst| aead_open_in_place(key, aad, data[..NONCE_LEN].try_into().unwrap(), dst.write_copy_of_slice(&data[NONCE_LEN..]))).map(|(ba, _)| ba)
        }, identity)
    };
    qed_server_file_lock(path_obj: *mut LeanObj, nonblock: u8) => mk_io_except(flock_file(val(path_obj).as_str(), nonblock != 0), |fd| box_u64(fd as u64));
    qed_server_file_unlock(fd: u64) => {
        let raw = fd as libc::c_int;
        unsafe { libc::flock(raw, libc::LOCK_UN); }
        close_fd(raw);
        mk_io_unit()
    };
}

fn flock_file(path: &str, nonblock: bool) -> Result<libc::c_int, String> {
    let cs = CString::new(path).map_err(|_| "invalid lock path".to_owned())?;
    let fd = unsafe { libc::open(cs.as_ptr(), libc::O_CREAT | libc::O_RDWR | libc::O_CLOEXEC, 0o644) };
    if fd < 0 { return Err(format!("open lock failed: {}", std::io::Error::last_os_error())); }
    let op = libc::LOCK_EX | if nonblock { libc::LOCK_NB } else { 0 };
    loop {
        if unsafe { libc::flock(fd, op) } == 0 { return Ok(fd); }
        let e = last_errno();
        if e == libc::EINTR { continue; }
        close_fd(fd);
        return Err(if e == libc::EWOULDBLOCK { "busy".to_owned() } else { format!("flock failed: {}", std::io::Error::from_raw_os_error(e)) });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::TempDir;
    use std::os::fd::AsRawFd;

    fn test_aead_seal(key: &[u8], aad: &[u8], pt: &[u8]) -> Result<Vec<u8>, &'static str> {
        let mut buf = pt.to_vec(); let (n, t) = aead_seal_parts(key, aad, &mut buf)?; Ok([&n[..], &buf, t.as_ref()].concat())
    }
    fn test_aead_open(key: &[u8], aad: &[u8], ct: &[u8]) -> Result<Vec<u8>, &'static str> {
        if ct.len() < NONCE_LEN + AES_256_GCM.tag_len() { return Err("AEAD ciphertext too short"); }
        let mut buf = ct[NONCE_LEN..].to_vec(); let n = aead_open_in_place(key, aad, ct[..NONCE_LEN].try_into().unwrap(), &mut buf)?; buf.truncate(n); Ok(buf)
    }

    #[test]
    fn static_open_beneath_blocks_escape_symlinks_fifo_and_stats_regular() {
        let tmp = TempDir::new("static");
        std::fs::create_dir_all(tmp.0.join("sub")).unwrap(); std::fs::write(tmp.0.join("sub/ok.txt"), b"hello-static").unwrap();
        let _ = std::os::unix::fs::symlink("/etc/passwd", tmp.0.join("sub/link.txt"));
        let fifo = tmp.0.join("sub/pipe.fifo");
        let fifo_c = CString::new(fifo.to_str().unwrap()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(fifo_c.as_ptr(), 0o600) }, 0);
        let dir = std::fs::File::open(&tmp.0).unwrap();
        assert_eq!(stat_regular(open_beneath_nofollow(dir.as_raw_fd(), "sub/ok.txt").unwrap().0).unwrap().0, 12);
        for bad in ["", "/etc/passwd", "../ok.txt", "sub/../../etc/passwd", "sub/../sub/ok.txt", "sub//ok.txt", "sub\\ok.txt", "sub/ok.txt/", "sub", "sub/link.txt", "sub/pipe.fifo"] {
            assert!(open_beneath_nofollow(dir.as_raw_fd(), bad).and_then(|f| stat_regular(f.0)).is_none(), "expected reject for `{bad}`");
        }
    }
    #[test]
    fn shared_key_cache_mru_eviction_and_oversized() {
        let (msg, keys, mut cache) = (b"session-payload-v2", (0u8..6).map(|i| vec![b'k' + i; 32]).collect::<Vec<_>>(), KeyCache::new());
        let (mk, ref_sig) = (|k: &[u8]| Ok::<_, ()>(hmac::Key::new(hmac::HMAC_SHA256, k)), |k: &[u8]| hmac::sign(&hmac::Key::new(hmac::HMAC_SHA256, k), msg));
        for k in &keys[..4] { assert_eq!(hmac::sign(cache.get_or_try_insert(k, mk).unwrap(), msg).as_ref(), ref_sig(k).as_ref()); }
        let _ = cache.get_or_try_insert(&keys[0], mk).unwrap();
        let mru = &cache.slots[cache.order[0] as usize]; assert_eq!((cache.slots.len(), &mru.raw[..mru.len]), (4, &keys[0][..]));
        let _ = cache.get_or_try_insert(&keys[4], mk).unwrap();
        assert!(cache.slots.len() == 4 && !cache.slots.iter().any(|e| &e.raw[..e.len] == &keys[1][..]));
        for k in [keys[0].as_slice(), keys[5].as_slice(), &[0x42u8; 300][..]] { assert!(ct_eq(with_hmac_key(k, |hk| hmac::sign(hk, msg)).as_ref(), ref_sig(k).as_ref())); }
    }
    #[test]
    fn aead_aes256_gcm_roundtrip_cache_and_tamper_rejection() {
        let (key, aad, big_key) = (b"super-secret-notes-key", b"notes.body", [0x5Au8; 300]);
        for k in [key.as_slice(), b"key-2", b"key-3", b"key-4", b"key-5", &big_key] {
            for pt in [&b""[..], b"hello", "unicode \u{1f512} secret".as_bytes(), &[0xABu8; 512][..]] {
                let (c1, c2) = (test_aead_seal(k, aad, pt).unwrap(), test_aead_seal(k, aad, pt).unwrap());
                assert!(c1.len() == pt.len() + 28 && c1 != c2);
                for ct in [&c1, &c2] { assert_eq!(test_aead_open(k, aad, ct).unwrap(), pt); }
                let mut bad = c1.clone(); bad[c1.len() - 1] ^= 0x01;
                for (tk, ta, tc) in [(&b"wrong-key"[..], &aad[..], &c1[..]), (k, b"other.col", &c1), (k, aad, &bad)] { assert!(test_aead_open(tk, ta, tc).is_err()); }
            }
        }
        assert!(test_aead_seal(b"", aad, b"x").is_err() && test_aead_open(key, aad, &[0u8; 27]).is_err());
    }
    #[test]
    fn ct_eq_checks_all_bytes_and_lengths() {
        for (a, b, eq) in [(&b""[..], &b""[..], true), (b"hello-world", b"hello-world", true), (b"hello-world", b"hello-worlD", false), (b"hello", b"hello!", false), (b"a", b"", false)] { assert_eq!(ct_eq(a, b), eq); }
    }
    #[test]
    fn file_lock_blocks_concurrent_acquire_until_closed() {
        let tmp = TempDir::new("lock");
        std::fs::create_dir_all(&tmp.0).unwrap();
        let path = tmp.0.join("build.lock");
        let pstr = path.to_str().unwrap();
        let fd1 = flock_file(pstr, true).unwrap();
        assert_ne!(unsafe { libc::fcntl(fd1, libc::F_GETFD) } & libc::FD_CLOEXEC, 0, "flock fd must be CLOEXEC");
        assert_eq!(flock_file(pstr, true).unwrap_err(), "busy");
        let mut child = std::process::Command::new("sleep").arg("5").spawn().unwrap();
        close_fd(fd1);
        let fd2 = flock_file(pstr, true).expect("lock must be released even while child process is alive");
        close_fd(fd2);
        let _ = child.kill();
        let _ = child.wait();
    }
}

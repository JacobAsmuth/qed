use std::{cell::RefCell, convert::identity, ffi::{c_void, CString}, io::Read, os::fd::{AsRawFd, FromRawFd}, sync::{OnceLock, RwLock}, thread::LocalKey, time::{SystemTime, UNIX_EPOCH}};
use ring::{aead::{Aad, LessSafeKey, Nonce, UnboundKey, AES_256_GCM, NONCE_LEN}, digest, hmac, pbkdf2, rand::{SecureRandom, SystemRandom},
    signature::{EcdsaKeyPair, KeyPair, RsaKeyPair, UnparsedPublicKey, VerificationAlgorithm, ECDSA_P256_SHA256_FIXED, ECDSA_P256_SHA256_FIXED_SIGNING, RSA_PKCS1_2048_8192_SHA256, RSA_PKCS1_SHA256}};

use crate::lean_ffi::*;
use crate::{close_fd, parse_pem_blocks, read_unpoison, write_unpoison};

const MAX_STATIC_FILE_BYTES: u64 = 256 * 1024 * 1024;
const KEY_CACHE_SLOTS: usize = 4;
const KEY_CACHE_MAX_KEY: usize = 256;
const RSA_DER_BUF_CAP: usize = 1120;

struct ExtClassCell(*mut LeanExtClass);
unsafe impl Send for ExtClassCell {}
unsafe impl Sync for ExtClassCell {}
static STATE_BOX_CLASS: OnceLock<ExtClassCell> = OnceLock::new();
static STATIC_DIR_CLASS: OnceLock<ExtClassCell> = OnceLock::new();

extern "C" fn drop_ext<T>(ptr: *mut c_void) { if !ptr.is_null() { unsafe { drop(Box::from_raw(ptr as *mut T)); } } }
extern "C" fn noop_foreach(_: *mut c_void, _: *mut LeanObj) {}
unsafe fn ext_ref<'a, T>(o: *mut LeanObj) -> &'a T { &*(qed_lean_get_ext(o) as *const T) }
unsafe fn alloc_ext_io<T>(cell: &OnceLock<ExtClassCell>, foreach: ForeachProc, val: T) -> *mut LeanObj {
    let cls = cell.get_or_init(|| ExtClassCell(lean_register_external_class(drop_ext::<T>, foreach))).0;
    qed_lean_io_mk_ok(qed_lean_alloc_ext(cls, Box::into_raw(Box::new(val)) as *mut c_void))
}

// ---- Thread-Safe Shared StateBox & Anchored Static File Reader ----

struct StateBoxInner(RwLock<Option<*mut LeanObj>>);
impl Drop for StateBoxInner {
    fn drop(&mut self) { if let Some(o) = self.0.get_mut().unwrap_or_else(|e| e.into_inner()).take() { unsafe { qed_lean_dec(o) }; } }
}
extern "C" fn state_box_foreach(ptr: *mut c_void, f: *mut LeanObj) {
    if let Some(p) = (!ptr.is_null()).then_some(ptr as *const StateBoxInner) {
        if let Ok(g) = unsafe { (*p).0.read() } {
            if let Some(o) = *g { unsafe { qed_lean_inc(f); qed_lean_inc(o); qed_lean_dec(lean_apply_1(f, o)); } }
        }
    }
}

struct StaticDirInner(libc::c_int);
impl Drop for StaticDirInner { fn drop(&mut self) { close_fd(self.0); } }

fn open_beneath_nofollow(dirfd: libc::c_int, rel_path: &str) -> Option<libc::c_int> {
    if dirfd < 0 || rel_path.is_empty() || rel_path.starts_with('/') { return None; }
    #[cfg(target_os = "linux")]
    {
        #[repr(C)] struct OpenHow { flags: u64, mode: u64, resolve: u64 }
        let bytes = rel_path.as_bytes();
        if bytes.contains(&0) { return None; }
        let how = OpenHow { flags: (libc::O_RDONLY | libc::O_CLOEXEC) as u64, mode: 0, resolve: 0x0C };
        let (mut stack, heap) = ([0u8; 512], (bytes.len() >= 512).then(|| CString::new(bytes).ok()).flatten());
        let cptr = if bytes.len() < 512 { stack[..bytes.len()].copy_from_slice(bytes); stack.as_ptr() as *const libc::c_char } else { heap.as_ref()?.as_ptr() };
        let fd = unsafe { libc::syscall(libc::SYS_openat2, dirfd, cptr, &how as *const OpenHow, std::mem::size_of::<OpenHow>()) };
        if fd >= 0 { return Some(fd as libc::c_int); }
        if crate::last_errno() != libc::ENOSYS { return None; }
    }
    let (mut segs, mut cur, mut owned) = (rel_path.split('/').peekable(), dirfd, false);
    while let Some(seg) = segs.next() {
        let Some(cs) = (!seg.is_empty() && seg != "." && seg != "..").then(|| CString::new(seg).ok()).flatten() else {
            if owned { close_fd(cur); } return None;
        };
        let flags = libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC | if segs.peek().is_none() { 0 } else { libc::O_DIRECTORY };
        let next = unsafe { libc::openat(cur, cs.as_ptr(), flags) };
        if owned { close_fd(cur); }
        if next < 0 { return None; }
        (cur, owned) = (next, true);
    }
    Some(cur)
}

unsafe fn read_fd_exact_or_eof(fd: libc::c_int, dst: *mut u8, len: usize) -> Option<usize> {
    let mut filled = 0;
    while filled < len {
        let n = libc::read(fd, dst.add(filled) as *mut c_void, len - filled);
        if n == 0 { break; }
        if n > 0 { filled += n as usize; } else if crate::last_errno() != libc::EINTR { return None; }
    }
    Some(filled)
}

// ---- Shared MRU Key Cache (HMAC-SHA256 & AES-256-GCM), In-Place AEAD, RSA/ECDSA & DER ----

fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && std::hint::black_box(a.iter().zip(b).fold(0u8, |d, (&x, &y)| d | (x ^ y))) == 0
}

struct KeyCacheEntry<V> { len: usize, raw: [u8; KEY_CACHE_MAX_KEY], val: V }
struct KeyCache<V> { slots: Vec<KeyCacheEntry<V>>, order: [u8; KEY_CACHE_SLOTS] }
impl<V> KeyCache<V> {
    const fn new() -> Self { Self { slots: Vec::new(), order: [0, 1, 2, 3] } }
    fn get_or_try_insert<E>(&mut self, kb: &[u8], build: impl FnOnce(&[u8]) -> Result<V, E>) -> Result<&V, E> {
        if let Some(rank) = (0..self.slots.len()).find(|&r| { let s = &self.slots[self.order[r] as usize]; ct_eq(&s.raw[..s.len], kb) }) {
            if rank > 0 { self.order[..=rank].rotate_right(1); }
            return Ok(&self.slots[self.order[0] as usize].val);
        }
        let (val, len) = (build(kb)?, self.slots.len());
        let idx = if len < KEY_CACHE_SLOTS {
            self.slots.push(KeyCacheEntry { len: 0, raw: [0; KEY_CACHE_MAX_KEY], val });
            self.order[..=len].rotate_right(1); self.order[0] = len as u8; len
        } else {
            let v = self.order[KEY_CACHE_SLOTS - 1] as usize; self.slots[v].val = val; self.order.rotate_right(1); v
        };
        let s = &mut self.slots[idx]; s.len = kb.len(); s.raw[..kb.len()].copy_from_slice(kb);
        Ok(&s.val)
    }
    fn with<R, E>(tl: &'static LocalKey<RefCell<Self>>, kb: &[u8], build: impl FnOnce(&[u8]) -> Result<V, E>, f: impl FnOnce(&V) -> Result<R, E>) -> Result<R, E> {
        if kb.len() > KEY_CACHE_MAX_KEY { f(&build(kb)?) } else { tl.with(|c| f(c.borrow_mut().get_or_try_insert(kb, build)?)) }
    }
}
thread_local! {
    static HMAC_KEY_CACHE: RefCell<KeyCache<hmac::Key>> = const { RefCell::new(KeyCache::new()) };
    static AEAD_KEY_CACHE: RefCell<KeyCache<LessSafeKey>> = const { RefCell::new(KeyCache::new()) };
}

fn with_hmac_key<R>(kb: &[u8], f: impl FnOnce(&hmac::Key) -> R) -> R {
    KeyCache::with(&HMAC_KEY_CACHE, kb, |k| Ok::<_, std::convert::Infallible>(hmac::Key::new(hmac::HMAC_SHA256, k)), |k| Ok(f(k))).unwrap_or_else(|e| match e {})
}
fn with_aead_key<R>(key: &[u8], f: impl FnOnce(&LessSafeKey) -> Result<R, &'static str>) -> Result<R, &'static str> {
    if key.is_empty() { return Err("encryption key must not be empty"); }
    KeyCache::with(&AEAD_KEY_CACHE, key, |raw| {
        let mut ctx = digest::Context::new(&digest::SHA256);
        ctx.update(b"qed-aead-aes256gcm-v1:"); ctx.update(raw);
        Ok(LessSafeKey::new(UnboundKey::new(&AES_256_GCM, ctx.finish().as_ref()).map_err(|_| "AEAD key init failed")?))
    }, f)
}
#[inline] unsafe fn ba_mut_ptr(ba: *mut LeanObj) -> *mut u8 { let mut _n = 0; qed_lean_ba_slice(ba, &mut _n) }
unsafe fn aead_seal_to_ptr(key: &[u8], aad: &[u8], pt: &[u8], out_ptr: *mut u8) -> Result<(), &'static str> {
    with_aead_key(key, |lsk| {
        let mut nonce = [0u8; NONCE_LEN];
        SystemRandom::new().fill(&mut nonce).map_err(|_| "CSPRNG failure")?;
        std::ptr::copy_nonoverlapping(nonce.as_ptr(), out_ptr, NONCE_LEN);
        if !pt.is_empty() { std::ptr::copy_nonoverlapping(pt.as_ptr(), out_ptr.add(NONCE_LEN), pt.len()); }
        let pt_buf = if pt.is_empty() { &mut [][..] } else { std::slice::from_raw_parts_mut(out_ptr.add(NONCE_LEN), pt.len()) };
        let tag = lsk.seal_in_place_separate_tag(Nonce::assume_unique_for_key(nonce), Aad::from(aad), pt_buf).map_err(|_| "AEAD encryption failed")?;
        std::ptr::copy_nonoverlapping(tag.as_ref().as_ptr(), out_ptr.add(NONCE_LEN + pt.len()), AES_256_GCM.tag_len());
        Ok(())
    })
}
fn aead_open_in_place(key: &[u8], aad: &[u8], nonce: [u8; NONCE_LEN], buf: &mut [u8]) -> Result<usize, &'static str> {
    with_aead_key(key, |lsk| Ok(lsk.open_in_place(Nonce::assume_unique_for_key(nonce), Aad::from(aad), buf).map_err(|_| "AEAD decryption failed")?.len()))
}
fn ec_p256_pair(pkcs8: &[u8], rng: &SystemRandom, err: &'static str) -> Result<EcdsaKeyPair, &'static str> {
    EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, pkcs8, rng).map_err(|_| err)
}
fn parse_rsa_keypair(pem: &str) -> Option<RsaKeyPair> {
    parse_pem_blocks(pem, "PRIVATE KEY").into_iter().next().and_then(|d| RsaKeyPair::from_pkcs8(&d).ok())
        .or_else(|| parse_pem_blocks(pem, "RSA PRIVATE KEY").into_iter().next().and_then(|d| RsaKeyPair::from_der(&d).ok()))
}
unsafe fn verify_pub<A: VerificationAlgorithm>(alg: &'static A, key: &[u8], msg: *mut LeanObj, sig: *mut LeanObj) -> bool {
    UnparsedPublicKey::new(alg, key).verify(ba_slice(msg), ba_slice(sig)).is_ok()
}
fn der_write_tlv_hdr(out: &mut [u8], pos: &mut usize, tag: u8, len: usize) {
    let h: &[u8] = if len < 0x80 { &[tag, len as u8] } else if len < 0x100 { &[tag, 0x81, len as u8] }
        else { &[tag, 0x82, (len >> 8) as u8, len as u8] };
    out[*pos..*pos + h.len()].copy_from_slice(h);
    *pos += h.len();
}
fn encode_rsa_pub_der<'a>(n: &[u8], e: &[u8], buf: &'a mut [u8; RSA_DER_BUF_CAP]) -> Option<&'a [u8]> {
    if n.is_empty() || e.is_empty() || n.len() > 1024 || e.len() > 64 { return None; }
    let mut pos = 4; // reserve up to 4 bytes for outer SEQUENCE header
    for raw in [n, e] {
        let trimmed = raw.iter().position(|&b| b != 0).map_or(&[0u8][..], |i| &raw[i..]);
        let pad = trimmed[0] & 0x80 != 0;
        der_write_tlv_hdr(buf, &mut pos, 0x02, trimmed.len() + usize::from(pad));
        if pad { buf[pos] = 0; pos += 1; }
        buf[pos..pos + trimmed.len()].copy_from_slice(trimmed);
        pos += trimmed.len();
    }
    let body_len = pos - 4;
    let hdr_len = 2 + usize::from(body_len >= 0x80) + usize::from(body_len >= 0x100);
    let mut start = 4 - hdr_len;
    der_write_tlv_hdr(buf, &mut start, 0x30, body_len);
    Some(&buf[4 - hdr_len..pos])
}

ffi_export! {
    qed_server_state_new(init: *mut LeanObj) => {
        lean_mark_mt(init);
        alloc_ext_io(&STATE_BOX_CLASS, state_box_foreach, StateBoxInner(RwLock::new(Some(init))))
    };
    qed_server_state_read(box_obj: *mut LeanObj, f: *mut LeanObj) => {
        let snap = { let ptr = read_unpoison(&ext_ref::<StateBoxInner>(box_obj).0).expect("StateBox empty"); qed_lean_inc(ptr); ptr };
        qed_lean_io_mk_ok(lean_apply_1(f, snap))
    };
    qed_server_state_modify(box_obj: *mut LeanObj, f: *mut LeanObj) => {
        let mut g = write_unpoison(&ext_ref::<StateBoxInner>(box_obj).0);
        let pair = lean_apply_1(f, g.take().expect("StateBox empty"));
        let (new_st, ret_val) = (qed_lean_ctor_get(pair, 0), qed_lean_ctor_get(pair, 1));
        qed_lean_inc(new_st); qed_lean_inc(ret_val); qed_lean_dec(pair); lean_mark_mt(new_st);
        *g = Some(new_st);
        qed_lean_io_mk_ok(ret_val)
    };
    qed_server_open_static_dir(path_obj: *mut LeanObj) => {
        let fd = CString::new(str_slice(path_obj)).ok().map_or(-1, |cs| libc::open(cs.as_ptr(), libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC));
        alloc_ext_io(&STATIC_DIR_CLASS, noop_foreach, StaticDirInner(fd))
    };
    qed_server_read_static_file(dir_obj: *mut LeanObj, rel_obj: *mut LeanObj, head_only: u8) => {
        let dirfd = ext_ref::<StaticDirInner>(dir_obj).0;
        let res = (|| -> Option<*mut LeanObj> {
            let mut file = std::fs::File::from_raw_fd(open_beneath_nofollow(dirfd, str_slice(rel_obj))?);
            let meta = file.metadata().ok()?;
            if !meta.is_file() || meta.len() > MAX_STATIC_FILE_BYTES { return None; }
            let mtime_ms = meta.modified().ok().and_then(|t| t.duration_since(UNIX_EPOCH).ok()).map_or(0usize, |d| d.as_millis().min(usize::MAX as u128) as usize);
            let meta_len = meta.len() as usize;
            let (size, ba_obj) = if head_only != 0 { (meta_len, mk_ba(&[])) } else {
                let ba = (meta_len > 0).then(|| LeanRef(qed_lean_alloc_ba_uninit(meta_len)));
                let dst_ptr = ba.as_ref().map_or(std::ptr::null_mut(), |b| ba_mut_ptr(b.0));
                let filled = if meta_len > 0 { read_fd_exact_or_eof(file.as_raw_fd(), dst_ptr, meta_len)? } else { 0 };
                let mut extra = [0u8; 64];
                let extra_n = if filled == meta_len { read_fd_exact_or_eof(file.as_raw_fd(), extra.as_mut_ptr(), extra.len())? } else { 0 };
                if extra_n > 0 {
                    let base = filled.checked_add(extra_n)?;
                    if (base as u64) > MAX_STATIC_FILE_BYTES { return None; }
                    let head = if filled == 0 { &[][..] } else { std::slice::from_raw_parts(dst_ptr, filled) };
                    let mut out = [head, &extra[..extra_n]].concat();
                    file.by_ref().take(MAX_STATIC_FILE_BYTES - base as u64 + 1).read_to_end(&mut out).ok()?;
                    if (out.len() as u64) > MAX_STATIC_FILE_BYTES { return None; }
                    (out.len(), mk_ba(&out))
                } else if filled == 0 { (0, mk_ba(&[])) } else {
                    let b = ba.unwrap(); qed_lean_ba_set_size(b.0, filled); (filled, b.into_raw())
                }
            };
            Some(qed_lean_mk_prod(qed_lean_usize_to_nat(size), qed_lean_mk_prod(qed_lean_usize_to_nat(mtime_ms), ba_obj)))
        })();
        qed_lean_io_mk_ok(mk_opt(res))
    };
    qed_server_now_ms() => qed_lean_io_mk_ok(qed_lean_box_u64(SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_millis() as u64)));
    qed_server_random_bytes(num_bytes: u32) => {
        let n = (num_bytes as usize).min(65536);
        let (mut sr, mut hr) = ([0u8; 64], Vec::new());
        let raw: &mut [u8] = if n <= 64 { &mut sr[..n] } else { hr.resize(n, 0); &mut hr };
        if n > 0 && SystemRandom::new().fill(raw).is_err() { return qed_lean_io_mk_err(c"CSPRNG failure".as_ptr()); }
        qed_lean_io_mk_ok(mk_ba(raw))
    };
    qed_server_sha256_pure(data_obj: *mut LeanObj) => mk_ba(digest::digest(&digest::SHA256, ba_slice(data_obj)).as_ref());
    qed_server_hmac_sha256_pure(key_obj: *mut LeanObj, msg_obj: *mut LeanObj) =>
        mk_ba(with_hmac_key(ba_slice(key_obj), |k| hmac::sign(k, ba_slice(msg_obj))).as_ref());
    qed_server_rsa_sha256_sign(pem_obj: *mut LeanObj, msg_obj: *mut LeanObj) => mk_io_except(
        parse_rsa_keypair(str_slice(pem_obj)).ok_or("failed to parse RSA private key PEM").and_then(|kp| {
            let mut sig = vec![0u8; kp.public().modulus_len()];
            kp.sign(&RSA_PKCS1_SHA256, &SystemRandom::new(), ba_slice(msg_obj), &mut sig).map_err(|_| "RSA-SHA256 signing failed")?;
            Ok(sig)
        }), |sig| mk_ba(&sig));
    qed_server_rsa_sha256_verify(pem_obj: *mut LeanObj, msg_obj: *mut LeanObj, sig_obj: *mut LeanObj) =>
        mk_io_bool(parse_rsa_keypair(str_slice(pem_obj)).is_some_and(|kp| verify_pub(&RSA_PKCS1_2048_8192_SHA256, kp.public_key().as_ref(), msg_obj, sig_obj)));
    qed_server_pbkdf2_sha256(password_obj: *mut LeanObj, salt_obj: *mut LeanObj, iterations: u32) => {
        let mut out = [0u8; 32];
        pbkdf2::derive(pbkdf2::PBKDF2_HMAC_SHA256, std::num::NonZeroU32::new(iterations.max(1)).unwrap(), ba_slice(salt_obj), ba_slice(password_obj), &mut out);
        qed_lean_io_mk_ok(mk_ba(&out))
    };
    qed_server_rsa_jwk_verify(n_obj: *mut LeanObj, e_obj: *mut LeanObj, msg_obj: *mut LeanObj, sig_obj: *mut LeanObj) => {
        let mut der_buf = [0u8; RSA_DER_BUF_CAP];
        mk_io_bool(encode_rsa_pub_der(ba_slice(n_obj), ba_slice(e_obj), &mut der_buf).is_some_and(|der| verify_pub(&RSA_PKCS1_2048_8192_SHA256, der, msg_obj, sig_obj)))
    };
    qed_server_ec_p256_jwk_verify(x_obj: *mut LeanObj, y_obj: *mut LeanObj, msg_obj: *mut LeanObj, sig_obj: *mut LeanObj) => {
        let (x, y) = (ba_slice(x_obj), ba_slice(y_obj));
        mk_io_bool(x.len() == 32 && y.len() == 32 && {
            let mut raw = [0u8; 65]; raw[0] = 0x04; raw[1..33].copy_from_slice(x); raw[33..65].copy_from_slice(y);
            verify_pub(&ECDSA_P256_SHA256_FIXED, &raw, msg_obj, sig_obj)
        })
    };
    qed_server_ec_p256_keygen() => mk_io_except((|| -> Result<_, &'static str> {
        let rng = SystemRandom::new();
        let doc = EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &rng).map_err(|_| "P-256 keygen failed")?;
        let kp = ec_p256_pair(doc.as_ref(), &rng, "P-256 key parse failed")?;
        let pb = kp.public_key().as_ref();
        if pb.len() != 65 || pb[0] != 0x04 { return Err("unexpected P-256 public key format"); }
        Ok(qed_lean_mk_prod(mk_ba(doc.as_ref()), qed_lean_mk_prod(mk_ba(&pb[1..33]), mk_ba(&pb[33..65]))))
    })(), identity);
    qed_server_ec_p256_sign(pkcs8_obj: *mut LeanObj, msg_obj: *mut LeanObj) => {
        let rng = SystemRandom::new();
        mk_io_except(ec_p256_pair(ba_slice(pkcs8_obj), &rng, "invalid P-256 PKCS#8 private key")
            .and_then(|kp| kp.sign(&rng, ba_slice(msg_obj)).map_err(|_| "ES256 signing failed")), |sig| mk_ba(sig.as_ref()))
    };
    qed_server_aead_encrypt(key_obj: *mut LeanObj, aad_obj: *mut LeanObj, pt_obj: *mut LeanObj) => {
        let (key, aad, pt) = (ba_slice(key_obj), ba_slice(aad_obj), ba_slice(pt_obj));
        mk_io_except((|| -> Result<*mut LeanObj, &'static str> {
            let total = pt.len().checked_add(NONCE_LEN + AES_256_GCM.tag_len()).ok_or("AEAD plaintext too large")?;
            let ba = LeanRef(qed_lean_alloc_ba_uninit(total));
            aead_seal_to_ptr(key, aad, pt, ba_mut_ptr(ba.0))?;
            qed_lean_ba_set_size(ba.0, total); Ok(ba.into_raw())
        })(), identity)
    };
    qed_server_aead_decrypt(key_obj: *mut LeanObj, aad_obj: *mut LeanObj, ct_obj: *mut LeanObj) => {
        let (key, aad, ct) = (ba_slice(key_obj), ba_slice(aad_obj), ba_slice(ct_obj));
        mk_io_except((|| -> Result<*mut LeanObj, &'static str> {
            if ct.len() < NONCE_LEN + AES_256_GCM.tag_len() { return Err("AEAD ciphertext too short"); }
            let body_len = ct.len() - NONCE_LEN;
            let ba = LeanRef(qed_lean_alloc_ba_uninit(body_len));
            let ptr = ba_mut_ptr(ba.0);
            std::ptr::copy_nonoverlapping(ct.as_ptr().add(NONCE_LEN), ptr, body_len);
            let pt_len = aead_open_in_place(key, aad, ct[..NONCE_LEN].try_into().unwrap(), std::slice::from_raw_parts_mut(ptr, body_len))?;
            if pt_len == 0 { Ok(mk_ba(&[])) } else { qed_lean_ba_set_size(ba.0, pt_len); Ok(ba.into_raw()) }
        })(), identity)
    };
}

#[no_mangle] pub unsafe extern "C" fn qed_server_const_eq_pure(a_obj: *mut LeanObj, b_obj: *mut LeanObj) -> u8 {
    u8::from(ct_eq(ba_slice(a_obj), ba_slice(b_obj)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_aead_seal(key: &[u8], aad: &[u8], pt: &[u8]) -> Result<Vec<u8>, &'static str> {
        let total = NONCE_LEN + pt.len() + AES_256_GCM.tag_len();
        let mut out = Vec::with_capacity(total);
        unsafe { aead_seal_to_ptr(key, aad, pt, out.as_mut_ptr())?; out.set_len(total); } Ok(out)
    }
    fn test_aead_open(key: &[u8], aad: &[u8], ct: &[u8]) -> Result<Vec<u8>, &'static str> {
        if ct.len() < NONCE_LEN + AES_256_GCM.tag_len() { return Err("AEAD ciphertext too short"); }
        let mut buf = ct[NONCE_LEN..].to_vec();
        let n = aead_open_in_place(key, aad, ct[..NONCE_LEN].try_into().unwrap(), &mut buf)?;
        buf.truncate(n); Ok(buf)
    }

    #[test]
    fn encode_rsa_pub_der_edge_cases() {
        let mut buf = [0u8; RSA_DER_BUF_CAP];
        for (n, e) in [(&[][..], &[1u8][..]), (&[1], &[]), (&[1; 1025], &[1]), (&[1], &[1; 65])] { assert!(encode_rsa_pub_der(n, e, &mut buf).is_none()); }
        for (n, e, pfx, len) in [
            (&[0, 0, 0x80, 0x01][..], &[0, 0][..], &[0x30, 0x08, 0x02, 0x03, 0x00, 0x80, 0x01, 0x02, 0x01, 0x00][..], 10),
            (&[0x80u8; 128][..], &[0x01, 0x00, 0x01][..], &[0x30, 0x81, 0x89, 0x02, 0x81, 0x81, 0x00][..], 140),
            (&[0xFFu8; 1024][..], &[0xFFu8; 64][..], &[0x30, 0x82, 0x04, 0x48, 0x02, 0x82, 0x04, 0x01][..], 1100),
        ] { let d = encode_rsa_pub_der(n, e, &mut buf).unwrap(); assert_eq!((&d[..pfx.len()], d.len()), (pfx, len)); }
    }

    #[test]
    fn shared_key_cache_mru_eviction_and_oversized() {
        let (msg, keys, mut cache) = (b"session-payload-v2", (0u8..6).map(|i| vec![b'k' + i; 32]).collect::<Vec<_>>(), KeyCache::new());
        let mk = |k: &[u8]| Ok::<_, ()>(hmac::Key::new(hmac::HMAC_SHA256, k));
        let ref_sig = |k: &[u8]| hmac::sign(&hmac::Key::new(hmac::HMAC_SHA256, k), msg);
        for k in &keys[..4] { assert_eq!(hmac::sign(cache.get_or_try_insert(k, mk).unwrap(), msg).as_ref(), ref_sig(k).as_ref()); }
        let _ = cache.get_or_try_insert(&keys[0], mk).unwrap();
        let mru = &cache.slots[cache.order[0] as usize];
        assert_eq!((cache.slots.len(), &mru.raw[..mru.len]), (4, &keys[0][..]));
        let _ = cache.get_or_try_insert(&keys[4], mk).unwrap();
        assert!(cache.slots.len() == 4 && !cache.slots.iter().any(|e| &e.raw[..e.len] == &keys[1][..]));
        for k in [keys[0].as_slice(), keys[5].as_slice(), &[0x42u8; 300][..]] {
            let tag = with_hmac_key(k, |hk| hmac::sign(hk, msg));
            assert!(ct_eq(tag.as_ref(), ref_sig(k).as_ref()));
        }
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
                for (tk, ta, tc) in [(&b"wrong-key"[..], &aad[..], &c1[..]), (k, b"other.col", &c1), (k, aad, &bad)] {
                    assert!(test_aead_open(tk, ta, tc).is_err());
                }
            }
        }
        assert!(test_aead_seal(b"", aad, b"x").is_err() && test_aead_open(key, aad, &[0u8; 27]).is_err());
    }

    #[test]
    fn ct_eq_checks_all_bytes_and_lengths() {
        for (a, b, eq) in [(&b""[..], &b""[..], true), (b"hello-world", b"hello-world", true), (b"hello-world", b"hello-worlD", false), (b"hello", b"hello!", false), (b"a", b"", false)] {
            assert_eq!(ct_eq(a, b), eq);
        }
    }
}

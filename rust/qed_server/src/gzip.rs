use std::cell::RefCell;
use crate::lean_ffi::*;

const WINDOW: usize = 32768;
const MAX_MATCH: usize = 258;
const SMALL_FAST_MAX: usize = 8192;

const CRC32_T: [[u32; 256]; 8] = {
    let (mut t, mut i, mut s) = ([[0u32; 256]; 8], 0, 1);
    while i < 256 { let (mut c, mut k) = (i as u32, 0); while k < 8 { c = (c >> 1) ^ (0xEDB8_8320 & (c & 1).wrapping_neg()); k += 1; } t[0][i] = c; i += 1; }
    while s < 8 { let mut j = 0; while j < 256 { let p = t[s - 1][j]; t[s][j] = (p >> 8) ^ t[0][(p & 0xFF) as usize]; j += 1; } s += 1; }
    t
};
const fn gf2_vec(mat: &[u32; 32], mut v: u32) -> u32 { let (mut s, mut i) = (0u32, 0); while v != 0 { if (v & 1) != 0 { s ^= mat[i]; } v >>= 1; i += 1; } s }
const fn gf2_sq(mat: &[u32; 32]) -> [u32; 32] { let (mut sq, mut i) = ([0u32; 32], 0); while i < 32 { sq[i] = gf2_vec(mat, mat[i]); i += 1; } sq }
const CRC_S256: [u32; 32] = { let (mut m, mut i, mut k) = ([0u32; 32], 1, 0); m[0] = 0xEDB8_8320; while i < 32 { m[i] = 1u32 << (i - 1); i += 1; } while k < 11 { m = gf2_sq(&m); k += 1; } m };
const CRC_S1024: [u32; 32] = { let m = gf2_sq(&CRC_S256); gf2_sq(&m) };

const LITLEN_LUT: [(u32, u32); 286] = {
    let (mut lut, mut sym) = ([(0u32, 0u32); 286], 0usize);
    while sym < 286 { let s = sym as u32; let (c, b) = if sym <= 143 { (0x30 + s, 8) } else if sym <= 255 { (0x190 + s - 144, 9) } else if sym <= 279 { (s - 256, 7) } else { (0xC0 + s - 280, 8) }; lut[sym] = (c.reverse_bits() >> (32 - b), b); sym += 1; }
    lut
};
const LEN_LUT: [(u32, u32); 259] = {
    let (mut lut, mut idx, mut base) = ([(0u32, 0u32); 259], 0usize, 3usize);
    while idx < 28 { let extra = if idx < 8 { 0u32 } else { ((idx - 4) / 4) as u32 }; let ((hc, hb), span, mut off) = (LITLEN_LUT[257 + idx], 1usize << extra, 0usize); while off < span { lut[base + off] = (hc | ((off as u32) << hb), hb + extra); off += 1; } base += span; idx += 1; }
    lut[258] = LITLEN_LUT[285]; lut
};
const DIST_INFO: [(u32, u32, u32); 30] = {
    let (mut info, mut i, mut base) = ([(0u32, 0u32, 0u32); 30], 0usize, 1u32);
    while i < 30 { let extra = if i < 4 { 0u32 } else { ((i - 2) / 2) as u32 }; info[i] = (base, (((i as u8).reverse_bits() >> 3) & 0x1F) as u32, extra); base += 1u32 << extra; i += 1; }
    info
};
const DIST_CODE_LUT: [u8; 512] = {
    let (mut lut, mut i, mut d, mut hi) = ([0u8; 512], 0usize, 0usize, 2usize);
    while d < 256 { while i + 1 < 16 && DIST_INFO[i + 1].0 <= (d + 1) as u32 { i += 1; } lut[d] = i as u8; d += 1; }
    i = 16; while hi < 256 { while i + 1 < 30 && DIST_INFO[i + 1].0 <= ((hi << 7) + 1) as u32 { i += 1; } lut[256 + hi] = i as u8; hi += 1; }
    lut
};

#[inline(always)] fn crc_step8(crc: u32, c: &[u8]) -> u32 {
    let lo = (u32::from_le_bytes(c[..4].try_into().unwrap()) ^ crc).to_le_bytes();
    CRC32_T[7][lo[0] as usize] ^ CRC32_T[6][lo[1] as usize] ^ CRC32_T[5][lo[2] as usize] ^ CRC32_T[4][lo[3] as usize]
        ^ CRC32_T[3][c[4] as usize] ^ CRC32_T[2][c[5] as usize] ^ CRC32_T[1][c[6] as usize] ^ CRC32_T[0][c[7] as usize]
}
fn crc32(mut data: &[u8]) -> u32 {
    let mut crc = !0u32;
    while data.len() >= 4096 {
        let (mut c0, mut c1, mut c2, mut c3) = (crc, 0, 0, 0);
        for i in (0..1024).step_by(8) { c0 = crc_step8(c0, &data[i..i + 8]); c1 = crc_step8(c1, &data[1024 + i..1032 + i]); c2 = crc_step8(c2, &data[2048 + i..2056 + i]); c3 = crc_step8(c3, &data[3072 + i..3080 + i]); }
        crc = gf2_vec(&CRC_S1024, gf2_vec(&CRC_S1024, gf2_vec(&CRC_S1024, c0) ^ c1) ^ c2) ^ c3; data = &data[4096..];
    }
    while data.len() >= 512 {
        let (mut c0, mut c1) = (crc, 0);
        for i in (0..256).step_by(8) { c0 = crc_step8(c0, &data[i..i + 8]); c1 = crc_step8(c1, &data[256 + i..264 + i]); }
        crc = gf2_vec(&CRC_S256, c0) ^ c1; data = &data[512..];
    }
    let mut chunks = data.chunks_exact(8);
    for c in &mut chunks { crc = crc_step8(crc, c); }
    for &b in chunks.remainder() { crc = (crc >> 8) ^ CRC32_T[0][(crc as u8 ^ b) as usize]; }
    !crc
}

struct BitWriter<'a> { out: &'a mut [u8], pos: usize, buf: u64, cnt: u32 }
impl<'a> BitWriter<'a> {
    #[inline(always)] fn write_bits(&mut self, val: u64, n: u32) {
        self.buf |= val << self.cnt; self.cnt += n;
        if self.cnt >= 32 { self.out[self.pos..self.pos + 4].copy_from_slice(&(self.buf as u32).to_le_bytes()); self.pos += 4; self.buf >>= 32; self.cnt -= 32; }
    }
    #[inline(always)] fn write_lit(&mut self, b: u8) { let (c, n) = LITLEN_LUT[b as usize]; self.write_bits(c as u64, n); }
    #[inline(always)] fn write_match(&mut self, len: usize, dist: usize) {
        let ((lcode, lbits), d) = (LEN_LUT[len], dist - 1);
        let (dbase, rev5, dbits) = DIST_INFO[DIST_CODE_LUT[if d < 256 { d } else { 256 + (d >> 7) }] as usize];
        self.write_bits((lcode as u64) | (((rev5 as u64) | (((dist as u64) - (dbase as u64)) << 5)) << lbits), lbits + 5 + dbits);
    }
    fn finish(mut self) -> usize { while self.cnt > 0 { self.out[self.pos] = self.buf as u8; self.pos += 1; self.buf >>= 8; self.cnt = self.cnt.saturating_sub(8); } self.pos }
}

#[inline(always)] fn load4(data: &[u8], pos: usize) -> u32 { u32::from_le_bytes(data[pos..pos + 4].try_into().unwrap()) }
#[inline(always)] fn load3(data: &[u8], pos: usize) -> u32 { if pos + 4 <= data.len() { load4(data, pos) & 0x00FF_FFFF } else { (data[pos] as u32) | ((data[pos + 1] as u32) << 8) | ((data[pos + 2] as u32) << 16) } }
#[inline(always)] fn hash3(v: u32) -> usize { (v.wrapping_mul(0x1E35_A7BD) >> 17) as usize }
#[inline(always)] fn match_len(a: &[u8], b: &[u8], mut l: usize) -> usize {
    let max_l = a.len().min(b.len());
    while l + 8 <= max_l { let d = u64::from_le_bytes(a[l..l + 8].try_into().unwrap()) ^ u64::from_le_bytes(b[l..l + 8].try_into().unwrap()); if d != 0 { return l + (d.trailing_zeros() >> 3) as usize; } l += 8; }
    while l < max_l && a[l] == b[l] { l += 1; } l
}

struct GzipScratch { head: Box<[u32; WINDOW]>, prev: Option<Box<[u32; WINDOW]>>, out: Vec<u8>, base: u32 }
impl GzipScratch {
    fn new() -> Box<Self> { Box::new(Self { head: vec![0u32; WINDOW].into_boxed_slice().try_into().unwrap(), prev: None, out: Vec::new(), base: 1 }) }
    /// Zero-dependency RFC 1952 gzip encoder using RFC 1951 LZ77 + fixed Huffman DEFLATE.
    fn compress_into(&mut self, input: &[u8]) -> usize {
        const MAX_EPOCH_INPUT: usize = (u32::MAX / 2) as usize;
        let (n, prev_base) = (input.len(), self.base);
        let (base, after_base) = (n < MAX_EPOCH_INPUT).then(|| prev_base.checked_add((n as u32).saturating_add(1))).flatten()
            .map_or_else(|| { self.head.fill(0); if let Some(p) = &mut self.prev { p.fill(0); } (1u32, if n >= MAX_EPOCH_INPUT { u32::MAX } else { 2 + n as u32 }) }, |nb| (prev_base, nb));
        self.base = after_base;
        let want_cap = n + (n >> 3) + 64;
        if self.out.len() < want_cap { self.out.resize(want_cap, 0); }
        self.out[..10].copy_from_slice(&[0x1f, 0x8b, 0x08, 0x00, 0, 0, 0, 0, 0x00, 0xff]);
        let mut bw = BitWriter { out: &mut self.out, pos: 10, buf: 0b011, cnt: 3 };
        if n <= SMALL_FAST_MAX {
            let (head, limit, mut i) = (&mut self.head[..4096], n.saturating_sub(4), 0usize);
            while i < limit {
                let v = load4(input, i); let h = (v.wrapping_mul(0x1E35_A7BD) >> 20) as usize;
                let cand = head[h]; head[h] = base + i as u32;
                if cand >= base { let c = (cand - base) as usize; if c < i && load4(input, c) == v { let max_l = (n - i).min(MAX_MATCH); let l = match_len(&input[c..c + max_l], &input[i..i + max_l], 4); bw.write_match(l, i - c); i += l; continue; } }
                bw.write_lit(input[i]); i += 1;
            }
            while i < n { bw.write_lit(input[i]); i += 1; }
        } else {
            let prev = self.prev.get_or_insert_with(|| vec![0u32; WINDOW].into_boxed_slice().try_into().unwrap());
            let (head, hash_limit, mut i) = (&mut *self.head, n.min((u32::MAX - 1) as usize).saturating_sub(2), 0usize);
            while i < n {
                let (mut best_len, mut best_dist) = (2usize, 0usize);
                if i < hash_limit {
                    let (cur3, max_l, min_cand) = (load3(input, i), (n - i).min(MAX_MATCH), base + i.saturating_sub(WINDOW) as u32);
                    let (h, nice_l, cur_slice) = (hash3(cur3), 64usize.min(max_l), &input[i..i + max_l]);
                    let (mut cur_end, mut cand, mut steps) = (cur_slice[2], head[h], 0usize);
                    while cand >= min_cand && steps < 16 {
                        let c = (cand - base) as usize; if c >= i { break; }
                        let cand_slice = &input[c..c + max_l];
                        if cand_slice[best_len] == cur_end && (load4(input, c) & 0x00FF_FFFF) == cur3 {
                            let l = match_len(cand_slice, cur_slice, 3);
                            if l > best_len { (best_len, best_dist) = (l, i - c); if l >= nice_l { break; } cur_end = cur_slice[l]; }
                        }
                        let next = prev[c & (WINDOW - 1)]; if next >= cand { break; } cand = next; steps += 1;
                    }
                    prev[i & (WINDOW - 1)] = head[h]; head[h] = base + i as u32;
                }
                if best_len >= 3 {
                    bw.write_match(best_len, best_dist);
                    let ins_end = (i + best_len).min(hash_limit);
                    for j in (if best_len <= 32 { i + 1 } else { ins_end.saturating_sub(2).max(i + 1) })..ins_end { let hj = hash3(load3(input, j)); prev[j & (WINDOW - 1)] = head[hj]; head[hj] = base + j as u32; }
                    i += best_len;
                } else { bw.write_lit(input[i]); i += 1; }
            }
        }
        let (ec, eb) = LITLEN_LUT[256]; bw.write_bits(ec as u64, eb);
        let pos = bw.finish();
        self.out[pos..pos + 4].copy_from_slice(&crc32(input).to_le_bytes()); self.out[pos + 4..pos + 8].copy_from_slice(&(n as u32).to_le_bytes()); pos + 8
    }
}

thread_local! { static SCRATCH: RefCell<Option<Box<GzipScratch>>> = const { RefCell::new(None) }; }
fn gzip_compress<R>(input: &[u8], f: impl FnOnce(&[u8]) -> R) -> R {
    SCRATCH.with(|cell| { let mut slot = cell.borrow_mut(); let sc = slot.get_or_insert_with(GzipScratch::new); let len = sc.compress_into(input); let res = f(&sc.out[..len]); if sc.out.capacity() > 131_072 { sc.out = Vec::new(); } res })
}

ffi_export! { qed_server_gzip_compress(data_obj: *mut LeanObj) => mk_io_ok(gzip_compress(val(data_obj).as_bytes(), mk_ba)); }

#[cfg(test)]
mod tests {
    use super::*;
    use std::{io::Write, process::{Command, Stdio}};

    fn gunzip(gz: &[u8]) -> Vec<u8> {
        let mut child = Command::new("gzip").arg("-dc").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("spawn gzip -dc");
        let (mut stdin, payload) = (child.stdin.take().unwrap(), gz.to_vec());
        let w = std::thread::spawn(move || { let _ = stdin.write_all(&payload); });
        let out = child.wait_with_output().expect("wait gzip -dc"); w.join().unwrap();
        assert!(out.status.success(), "gzip -dc failed: {}", String::from_utf8_lossy(&out.stderr)); out.stdout
    }
    fn mk_repetitive_40k(rows: u32, m: u32) -> Vec<u8> { (0..rows).flat_map(|i| format!("<div class=\"row\" data-id=\"{i}\">item-{}-payload</div>\n", i % m).into_bytes()).collect() }

    #[test]
    fn crc32_vectors_and_alignments() {
        let crc_ref = |d: &[u8]| !d.iter().fold(!0u32, |mut c, &b| { c ^= b as u32; for _ in 0..8 { c = (c >> 1) ^ (0xEDB8_8320 & (c & 1).wrapping_neg()); } c });
        assert_eq!((crc32(b""), crc32(b"123456789")), (0, 0xCBF4_3926));
        let buf: Vec<u8> = (0..9000usize).map(|i| (i.wrapping_mul(37).wrapping_add(13)) as u8).collect();
        for s in 0..8 { for l in (0..=33).chain([511, 512, 513, 1024, 4095, 4096, 4097, 8192, 8703]) { assert_eq!(crc32(&buf[s..s + l]), crc_ref(&buf[s..s + l]), "s={s}, l={l}"); } }
    }
    #[test]
    fn gzip_roundtrip_table() {
        let mut rng = 0x9E37_79B9_7F4A_7C15u64;
        let rnd16k: Vec<u8> = (0..16384).map(|_| { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; (rng >> 24) as u8 }).collect();
        let json: Vec<u8> = format!("{{\"items\":[{}]}}", (0..400).map(|i| format!("{{\"id\":{i},\"title\":\"Book #{}\",\"stock\":{},\"active\":true}}", i % 29, i % 100)).collect::<Vec<_>>().join(",")).into_bytes();
        for (name, input, max_ratio_pct) in [
            ("empty", Vec::new(), 1000), ("1B", vec![b'z'], 5000), ("3B", b"abc".to_vec(), 2000), ("258B_max_match", vec![b'A'; 258], 20),
            ("2KiB_html_fast", mk_repetitive_40k(40, 17), 30), ("40KiB_html", mk_repetitive_40k(700, 53), 25),
            ("24KiB_json", json, 30), ("16KiB_random", rnd16k, 120), ("8KiB_repetitive", b"hello-qed-gzip-runtime!".repeat(360), 10),
        ] {
            let gz = gzip_compress(&input, |b| b.to_vec());
            assert_eq!(gunzip(&gz), input, "case `{name}` roundtrip");
            if !input.is_empty() { assert!(gz.len() * 100 <= input.len() * max_ratio_pct, "case `{name}` ratio {}B / {}B", gz.len(), input.len()); }
        }
    }
    #[test]
    fn gzip_base_epoch_wrap_equivalence() {
        let (payload, mut fresh, mut dirty) = (mk_repetitive_40k(750, 41), GzipScratch::new(), GzipScratch::new());
        let fl = fresh.compress_into(&payload); let _ = dirty.compress_into(&b"seed-different-data-for-hash-tables-1234567890".repeat(900));
        dirty.base = u32::MAX - 10; let dl = dirty.compress_into(&payload);
        assert_eq!(&dirty.out[..dl], &fresh.out[..fl], "epoch wrap must match fresh scratch byte-for-byte");
        let small = b"{\"status\":\"ok\",\"items\":[1,2,3,4,5,1,2,3,4,5]}";
        let fl = fresh.compress_into(small); dirty.base = u32::MAX - (small.len() as u32 + 1); let dl = dirty.compress_into(small);
        assert_eq!((&dirty.out[..dl], dirty.base), (&fresh.out[..fl], u32::MAX));
        let dl2 = dirty.compress_into(small); assert_eq!(&dirty.out[..dl2], &fresh.out[..fl]);
    }
}

use std::{ffi::c_void, marker::PhantomData, mem::MaybeUninit, slice};

#[repr(C)] pub struct LeanObj([u8; 0]);
#[repr(C)] pub struct LeanExtClass([u8; 0]);
pub type ForeachProc = extern "C" fn(*mut c_void, *mut LeanObj);

extern "C" {
    pub fn qed_lean_io_mk_ok(v: *mut LeanObj) -> *mut LeanObj;
    pub fn qed_lean_io_mk_err(msg: *const libc::c_char) -> *mut LeanObj;
    fn qed_lean_io_ok_val(r: *mut LeanObj) -> *mut LeanObj;
    pub fn qed_lean_mk_ctor_1(tag: libc::c_uint, a: *mut LeanObj) -> *mut LeanObj;
    pub fn qed_lean_mk_prod(a: *mut LeanObj, b: *mut LeanObj) -> *mut LeanObj;
    pub fn qed_lean_mk_ba(data: *const u8, len: usize) -> *mut LeanObj;
    pub fn qed_lean_alloc_ba_uninit(cap: usize) -> *mut LeanObj;
    pub fn qed_lean_ba_slice(ba: *mut LeanObj, len: *mut usize) -> *mut u8;
    pub fn qed_lean_ba_set_size(ba: *mut LeanObj, sz: usize);
    fn qed_lean_mk_str_bytes(data: *const u8, len: usize) -> *mut LeanObj;
    fn qed_lean_str_slice(s: *mut LeanObj, len: *mut usize) -> *const u8;
    pub fn qed_lean_array_with_cap(cap: usize) -> *mut LeanObj;
    pub fn qed_lean_array_size(arr: *mut LeanObj) -> usize;
    pub fn qed_lean_array_get_core(arr: *mut LeanObj, i: usize) -> *mut LeanObj;
    pub fn qed_lean_ctor_get(o: *mut LeanObj, i: libc::c_uint) -> *mut LeanObj;
    pub fn qed_lean_obj_tag(o: *mut LeanObj) -> libc::c_uint;
    pub fn qed_lean_usize_to_nat(n: usize) -> *mut LeanObj;
    pub fn qed_lean_usize_of_nat(o: *mut LeanObj) -> usize;
    pub fn qed_lean_box_u32(n: u32) -> *mut LeanObj;
    pub fn qed_lean_box_u64(n: u64) -> *mut LeanObj;
    pub fn qed_lean_inc(o: *mut LeanObj);
    pub fn qed_lean_dec(o: *mut LeanObj);
    pub fn qed_lean_alloc_ext(cls: *mut LeanExtClass, data: *mut c_void) -> *mut LeanObj;
    pub fn qed_lean_get_ext(o: *mut LeanObj) -> *mut c_void;
    pub fn lean_array_push(arr: *mut LeanObj, v: *mut LeanObj) -> *mut LeanObj;
    pub fn lean_mark_mt(o: *mut LeanObj);
    pub fn lean_mark_persistent(o: *mut LeanObj);
    pub fn lean_apply_1(f: *mut LeanObj, a: *mut LeanObj) -> *mut LeanObj;
    pub fn lean_apply_4(f: *mut LeanObj, a: *mut LeanObj, b: *mut LeanObj, c: *mut LeanObj, d: *mut LeanObj) -> *mut LeanObj;
    pub fn lean_apply_5(f: *mut LeanObj, a: *mut LeanObj, b: *mut LeanObj, c: *mut LeanObj, d: *mut LeanObj, e: *mut LeanObj) -> *mut LeanObj;
    pub fn lean_apply_6(f: *mut LeanObj, a: *mut LeanObj, b: *mut LeanObj, c: *mut LeanObj, d: *mut LeanObj, e: *mut LeanObj, g: *mut LeanObj) -> *mut LeanObj;
    pub fn lean_register_external_class(fin: extern "C" fn(*mut c_void), fe: ForeachProc) -> *mut LeanExtClass;
    pub fn lean_initialize_thread();
    pub fn lean_finalize_thread();
}

#[inline] pub fn qed_lean_box(n: usize) -> *mut LeanObj { ((n << 1) | 1) as *mut LeanObj }
#[inline] pub fn qed_lean_unbox(o: *mut LeanObj) -> usize { (o as usize) >> 1 }
#[inline] pub unsafe fn ba_slice<'a>(ba: *mut LeanObj) -> &'a [u8] { let mut n = 0; let p = qed_lean_ba_slice(ba, &mut n); if n == 0 { &[] } else { slice::from_raw_parts(p, n) } }
#[inline] pub unsafe fn str_slice<'a>(s: *mut LeanObj) -> &'a str { let mut n = 0; let p = qed_lean_str_slice(s, &mut n); if n == 0 { "" } else { std::str::from_utf8_unchecked(slice::from_raw_parts(p, n)) } }
#[inline] pub fn mk_ba(data: &[u8]) -> *mut LeanObj { unsafe { qed_lean_mk_ba(data.as_ptr(), data.len()) } }
#[inline] pub fn mk_str(s: &str) -> *mut LeanObj { unsafe { qed_lean_mk_str_bytes(s.as_ptr(), s.len()) } }
#[inline] pub unsafe fn mk_opt(v: Option<*mut LeanObj>) -> *mut LeanObj { v.map_or_else(|| qed_lean_box(0), |o| qed_lean_mk_ctor_1(1, o)) }
#[inline] pub fn mk_io_unit() -> *mut LeanObj { unsafe { qed_lean_io_mk_ok(qed_lean_box(0)) } }
#[inline] pub fn mk_io_bool(b: bool) -> *mut LeanObj { unsafe { qed_lean_io_mk_ok(qed_lean_box(b as usize)) } }
#[inline] pub unsafe fn mk_io_except<T, E: AsRef<str>>(res: Result<T, E>, f: impl FnOnce(T) -> *mut LeanObj) -> *mut LeanObj {
    qed_lean_io_mk_ok(match res { Ok(v) => qed_lean_mk_ctor_1(1, f(v)), Err(e) => qed_lean_mk_ctor_1(0, mk_str(e.as_ref())) })
}
#[inline] pub unsafe fn mk_io_except_unit<E: AsRef<str>>(res: Result<(), E>) -> *mut LeanObj { mk_io_except(res, |()| qed_lean_box(0)) }
#[inline] pub fn with_lean_thread(f: impl FnOnce()) { unsafe { lean_initialize_thread() }; f(); unsafe { lean_finalize_thread() }; }

#[inline] pub fn alloc_ba_with<E>(cap: usize, fill: impl FnOnce(&mut [MaybeUninit<u8>]) -> Result<usize, E>) -> Result<*mut LeanObj, E> {
    if cap == 0 { return fill(&mut []).map(|_| mk_ba(&[])); }
    let (ba, mut _n) = (LeanRef(unsafe { qed_lean_alloc_ba_uninit(cap) }), 0);
    let buf = unsafe { slice::from_raw_parts_mut(qed_lean_ba_slice(ba.0, &mut _n) as *mut MaybeUninit<u8>, cap) };
    let len = fill(buf)?.min(cap);
    if len == 0 { Ok(mk_ba(&[])) } else { unsafe { qed_lean_ba_set_size(ba.0, len) }; Ok(ba.into_raw()) }
}

#[derive(Copy, Clone)]
pub struct LeanVal<'a>(*mut LeanObj, PhantomData<&'a ()>);
impl<'a> LeanVal<'a> {
    #[inline] pub fn tag(self) -> u32 { unsafe { qed_lean_obj_tag(self.0) } }
    #[inline] pub fn field(self, i: u32) -> Self { Self(unsafe { qed_lean_ctor_get(self.0, i) }, PhantomData) }
    #[inline] pub fn as_usize(self) -> usize { unsafe { qed_lean_usize_of_nat(self.0) } }
    #[inline] pub fn as_bytes(self) -> &'a [u8] { unsafe { ba_slice(self.0) } }
    #[inline] pub fn as_str(self) -> &'a str { unsafe { str_slice(self.0) } }
    #[inline] pub fn arr_len(self) -> usize { unsafe { qed_lean_array_size(self.0) } }
    #[inline] pub fn arr_get(self, i: usize) -> Self { Self(unsafe { qed_lean_array_get_core(self.0, i) }, PhantomData) }
    #[inline] pub fn clone_st(self) -> LeanRef { unsafe { qed_lean_inc(self.0) }; LeanRef(self.0) }
    #[inline] pub fn clone_mt(self) -> LeanRef { unsafe { LeanRef::clone_mt(self.0) } }
}

#[inline] pub unsafe fn with_io_ok<R>(res: *mut LeanObj, f: impl FnOnce(LeanVal<'_>) -> R) -> Option<R> {
    let val = qed_lean_io_ok_val(res); let out = (!val.is_null()).then(|| f(LeanVal(val, PhantomData))); qed_lean_dec(res); out
}

pub struct LeanRef(pub *mut LeanObj);
unsafe impl Send for LeanRef {}
unsafe impl Sync for LeanRef {}
impl LeanRef {
    #[inline] pub fn from_ba(data: &[u8]) -> Self { Self(mk_ba(data)) }
    #[inline] pub fn from_ba_mt(data: &[u8]) -> Self { let r = Self::from_ba(data); if !data.is_empty() { r.mark_mt(); } r }
    #[inline] pub fn from_str_mt(s: &str) -> Self { let r = Self(mk_str(s)); if !s.is_empty() { r.mark_mt(); } r }
    #[inline] pub fn from_usize(n: usize) -> Self { Self(unsafe { qed_lean_usize_to_nat(n) }) }
    #[inline] pub fn mk_prod(a: Self, b: Self) -> Self { Self(unsafe { qed_lean_mk_prod(a.into_raw(), b.into_raw()) }) }
    #[inline] pub fn mk_array<I: ExactSizeIterator<Item = Self>>(it: I) -> Self {
        let init = unsafe { qed_lean_array_with_cap(it.len()) }; Self(it.fold(init, |a, v| unsafe { lean_array_push(a, v.into_raw()) }))
    }
    #[inline] pub fn mark_mt(&self) { unsafe { lean_mark_mt(self.0) }; }
    #[inline] pub unsafe fn new_persistent(ptr: *mut LeanObj) -> Self { lean_mark_persistent(ptr); Self(ptr) }
    #[inline] pub unsafe fn clone_mt(ptr: *mut LeanObj) -> Self { qed_lean_inc(ptr); lean_mark_mt(ptr); Self(ptr) }
    #[inline] pub fn clone_ptr(&self) -> *mut LeanObj { unsafe { qed_lean_inc(self.0) }; self.0 }
    #[inline] pub fn into_raw(mut self) -> *mut LeanObj { std::mem::replace(&mut self.0, std::ptr::null_mut()) }
    #[inline] pub fn as_bytes(&self) -> &[u8] { unsafe { ba_slice(self.0) } }
    #[inline] pub fn borrow(&self) -> LeanVal<'_> { LeanVal(self.0, PhantomData) }
}
impl Clone for LeanRef { fn clone(&self) -> Self { Self(self.clone_ptr()) } }
impl Drop for LeanRef { fn drop(&mut self) { if !self.0.is_null() { unsafe { qed_lean_dec(self.0) }; } } }

macro_rules! ffi_export {
    ($( $name:ident ($($arg:ident : $ty:ty),* $(,)?) => $body:expr; )*) => {
        $( #[no_mangle] pub unsafe extern "C" fn $name($($arg: $ty),*) -> *mut $crate::lean_ffi::LeanObj { $body } )*
    };
}
pub(crate) use ffi_export;

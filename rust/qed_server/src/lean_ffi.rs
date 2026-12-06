use std::{ffi::c_void, marker::PhantomData, mem::MaybeUninit, ptr, slice, sync::OnceLock};

const _: () = assert!(std::mem::size_of::<usize>() == 8);

#[repr(C)] pub struct LeanObj([u8; 0]);
#[repr(C)] pub struct LeanExtClass([u8; 0]);
pub type ForeachProc = extern "C" fn(*mut c_void, *mut LeanObj);

extern "C" {
    fn qed_lean_mk_ctor(tag: libc::c_uint, a: *mut LeanObj, b: *mut LeanObj) -> *mut LeanObj;
    fn qed_lean_mk_ba(data: *const u8, len: usize) -> *mut LeanObj;
    fn qed_lean_ba_slice(ba: *mut LeanObj, len: *mut usize) -> *mut u8;
    fn qed_lean_ba_set_size(ba: *mut LeanObj, sz: usize);
    fn qed_lean_str_slice(s: *mut LeanObj, len: *mut usize) -> *const u8;
    fn qed_lean_array_with_cap(cap: usize) -> *mut LeanObj;
    fn qed_lean_array_size(arr: *mut LeanObj) -> usize;
    fn qed_lean_array_get_core(arr: *mut LeanObj, i: usize) -> *mut LeanObj;
    fn qed_lean_ctor_get(o: *mut LeanObj, i: libc::c_uint) -> *mut LeanObj;
    fn qed_lean_obj_tag(o: *mut LeanObj) -> libc::c_uint;
    fn qed_lean_box_u64(n: u64) -> *mut LeanObj;
    fn qed_lean_inc(o: *mut LeanObj);
    fn qed_lean_dec(o: *mut LeanObj);
    fn qed_lean_alloc_ext(cls: *mut LeanExtClass, data: *mut c_void) -> *mut LeanObj;
    fn qed_lean_get_ext(o: *mut LeanObj) -> *mut c_void;
    fn lean_mk_string_from_bytes(data: *const libc::c_char, len: usize) -> *mut LeanObj;
    fn lean_mk_string_from_bytes_unchecked(data: *const libc::c_char, len: usize) -> *mut LeanObj;
    fn lean_big_usize_to_nat(n: usize) -> *mut LeanObj;
    fn lean_usize_of_big_nat(o: *mut LeanObj) -> usize;
    fn lean_array_push(arr: *mut LeanObj, v: *mut LeanObj) -> *mut LeanObj;
    fn lean_mark_mt(o: *mut LeanObj);
    fn lean_mark_persistent(o: *mut LeanObj);
    fn lean_apply_1(f: *mut LeanObj, a: *mut LeanObj) -> *mut LeanObj;
    fn lean_apply_4(f: *mut LeanObj, a: *mut LeanObj, b: *mut LeanObj, c: *mut LeanObj, d: *mut LeanObj) -> *mut LeanObj;
    fn lean_apply_5(f: *mut LeanObj, a: *mut LeanObj, b: *mut LeanObj, c: *mut LeanObj, d: *mut LeanObj, e: *mut LeanObj) -> *mut LeanObj;
    fn lean_apply_6(f: *mut LeanObj, a: *mut LeanObj, b: *mut LeanObj, c: *mut LeanObj, d: *mut LeanObj, e: *mut LeanObj, g: *mut LeanObj) -> *mut LeanObj;
    fn lean_register_external_class(fin: extern "C" fn(*mut c_void), fe: ForeachProc) -> *mut LeanExtClass;
    fn lean_initialize_thread();
    fn lean_finalize_thread();
}

static EMPTY_BA: OnceLock<LeanRef> = OnceLock::new();
static EMPTY_STR: OnceLock<LeanRef> = OnceLock::new();

#[inline] pub fn qed_lean_box(n: usize) -> *mut LeanObj { ((n << 1) | 1) as *mut LeanObj }
#[inline] pub fn qed_lean_unbox(o: *mut LeanObj) -> usize { (o as usize) >> 1 }
#[inline] pub fn box_u32(n: u32) -> *mut LeanObj { qed_lean_box(n as usize) }
#[inline] pub fn box_u64(n: u64) -> *mut LeanObj { unsafe { qed_lean_box_u64(n) } }
#[inline] pub fn usize_to_nat(n: usize) -> *mut LeanObj { if n <= (usize::MAX >> 1) { qed_lean_box(n) } else { unsafe { lean_big_usize_to_nat(n) } } }
#[inline] pub fn val<'a>(p: *mut LeanObj) -> LeanVal<'a> { LeanVal::from_ptr(p) }
#[inline] pub fn ext_ref<'a, T>(o: *mut LeanObj) -> &'a T { unsafe { &*(qed_lean_get_ext(o) as *const T) } }
#[inline] fn mk_ba_raw(data: *const u8, len: usize) -> *mut LeanObj { unsafe { qed_lean_mk_ba(data, len) } }
#[inline] pub fn mk_ba(data: &[u8]) -> *mut LeanObj {
    if data.is_empty() { EMPTY_BA.get_or_init(|| { let r = LeanRef(mk_ba_raw(ptr::null(), 0)); r.mark_persistent(); r }).0 } else { mk_ba_raw(data.as_ptr(), data.len()) }
}
#[inline] fn mk_str_raw(s: &str) -> *mut LeanObj {
    let (p, n) = (s.as_ptr() as *const libc::c_char, s.len());
    unsafe { if s.as_bytes().contains(&0) { lean_mk_string_from_bytes(p, n) } else { lean_mk_string_from_bytes_unchecked(p, n) } }
}
#[inline] pub fn mk_str(s: &str) -> *mut LeanObj { if s.is_empty() { EMPTY_STR.get_or_init(|| LeanRef::from_str_persistent("")).0 } else { mk_str_raw(s) } }
#[inline] pub fn mk_ctor(tag: u32, a: *mut LeanObj, b: *mut LeanObj) -> *mut LeanObj { unsafe { qed_lean_mk_ctor(tag, a, b) } }
#[inline] pub fn mk_io_ok(v: *mut LeanObj) -> *mut LeanObj { mk_ctor(0, v, ptr::null_mut()) }
#[inline] pub fn mk_prod(a: *mut LeanObj, b: *mut LeanObj) -> *mut LeanObj { mk_ctor(0, a, b) }
#[inline] pub fn mk_opt(v: Option<*mut LeanObj>) -> *mut LeanObj { v.map_or_else(|| qed_lean_box(0), |o| mk_ctor(1, o, ptr::null_mut())) }
#[inline] pub fn mk_io_unit() -> *mut LeanObj { mk_io_ok(qed_lean_box(0)) }
#[inline] pub fn mk_io_bool(b: bool) -> *mut LeanObj { mk_io_ok(qed_lean_box(b as usize)) }
#[cold] pub fn mk_io_except_err(msg: &str) -> *mut LeanObj { mk_io_ok(mk_ctor(0, mk_str(msg), ptr::null_mut())) }
#[inline] pub fn mk_io_except<T, E: AsRef<str>>(res: Result<T, E>, f: impl FnOnce(T) -> *mut LeanObj) -> *mut LeanObj {
    match res { Ok(v) => mk_io_ok(mk_ctor(1, f(v), ptr::null_mut())), Err(e) => mk_io_except_err(e.as_ref()) }
}
#[inline] pub fn mk_io_except_unit<E: AsRef<str>>(res: Result<(), E>) -> *mut LeanObj { mk_io_except(res, |()| qed_lean_box(0)) }
#[inline] pub fn with_lean_thread(f: impl FnOnce()) { unsafe { lean_initialize_thread() }; f(); unsafe { lean_finalize_thread() }; }

#[inline] pub fn alloc_ba_with<E>(cap: usize, fill: impl FnOnce(&mut [MaybeUninit<u8>]) -> Result<usize, E>) -> Result<(*mut LeanObj, usize), E> {
    if cap == 0 { return fill(&mut []).map(|_| (mk_ba(&[]), 0)); }
    let (ba, mut _n) = (LeanRef(mk_ba_raw(ptr::null(), cap)), 0);
    let len = fill(unsafe { slice::from_raw_parts_mut(qed_lean_ba_slice(ba.0, &mut _n) as *mut MaybeUninit<u8>, cap) })?.min(cap);
    if len == 0 { Ok((mk_ba(&[]), 0)) } else { unsafe { qed_lean_ba_set_size(ba.0, len) }; Ok((ba.into_raw(), len)) }
}

pub struct ExtClass(OnceLock<usize>);
impl ExtClass {
    pub const fn new() -> Self { Self(OnceLock::new()) }
    pub fn alloc_io<T>(&self, fe: ForeachProc, val: T) -> *mut LeanObj {
        extern "C" fn drop_ext<T>(p: *mut c_void) { if !p.is_null() { unsafe { drop(Box::from_raw(p as *mut T)); } } }
        let cls = *self.0.get_or_init(|| unsafe { lean_register_external_class(drop_ext::<T>, fe) as usize }) as *mut LeanExtClass;
        mk_io_ok(unsafe { qed_lean_alloc_ext(cls, Box::into_raw(Box::new(val)) as *mut c_void) })
    }
}

#[derive(Copy, Clone)]
pub struct LeanVal<'a>(*mut LeanObj, PhantomData<&'a ()>);
impl<'a> LeanVal<'a> {
    #[inline] pub fn from_ptr(p: *mut LeanObj) -> Self { Self(p, PhantomData) }
    #[inline] pub fn tag(self) -> u32 { unsafe { qed_lean_obj_tag(self.0) } }
    #[inline] pub fn field(self, i: u32) -> Self { Self::from_ptr(unsafe { qed_lean_ctor_get(self.0, i) }) }
    #[inline] pub fn as_usize(self) -> usize { if ((self.0 as usize) & 1) != 0 { qed_lean_unbox(self.0) } else { unsafe { lean_usize_of_big_nat(self.0) } } }
    #[inline] pub fn as_bytes(self) -> &'a [u8] { let mut n = 0; unsafe { let p = qed_lean_ba_slice(self.0, &mut n); if n == 0 { &[] } else { slice::from_raw_parts(p, n) } } }
    #[inline] pub fn as_str(self) -> &'a str { let mut n = 0; unsafe { let p = qed_lean_str_slice(self.0, &mut n); if n == 0 { "" } else { std::str::from_utf8_unchecked(slice::from_raw_parts(p, n)) } } }
    #[inline] pub fn arr_elems(self) -> impl ExactSizeIterator<Item = Self> + 'a { (0..unsafe { qed_lean_array_size(self.0) }).map(move |i| Self::from_ptr(unsafe { qed_lean_array_get_core(self.0, i) })) }
    #[inline] pub fn clone_st(self) -> LeanRef { unsafe { qed_lean_inc(self.0) }; LeanRef(self.0) }
    #[inline] pub fn clone_mt(self) -> LeanRef { let r = self.clone_st(); r.mark_mt(); r }
    #[inline] pub fn apply1(self, a: *mut LeanObj) -> *mut LeanObj { unsafe { lean_apply_1(self.0, a) } }
    #[inline] pub fn apply1_inc(self, a: *mut LeanObj) -> LeanRef { LeanRef(val(self.clone_st().into_raw()).apply1(a)) }
    #[inline] pub fn apply_bool(self, a: *mut LeanObj) -> bool { qed_lean_unbox(self.apply1_inc(a).0) != 0 }
}

#[inline] fn with_io_ok<R>(res: *mut LeanObj, f: impl FnOnce(LeanVal<'_>) -> R) -> Option<R> {
    let r = LeanRef(res); (r.borrow().tag() == 0).then(|| f(r.borrow().field(0)))
}

pub struct LeanRef(pub *mut LeanObj);
unsafe impl Send for LeanRef {}
unsafe impl Sync for LeanRef {}
impl LeanRef {
    #[inline] pub fn from_ba(data: &[u8]) -> Self { Self(mk_ba(data)) }
    #[inline] pub fn from_ba_mt(data: &[u8]) -> Self { let r = Self::from_ba(data); if !data.is_empty() { r.mark_mt(); } r }
    #[inline] pub fn from_str(s: &str) -> Self { Self(mk_str(s)) }
    #[inline] pub fn from_str_persistent(s: &str) -> Self { let r = Self(mk_str_raw(s)); r.mark_persistent(); r }
    #[inline] pub fn from_usize(n: usize) -> Self { Self(usize_to_nat(n)) }
    #[inline] pub fn mk_prod(a: Self, b: Self) -> Self { Self(mk_prod(a.into_raw(), b.into_raw())) }
    #[inline] pub fn mk_array<I: ExactSizeIterator<Item = Self>>(it: I) -> Self { let n = it.len(); Self(unsafe { it.fold(qed_lean_array_with_cap(n), |a, v| lean_array_push(a, v.into_raw())) }) }
    #[inline] pub fn mark_mt(&self) { unsafe { lean_mark_mt(self.0) }; }
    #[inline] pub fn mark_persistent(&self) { unsafe { lean_mark_persistent(self.0) }; }
    #[inline] pub fn clone_mt_ptr(ptr: *mut LeanObj) -> Self { LeanVal::from_ptr(ptr).clone_mt() }
    #[inline] pub fn clone_ptr(&self) -> *mut LeanObj { self.borrow().clone_st().into_raw() }
    #[inline] pub fn into_raw(mut self) -> *mut LeanObj { std::mem::replace(&mut self.0, ptr::null_mut()) }
    #[inline] pub fn as_bytes(&self) -> &[u8] { self.borrow().as_bytes() }
    #[inline] pub fn borrow(&self) -> LeanVal<'_> { LeanVal::from_ptr(self.0) }
    #[inline] fn raw_apply4(&self, a: *mut LeanObj, b: *mut LeanObj, c: *mut LeanObj, d: *mut LeanObj) -> *mut LeanObj { unsafe { lean_apply_4(self.clone_ptr(), a, b, c, d) } }
    #[inline] pub fn apply_io_4<R>(&self, a: Self, b: Self, c: Self, f: impl FnOnce(LeanVal<'_>) -> R) -> Option<R> { with_io_ok(self.raw_apply4(a.into_raw(), b.into_raw(), c.into_raw(), qed_lean_box(0)), f) }
    #[inline] pub fn apply_io_5<R>(&self, a: Self, b: Self, c: Self, d: usize, f: impl FnOnce(LeanVal<'_>) -> R) -> Option<R> { with_io_ok(unsafe { lean_apply_5(self.clone_ptr(), a.into_raw(), b.into_raw(), c.into_raw(), qed_lean_box(d), qed_lean_box(0)) }, f) }
    #[inline] pub fn apply_io_6<R>(&self, a: Self, b: Self, c: Self, d: Self, e: usize, f: impl FnOnce(LeanVal<'_>) -> R) -> Option<R> { with_io_ok(unsafe { lean_apply_6(self.clone_ptr(), a.into_raw(), b.into_raw(), c.into_raw(), d.into_raw(), qed_lean_box(e), qed_lean_box(0)) }, f) }
    #[inline] pub fn apply_io_4_drop(&self, a: Self, b: Self, c: Self) { drop(Self(self.raw_apply4(a.into_raw(), b.into_raw(), c.into_raw(), qed_lean_box(0)))); }
    #[inline] pub fn apply_4_ref(&self, a: &Self, b: &Self, c: &Self, d: &Self) -> Self { Self(self.raw_apply4(a.clone_ptr(), b.clone_ptr(), c.clone_ptr(), d.clone_ptr())) }
}
impl Clone for LeanRef { fn clone(&self) -> Self { Self(self.clone_ptr()) } }
impl Drop for LeanRef { fn drop(&mut self) { if !self.0.is_null() { unsafe { qed_lean_dec(self.0) }; } } }

macro_rules! ffi_export {
    ($( $name:ident ($($arg:ident : $ty:ty),* $(,)?) $(-> $ret:ty)? => $body:expr; )*) => {
        $( #[no_mangle] pub extern "C" fn $name($($arg: $ty),*) -> ffi_export!(@ret $($ret)?) { $body } )*
    };
    (@ret) => { *mut $crate::lean_ffi::LeanObj };
    (@ret $ret:ty) => { $ret };
}
pub(crate) use ffi_export;

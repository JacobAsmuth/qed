#include <lean/lean.h>
#include <string.h>

lean_object *qed_lean_mk_ctor(unsigned tag, lean_object *a, lean_object *b) {
    lean_object *o = lean_alloc_ctor(tag, b ? 2 : 1, 0);
    lean_ctor_set(o, 0, a); if (b) lean_ctor_set(o, 1, b); return o;
}
lean_object *qed_lean_mk_ba(const uint8_t *data, size_t len) {
    lean_object *ba = lean_alloc_sarray(1, data ? len : 0, len);
    if (data && len) memcpy(lean_sarray_cptr(ba), data, len);
    return ba;
}
uint8_t *qed_lean_ba_slice(lean_object *ba, size_t *len) { *len = lean_sarray_size(ba); return lean_sarray_cptr(ba); }
void qed_lean_ba_set_size(lean_object *ba, size_t sz) { lean_sarray_set_size(ba, sz); }
const uint8_t *qed_lean_str_slice(lean_object *s, size_t *len) { size_t n = lean_string_size(s); *len = n ? n - 1 : 0; return (const uint8_t *)lean_string_cstr(s); }
lean_object *qed_lean_array_with_cap(size_t cap) { return lean_alloc_array(0, cap); }
size_t qed_lean_array_size(lean_object *a) { return lean_array_size(a); }
lean_object *qed_lean_array_get_core(lean_object *a, size_t i) { return lean_array_get_core(a, i); }
lean_object *qed_lean_ctor_get(lean_object *o, unsigned i) { return lean_ctor_get(o, i); }
unsigned qed_lean_obj_tag(lean_object *o) { return lean_obj_tag(o); }
lean_object *qed_lean_box_u64(uint64_t n) { return lean_box_uint64(n); }
void qed_lean_inc(lean_object *o) { lean_inc(o); }
void qed_lean_dec(lean_object *o) { lean_dec(o); }
lean_object *qed_lean_alloc_ext(lean_external_class *cls, void *data) { return lean_alloc_external(cls, data); }
void *qed_lean_get_ext(lean_object *o) { return lean_get_external_data(o); }

#if defined(__linux__) && (defined(__x86_64__) || defined(__aarch64__))
#include <stdarg.h>
extern int fcntl(int fd, int cmd, ...); /* Weak glibc 2.27 sysroot shim: 64-bit Linux off_t/flock are already 64-bit. */
__attribute__((weak)) int fcntl64(int fd, int cmd, ...) {
    va_list ap; va_start(ap, cmd); void *arg = va_arg(ap, void *); va_end(ap); return fcntl(fd, cmd, arg);
}
#endif

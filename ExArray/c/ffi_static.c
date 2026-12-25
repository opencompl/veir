#include <stdint.h>
#include <lean/lean.h>

typedef size_t usize;
typedef uint8_t uint8;

__attribute__((always_inline))
lean_object * buffed_zalloc_object(size_t sz) {
    void * r = mi_zalloc(sz);
    if (r == NULL) lean_internal_panic_out_of_memory();
    lean_object * o = (lean_object*)r;
    // not a small object
    o->m_cs_sz = 0;
    return o;
}

__attribute__((always_inline))
static inline lean_obj_res buffed_alloc_ex_array(unsigned elem_size, size_t size, size_t capacity) {
    lean_sarray_object * o = (lean_sarray_object*)buffed_zalloc_object(sizeof(lean_sarray_object) + elem_size*capacity);
    lean_set_st_header((lean_object*)o, LeanScalarArray, elem_size);
    o->m_size = size;
    o->m_capacity = capacity;
    return (lean_object*)o;
}


// IMPLEMENTATION NOTE
// For some reason, it's much faster to copy paste functions defined in `lean.h`
// in this file, even though the source code should be available to lean...
//
// Maybe we should try to compile the lean std lib with LTO enabled??

__attribute__((always_inline))
static inline lean_sarray_object * buffed_to_ex_array(lean_object * o) { return (lean_sarray_object*)(o); }

__attribute__((always_inline))
static inline uint8_t* buffed_ex_array_cptr(lean_object * o) { return buffed_to_ex_array(o)->m_data; }

__attribute__((always_inline))
static inline bool buffed_is_exclusive(lean_object * o) {
    if (LEAN_LIKELY(o->m_rc > 0)) {
        return o->m_rc == 1;
    } else {
        return false;
    }
}

__attribute__((always_inline))
static inline size_t buffed_sarray_capacity(lean_object * o) { return buffed_to_ex_array(o)->m_capacity; }

__attribute__((always_inline))
static inline size_t buffed_sarray_size(b_lean_obj_arg o) { return buffed_to_ex_array(o)->m_size; }

__attribute__((always_inline))
uint64_t buffed_ex_array_usize(b_lean_obj_arg o) { return buffed_to_ex_array(o)->m_size; }

__attribute__((always_inline))
lean_obj_res buffed_ex_array_data(lean_obj_arg a) {
    usize sz            = lean_array_size(a);
    lean_obj_res r      = lean_alloc_array(sz, sz);
    uint8 * it          = buffed_ex_array_cptr(a);
    uint8 * end         = it + sz;
    lean_object ** dest = lean_array_cptr(r);
    for (; it != end; ++it, ++dest) {
        *dest = lean_box(*it);
    }
    lean_dec(a);
    return r;
}

__attribute__((always_inline))
lean_obj_res buffed_ex_array_mk(lean_obj_arg a) {
    usize sz      = lean_array_size(a);
    lean_obj_res r     = buffed_alloc_ex_array(1, sz, sz);
    lean_object ** it  = lean_array_cptr(a);
    lean_object ** end = it + sz;
    uint8 * dest  = buffed_ex_array_cptr(r);
    for (; it != end; ++it, ++dest) {
        *dest = lean_unbox(*it);
    }
    lean_dec(a);
    return r;
}

__attribute__((always_inline))
lean_obj_res buffed_mk_empty_ex_array(b_lean_obj_arg capacity) {
    if (!lean_is_scalar(capacity)) lean_internal_panic_out_of_memory();
    return buffed_alloc_ex_array(1, 0, lean_unbox(capacity));
}

__attribute__((always_inline))
lean_obj_res buffed_copy_ex_array(lean_obj_arg a, size_t cap) {
    unsigned esz   = lean_sarray_elem_size(a);
    size_t sz      = buffed_sarray_size(a);
    lean_object * r     = buffed_alloc_ex_array(esz, sz, cap);
    uint8 * it     = buffed_ex_array_cptr(a);
    uint8 * dest   = buffed_ex_array_cptr(r);
    __builtin_memcpy(dest, it, esz*sz);
    lean_dec(a);
    return r;
}

__attribute__((always_inline))
static inline lean_obj_res buffed_ex_array_ensure_capacity(lean_obj_arg a, size_t min_cap, bool exact) {
    size_t cap = buffed_sarray_capacity(a);
    if (min_cap <= cap) {
        return a;
    } else {
        return buffed_copy_ex_array(a, exact ? min_cap : min_cap * 2);
    }
}

__attribute__((always_inline))
lean_obj_res buffed_ex_array_ensure_exclusive(lean_obj_arg a) {
    if (buffed_is_exclusive(a)) {
        return a;
    } else {
        __builtin_printf("\n\nNON EXCLUSIVE ARRAY!\n\n");
        return buffed_copy_ex_array(a, buffed_sarray_capacity(a));
    }
}

__attribute__((always_inline))
lean_obj_res buffed_ex_array_extend(lean_obj_arg a, size_t len) {
    size_t sz = buffed_sarray_size(a);
    lean_object * r1 = buffed_ex_array_ensure_capacity(a, sz + len, false);
    lean_object * r = buffed_ex_array_ensure_exclusive(r1);
    buffed_to_ex_array(r)->m_size = sz + len;
    return r;
}

__attribute__((always_inline))
uint8_t buffed_ex_array_uget(b_lean_obj_arg a, size_t i) {
    assert(i < buffed_sarray_size(a));
    return buffed_ex_array_cptr(a)[i];
}

__attribute__((always_inline))
lean_object * buffed_ex_array_uset(lean_obj_arg a, size_t i, uint8_t v) {
    lean_obj_res r;
    if (buffed_is_exclusive(a)) r = a;
    else r = buffed_copy_ex_array(a, buffed_sarray_capacity(a));
    uint8_t * it = buffed_ex_array_cptr(r) + i;
    *it = v;
    return r;
}

__attribute__((always_inline))
lean_obj_res buffed_ex_array_size(b_lean_obj_arg a) {
    return lean_box(buffed_sarray_size(a));
}

__attribute__((always_inline))
lean_obj_res buffed_ex_array_push(lean_obj_arg a, uint8 b) {
    lean_object * r = buffed_ex_array_ensure_exclusive(buffed_ex_array_ensure_capacity(a, buffed_sarray_size(a) + 1, /* exact */ false));
    size_t sz = buffed_to_ex_array(r)->m_size;
    uint8 * it   = buffed_ex_array_cptr(r) + sz;
    *it = b;
    buffed_to_ex_array(r)->m_size = sz + 1;
    return r;
}

__attribute__((always_inline))
uint32_t buffed_ex_array_read32(b_lean_obj_arg a, size_t offset) {
    return *(uint32_t *)(buffed_ex_array_cptr(a) + offset);
}

__attribute__((always_inline))
uint64_t buffed_ex_array_read64(b_lean_obj_arg a, size_t offset) {
    return *(uint64_t *)(buffed_ex_array_cptr(a) + offset);
}

__attribute__((always_inline))
lean_obj_res buffed_ex_array_blit32(lean_obj_arg a, size_t offset, uint32_t x) {
    lean_object * r = buffed_ex_array_ensure_exclusive(a);
    uint32_t * p = (uint32_t *)(buffed_ex_array_cptr(r) + offset);
    *p = x;
    return r;
}

__attribute__((always_inline))
lean_obj_res buffed_ex_array_blit64(lean_obj_arg a, size_t offset, uint64_t x) {
    lean_object * r = buffed_ex_array_ensure_exclusive(a);
    uint64_t * p = (uint64_t *)(buffed_ex_array_cptr(r) + offset);
    *p = x;
    return r;
}

// `w`, the width of the result, is the implicit argument of `ExArray.read`; it is passed but unused.
lean_obj_res buffed_ex_array_read(b_lean_obj_arg w, b_lean_obj_arg buf, uint64_t n, uint64_t len) {
    if (len < 8) { // scalar
      uint64_t res = *(uint64_t *)(buffed_ex_array_cptr(buf) + n);
      res = res & ~((uint64_t)(-1) << (len * 8));
      return lean_box(res);
    } else {
      // Little-endian: build the `Nat` from its most significant 8-byte chunk down.
      uint8_t *p = (uint8_t *)(buffed_ex_array_cptr(buf) + n);
      lean_object *res = lean_box(0);
      uint64_t i = len;
      while (i > 0) {
        unsigned k = i >= 8 ? 8 : (unsigned)i;
        i -= k;
        uint64_t chunk = 0;
        for (unsigned j = 0; j < k; j++) {
          chunk |= (uint64_t)p[i + j] << (8 * j);
        }
        lean_object *shifted = lean_nat_shiftl(res, lean_box(8 * k));
        lean_dec(res);
        lean_object *low = lean_uint64_to_nat(chunk);
        res = lean_nat_lor(shifted, low);
        lean_dec(shifted);
        lean_dec(low);
      }
      return res;
    }
}

// [[gnu::noinline]]
lean_obj_res buffed_ex_array_blit(b_lean_obj_arg *w, lean_obj_arg a, size_t offset, uint64_t len, lean_obj_arg o) {
    lean_object *r = buffed_ex_array_ensure_exclusive(a);
    uint8_t *p = (uint8_t *)(buffed_ex_array_cptr(r) + offset);
    if (lean_is_scalar(o)) {
      uint64_t val = lean_unbox(o);
      for (int i = 0; i < len; i++) {
        p[i] = (uint8_t)(val >> 8*i);
      }
    } else {
      // Little-endian, 8 bytes at a time: `lean_uint64_of_nat` keeps the low 64 bits.
      for (uint64_t i = 0; i < len; i += 8) {
        lean_object *shifted = lean_nat_shiftr(o, lean_box(8 * i));
        uint64_t chunk = lean_uint64_of_nat(shifted);
        lean_dec(shifted);
        for (uint64_t j = 0; j < 8 && i + j < len; j++) {
          p[i + j] = (uint8_t)(chunk >> (8 * j));
        }
      }
    }

    return r;
}

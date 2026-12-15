// ABI of the Lean version pinned in panzk/lean/lean-toolchain.
// Exported kernels consume all arguments. No Lean object escapes this call.
#include <lean/lean.h>
#include <string.h>

extern lean_object *initialize_PanZk_Native_Levels(uint8_t);
extern lean_object *initialize_PanZk_Native_Exprs(uint8_t);
extern lean_object *initialize_PanZk_Native_Hol(uint8_t);
extern lean_object *panzk_cert_levels(lean_obj_arg, lean_obj_arg);
extern lean_object *panzk_cert_exprs(lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern lean_object *panzk_hol_hashes(lean_obj_arg, lean_obj_arg);
extern lean_object *panzk_hash_control(lean_obj_arg, lean_obj_arg);
extern void panzk_rust_ts12(const uint64_t *, uint64_t *);

static int initialized(lean_obj_arg result) {
    int ok = !lean_io_result_is_error(result);
    lean_dec(result);
    return ok;
}

int panzk_init(void) {
    if (!initialized(initialize_PanZk_Native_Levels(1)) ||
        !initialized(initialize_PanZk_Native_Exprs(1)) ||
        !initialized(initialize_PanZk_Native_Hol(1))) return 0;
    lean_io_mark_end_initialization();
    return 1;
}

// The word index is a borrowed Nat. Non-immediates cannot fit in an array.
uint64_t panzk_read_word(b_lean_obj_arg b, b_lean_obj_arg i) {
    uint64_t x = 0;
    if (lean_is_scalar(i) && lean_unbox(i) < lean_sarray_size(b)/8)
        memcpy(&x, lean_sarray_cptr(b) + 8*lean_unbox(i), 8);
    return x;
}

static _Thread_local size_t copies;

lean_obj_res panzk_write_word(lean_obj_arg b, b_lean_obj_arg i, uint64_t x) {
    if (lean_is_scalar(i) && lean_unbox(i) < lean_sarray_size(b)/8) {
        if (!lean_is_exclusive(b)) ++copies;
        b = lean_sarray_ensure_exclusive(b);
        memcpy(lean_sarray_cptr(b) + 8*lean_unbox(i), &x, 8);
    }
    return b;
}

lean_obj_res panzk_ts12(uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                        uint64_t e, uint64_t f, uint64_t g, uint64_t h) {
    uint64_t input[8] = {a,b,c,d,e,f,g,h}, hash[4];
    panzk_rust_ts12(input, hash);
    lean_object *v = lean_alloc_ctor(0, 0, 32);
    for (unsigned j = 0; j < 4; ++j) lean_ctor_set_uint64(v, 8*j, hash[j]);
    return v;
}

static lean_obj_res bytes(const void *src, size_t len) {
    lean_object *r = lean_alloc_sarray(1, len, len);
    if (len) memcpy(lean_sarray_cptr(r), src, len);
    return r;
}

// Returns SIZE_MAX on invalid input, otherwise the number of copy-on-write
// events. Source/destination are disjoint Rust slices, lengths in bytes.
size_t panzk_run(uint32_t kind, const void *levels, size_t nl,
                 const void *input, size_t ni, void *output, size_t no) {
    if (kind > 3 || no == 0) return SIZE_MAX;
    copies = 0;
    lean_object *in = bytes(input, ni), *out = lean_alloc_sarray(1, no, no);
    memset(lean_sarray_cptr(out), 0, no);
    switch (kind) {
    case 0: out = panzk_cert_levels(in, out); break;
    case 1: out = panzk_cert_exprs(bytes(levels, nl), in, out); break;
    case 2: out = panzk_hol_hashes(in, out); break;
    default: out = panzk_hash_control(in, out); break;
    }
    int ok = lean_sarray_size(out) == no;
    if (ok) memcpy(output, lean_sarray_cptr(out), no);
    lean_dec(out);
    return ok ? copies : SIZE_MAX;
}

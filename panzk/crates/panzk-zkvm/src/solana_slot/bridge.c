// The slot receiver `Solana.SlotReceipt.receiveBytes` (panzk/lean/Solana/SlotReceive.lean),
// compiled by build.rs, for `solana_slot`. ABI of the Lean version pinned in
// panzk/lean/lean-toolchain. The answer is a Lean byte array the caller reads and then frees.
#include <lean/lean.h>
#include <string.h>

extern void lean_initialize(void);
extern lean_object *initialize_Solana_SlotReceive(uint8_t);
extern lean_object *dww_slot_receive(lean_obj_arg);

// Initialize the runtime and the receiver's modules, as a Lean executable's `main` does (once per
// process, before any receive). The closure holds the `Lean` package, so the runtime is
// `lean_initialize`'s; its builtin initializers run only while the process is initializing.
int dww_slot_init(void) {
    lean_initialize();
    lean_object *res = initialize_Solana_SlotReceive(1);
    int ok = !lean_io_result_is_error(res);
    lean_dec(res);
    lean_io_mark_end_initialization();
    return ok;
}

// The receiver's answer to the `n` bytes at `input`, which are copied.
lean_object *dww_slot_run(const uint8_t *input, size_t n) {
    lean_object *in = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(in), input, n);
    return dww_slot_receive(in);
}

size_t dww_slot_len(b_lean_obj_arg out) { return lean_sarray_size(out); }

const uint8_t *dww_slot_bytes(b_lean_obj_arg out) { return lean_sarray_cptr(out); }

void dww_slot_free(lean_obj_arg out) { lean_dec(out); }

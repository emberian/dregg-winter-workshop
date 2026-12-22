// The slot receiver `Solana.SlotReceipt.receiveBytes` (panzk/lean/Solana/SlotReceive.lean) and the
// bank step's key from its shape, `PanZk.Solana.BankOpen.openKeyAnswer`
// (panzk/lean/PanZk/Solana/BankOpenKey.lean), compiled by build.rs, for `solana_slot`. ABI of the
// Lean version pinned in panzk/lean/lean-toolchain. An answer is a Lean byte array the caller reads
// and then frees.
#include <lean/lean.h>
#include <string.h>

extern void lean_initialize(void);
extern lean_object *initialize_Solana_SlotReceive(uint8_t);
extern lean_object *initialize_PanZk_Solana_BankOpenKey(uint8_t);
extern lean_object *initialize_Solana_SpanReceive(uint8_t);
extern lean_object *dww_slot_receive(lean_obj_arg);
extern lean_object *dww_span_receive(lean_obj_arg);
extern lean_object *dww_slot_open_key(uint64_t, uint64_t, lean_obj_arg);

// Initialize the runtime and both entries' modules, as a Lean executable's `main` does (once per
// process, before any call). The closure holds the `Lean` package, so the runtime is
// `lean_initialize`'s; its builtin initializers run only while the process is initializing.
int dww_slot_init(void) {
    lean_initialize();
    lean_object *res = initialize_Solana_SlotReceive(1);
    int ok = !lean_io_result_is_error(res);
    lean_dec(res);
    if (ok) {
        res = initialize_PanZk_Solana_BankOpenKey(1);
        ok = !lean_io_result_is_error(res);
        lean_dec(res);
    }
    if (ok) {
        res = initialize_Solana_SpanReceive(1);
        ok = !lean_io_result_is_error(res);
        lean_dec(res);
    }
    lean_io_mark_end_initialization();
    return ok;
}

static lean_object *bytes_of(const uint8_t *input, size_t n) {
    lean_object *in = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(in), input, n);
    return in;
}

// The receiver's answer to the `n` bytes at `input`, which are copied.
lean_object *dww_slot_run(const uint8_t *input, size_t n) { return dww_slot_receive(bytes_of(input, n)); }

// The span receiver's answer (`Solana.SpanReceipt.receiveBytes`, panzk/lean/Solana/SpanReceive.lean)
// to the `n` bytes at `input`, which are copied.
lean_object *dww_span_run(const uint8_t *input, size_t n) { return dww_span_receive(bytes_of(input, n)); }

// The key of the `n` shape bytes at `shape`, which are copied, for a circuit of at most `limit` words and
// `before` steps before it in its span.
lean_object *dww_slot_key(const uint8_t *shape, size_t n, uint64_t limit, uint64_t before) {
    return dww_slot_open_key(limit, before, bytes_of(shape, n));
}

size_t dww_slot_len(b_lean_obj_arg out) { return lean_sarray_size(out); }

const uint8_t *dww_slot_bytes(b_lean_obj_arg out) { return lean_sarray_cptr(out); }

void dww_slot_free(lean_obj_arg out) { lean_dec(out); }

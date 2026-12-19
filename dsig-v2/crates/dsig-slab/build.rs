//! Link the wiring receiver compiled from dsig-v2/lean/Dsig/Verifier/WiringC.lean (its weight and
//! target proved equal to `Dsig.Verifier.WiringSpec`'s by `Dsig.Verifier.WiringCEval`), which the
//! wiring verifier runs, the claim batch's receiver compiled from
//! dsig-v2/lean/Dsig/Verifier/ClaimBatchC.lean (its weight proved equal to
//! `Dsig.Verifier.ClaimBatchSpec`'s by `Dsig.Verifier.ClaimBatchCSound`), and the multiplier's receiver compiled from
//! dsig-v2/lean/Dsig/Verifier/IntMulC.lean. `src/wiring_lean.rs`, `src/claim_batch_lean.rs` and
//! `src/intmul_lean.rs` supply the operations the compiled code calls. A host without the pinned Lean toolchain cannot build
//! the crate.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    lean_c_link::link(
        // The manifest directory of this run, not of the build script's compilation: a target
        // directory shared by two checkouts reuses one build script binary for both.
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/WiringC.lean",
        &[
            ("sw_stride_sum", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("sw_bit_run", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            (
                "sw_strided_side",
                "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
            ),
            ("sw_wiring_mu", "uint64_t %(uint64_t)"),
            ("sw_wiring_weight", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("sw_wiring_target", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("sw_wiring_receive", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("sw_words_ok", "uint8_t %(uint64_t)"),
        ],
        "slab_wiring",
    );
    lean_c_link::link(
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/ClaimBatchC.lean",
        &[
            ("cb_words_ok", "uint64_t %(uint64_t)"),
            ("cb_claim_weight", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("cb_batch_weight", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("cb_receive", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
        ],
        "slab_claim_batch",
    );
    // The multiplier's receiver (dsig-v2/lean/Dsig/Verifier/IntMulC.lean, its kernels proved
    // equal to their sums by `Dsig.Verifier.IntMulCSound`); `src/intmul_lean.rs` supplies its
    // operations.
    lean_c_link::link(
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/IntMulC.lean",
        &[
            ("im_eq_pts", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("im_col_fold", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("im_frob_sum", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("im_twist_tab", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("im_w_cols", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("im_run_a", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("im_run_b", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("im_run_c", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("im_basis_tab", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            (
                "im_mask_cols",
                "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
            ),
            (
                "im_gather_listed",
                "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
            ),
            (
                "im_gather_strided",
                "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
            ),
            ("im_mask_gather", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("im_receive", "uint64_t %(uint64_t,uint64_t)"),
            ("im_plan_ok", "uint8_t %(uint64_t)"),
        ],
        "slab_intmul",
    );
    // `ArxCo`'s receiver (dsig-v2/lean/Dsig/Verifier/ArxC.lean); `src/arx/lean.rs` supplies its
    // operations over the multiplier's arena.
    lean_c_link::link(
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/ArxC.lean",
        &[
            ("ax_words_ok", "uint8_t %(uint64_t)"),
            ("ax_receive", "uint64_t %(uint64_t,uint64_t)"),
            ("ax_lag_tab", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
        ],
        "slab_arx",
    );
    // The word coprocessors' step weight, constant offset and row weight, and the flat
    // coprocessor's receiver (dsig-v2/lean/Dsig/Verifier/WordRowsC.lean); `src/word_rows_lean.rs`
    // supplies its operations, its `wr_stride_sum` being the wiring module's compiled `strideSum`.
    lean_c_link::link(
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/WordRowsC.lean",
        &[
            ("wr_words_ok", "uint8_t %(uint64_t)"),
            ("wr_row_vars", "uint64_t %(uint64_t)"),
            ("wr_word_vars", "uint64_t %(uint64_t)"),
            ("wr_weight", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("wr_const", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("wr_receive", "uint64_t %(uint64_t,uint64_t)"),
        ],
        "slab_word_rows",
    );
    // The slab verifier's sequence, transparent and hiding (dsig-v2/lean/Dsig/Verifier/FlatC.lean,
    // what it computes proved by `Dsig.Verifier.FlatCModel` and `Dsig.Verifier.FlatCDraws`): it
    // binds the statement and runs the receivers above in order on one transcript;
    // `src/flat_lean.rs` supplies its operations.
    lean_c_link::link(
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/FlatC.lean",
        &[("fl_verify", "uint64_t %(uint64_t,uint64_t)"), ("fl_words_ok", "uint64_t %(uint64_t)")],
        "dsig_flat",
    );
    // The hiding product check after each receiver's hiding run, and the bank fold that ends the
    // hiding verifier (dsig-v2/lean/Dsig/Verifier/SealC.lean); `src/seal_lean.rs` supplies their
    // operations over the multiplier's arena.
    lean_c_link::link(
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/SealC.lean",
        &[("se_seal", "uint64_t %(uint64_t,uint64_t)"), ("se_fold", "uint64_t %(uint64_t,uint64_t)")],
        "slab_seal",
    );
    // The witness check of a public statement sent with its witness
    // (dsig-v2/lean/Dsig/Verifier/SlbcCheckC.lean, which decides `SlabCircuit.Sat` on an SLBC
    // circuit's bytes by `Dsig.Verifier.SlbcCheckCSound.check_iff_sat4`, and `SlabCall.Circuit.Sat` on
    // an SLCL circuit's by `checkSlcl_iff`) and the size rule choosing between a witness and a
    // transparent proof (`witnessSmaller`); `src/witness_proof.rs` supplies its reads.
    lean_c_link::link(
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/SlbcCheckC.lean",
        &[
            ("sc_check", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("sc_check_slcl", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("sc_locate", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("sc_witness_smaller", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
        ],
        "slab_slbc_check",
    );
}

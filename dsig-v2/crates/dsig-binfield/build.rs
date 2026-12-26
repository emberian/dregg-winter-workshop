//! Link the `BinPcs` opening's verifier compiled from dsig-v2/lean/Dsig/Verifier/BinPcsC.lean
//! (its transcript replay proved equal to `Dsig.Spine.BinPcsVerify.coinsFrom` by
//! `Dsig.Verifier.BinPcsCCoins`, the statement's binding by `BinPcsCBare`, the checks before the
//! query phase by `BinPcsCAlgebra`); `src/lean_arena.rs` supplies the operations the compiled code
//! calls. With it the parser of an opening's bytes, dsig-v2/lean/Dsig/Verifier/BinPcsBytesC.lean
//! (proved to accept what `BinPcsVerify.decodeProof` decodes, and to read its parts, by
//! `Dsig.Verifier.BinPcsBytesCSound`), whose operations are in `src/lean_bytes.rs`. A host without the pinned Lean toolchain of dsig-v2/lean/lean-toolchain cannot build
//! the crate.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    lean_c_link::link(
        // The manifest directory of this run, not of the build script's compilation: a target
        // directory shared by two checkouts reuses one build script binary for both.
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/BinPcsC.lean",
        &[
            ("bp_words_ok", "uint64_t %(uint64_t)"),
            ("bp_coins", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("bp_algebra", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("bp_tw_table", "uint64_t %(uint64_t,uint64_t)"),
            ("bp_twiddle", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("bp_point", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("bp_msort", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("bp_dedup_last", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("bp_query_stages", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("bp_verify_bound", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
        ],
        "binfield_binpcs",
    );
    lean_c_link::link(
        &std::path::PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Verifier/BinPcsBytesC.lean",
        &[
            ("bpb_parse", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("bpb_pword_at", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("bpb_val_at", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("bpb_base_at", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("bpb_root_at", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("bpb_sib_at", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
        ],
        "binfield_binpcs_bytes",
    );
}

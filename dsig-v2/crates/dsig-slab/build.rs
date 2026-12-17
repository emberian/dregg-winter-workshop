//! With the `lean-wiring` feature: link the wiring sums of
//! dsig-v2/lean/Dsig/Verifier/WiringC.lean (related to `Dsig.Verifier.WiringSums` by
//! `Dsig.Verifier.WiringCSound`). `src/wiring_lean.rs` supplies the operations the compiled code
//! calls. A host without the pinned Lean toolchain cannot build the crate with that feature.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    #[cfg(feature = "lean-wiring")]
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
        ],
        "slab_wiring",
    );
}

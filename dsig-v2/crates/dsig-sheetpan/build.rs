//! Link the compiled Lean of this crate: the weight and correction of a recursion key from
//! dsig-v2/lean/Dsig/Sheetpan/KeyWeightC.lean (related to `PanZk.Zkvm.KeyWeight` by
//! `PanZk.Zkvm.KeyWeightCSound`). `src/key_weight.rs` supplies the field operations the
//! compiled code calls. A host without the pinned Lean toolchain cannot build this crate.
use std::path::Path;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    lean_c_link::link(
        &Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Sheetpan/KeyWeightC.lean",
        &[
            ("sp_small", "uint64_t %(uint64_t)"),
            ("sp_draws", "uint64_t %(uint64_t,uint64_t)"),
            ("sp_refusal", "uint64_t %(uint64_t,uint64_t)"),
            ("sp_weight", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("sp_correction", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            (
                "sp_shifted",
                "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
            ),
            ("sp_shift_bilinear", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("sp_tilde_run", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
        ],
        "sheetpan_key_weight",
    );
    // The transcript schedule of a cycle child's unified argument (`transition::prefix::standard_unified`,
    // which supplies `us_step`).
    lean_c_link::link(
        &Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Sheetpan/UnifiedSchedC.lean",
        &[(
            "us_run",
            "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
        )],
        "sheetpan_unified_sched",
    );
    // The transcript schedule of an opening a cycle key verifies (`transition::wrap::transcript`, which supplies
    // `os_step`).
    lean_c_link::link(
        &Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/Sheetpan/OpeningSchedC.lean",
        &[
            ("os_run", "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)"),
            (
                "os_pool",
                "uint64_t %(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
            ),
        ],
        "sheetpan_opening_sched",
    );
}

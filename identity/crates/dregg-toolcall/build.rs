//! Link the request layout of a call template from panzk/lean/PanZk/WitnessedCall/LayoutC.lean
//! (related to `esc`, `requestPieces` and `layoutBlocks` by `PanZk.WitnessedCall.LayoutCSound`).
//! `src/layout.rs` supplies the input and output operations the compiled code calls. A host
//! without the pinned Lean toolchain cannot build this crate.
use std::path::Path;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    lean_c_link::link(
        &Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../../panzk/lean"),
        "PanZk/WitnessedCall/LayoutC.lean",
        &[
            ("tl_esc", "uint64_t %(uint64_t,uint64_t)"),
            ("tl_pieces", "uint64_t %(uint64_t,uint64_t)"),
            ("tl_layout", "uint64_t %(uint64_t,uint64_t)"),
        ],
        "toolcall_layout",
    );
}

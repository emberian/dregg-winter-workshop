//! The templates and constants in `descriptors/` are what Lean emits now.
//!
//! `lake exe sheetpan-pieces --check` (dsig-v2/lean/SheetpanPieces.lean)
//! compares every emitted file byte for byte. This needs the toolchain
//! pinned in dsig-v2/lean/lean-toolchain on PATH, and builds only the
//! executable and the modules under `Dsig/Sheetpan` it imports.
//!
//! ```sh
//! cargo test --locked -p dsig-sheetpan --test lean_pieces
//! ```
use std::path::Path;
use std::process::Command;

#[test]
fn descriptors_match_the_lean_emission() {
    let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let lean = crate_dir.join("../../lean");
    let status = Command::new("lake")
        .current_dir(&lean)
        .args(["exe", "sheetpan-pieces", "--check"])
        .arg(crate_dir.join("descriptors"))
        .status()
        .expect("lake on PATH");
    assert!(status.success(), "descriptors differ from `lake exe sheetpan-pieces`");
}

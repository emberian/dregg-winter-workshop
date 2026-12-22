//! Link the public clauses of a call-tree action from
//! dsig-v2/lean/Dsig/CallTree/PublicDecision.lean (proved to be `Authorized`'s clauses in
//! `Dsig.CallTree.PublicDecisionSound`). There is no Rust copy of any of them, so a host without
//! the pinned Lean toolchain cannot build this crate.
use std::path::Path;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    lean_c_link::link(
        &Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dsig/CallTree/PublicDecision.lean",
        &[
            ("dww_calltree_id_byte", "uint8_t %(uint8_t)"),
            ("dww_calltree_id_len", "uint8_t %(uint64_t)"),
            ("dww_calltree_amount", "uint64_t %(uint64_t,uint64_t)"),
            ("dww_calltree_cap_ok", "uint8_t %(uint64_t)"),
        ],
        "calltree_public",
    );
}

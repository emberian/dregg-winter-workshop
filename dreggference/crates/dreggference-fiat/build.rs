//! Link the exports of dreggference/lean/Dreggference/FiatRelease.lean. There is no Rust copy of
//! any of these decisions, so a host without the pinned Lean toolchain cannot build this crate.
use std::path::Path;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    lean_c_link::link(
        &Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dreggference/FiatRelease.lean",
        &[
            ("dww_fiat_shape", "uint8_t %(uint8_t,uint8_t)"),
            ("dww_fiat_endorse", "uint8_t %(uint8_t,uint8_t,uint8_t,uint8_t,uint8_t)"),
            ("dww_fiat_release", "uint8_t %(uint8_t,uint8_t,uint8_t,uint8_t,uint8_t)"),
            ("dww_fiat_cancel", "uint8_t %(uint8_t,uint8_t,uint8_t,uint64_t,uint64_t)"),
        ],
        "fiatrelease",
    );
}

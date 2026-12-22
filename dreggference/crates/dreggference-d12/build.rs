//! Link the exports of dreggference/lean/Dreggference/D12Room.lean. There is no Rust copy of any
//! of these decisions, so a host without the pinned Lean toolchain cannot build this crate.
use std::path::Path;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    lean_c_link::link(
        &Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../lean"),
        "Dreggference/D12Room.lean",
        &[
            ("dww_d12_room", "uint8_t %(uint64_t,uint64_t,uint64_t,uint64_t)"),
            ("dww_d12_split", "uint64_t %(uint64_t,uint64_t)"),
            ("dww_d12_onward", "uint64_t %(uint64_t,uint64_t,uint64_t)"),
            ("dww_d12_reserved", "uint64_t %(uint64_t,uint64_t)"),
            (
                "dww_d12_step",
                "uint8_t %(uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,\
                 uint8_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
            ),
            (
                "dww_d12_auction",
                "uint8_t %(uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint8_t,uint64_t,uint64_t,uint64_t,\
                 uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t)",
            ),
        ],
        "d12room",
    );
}

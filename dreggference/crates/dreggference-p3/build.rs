//! Pin both public graphs before building. No private fixture data.
mod exit_plan;
use sha2::{Digest, Sha256};
use std::{env, fs, path::PathBuf};
fn pinned(path: &str, expected: &str) -> Vec<u8> {
    println!("cargo:rerun-if-changed={path}");
    let raw = fs::read(path).unwrap();
    assert_eq!(format!("{:x}", Sha256::digest(&raw)), expected, "{path}");
    raw
}
fn main() {
    println!("cargo:rerun-if-changed=exit_plan.rs");
    println!("cargo:rerun-if-changed=build.rs");
    for flag in [
        "workshop_p3",
        "p3_folded",
        "p3_rate8",
        "p3_rank_check",
        "p3_salted",
        "exit_private",
    ] {
        println!("cargo:rustc-check-cfg=cfg({flag})");
        println!("cargo:rustc-cfg={flag}");
    }
    for flag in [
        "p3_cosets",
        "p3_privacy_test",
        "p3_stream_salts",
        "exit_two_trees",
    ] {
        println!("cargo:rustc-check-cfg=cfg({flag})");
    }
    pinned(
        "../../lean/Dreggference/Evm/P3S03Graph.bin",
        "1d442a705c54cdfa53c34764d97e866526281c5f6a2e13340a32c1dcc5536522",
    );
    let graph = pinned(
        "../../lean/Dreggference/Evm/ExitP.json",
        "bf5097e79ea21adb19be2be70697b0a2b064d78f26a9d267ccb0727dcf6f21d2",
    );
    let file = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("exit.bin");
    fs::write(&file, exit_plan::encode(&graph)).unwrap();
    println!("cargo:rustc-env=EXIT_PRIVATE_PLAN={}", file.display());
}

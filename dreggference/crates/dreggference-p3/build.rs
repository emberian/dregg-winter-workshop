//! Pin both public graphs before building, and require the S03 key Lean
//! links the deployment to be the key this crate proves under. No private
//! fixture data.
mod exit_plan;
#[path = "src/p3_key.rs"]
mod key;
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
    ] {
        println!("cargo:rustc-check-cfg=cfg({flag})");
    }
    let s03 = pinned(
        "../../lean/Dreggference/Evm/P3S03Graph.bin",
        "1d442a705c54cdfa53c34764d97e866526281c5f6a2e13340a32c1dcc5536522",
    );
    // P3LocalLink.vk is P3S03Forms.key, which emit-p3-graphs writes and
    // P3GraphPins compares with the graph file; `program` hashes the same
    // preimage at rate 8.
    let path = "../../lean/Dreggference/Evm/P3S03Graph.key";
    println!("cargo:rerun-if-changed={path}");
    let lean = fs::read(path).unwrap();
    let mut ours = [0u8; 32];
    let mut keccak = tiny_keccak::Keccak::v256();
    tiny_keccak::Hasher::update(&mut keccak, &key::preimage(&s03, 8));
    tiny_keccak::Hasher::finalize(keccak, &mut ours);
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    assert_eq!(
        hex(&lean),
        hex(&ours),
        "the S03 key Lean links (P3S03Graph.key) differs from the key of P3S03Graph.bin"
    );
    let graph = pinned(
        "../../lean/Dreggference/Evm/ExitP.json",
        "b740d6c2d657a30d930079d873234cd41f242d4477f3eaf0c212a351ae1588d6",
    );
    let file = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("exit.bin");
    fs::write(&file, exit_plan::encode(&graph)).unwrap();
    println!("cargo:rustc-env=EXIT_PRIVATE_PLAN={}", file.display());
}

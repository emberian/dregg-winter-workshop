#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
use tiny_keccak::{Hasher, Keccak};
// keccak chain: h <- Keccak-256(h), N times, from 32 zero bytes (software Keccak-f, no precompile).
fn run() -> usize {
    let n: u32 = opaque(1000);
    let mut h = [0u8; 32];
    marker(1);
    for _ in 0..n { let mut k = Keccak::v256(); k.update(&h); k.finalize(&mut h); }
    marker(2);
    write_hex(&h);
    0
}
entry!(run);

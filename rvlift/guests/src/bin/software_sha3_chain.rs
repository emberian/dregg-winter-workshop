#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
use tiny_keccak::{Hasher, Keccak};
// Binary Jolt's software-sha3-chain workload: h <- Keccak-256(h) from 32 bytes of 5, n = 274 times (their 2^22-cycle
// input), software Keccak-f (tiny-keccak here, RustCrypto sha3 0.12.0 there).
fn run() -> usize {
    let n: u32 = opaque(274);
    let mut h = [5u8; 32];
    marker(1);
    for _ in 0..n { let mut k = Keccak::v256(); k.update(&h); k.finalize(&mut h); }
    marker(2);
    write_hex(&h);
    0
}
entry!(run);

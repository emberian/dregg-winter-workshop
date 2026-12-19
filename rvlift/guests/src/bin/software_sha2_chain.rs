#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
use sha2::{Digest, Sha256};
// Binary Jolt's software-sha2-chain workload: h <- SHA-256(h) from 32 bytes of 5, n = 1,173 times (their 2^22-cycle
// input), software SHA-256 (RustCrypto sha2, no precompile; theirs is sha2 0.11.0, ours 0.10.9).
fn run() -> usize {
    let n: u32 = opaque(1173);
    let mut h = [5u8; 32];
    marker(1);
    for _ in 0..n { h = Sha256::digest(h).into(); }
    marker(2);
    write_hex(&h);
    0
}
entry!(run);

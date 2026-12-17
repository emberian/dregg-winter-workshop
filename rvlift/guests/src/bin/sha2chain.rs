#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
use sha2::{Digest, Sha256};
// sha2 chain: h <- SHA-256(h), N times, from 32 zero bytes (software SHA-256, no precompile).
fn run() -> usize {
    let n: u32 = opaque(1000);
    let mut h = [0u8; 32];
    marker(1);
    for _ in 0..n { h = Sha256::digest(h).into(); }
    marker(2);
    write_hex(&h);
    0
}
entry!(run);

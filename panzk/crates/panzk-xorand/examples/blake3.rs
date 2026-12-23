//! Throughput and proof-size benchmark of the binary-spine `BLAKE3` coprocessor
//! (`XorAndCo` plain and `run_hidden` + `Uniform` zero-knowledge).
//!
//! Run with `-C target-cpu=native` so `GF(2^64)` carry-less multiplications lower to hardware
//! `pclmulqdq` / `pmull`:
//! ```text
//! RUSTFLAGS="-C target-cpu=native" cargo run --release -p panzk-xorand --example blake3
//! ```

use std::time::{Duration, Instant};

use dsig_binfield::BinTarget;
use dsig_field::rng::XofRng;
use panzk_xorand::blake3::{
    CHUNK_END, CHUNK_START, IV, ROOT, blake3_compress, prove_blake3_compress,
    prove_blake3_compress_zk, verify_blake3_compress, verify_blake3_compress_zk,
};

const TARGET: BinTarget = BinTarget::Qrom128;

fn median(mut v: Vec<Duration>) -> Duration {
    v.sort();
    v[v.len() / 2]
}

fn bench_blake3(runs: usize) {
    let c = blake3_compress();
    println!(
        "[blake3_compress] inputs={} rows={} wires={} seg=2^{}",
        c.inputs(),
        c.rows().len(),
        c.wires(),
        c.segment_vars(),
    );
    let mut rng = XofRng::from_seed([0x11; 32]);
    let mut block = [0u8; 64];
    rng.fill(&mut block);
    let flags = CHUNK_START | CHUNK_END | ROOT;

    let mut plain_prove = Vec::with_capacity(runs);
    let mut plain_verify = Vec::with_capacity(runs);
    let mut plain_bytes = [0usize; 4];
    for _ in 0..runs {
        let t0 = Instant::now();
        let (digest, proof) = prove_blake3_compress(&IV, &block, 0, 64, flags, TARGET, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        plain_prove.push(t0.elapsed());
        let t1 = Instant::now();
        verify_blake3_compress(&IV, 0, 64, flags, &digest, &proof, TARGET, dsig_binfield::Destination::Offchain).unwrap();
        plain_verify.push(t1.elapsed());
        plain_bytes = [
            proof.byte_len(),
            proof.co_proof.byte_len(),
            proof.wiring_proof.byte_len(),
            proof.opening.byte_len(),
        ];
    }
    println!(
        "  blake3 plain (XorAndCo):   prove={:?} verify={:?} total={} B (co={} B, wiring={} B, opening={} B)",
        median(plain_prove),
        median(plain_verify),
        plain_bytes[0],
        plain_bytes[1],
        plain_bytes[2],
        plain_bytes[3],
    );

    let mut zk_prove = Vec::with_capacity(runs);
    let mut zk_verify = Vec::with_capacity(runs);
    let mut zk_bytes = [0usize; 4];
    for _ in 0..runs {
        let t0 = Instant::now();
        let (digest, proof) = prove_blake3_compress_zk(&IV, &block, 0, 64, flags, &mut rng).unwrap();
        zk_prove.push(t0.elapsed());
        let t1 = Instant::now();
        verify_blake3_compress_zk(&IV, 0, 64, flags, &digest, &proof).unwrap();
        zk_verify.push(t1.elapsed());
        zk_bytes = [
            proof.byte_len(),
            proof.co_proof.byte_len(),
            proof.wiring_proof.inner().byte_len() + proof.wiring_proof.added_bytes(),
            proof.opening.byte_len(),
        ];
    }
    println!(
        "  blake3 zk    (run_hidden+Uniform): prove={:?} verify={:?} total={} B (co={} B, wiring={} B, opening={} B)",
        median(zk_prove),
        median(zk_verify),
        zk_bytes[0],
        zk_bytes[1],
        zk_bytes[2],
        zk_bytes[3],
    );
}

fn main() {
    let runs: usize = std::env::var("RUNS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    println!("=== panzk-xorand binary-spine coprocessor benchmarks (RUNS={runs}) ===");
    bench_blake3(runs);
}

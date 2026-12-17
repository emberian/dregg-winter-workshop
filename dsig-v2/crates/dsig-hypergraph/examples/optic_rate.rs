//! `cargo run --release -p dsig-hypergraph --example optic_rate [public|witness]..`
//!
//! What one ternary projection costs the hypergraph crate's two projection proofs, at the
//! shapes of `Ternary-Bonsai-2-2B` (`d = 2048`, `inter = 6144`). The provers take a Hadamard
//! block with an integer square root, so the bench uses 1024 for the model's 512; the cost per
//! trit does not depend on it.
//!
//! * `public`: [`prove_bonsai_public_optic`], public trits; the receiver pulls the cotangent
//!   through every trit, so its work is linear in the matrix.
//! * `witness`: [`prove_bonsai_witness_trits`], trits committed with the proof (the receiver's
//!   work is the sum-checks and two WHIR openings); power-of-two shapes only.
//!
//! Each line: shape, trits, prove and verify milliseconds, proof bytes, and nanoseconds of
//! proving per trit. Inputs are uniform in `F_p`, which costs the prover what any input does.

use std::time::Instant;

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::ternary_bonsai::{
    TernaryGroupMatrix, prove_bonsai_public_optic, prove_bonsai_witness_trits, verify_bonsai_public_optic,
    verify_bonsai_witness_trits,
};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn public(rows: usize, cols: usize, block: usize) {
    let mat = TernaryGroupMatrix::sample_bonsai_layer(rows, cols, 0x2b2b);
    let mut rng = SplitMix64::new(5);
    let x: Vec<Fp> = (0..cols).map(|_| rng.fp()).collect();
    let digest = mat.transcript_digest();
    let t0 = Instant::now();
    let (y, pf, _) =
        prove_bonsai_public_optic(&mat, &x, block, &digest, &mut Transcript::new(b"rate"), &mut XofRng::from_seed([1; 32]))
            .expect("prove");
    let tp = ms(t0);
    let t1 = Instant::now();
    verify_bonsai_public_optic(&mat, &y, block, &digest, &pf, &mut Transcript::new(b"rate")).expect("verify");
    let tv = ms(t1);
    let n = rows * cols;
    println!(
        "public  {rows}x{cols}: {n} trits | prove {tp:.1} ms ({:.2} ns/trit), verify {tv:.1} ms, proof {} B",
        tp * 1e6 / n as f64,
        pf.size_bytes()
    );
}

fn witness(rows: usize, cols: usize, block: usize) {
    let mut rng = SplitMix64::new(9);
    let n = rows * cols;
    let w: Vec<Fp> = (0..n)
        .map(|_| match rng.next_u64() % 3 {
            0 => Fp::ZERO,
            1 => Fp::ONE,
            _ => Fp::ZERO - Fp::ONE,
        })
        .collect();
    let scales: Vec<Fp> = (0..rows * (cols / 128)).map(|_| Fp::new((rng.next_u64() & 0x7FF) + 1)).collect();
    let signs: Vec<i8> = (0..cols).map(|_| if rng.next_u64() & 1 == 0 { 1 } else { -1 }).collect();
    let x: Vec<Fp> = (0..cols).map(|_| rng.fp()).collect();
    let t0 = Instant::now();
    let (y, pf) = prove_bonsai_witness_trits(
        rows, cols, &w, &scales, &signs, &x, block, &mut Transcript::new(b"rate"), &mut XofRng::from_seed([2; 32]),
    )
    .expect("prove");
    let tp = ms(t0);
    let t1 = Instant::now();
    verify_bonsai_witness_trits(
        rows, cols, &scales, &signs, &y, block, &pf.x_commitment, &pf.w_commitment, &pf, &mut Transcript::new(b"rate"),
    )
    .expect("verify");
    let tv = ms(t1);
    println!(
        "witness {rows}x{cols}: {n} trits | prove {tp:.1} ms ({:.2} ns/trit), verify {tv:.1} ms",
        tp * 1e6 / n as f64
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let all = args.is_empty();
    if all || args.iter().any(|a| a == "public") {
        // The 2B projections: GDN in (qkv ‖ z), out, gate ‖ up, down, attention in, the LM head.
        for (rows, cols) in [(8192, 2048), (2048, 2048), (12288, 2048), (2048, 6144), (5120, 2048), (248_320, 2048)] {
            public(rows, cols, 1024);
        }
    }
    if all || args.iter().any(|a| a == "witness") {
        for (rows, cols) in [(2048, 2048), (8192, 2048), (2048, 8192)] {
            witness(rows, cols, 1024);
        }
    }
}

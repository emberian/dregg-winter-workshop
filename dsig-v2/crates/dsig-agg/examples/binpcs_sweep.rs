//! `BinPcs` over the shapes it admits: for each rate `2^-r`, folding arity `2^f` and soundness
//! target, the queries, the proof bytes and the commit, open and verify times of a three-claim
//! opening of one packed bit table (the aggregate's: two `Keccak-GKR` boundary claims and the
//! wiring claim).
//!
//! `cargo run --release -p dsig-agg --example binpcs_sweep [bit_vars]` (default 24; a 1400
//! signature leanXMSS aggregate commits `2^30` bits). The table is pseudorandom: sizes and times
//! do not depend on its content.

use std::time::Instant;

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinPcsParams, BinTarget, BinTranscript, pcs};
use dsig_field::par;

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn main() {
    let bit_vars: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(24);
    let mut x = 0x243f_6a88_85a3_08d3u64;
    let words: Vec<u64> = (0..1usize << (bit_vars - 6))
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        })
        .collect();
    let mut tc = BinTranscript::new(b"binpcs-sweep/claims");
    let claims: Vec<_> = (0..3)
        .map(|_| {
            let z = tc.challenge_exts(bit_vars);
            let v = mle_eval_bits(&words, &z);
            (z, v)
        })
        .collect();
    println!("threads={} bit_vars={bit_vars} claims={}", par::threads(), claims.len());
    println!("target        rate fold queries trees  rbr_bits  proof_KiB  commit_ms  open_ms  verify_ms");
    for (target, name) in [(BinTarget::Qrom128, "qrom128"), (BinTarget::Classical128, "classical128")] {
        for log_inv_rate in 1..=4 {
            for fold in 2..=6 {
                let Ok(params) = BinPcsParams::new(bit_vars, log_inv_rate, fold, target) else { continue };
                let t = Instant::now();
                let (commitment, state) = pcs::commit(&params, &words);
                let commit_ms = ms(t);
                let t = Instant::now();
                let proof = pcs::open(&params, &state, &claims, &mut BinTranscript::new(b"binpcs-sweep")).expect("open");
                let open_ms = ms(t);
                let t = Instant::now();
                pcs::verify(&params, &commitment, &claims, &proof, &mut BinTranscript::new(b"binpcs-sweep")).expect("verify");
                let verify_ms = ms(t);
                println!(
                    "{name:<13} 1/{:<2} {fold:>4} {:>7} {:>5} {:>9.1} {:>10.1} {commit_ms:>10.1} {open_ms:>8.1} {verify_ms:>10.2}",
                    1 << log_inv_rate,
                    params.queries,
                    params.fold_schedule.len(),
                    params.rbr_bits,
                    proof.to_bytes().len() as f64 / 1024.0,
                );
            }
        }
    }
}

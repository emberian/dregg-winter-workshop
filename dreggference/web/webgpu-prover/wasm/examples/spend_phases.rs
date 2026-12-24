// SPDX-License-Identifier: AGPL-3.0-or-later
//! The page's spends proved by the native build of the same prover, to set beside `scripts/spend-phases.mjs`: each as many times as asked, in one process (the first
//! makes the circuit and the key). `DSIG_THREADS` threads; `DSIG_SLAB_TRACE=1 DSIG_PCS_TRACE=1` prints the phases, with `--features opcount` their products and permutations.
//!   cargo run --release --locked --example spend_phases -- [ROUNDS]

use std::time::Instant;

use dregg_webgpu_prover::workload::{PROFILES, job};
use dsig_field::keccak::digest50_framed;

fn main() {
    let rounds: usize = std::env::args().nth(1).map_or(3, |n| n.parse().expect("how many rounds"));
    for (name, profile, l1) in [("a spend, 80 bits", 0, false), ("a spend, 128 bits", 1, false), ("for Solana, 80 bits", 0, true), ("for Solana, 128", 1, true)] {
        let job = job(PROFILES[profile], l1);
        for round in 0..rounds {
            eprintln!("== {name}, round {round}");
            let began = Instant::now();
            let proof = solana2_prover::prove(&job).expect("a proof");
            let ms = began.elapsed().as_secs_f64() * 1e3;
            let digest: String = digest50_framed(b"proof", &[&proof])[..8].iter().map(|b| format!("{b:02x}")).collect();
            println!("{name:<20} round {round} {ms:>8.1} ms  {} bytes {digest}", proof.len());
        }
    }
}

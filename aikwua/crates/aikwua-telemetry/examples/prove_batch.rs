//! Benchmark one hiding cumulative telemetry state-chain epoch under both `Everyday80` (default)
//! and `Standard128` (reference).
//!
//! ```text
//! RUSTFLAGS='-C target-cpu=native' cargo run --release -p aikwua-telemetry --example prove_batch [RUNS]
//! ```

#[path = "../tests/common/mod.rs"]
mod common;

use std::time::{Duration, Instant};

use aikwua_telemetry::SecurityTier;
use aikwua_telemetry::state_chain::{TransitionWitness, prove_epoch, verify_epoch};
use common::{Rng, TestFacility, compliant};

fn median(mut v: Vec<Duration>) -> Duration {
    v.sort();
    v[v.len() / 2]
}

fn bench_tier(tw: &TransitionWitness, tier: SecurityTier, runs: usize) {
    let mut witness_t = Vec::with_capacity(runs);
    let mut prove_t = Vec::with_capacity(runs);
    let mut verify_t = Vec::with_capacity(runs);
    let mut proof_bytes = 0usize;

    for i in 0..runs {
        let (pub_stmt, _, proof, timings) =
            prove_epoch(tw, tier, [i as u8; 32]).expect("epoch proves");
        let t_v = Instant::now();
        verify_epoch(&pub_stmt, &proof, tier).expect("epoch verifies");
        verify_t.push(t_v.elapsed());
        witness_t.push(timings.witness);
        prove_t.push(timings.prove);
        proof_bytes = proof.byte_len();
    }

    println!(
        "{:<11} proof={:>7} B  witness={:>7.2?}  prove={:>8.2?}  verify={:>7.2?}  (median of {runs})",
        tier.name(),
        proof_bytes,
        median(witness_t),
        median(prove_t),
        median(verify_t),
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let runs: usize = args.get(1).map_or(3, |s| s.parse().expect("RUNS"));

    let fac = TestFacility::new(7, 1);
    let mut rng = Rng(99);
    let genesis = fac.genesis(&mut rng);
    let samples = compliant(&mut rng, 128);
    let tw = TransitionWitness {
        samples,
        prev_state: genesis,
        next_salt: rng.salt(),
        meter_key: fac.key,
        host_nonce_commit: fac.diode.epoch_nonce_commit(7, 1),
        max_total_energy: 50_000,
        max_total_high_links: 256,
    };

    println!("aikwua hiding state-chain benchmark (128 private samples, threads={})", dsig_field::par::threads());
    bench_tier(&tw, SecurityTier::Everyday80, runs);
    bench_tier(&tw, SecurityTier::Standard128, runs);
}

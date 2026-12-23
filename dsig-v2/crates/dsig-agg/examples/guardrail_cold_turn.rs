//! Cold and warm cost of a guardrail turn, and of loading the turn circuit.
//!
//! Loads the circuit in a fresh process, then proves and verifies three turns.
//!
//! Run with `cargo run --release -p dsig-agg --example guardrail_cold_turn`; `DSIG_THREADS` sets the
//! prover's worker threads.

use std::hint::black_box;
use std::time::{Duration, Instant};

use dsig_agg::guardrail_envelope::{Accumulator, AgentState, CallTerms, Policy, TURN_SLBC, prove_turn, turn_circuit, verify_turn};
use dsig_field::rng::XofRng;

fn time<T>(f: impl FnOnce() -> T) -> (T, Duration) {
    let t = Instant::now();
    let out = black_box(f());
    (out, t.elapsed())
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

fn main() {
    let (circuit, loaded) = time(turn_circuit);
    println!("turn circuit: {} bytes, {} words, loaded in {:.2} ms", TURN_SLBC.len(), circuit.num_words(), ms(loaded));
    let policy =
        Policy { alpha_fast: 26214, alpha_slow: 3277, tau_fast: 39322, tau_slow: 19661, tier_cut: 16384, spend_cap: 500 };
    let mut rng = XofRng::from_seed([7; 32]);
    let mut state = AgentState::genesis(0b1011, &mut rng);
    let mut acc = Accumulator::new();
    for i in 0..3u8 {
        let leaf = acc.append(state.commitment()).unwrap();
        let path = acc.path(leaf).unwrap();
        let root = acc.root();
        let terms = CallTerms { score_q16: 9_000, cost: 10, tool: 0 };
        let context = [b"call-".as_slice(), &[i]].concat();
        let ((proof, next), proved) =
            time(|| prove_turn(&policy, &state, &path, &root, &context, &terms, &mut rng).unwrap());
        let (ok, verified) = time(|| verify_turn(&policy, &proof, &context));
        ok.unwrap();
        println!("turn {i}: prove {:.2} ms, verify {:.2} ms, proof {} bytes", ms(proved), ms(verified), proof.proof.to_bytes().len());
        state = next;
    }
}

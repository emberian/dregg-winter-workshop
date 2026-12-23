//! Where the bytes of a guardrail turn proof go: the commitment and its opening against the
//! arguments that reduce the circuit to it.
//!
//! `cargo run --release -p dsig-compress --example guardrail_split`

use dsig_agg::guardrail_envelope::{AgentState, CallTerms, Policy, Provider, prove_genesis, prove_turn};
use dsig_field::rng::XofRng;

fn main() {
    let policy = Policy { alpha_fast: 26214, alpha_slow: 3277, tau_fast: 39322, tau_slow: 19661, tier_cut: 16384, spend_cap: 500 };
    let mut rng = XofRng::from_seed([7; 32]);
    let mut provider = Provider::new(policy, &[0x5d; 32]);
    let state = AgentState::genesis(0b1011, &mut rng);
    let genesis = prove_genesis(&state, &mut rng).unwrap();
    let leaf = provider.register(&genesis, 0b1011, 1_000).unwrap();
    let path = provider.path(leaf).unwrap();
    let terms = CallTerms { score_q16: 1000, cost: 3, tool: 1 };
    let (turn, _) = prove_turn(provider.policy(), &state, &path, &provider.root(), b"guardrail-split", &terms, &mut rng).unwrap();

    let (total, opening) = (turn.proof.byte_len(), turn.proof.opening.byte_len());
    let kib = |b: usize| b as f64 / 1024.0;
    println!("guardrail turn proof: {:.1} KiB", kib(total));
    println!("  commitment and opening: {:.1} KiB ({:.1}%)", kib(opening), 100.0 * opening as f64 / total as f64);
    println!("  arguments over the rows and the wiring: {:.1} KiB", kib(total - opening));
}

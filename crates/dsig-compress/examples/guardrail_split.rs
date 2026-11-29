//! Where the bytes of a guardrail turn proof go: the HVZK WHIR openings and commitments against
//! the PIOP transcript they bind. This is the "before" of an outer wrap of the turn; the wrap
//! itself is not built, because the lattice layer is not hiding (see `notes/compress.md`).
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

    let p = &turn.proof;
    let total = p.to_bytes().len();
    let table_openings: Vec<usize> = p.table_whir_proofs.iter().map(|w| w.to_bytes().len()).collect();
    let libra = p.libra_whir_proof.to_bytes().len();
    let psi = p.psi_whir_proof.as_ref().map_or(0, |w| w.to_bytes().len());
    let commits: usize = p.table_commits.iter().map(|c| c.to_bytes().len()).sum::<usize>()
        + p.libra_commit.to_bytes().len()
        + p.psi_commit.as_ref().map_or(0, |c| c.to_bytes().len());
    let openings = table_openings.iter().sum::<usize>() + libra + psi;
    let kib = |b: usize| b as f64 / 1024.0;
    println!("guardrail turn proof: {:.1} KiB", kib(total));
    println!("  WHIR openings: {:.1} KiB ({:.1}%)", kib(openings), 100.0 * openings as f64 / total as f64);
    for (i, b) in table_openings.iter().enumerate() {
        println!("    table {i}: {:.1} KiB", kib(*b));
    }
    println!("    Libra masks: {:.1} KiB", kib(libra));
    println!("    inverse columns: {:.1} KiB", kib(psi));
    println!("  WHIR commitments: {:.1} KiB", kib(commits));
    println!("  PIOP transcript (sumchecks, evaluations, framing): {:.1} KiB", kib(total - openings - commits));
}

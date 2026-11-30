//! The `dsig-agg` descriptors.
//!
//! Guardrail: the fills are `guardrail_envelope::{turn_witness, genesis_witness}`, the
//! assignments `prove_turn` and `prove_genesis` prove. A turn mutation is the module's own
//! attack: the unchecked prover's assignment for a claim the policy forbids (overspending, a
//! shaved average, a missing capability, a state outside the accumulator, a swapped secret).

use dsig_agg::guardrail_envelope::{
    self as ge, Accumulator, AgentState, CallTerms, MerklePath, Policy, TurnPublic, call_challenge, tier_of,
};
use dsig_field::Fp;
use dsig_field::rng::XofRng;

use crate::{Breaks, Case, Cols, Entry, mutate};

pub fn entries() -> Vec<Entry> {
    vec![
        Entry {
            name: "guardrail_genesis",
            path: "crates/dsig-agg/descriptors/guardrail_genesis.dsig.cbor",
            cbor: include_bytes!("../../dsig-agg/descriptors/guardrail_genesis.dsig.cbor"),
            heavy: false,
            descriptor: ge::genesis_descriptor,
            cases: genesis_cases,
        },
        Entry {
            name: "guardrail_turn",
            path: "crates/dsig-agg/descriptors/guardrail_turn.dsig.cbor",
            cbor: include_bytes!("../../dsig-agg/descriptors/guardrail_turn.dsig.cbor"),
            heavy: false,
            descriptor: ge::turn_descriptor,
            cases: turn_cases,
        },
    ]
}

// ---- guardrail_genesis ----

fn genesis_cases() -> Vec<Case> {
    let mut rng = XofRng::from_seed([7; 32]);
    let state = AgentState::genesis(0b1011, &mut rng);
    let honest = Cols::from_witness(&ge::genesis_witness(&state).expect("genesis witness"));
    vec![
        // `registration_checks_..`: a deposit key the secret is not the preimage of.
        mutate(&honest, "other_deposit_key", Breaks::Constraint("linmem:hash_io"), |c| {
            for row in 0..2 {
                let v = c.get("gen", "pk_0", row);
                c.set("gen", "pk_0", row, v + Fp::ONE);
            }
        }),
        // A first-round S-box output that is not the S-box of its input.
        mutate(&honest, "forged_sbox", Breaks::Constraint("gate:sbox_f0_0"), |c| {
            let v = c.get("perm", "f0_0", 0);
            c.set("perm", "f0_0", 0, v + Fp::ONE);
        }),
        Case::honest(honest),
    ]
}

// ---- guardrail_turn (the module's test fixture: a state at leaf 2 of five, mid-history) ----

const CONTEXT: &[u8] = b"satkat";

struct Turn {
    policy: Policy,
    state: AgentState,
    next: AgentState,
    path: MerklePath,
    public: TurnPublic,
}

fn fixture() -> Turn {
    let mut rng = XofRng::from_seed([42; 32]);
    let policy = Policy { alpha_fast: 26214, alpha_slow: 3277, tau_fast: 39322, tau_slow: 19661, tier_cut: 16384, spend_cap: 500 };
    let mut state = AgentState::genesis(0b0101, &mut rng);
    (state.epoch, state.spend_total, state.ewma_fast_q16, state.ewma_slow_q16) = (7, 300, 30_000, 12_000);
    let mut acc = Accumulator::new();
    for i in 0..5u64 {
        let leaf = if i == 2 { state.commitment() } else { [Fp::new(i + 1); 4] };
        acc.append(leaf).expect("room in the accumulator");
    }
    let path = acc.path(2).expect("leaf 2");
    let terms = CallTerms { score_q16: 40_000, cost: 150, tool: 2 };
    let next = state.step(&policy, &terms, [rng.fp(), rng.fp()]).expect("an allowed step");
    let public = TurnPublic {
        root: acc.root(),
        nullifier: state.nullifier(),
        next_commitment: next.commitment(),
        slash_tag: [Fp::ZERO; 4],
        tier: tier_of(&policy, next.ewma_fast_q16),
        terms,
    };
    Turn { policy, state, next, path, public }
}

/// The unchecked prover's assignment for the fixture after `f`, with the public values a
/// verifier recomputes (as the module's `accepted` test helper does).
fn turn_case(name: &'static str, breaks: Breaks, f: impl FnOnce(&mut Turn)) -> Case {
    let mut t = fixture();
    f(&mut t);
    t.public.next_commitment = t.next.commitment();
    let p = &t.public;
    let x = call_challenge(CONTEXT, &p.root, &p.nullifier, &p.next_commitment, &p.terms);
    t.public.slash_tag = t.state.slash_tag(x);
    let w = ge::turn_witness(&t.policy, &t.state, &t.next, &t.path, &t.public, x).expect("turn witness");
    Case { name, breaks, cols: Cols::from_witness(&w) }
}

fn turn_cases() -> Vec<Case> {
    vec![
        // 300 + 150 = 450 over a cap of 449.
        turn_case("overspend", Breaks::Constraint("gate:spend_below_cap"), |t| t.policy.spend_cap = 449),
        // The successor's fast average one below the update.
        turn_case("shaved_average", Breaks::Constraint("gate:ewma_f_update"), |t| t.next.ewma_fast_q16 -= 1),
        // Tool 1 is outside the mask 0b0101.
        turn_case("missing_capability", Breaks::Constraint("gate:cap_tool"), |t| t.public.terms.tool = 1),
        // The state's own path under a root it does not lead to.
        turn_case("outside_accumulator", Breaks::Constraint("linmem:merkle_chain"), |t| t.public.root[0] += Fp::ONE),
        // The successor carries a different slash secret.
        turn_case("swapped_secret", Breaks::Constraint("linmem:hash_io"), |t| t.next.slash_secret_base[0] += Fp::ONE),
        turn_case("honest", Breaks::Nothing, |_| ()),
    ]
}

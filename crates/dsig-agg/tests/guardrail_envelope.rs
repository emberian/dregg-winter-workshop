//! Stateful guardrail envelopes end to end: registration, sequential turns, the notarized
//! accumulator, rollback slashing, and rejection of tampered or mismatched turns.

use std::time::Instant;

use dsig_agg::guardrail_envelope::{
    AgentState, CallTerms, Policy, ProveError, Provider, Reject, StepError, TurnProof, VerifyError, call_challenge,
    deposit_key, extract_slash_secret, prove_genesis, prove_turn, tier_of, verify_genesis, verify_turn,
};
use dsig_field::Fp;
use dsig_field::rng::XofRng;

const GRANTED: u32 = 0b1011;
const DEPOSIT: u64 = 1_000;

fn policy() -> Policy {
    Policy { alpha_fast: 26214, alpha_slow: 3277, tau_fast: 39322, tau_slow: 19661, tier_cut: 16384, spend_cap: 500 }
}

fn terms(score_q16: u32, cost: u64, tool: u8) -> CallTerms {
    CallTerms { score_q16, cost, tool }
}

/// A provider with one registered agent; returns the agent's state and leaf.
fn registered(seed: u8) -> (Provider, AgentState, u64, XofRng) {
    let mut rng = XofRng::from_seed([seed; 32]);
    let mut provider = Provider::new(policy(), &[seed ^ 0x5a; 32], 64);
    let state = AgentState::genesis(GRANTED, &mut rng);
    let genesis = prove_genesis(&state, &mut rng).unwrap();
    let leaf = provider.register(&genesis, GRANTED, DEPOSIT).unwrap();
    (provider, state, leaf, rng)
}

fn turn(
    provider: &Provider,
    state: &AgentState,
    leaf: u64,
    context: &[u8],
    terms: &CallTerms,
    rng: &mut XofRng,
) -> (TurnProof, AgentState) {
    let path = provider.path(leaf).unwrap();
    prove_turn(provider.policy(), state, &path, &provider.root(), context, terms, rng).unwrap()
}

#[test]
fn sequential_turns_update_the_hidden_state() {
    let (mut provider, mut state, mut leaf, mut rng) = registered(1);
    let checkpoint = provider.checkpoint().unwrap();
    assert!(checkpoint.verify(&provider.notary_key()));
    assert_eq!(provider.path(leaf).unwrap().root(&state.commitment()), checkpoint.root);

    let calls = [terms(9_000, 40, 0), terms(30_000, 60, 1), terms(52_000, 100, 3)];
    let mut seen_nullifiers = Vec::new();
    for (i, call) in calls.iter().enumerate() {
        let context = [b"call-".as_slice(), &[i as u8]].concat();
        let started = Instant::now();
        let (proof, next) = turn(&provider, &state, leaf, &context, call, &mut rng);
        let proved = started.elapsed();
        let started = Instant::now();
        let receipt = provider.accept_turn(&proof, &context, call).unwrap();
        println!(
            "turn {i}: prove {proved:?}, verify+accept {:?}, proof {} bytes",
            started.elapsed(),
            proof.proof.to_bytes().len()
        );
        assert_eq!(receipt.tier, tier_of(provider.policy(), next.ewma_fast_q16));
        assert_eq!(next.epoch, state.epoch + 1);
        assert_eq!(next.spend_total, state.spend_total + call.cost);
        assert!(!seen_nullifiers.contains(&proof.public.nullifier));
        seen_nullifiers.push(proof.public.nullifier);
        (state, leaf) = (next, receipt.leaf);
    }
    assert_eq!(state.spend_total, 200);
    // (26214 * 9000) >> 16 = 3599; then ((39322 * 3599) + 26214 * 30000) >> 16 = 14159; ...
    assert_eq!(state.ewma_fast_q16, 29295);
    assert_eq!(tier_of(provider.policy(), state.ewma_fast_q16), 1);
    assert_eq!(provider.deposit(&state.deposit_key()).unwrap().slashed, false);
}

#[test]
fn reusing_a_state_for_a_second_call_slashes_the_deposit() {
    let (mut provider, state, leaf, mut rng) = registered(2);
    let call = terms(1_000, 10, 0);
    let (first, next) = turn(&provider, &state, leaf, b"call A", &call, &mut rng);
    let receipt = provider.accept_turn(&first, b"call A", &call).unwrap();

    // The same turn again is a replay, not a second use.
    assert_eq!(provider.accept_turn(&first, b"call A", &call), Err(Reject::Replay));
    assert!(!provider.deposit(&state.deposit_key()).unwrap().slashed);

    // The old state, rolled back, for a different call: same nullifier, a second line point.
    let (second, _) = turn(&provider, &state, leaf, b"call B", &call, &mut rng);
    assert_eq!(second.public.nullifier, first.public.nullifier);
    assert_ne!(second.public.next_commitment, first.public.next_commitment);
    let Err(Reject::DoubleSpend(evidence)) = provider.accept_turn(&second, b"call B", &call) else {
        panic!("a second use must be a double spend");
    };
    assert_eq!(evidence.secret, state.slash_secret_base);
    assert_eq!(evidence.deposit_key, deposit_key(&state.slash_secret_base));
    assert_eq!(evidence.slashed, Some(DEPOSIT));
    assert!(provider.deposit(&state.deposit_key()).unwrap().slashed);

    // Anyone holding both transcripts extracts the same secret.
    let x = |t: &TurnProof, context: &[u8]| {
        call_challenge(context, &t.public.root, &t.public.nullifier, &t.public.next_commitment, &t.public.terms)
    };
    let extracted =
        extract_slash_secret(x(&first, b"call A"), &first.public.slash_tag, x(&second, b"call B"), &second.public.slash_tag);
    assert_eq!(extracted, Some(state.slash_secret_base));

    // The successor of the slashed agent is refused from now on.
    let (third, _) = turn(&provider, &next, receipt.leaf, b"call C", &call, &mut rng);
    assert_eq!(provider.accept_turn(&third, b"call C", &call), Err(Reject::Revoked));
}

#[test]
fn a_single_use_leaves_the_deposit_and_the_secret_alone() {
    let (mut provider, state, leaf, mut rng) = registered(3);
    let call = terms(2_000, 5, 1);
    let (proof, _) = turn(&provider, &state, leaf, b"only", &call, &mut rng);
    provider.accept_turn(&proof, b"only", &call).unwrap();
    assert!(!provider.deposit(&state.deposit_key()).unwrap().slashed);
    let public = &proof.public;
    for limb in 0..4 {
        assert_ne!(public.slash_tag[limb], state.slash_secret_base[limb]);
        assert!(!public.nullifier.contains(&state.slash_secret_base[limb]));
    }
    let leaked = [public.root, public.nullifier, public.next_commitment, public.slash_tag].concat();
    assert!(!leaked.contains(&Fp::new(state.epoch)) || state.epoch == 0);
    assert_ne!(public.next_commitment, state.commitment());
}

#[test]
fn the_prover_refuses_turns_the_policy_forbids() {
    let (provider, state, leaf, mut rng) = registered(4);
    let path = provider.path(leaf).unwrap();
    let root = provider.root();
    let mut refuse = |call: CallTerms| {
        prove_turn(provider.policy(), &state, &path, &root, b"x", &call, &mut rng).map(|_| ()).unwrap_err()
    };
    assert_eq!(refuse(terms(1_000, 501, 0)), ProveError::Step(StepError::SpendCap));
    assert_eq!(refuse(terms(1_000, 1, 2)), ProveError::Step(StepError::Capability));
    assert_eq!(refuse(terms(65_536, 1, 0)), ProveError::Step(StepError::CallRange));
    assert_eq!(refuse(terms(1_000, 1, 32)), ProveError::Step(StepError::CallRange));

    let mut far = policy();
    far.tau_fast = 20_000;
    far.tau_slow = 65_536;
    let got = prove_turn(&far, &state, &path, &root, b"x", &terms(60_000, 1, 0), &mut rng).map(|_| ());
    assert_eq!(got, Err(ProveError::Step(StepError::FastThreshold)));

    // One maximal score from zero: fast 26213 stays under 39322, slow 3276 reaches 3000.
    let mut slow = policy();
    slow.tau_slow = 3_000;
    let got = prove_turn(&slow, &state, &path, &root, b"x", &terms(65_535, 1, 0), &mut rng).map(|_| ());
    assert_eq!(got, Err(ProveError::Step(StepError::SlowThreshold)));

    let mut stray = path.clone();
    stray.siblings[3][0] += Fp::ONE;
    let got = prove_turn(provider.policy(), &state, &stray, &root, b"x", &terms(1_000, 1, 0), &mut rng).map(|_| ());
    assert_eq!(got, Err(ProveError::NotInTree));
}

#[test]
fn tampered_turns_are_rejected() {
    let (mut provider, state, leaf, mut rng) = registered(5);
    let call = terms(20_000, 25, 3);
    let (proof, _) = turn(&provider, &state, leaf, b"ctx", &call, &mut rng);
    let policy = *provider.policy();
    assert_eq!(verify_turn(&policy, &proof, b"ctx"), Ok(()));

    let rejected = |t: &TurnProof, context: &[u8], p: &Policy| matches!(verify_turn(p, t, context), Err(VerifyError::Proof(_)));
    let mutated = |f: &dyn Fn(&mut TurnProof)| {
        let mut t = proof.clone();
        f(&mut t);
        t
    };

    assert!(rejected(&proof, b"other ctx", &policy));
    assert!(rejected(&mutated(&|t| t.public.next_commitment[0] += Fp::ONE), b"ctx", &policy));
    assert!(rejected(&mutated(&|t| t.public.nullifier[2] += Fp::ONE), b"ctx", &policy));
    assert!(rejected(&mutated(&|t| t.public.root[1] += Fp::ONE), b"ctx", &policy));
    assert!(rejected(&mutated(&|t| t.public.slash_tag[3] += Fp::ONE), b"ctx", &policy));
    assert!(rejected(&mutated(&|t| t.public.tier ^= 1), b"ctx", &policy));
    assert!(rejected(&mutated(&|t| t.public.terms.score_q16 -= 1), b"ctx", &policy));
    assert!(rejected(&mutated(&|t| t.public.terms.cost -= 1), b"ctx", &policy));
    assert!(rejected(&mutated(&|t| t.public.terms.tool = 0), b"ctx", &policy));

    // The same proof under a laxer or stricter policy is a different statement.
    for change in [
        (|p: &mut Policy| p.spend_cap += 1) as fn(&mut Policy),
        |p| p.alpha_fast += 1,
        |p| p.alpha_slow -= 1,
        |p| p.tau_fast -= 1,
        |p| p.tau_slow += 1,
        |p| p.tier_cut += 1,
    ] {
        let mut other = policy;
        change(&mut other);
        assert!(rejected(&proof, b"ctx", &other));
    }

    assert_eq!(verify_turn(&policy, &mutated(&|t| t.public.tier = 2), b"ctx"), Err(VerifyError::PublicRange));
    assert_eq!(verify_turn(&policy, &mutated(&|t| t.public.terms.tool = 32), b"ctx"), Err(VerifyError::PublicRange));

    // The provider checks the terms it issued and the roots it produced.
    assert_eq!(
        provider.accept_turn(&proof, b"ctx", &terms(20_001, 25, 3)),
        Err(Reject::Verify(VerifyError::PublicRange))
    );
    let mut other_provider = registered(6).0;
    assert_eq!(other_provider.accept_turn(&proof, b"ctx", &call), Err(Reject::UnknownRoot));
    provider.accept_turn(&proof, b"ctx", &call).unwrap();
}

#[test]
fn registration_checks_the_grant_the_proof_and_the_deposit_key() {
    let mut rng = XofRng::from_seed([9; 32]);
    let mut provider = Provider::new(policy(), &[10; 32], 8);
    let state = AgentState::genesis(GRANTED, &mut rng);
    let started = Instant::now();
    let genesis = prove_genesis(&state, &mut rng).unwrap();
    let proved = started.elapsed();
    let started = Instant::now();
    assert_eq!(verify_genesis(&genesis), Ok(()));
    println!("genesis: prove {proved:?}, verify {:?}, proof {} bytes", started.elapsed(), genesis.proof.to_bytes().len());

    assert_eq!(provider.register(&genesis, GRANTED | 4, DEPOSIT), Err(Reject::Capabilities));
    let mut wider = genesis.clone();
    wider.cap_mask = GRANTED | 4;
    assert!(matches!(provider.register(&wider, GRANTED | 4, DEPOSIT), Err(Reject::Verify(VerifyError::Proof(_)))));
    let mut other_key = genesis.clone();
    other_key.deposit_key[0] += Fp::ONE;
    assert!(matches!(verify_genesis(&other_key), Err(VerifyError::Proof(_))));
    let mut other_commitment = genesis.clone();
    other_commitment.commitment[3] += Fp::ONE;
    assert!(matches!(verify_genesis(&other_commitment), Err(VerifyError::Proof(_))));

    provider.register(&genesis, GRANTED, DEPOSIT).unwrap();
    assert_eq!(provider.register(&genesis, GRANTED, DEPOSIT), Err(Reject::DepositKeyTaken));

    // A state that already has history is not a genesis state.
    let mut used = state.clone();
    used.spend_total = 1;
    assert_eq!(prove_genesis(&used, &mut rng).map(|_| ()), Err(ProveError::NotGenesis));
}

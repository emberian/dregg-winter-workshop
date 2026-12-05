//! Stateful guardrail envelopes end to end: registration, sequential turns, the notarized
//! accumulator, rollback slashing, and rejection of tampered or mismatched turns.

use std::time::Instant;

use dsig_agg::guardrail_envelope::{
    Accumulator, AgentState, CallTerms, GenesisProof, IssuerToken, Policy, ProveError, Provider, Reject, SignedRoot,
    StepError, TurnProof, TurnPublic, VerifyError, call_challenge, deposit_key, extract_slash_secret, nullifier_at,
    prove_genesis, prove_turn, tier_of, verify_genesis, verify_turn,
};
use dsig_field::Fp;
use dsig_field::rng::XofRng;
use dsig_piop::ZkPiopProof;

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
    let mut provider = Provider::new(policy(), &[seed ^ 0x5a; 32]);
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
    assert!(!provider.deposit(&state.deposit_key()).unwrap().slashed);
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
        assert_ne!(public.slash_tag.0[limb], state.slash_secret_base[limb]);
        assert!(!public.nullifier.contains(&state.slash_secret_base[limb]));
    }
}

/// The hash outputs and tag limbs a turn publishes.
fn view_elements(public: &TurnPublic) -> Vec<Fp> {
    [public.nullifier.as_slice(), &public.next_commitment, &public.slash_tag.0].concat()
}

/// Every field element an agent keeps private in a state.
fn private_elements(state: &AgentState) -> Vec<Fp> {
    let mut out = vec![
        Fp::new(state.spend_total),
        Fp::new(u64::from(state.ewma_fast_q16)),
        Fp::new(u64::from(state.ewma_slow_q16)),
        Fp::new(u64::from(state.cap_mask)),
    ];
    out.extend_from_slice(&state.slash_secret_base);
    out.extend_from_slice(&state.salt);
    out
}

#[test]
fn views_under_one_root_share_no_element_and_repeat_no_private_value() {
    let mut rng = XofRng::from_seed([21; 32]);
    let policy = policy();
    let call = terms(12_000, 30, 0);
    let a0 = AgentState::genesis(GRANTED, &mut rng);
    let a1 = a0.step(&policy, &call, [rng.fp(), rng.fp()]).unwrap();
    let b0 = AgentState::genesis(GRANTED, &mut rng);
    let mut acc = Accumulator::new();
    for state in [&a0, &a1, &b0] {
        acc.append(state.commitment()).unwrap();
    }
    let root = acc.root();
    let prove = |state: &AgentState, leaf: u64, rng: &mut XofRng| {
        let (proof, next) = prove_turn(&policy, state, &acc.path(leaf).unwrap(), &root, b"same call", &call, rng).unwrap();
        assert_eq!(verify_turn(&policy, &proof, b"same call"), Ok(()));
        (proof, next)
    };
    let turns = [prove(&a0, 0, &mut rng), prove(&a1, 1, &mut rng), prove(&b0, 2, &mut rng)];

    // Same root, same terms, same context: the three views have no element in common.
    let views: Vec<Vec<Fp>> = turns.iter().map(|(t, _)| view_elements(&t.public)).collect();
    let all: Vec<Fp> = views.concat();
    for (i, x) in all.iter().enumerate() {
        assert!(!all[i + 1..].contains(x), "a view element occurs twice");
    }
    // No view repeats a private value of any state involved, nor a spent commitment.
    let mut private = Vec::new();
    for state in [&a0, &a1, &b0] {
        private.extend(private_elements(state));
        private.extend(state.commitment());
    }
    for (_, next) in &turns {
        private.extend(private_elements(next));
    }
    for x in &all {
        assert!(!private.contains(x), "a view element is a private value");
    }
    for (t, _) in &turns {
        assert_eq!(t.public.root, root);
        assert_eq!(t.public.terms, call);
    }

    // Proving one state for one call again: a new salt and blinding, hence a new successor,
    // challenge and tag and different proof bytes; the nullifier is the state's.
    let (again, _) = prove(&a0, 0, &mut rng);
    let first = &turns[0].0;
    assert_eq!(again.public.nullifier, first.public.nullifier);
    assert_ne!(again.public.next_commitment, first.public.next_commitment);
    assert_ne!(again.public.slash_tag, first.public.slash_tag);
    assert_ne!(again.proof.to_bytes(), first.proof.to_bytes());
}

#[test]
fn forged_signed_roots_and_issuer_tokens_are_refused() {
    let (mut provider, state, leaf, mut rng) = registered(7);
    let key = provider.notary_key();
    let before = provider.notary_remaining();
    let signed = provider.checkpoint().unwrap();
    assert!(signed.verify(&key));
    assert_eq!(provider.notary_remaining(), before - 1);

    let forged = |f: &dyn Fn(&mut SignedRoot)| {
        let mut s = signed.clone();
        f(&mut s);
        s.verify(&key)
    };
    let last = signed.signature.wots.len() - 1;
    assert!(!forged(&|s| s.signature.wots[0][0] ^= 1));
    assert!(!forged(&|s| s.signature.wots[last][15] ^= 0x80));
    assert!(!forged(&|s| s.signature.path[0][0] ^= 1));
    assert!(!forged(&|s| s.signature.path[7][15] ^= 0x80));
    assert!(!forged(&|s| s.signature.counter ^= 1));
    assert!(!forged(&|s| s.signature.leaf ^= 1));
    assert!(!forged(&|s| s.signature.leaf = 256));
    assert!(!forged(&|s| s.leaves += 1));
    assert!(!forged(&|s| s.root[0] += Fp::ONE));
    assert!(!signed.verify(&registered(8).0.notary_key()));

    // A token under an unchanged root reuses the signature.
    let token = provider.issue_token(leaf).unwrap();
    assert_eq!(token.signed, signed);
    assert_eq!(provider.notary_remaining(), before - 1);
    let commitment = state.commitment();
    assert!(token.verify(&key, &commitment));
    assert!(provider.issue_token(leaf + 1).is_none());

    let call = terms(1_000, 10, 0);
    let (proof, next) = turn(&provider, &state, leaf, b"t", &call, &mut rng);
    let receipt = provider.accept_turn(&proof, b"t", &call).unwrap();
    let successor = provider.issue_token(receipt.leaf).unwrap();
    assert_eq!(provider.notary_remaining(), before - 2);
    assert_eq!(successor.signed.leaves, 2);
    assert!(successor.verify(&key, &next.commitment()));
    // The earlier token still speaks for the earlier root.
    assert!(token.verify(&key, &commitment));

    let bent = |t: &IssuerToken, f: &dyn Fn(&mut IssuerToken)| {
        let mut t = t.clone();
        f(&mut t);
        t
    };
    assert!(!token.verify(&key, &next.commitment()));
    assert!(!successor.verify(&key, &commitment));
    assert!(!successor.verify(&registered(8).0.notary_key(), &next.commitment()));
    // The successor's path under the root signed before it existed.
    assert!(!bent(&successor, &|t| t.signed = signed.clone()).verify(&key, &next.commitment()));
    // A leaf number at or past the signed leaf count, with or without a matching path index.
    assert!(!bent(&token, &|t| t.leaf = t.signed.leaves).verify(&key, &commitment));
    assert!(!bent(&token, &|t| (t.leaf, t.path.index) = (t.signed.leaves, t.signed.leaves)).verify(&key, &commitment));
    assert!(!bent(&token, &|t| (t.leaf, t.path.index) = (1 << 20, 1 << 20)).verify(&key, &commitment));
    // Another leaf's path, a bent sibling, a forged signature.
    let other_path = provider.path(receipt.leaf).unwrap();
    assert!(!bent(&provider.issue_token(leaf).unwrap(), &|t| t.path = other_path.clone()).verify(&key, &commitment));
    assert!(!bent(&token, &|t| t.path.siblings[5][2] += Fp::ONE).verify(&key, &commitment));
    assert!(!bent(&token, &|t| t.signed.signature.wots[3][3] ^= 4).verify(&key, &commitment));
    assert!(!bent(&token, &|t| t.signed.leaves += 1).verify(&key, &commitment));
}

/// Offsets covering both ends of an encoding and a stride through the rest.
fn sweep(len: usize, strides: usize) -> Vec<usize> {
    let mut out: Vec<usize> = (0..8).chain(len - 8..len).collect();
    out.extend((1..strides).map(|i| i * len / strides + i % 7));
    out
}

#[test]
fn corrupted_proof_encodings_are_rejected() {
    let (provider, state, leaf, mut rng) = registered(11);
    let call = terms(20_000, 25, 3);
    let (proof, _) = turn(&provider, &state, leaf, b"ctx", &call, &mut rng);
    let policy = *provider.policy();
    let bytes = proof.proof.to_bytes();
    let check = |bytes: &[u8]| match ZkPiopProof::from_bytes(bytes) {
        Ok(decoded) => verify_turn(&policy, &TurnProof { public: proof.public.clone(), proof: decoded }, b"ctx").is_ok(),
        Err(_) => false,
    };
    assert!(check(&bytes));
    for offset in sweep(bytes.len(), 40) {
        for mask in [0x01, 0x80] {
            let mut bent = bytes.clone();
            bent[offset] ^= mask;
            assert!(!check(&bent), "flip {mask:#x} at byte {offset} of {} accepted", bytes.len());
        }
    }
    for cut in [0, 1, bytes.len() / 2, bytes.len() - 1] {
        assert!(ZkPiopProof::from_bytes(&bytes[..cut]).is_err());
    }
    for extra in [vec![0], vec![0; 8], bytes[..64].to_vec()] {
        assert!(ZkPiopProof::from_bytes(&[bytes.clone(), extra].concat()).is_err());
    }

    let genesis = prove_genesis(&AgentState::genesis(GRANTED, &mut rng), &mut rng).unwrap();
    let bytes = genesis.proof.to_bytes();
    let check = |bytes: &[u8]| match ZkPiopProof::from_bytes(bytes) {
        Ok(proof) => verify_genesis(&GenesisProof { proof, ..genesis.clone() }).is_ok(),
        Err(_) => false,
    };
    assert!(check(&bytes));
    for offset in sweep(bytes.len(), 12) {
        let mut bent = bytes.clone();
        bent[offset] ^= 0x10;
        assert!(!check(&bent), "flip at byte {offset} of {} accepted", bytes.len());
    }
    assert!(ZkPiopProof::from_bytes(&bytes[..bytes.len() - 1]).is_err());
}

#[test]
fn a_slash_revokes_every_epoch_the_secret_can_hold() {
    let (mut provider, genesis, leaf0, mut rng) = registered(12);
    let bystander = AgentState::genesis(GRANTED, &mut rng);
    let bystander_leaf = provider.register(&prove_genesis(&bystander, &mut rng).unwrap(), GRANTED, DEPOSIT).unwrap();
    let call = terms(1_000, 10, 0);

    let (t0, s1) = turn(&provider, &genesis, leaf0, b"0", &call, &mut rng);
    let leaf1 = provider.accept_turn(&t0, b"0", &call).unwrap().leaf;
    let (t1, s2) = turn(&provider, &s1, leaf1, b"1", &call, &mut rng);
    let leaf2 = provider.accept_turn(&t1, b"1", &call).unwrap().leaf;
    let base = genesis.slash_secret_base;
    assert!((0..8).all(|e| !provider.is_revoked(&nullifier_at(&base, e))));

    // Epoch 1 again, for another call. The accumulator holds four leaves at this point.
    let (again, _) = turn(&provider, &s1, leaf1, b"1 again", &call, &mut rng);
    let Err(Reject::DoubleSpend(evidence)) = provider.accept_turn(&again, b"1 again", &call) else {
        panic!("a second use must be a double spend");
    };
    assert_eq!(evidence.slashed, Some(DEPOSIT));
    // Agent ran turns 0 and 1 (reaching frontier epoch 2): epochs 0..=2 are revoked in O(agent_epochs),
    // independent of the bystander's leaf in the 4-leaf accumulator.
    assert!((0..3).all(|e| provider.is_revoked(&nullifier_at(&base, e))));
    assert!(!provider.is_revoked(&nullifier_at(&base, 3)));

    // The live state at epoch 2 is refused, and so the secret never reaches a later epoch.
    assert_eq!(s2.epoch, 2);
    let (t2, _) = turn(&provider, &s2, leaf2, b"2", &call, &mut rng);
    assert_eq!(provider.accept_turn(&t2, b"2", &call), Err(Reject::Revoked));
    // A third use of the spent state yields the secret again and takes nothing more.
    let (third, _) = turn(&provider, &s1, leaf1, b"1 third", &call, &mut rng);
    let Err(Reject::DoubleSpend(evidence)) = provider.accept_turn(&third, b"1 third", &call) else {
        panic!("a third use must be a double spend");
    };
    assert_eq!((evidence.secret, evidence.slashed), (base, None));

    // Another agent is untouched.
    assert!(!provider.is_revoked(&bystander.nullifier()));
    let (other, _) = turn(&provider, &bystander, bystander_leaf, b"b", &call, &mut rng);
    provider.accept_turn(&other, b"b", &call).unwrap();
    assert!(!provider.deposit(&bystander.deposit_key()).unwrap().slashed);
}

#[test]
fn averages_at_the_top_of_their_range_are_proved_exactly() {
    let mut rng = XofRng::from_seed([13; 32]);
    let top = Policy { alpha_fast: 1, alpha_slow: 65_535, tau_fast: 65_536, tau_slow: 65_536, tier_cut: 65_535, spend_cap: 500 };
    let run = |policy: &Policy, fast: u32, slow: u32, score: u32, rng: &mut XofRng| {
        let mut state = AgentState::genesis(GRANTED, rng);
        (state.ewma_fast_q16, state.ewma_slow_q16) = (fast, slow);
        let mut acc = Accumulator::new();
        acc.append(state.commitment()).unwrap();
        let call = terms(score, 1, 0);
        let got = prove_turn(policy, &state, &acc.path(0).unwrap(), &acc.root(), b"top", &call, rng);
        if let Ok((proof, _)) = &got {
            assert_eq!(verify_turn(policy, proof, b"top"), Ok(()));
        }
        got
    };
    let mean = |alpha: u64, ewma: u64, score: u64| (((65_536 - alpha) * ewma + alpha * score) >> 16) as u32;

    // Everything at 65535 stays at 65535, the largest value below the largest threshold.
    let (proof, next) = run(&top, 65_535, 65_535, 65_535, &mut rng).unwrap();
    assert_eq!((next.ewma_fast_q16, next.ewma_slow_q16), (65_535, 65_535));
    assert_eq!((next.ewma_fast_q16, next.ewma_slow_q16), (mean(1, 65_535, 65_535), mean(65_535, 65_535, 65_535)));
    assert_eq!(proof.public.tier, 1);
    // That proof is not a proof for a threshold of 65535.
    let mut tight = top;
    tight.tau_fast = 65_535;
    assert!(matches!(verify_turn(&tight, &proof, b"top"), Err(VerifyError::Proof(_))));
    assert_eq!(run(&tight, 65_535, 65_535, 65_535, &mut rng).map(|_| ()), Err(ProveError::Step(StepError::FastThreshold)));
    tight = top;
    tight.tau_slow = 65_535;
    assert_eq!(run(&tight, 65_535, 65_535, 65_535, &mut rng).map(|_| ()), Err(ProveError::Step(StepError::SlowThreshold)));

    // The heaviest and lightest weights against opposite extremes: the floor loses one unit.
    let (proof, next) = run(&top, 65_535, 0, 0, &mut rng).unwrap();
    assert_eq!((next.ewma_fast_q16, next.ewma_slow_q16), (65_534, 0));
    assert_eq!((next.ewma_fast_q16, next.ewma_slow_q16), (mean(1, 65_535, 0), mean(65_535, 0, 0)));
    assert_eq!(proof.public.tier, 0);
    let (_, next) = run(&top, 0, 0, 65_535, &mut rng).unwrap();
    assert_eq!((next.ewma_fast_q16, next.ewma_slow_q16), (0, 65_534));
    assert_eq!((next.ewma_fast_q16, next.ewma_slow_q16), (mean(1, 0, 65_535), mean(65_535, 0, 65_535)));

    // One over: a threshold equal to the new average refuses, one above admits.
    let mut edge = top;
    edge.tau_slow = 65_534;
    assert_eq!(run(&edge, 0, 0, 65_535, &mut rng).map(|_| ()), Err(ProveError::Step(StepError::SlowThreshold)));
    edge.tau_slow = 65_535;
    assert!(run(&edge, 0, 0, 65_535, &mut rng).is_ok());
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
    assert!(rejected(&mutated(&|t| t.public.slash_tag.0[4] += Fp::ONE), b"ctx", &policy));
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
    let mut provider = Provider::new(policy(), &[10; 32]);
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

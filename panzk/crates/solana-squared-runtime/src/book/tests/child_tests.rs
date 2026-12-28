// SPDX-License-Identifier: AGPL-3.0-or-later
//! A counter that came down from Solana goes on into a child of the ledger, is counted there, and comes back up; and it does when whoever collected the child's
//! messages has gone.

use super::*;
use crate::child::prove;
use dsig_solana_wire::crossing::BELOW;
use panzk_zkvm::solana_squared::evidence::{BRIDGE_PROGRAM, Instruction, deposit_data, down_data, message, release_data, up_data};

fn signed(m: Vec<u8>, by: &SigningKey) -> SignedMessage {
    SignedMessage { signatures_hex: vec![hex::encode(by.sign(&m).to_bytes())], message_hex: hex::encode(m) }
}

fn between(data: Vec<u8>, child: [u8; 32]) -> Instruction {
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true), (child, false, true)], data }
}

/// The action that settles the child 0 by `above`, made from nothing but the state `kept`.
fn settles(t: &Two, kept: &Kept, above: SignedMessage, arrivals: Vec<Brought>, calls: Vec<SignedMessage>) -> Result<(MempoolAction, Kept), String> {
    let c = t.member.child(0).unwrap();
    let next = kept.next(&c, &above.read()?.0, &arrivals, &calls, |k| t.state.svm.get(k).map(|h| h.mark))?;
    let begun = std::time::Instant::now();
    let (z, after) = prove(&c, next, [7; 32])?;
    let batch_hex = child::batch_hex(&z);
    println!("a batch of the child: {} messages, proved in {:.2?}, {} bytes", calls.len(), begun.elapsed(), batch_hex.len() / 2);
    let arrivals = arrivals.iter().map(|(o, d)| [hex::encode(o), hex::encode(d)]).collect();
    Ok((MempoolAction::SettleChild { child: 0, above, arrivals, calls, batch_hex, l1_proof_hex: None }, after))
}

#[test]
fn an_account_goes_into_a_child_and_comes_home_without_its_operator() {
    let dir = tempfile::tempdir().unwrap();
    let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
    let elf = std::fs::read(built).expect("scripts/emit-all panzk/crossing-counter-sbf");
    let programs = vec![crate::config::ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: hex::encode(elf) }];
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
    // The generated tree can run this guest. Without a tree, or without the
    // registered root of it, the ledger is refused. Both ledgers run locally here.
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let unpinned = crate::config::L1ExecutionKind::L1ZkProof { room: crate::cli::ROOM.into(), root: None, tree: None, closing: None };
    assert_eq!(crate::config::chain_of([0; 50], &unpinned, m.bin_profile(), &programs).err().unwrap(),
        "deployed programs require a pinned execution tree");
    let chain = |execution: &crate::config::L1ExecutionKind| crate::config::chain_of([0; 50], execution, m.bin_profile(), &programs);
    assert!(chain(&m.execution).unwrap().is_some());
    let mut unregistered = m.execution.clone();
    let crate::config::L1ExecutionKind::L1ZkProof { root, .. } = &mut unregistered;
    assert!(root.take().is_some());
    assert_eq!(chain(&unregistered).err().as_deref(), Some("the proof vault needs its registered sBPF evidence key"));
    let env = |n: u8| {
        let mut e = Env::local_steps(&m, &dir.path().join(n.to_string()));
        let chain = crate::config::deployed_chain(e.of.id, e.profile(), &programs).unwrap().unwrap();
        e.of.solana = Some(chain.digest());
        e.inst = e.of.instance();
        e.world.add(chain.clone());
        e.world.add_step(e.of);
        e.solana = Some(chain);
        e
    };
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let chain = member.solana.clone().unwrap();
    let c = member.child(0).unwrap();
    let there = address_of(&c.key);
    let mut t = Two::new(sequencer, member, state);
    let (alice, bob) = (SigningKey::from_bytes(&[0x61; 32]), SigningKey::from_bytes(&[0x62; 32]));
    let (hers, his) = (alice.verifying_key().to_bytes(), bob.verifying_key().to_bytes());
    let counted = |n: u64| [&hers[..], &n.to_le_bytes()].concat();
    let mark = |n: u64| marked(2, &COUNTERS, &counted(n));
    let count = |n: u8| Instruction { program: COUNTERS, accounts: vec![(COUNTER, false, true), (hers, true, false)], data: vec![n] };
    let (signs, bump) = solana_address::Address::find_program_address(&[dsig_solana_wire::crossing::SIGNER_SEED], &solana_address::Address::new_from_array(COUNTERS));
    let leave = |to: [u8; 32]| {
        let (none, bridge) = ((SYSTEM_PROGRAM_ID, false, false), (BRIDGE_PROGRAM, false, false));
        let accounts = vec![(COUNTER, false, true), (signs.to_bytes(), false, false), (hers, true, true), none, (to, false, false), none, none, none, bridge, (hers, true, true)];
        Instruction { program: COUNTERS, accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() }
    };

    // The counter comes down from Solana at 3, with lamports for alice and for bob. The child is opened by anybody.
    let purse = |to: [u8; 32]| Entry { of: Deposit::value(1_000_000, solana_key(&to)), brings: vec![] };
    let what = mark(3);
    let counter = Entry { of: Deposit { asset: NATIVE, amount: HELD, to: solana_key(&COUNTER), kind: ACCOUNT, back: [0x5e; 32], what }, brings: [&COUNTERS[..], &counted(3)].concat() };
    let a = t.take(vec![purse(hers), purse(his), counter], vec![MempoolAction::CreateAccount { vk: c.vk, commitment: Kept::new().ledger.root(), number: 0, signer_pubkey_hex: None }], &[]);
    assert_eq!(a.results, [Ok(json!({ "address_hex": hex::encode(there) }))]);

    // One signature of alice's: she counts to 5 here, and the counter and some lamports go down. The child's first batch, in the same transaction, counts it to 9.
    let into = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(hers, true, true), (there, false, true)], data: deposit_data(300_000, &solana_key(&hers)) };
    let down = signed(message(&chain, 0, &hers, &[count(2), leave(there), into, between(down_data(HELD, &mark(5)), there)]), &alice);
    let four = signed(message(&c.chain, 0, &hers, &[count(4)]), &alice);
    let kept = Kept::new();
    let sent = |n: u64| vec![(COUNTERS, counted(n))];
    assert!(settles(&t, &kept, down.clone(), sent(6), vec![]).is_err(), "other data than what goes down");
    assert!(settles(&t, &kept, down.clone(), sent(5), vec![signed(message(&chain, 0, &hers, &[count(4)]), &alice)]).is_err(), "a message for the ledger above");
    assert!(settles(&t, &kept, down.clone(), sent(5), vec![SignedMessage { signatures_hex: down.signatures_hex.clone(), ..four.clone() }]).is_err(), "a signature of another message");
    let (action, kept) = settles(&t, &kept, down.clone(), sent(5), vec![four.clone()]).unwrap();
    // A batch whose messages are not the proof's.
    let MempoolAction::SettleChild { child, above, arrivals, batch_hex, .. } = action.clone() else { unreachable!() };
    let other = MempoolAction::SettleChild { child, above, arrivals, batch_hex, calls: vec![], l1_proof_hex: None };
    let a = t.batch(&[], vec![other, action.clone(), action], &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, true, false], "{:?}", a.results);

    // What is left here is a shell with the number that the counter came down from Solana under, and everybody has the child.
    let shell = &t.state.svm[&COUNTER];
    assert_eq!((shell.owner, shell.mark, &shell.data[..32]), (BELOW, 2, &there[..]));
    assert_eq!(net(&t.state.ledger.get(&c.key).unwrap().holds(), NATIVE), i128::from(HELD) + 300_000);
    assert_eq!(t.state.children[&0].svm[&COUNTER], Held { owner: COUNTERS, data: counted(9), mark: 2 });
    let a = t.batch(&[], vec![
        MempoolAction::Message { message_hex: four.message_hex.clone(), signatures_hex: four.signatures_hex },
        { let s = signed(message(&chain, 1, &hers, &[count(1)]), &alice); MempoolAction::Message { message_hex: s.message_hex, signatures_hex: s.signatures_hex } },
    ], &[]);
    assert!(a.results.iter().all(Result::is_err), "nobody counts it here: {:?}", a.results);

    // Whoever collected the child's messages is gone, with what it had. Bob reads the child from a node here, and brings the counter up on alice's signature below.
    drop(kept);
    let told = t.state.children[&0].told(&c, 0);
    let read = Kept::of_told(&told).unwrap();
    let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true)], data: release_data(HELD, &mark(9)) };
    let home = signed(message(&c.chain, 1, &hers, &[leave(BRIDGE_PROGRAM), release]), &alice);
    let up = |n: u64| signed(message(&chain, 2, &his, &[between(up_data(HELD, &mark(n)), there)]), &bob);
    assert!(settles(&t, &read, up(5), vec![], vec![home.clone()]).is_err(), "as it left, and not as what it is");
    assert!(settles(&t, &read, up(9), vec![], vec![]).is_err(), "without her word");
    let (action, _) = settles(&t, &read, up(9), vec![], vec![home]).unwrap();
    let a = t.batch(&[], vec![action], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert_eq!(t.state.svm[&COUNTER], Held { owner: COUNTERS, data: counted(9), mark: 2 });
    assert_eq!((t.state.children[&0].batches, t.state.children[&0].svm.len()), (2, 0));
    assert_eq!(net(&t.state.ledger.get(&c.key).unwrap().holds(), NATIVE), 300_000);

    // Counted on here. A state without the child's does not read.
    let ten = signed(message(&chain, 3, &hers, &[count(1)]), &alice);
    t.batch(&[], vec![MempoolAction::Message { message_hex: ten.message_hex, signatures_hex: ten.signatures_hex }], &[]);
    assert_eq!(t.state.svm[&COUNTER].data, counted(10));
    let mut without = t.state.clone();
    without.children.clear();
    assert!(DeskState::from_bytes(&t.member, &without.to_bytes()).is_err());
}

/// Real `L1ZkProof` ("claims" room) end-to-end settlement and negative controls for a deployed
/// program (`crossing_counter.so`) crossing into a child ledger, counting there, returning via
/// `BRIDGE::6` + `brought`, and counting on the parent — verified through `Shown::of`, binary
/// round-trip, `ProverJob::L1TransparentSpan`, and `l1_proof::check` (`claim_run::step_child` +
/// `claim_run::Tx` + `semvm::machine`).
#[test]
fn child_ledger_settles_and_refuses_tampered_proofs_under_l1_zk_proof() {
    use crate::l1_proof::{Claimed, Takes, Words, check};
    use crate::l1_shown::Shown;
    use crate::wire::{ProverJob, ProverOutput, encode_proving_tape};

    let dir = tempfile::tempdir().unwrap();
    let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
    let elf = std::fs::read(built).expect("scripts/emit-all panzk/crossing-counter-sbf");
    let programs = vec![crate::config::ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: hex::encode(elf) }];
    let options = KeygenOptions {
        execution: crate::config::L1ExecutionKind::in_room("claims"),
        pool: false,
        programs,
        max_seqs: 8,
        max_rounds: 1,
        ticket_bits: 0,
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&options).expect("claims room + deployed programs pins tree before ledger_code");
    let m = generated.manifest;
    let crate::config::L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
    let room = room.clone();
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    assert!(member.proved && member.claimless);
    let state = DeskState::genesis(&member, &m).unwrap();
    let chain = member.solana.clone().unwrap();
    let c = member.child(0).unwrap();
    let there = address_of(&c.key);
    let mut t = Two::new(sequencer, member, state);

    let (alice, bob) = (SigningKey::from_bytes(&[0x61; 32]), SigningKey::from_bytes(&[0x62; 32]));
    let (hers, his) = (alice.verifying_key().to_bytes(), bob.verifying_key().to_bytes());
    let counted = |n: u64| [&hers[..], &n.to_le_bytes()].concat();
    let mark = |n: u64| marked(2, &COUNTERS, &counted(n));
    let count = |n: u8| Instruction { program: COUNTERS, accounts: vec![(COUNTER, false, true), (hers, true, false)], data: vec![n] };
    let (signs, bump) = solana_address::Address::find_program_address(&[dsig_solana_wire::crossing::SIGNER_SEED], &solana_address::Address::new_from_array(COUNTERS));
    let leave = |to: [u8; 32]| {
        let (none, bridge) = ((SYSTEM_PROGRAM_ID, false, false), (BRIDGE_PROGRAM, false, false));
        let accounts = vec![(COUNTER, false, true), (signs.to_bytes(), false, false), (hers, true, true), none, (to, false, false), none, none, none, bridge, (hers, true, true)];
        Instruction { program: COUNTERS, accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() }
    };

    let takes = Takes::of(&m).unwrap();
    let [key, book] = crate::core::vault_key(&m).unwrap();
    let verify_batch = |t: &Two, a: &Assembled, expect_claims: bool| -> Option<Shown> {
        let shown = Shown::of(&t.member, a.batch.claims(), &a.proofs).unwrap();
        assert_eq!(shown.is_some(), expect_claims);
        if let Some(s) = &shown {
            assert_eq!(Shown::from_bytes(&s.to_bytes()).as_ref(), Some(s), "Shown round-trip");
        }
        let job = ProverJob::L1TransparentSpan {
            job_id: a.header.seq,
            first_seq: a.header.seq,
            last_seq: a.header.seq,
            room_name: room.clone(),
            tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
        };
        let ProverOutput::L1TransparentSpan { proof_words, post_root, .. } =
            crate::core::execute_prover_job(&job, m.bin_profile(), 0, false).unwrap()
        else {
            unreachable!()
        };
        assert_eq!(post_root, a.tape.post);
        let words = Words { key: &key, book: &book, proof: &proof_words };
        let claimed = Claimed {
            header: &a.header,
            place: &a.place,
            pre: &a.header.prev_state,
            inbox: a.inbox,
            deposits: &a.tape.deposits,
            exits: &a.tape.exits,
            shown: shown.as_ref(),
        };
        check(&takes, words, &claimed).expect("honest proof + claims script must pass L1 check");
        if expect_claims {
            assert!(check(&takes, words, &Claimed { shown: None, ..claimed }).is_err(), "omitted claims must fail L1 check");
        }
        shown
    };

    // Deposit counter at 3 + purses and open child 0.
    let purse = |to: [u8; 32]| Entry { of: Deposit::value(1_000_000, solana_key(&to)), brings: vec![] };
    let counter = Entry {
        of: Deposit { asset: NATIVE, amount: HELD, to: solana_key(&COUNTER), kind: ACCOUNT, back: [0x5e; 32], what: mark(3) },
        brings: [&COUNTERS[..], &counted(3)].concat(),
    };
    let a0 = t.take(
        vec![purse(hers), purse(his), counter],
        vec![MempoolAction::CreateAccount { vk: c.vk, commitment: Kept::new().ledger.root(), number: 0, signer_pubkey_hex: None }],
        &[],
    );
    assert_eq!(a0.results, [Ok(json!({ "address_hex": hex::encode(there) }))]);
    verify_batch(&t, &a0, false);

    // Helper: build SettleChild WITH transparent L1Proof.
    let settles_l1 = |t: &Two, kept: &Kept, above: SignedMessage, arrivals: Vec<Brought>, calls: Vec<SignedMessage>, seed: u8| -> Result<(MempoolAction, Kept), String> {
        let c = t.member.child(0).unwrap();
        let next = kept.next(&c, &above.read()?.0, &arrivals, &calls, |k| t.state.svm.get(k).map(|h| h.mark))?;
        let l1_words = crate::core::prove_child_l1(&m, &next.batch, [seed; 32])?;
        let l1_proof_hex = Some(hex::encode(dsig_solana_wire::semvm::machine::bytes(&l1_words)));
        let (z, after) = prove(&c, next, [seed; 32])?;
        let batch_hex = child::batch_hex(&z);
        let arrivals = arrivals.iter().map(|(o, d)| [hex::encode(o), hex::encode(d)]).collect();
        Ok((MempoolAction::SettleChild { child: 0, above, arrivals, calls, batch_hex, l1_proof_hex }, after))
    };

    // 1. Cross counter down to child and count +4 inside child.
    let into = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(hers, true, true), (there, false, true)], data: deposit_data(300_000, &solana_key(&hers)) };
    let down = signed(message(&chain, 0, &hers, &[count(2), leave(there), into, between(down_data(HELD, &mark(5)), there)]), &alice);
    let four = signed(message(&c.chain, 0, &hers, &[count(4)]), &alice);
    let kept = Kept::new();
    let (down_act, kept) = settles_l1(&t, &kept, down, vec![(COUNTERS, counted(5))], vec![four], 11).unwrap();

    // Negative controls: missing L1 proof and mutated L1 proof must be refused at admission.
    let no_l1 = match down_act.clone() {
        MempoolAction::SettleChild { child, above, arrivals, calls, batch_hex, .. } => {
            MempoolAction::SettleChild { child, above, arrivals, calls, batch_hex, l1_proof_hex: None }
        }
        _ => unreachable!(),
    };
    let mut_l1 = match down_act.clone() {
        MempoolAction::SettleChild { child, above, arrivals, calls, batch_hex, l1_proof_hex: Some(h) } => {
            let mut raw = hex::decode(h).unwrap();
            let last = raw.len() - 1;
            raw[last] ^= 0x01;
            MempoolAction::SettleChild { child, above, arrivals, calls, batch_hex, l1_proof_hex: Some(hex::encode(raw)) }
        }
        _ => unreachable!(),
    };
    let a1 = t.batch(&[], vec![no_l1, mut_l1, down_act], &[]);
    assert_eq!(a1.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, false, true], "{:?}", a1.results);
    let down_shown = verify_batch(&t, &a1, true).unwrap();
    assert_eq!(down_shown.steps.len(), 1);
    assert!(down_shown.steps[0].child.is_some(), "child ran count(4), so nested child claims must be present");

    // Whoever makes the batch lies: beside the child's leg, the same message seals the counter for, and moves it down to, an account with a leg of its own
    // that is no child. Its holder would say what comes up. The legs are in the message's order and the transaction's digest is the leg's, so only the rule
    // that an account moves to the child whose leg waits (`claim_run::Tx::below`) is left to refuse it, and a node is not shown it.
    {
        let other = [0x4b; 32];
        let to_other = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true), (other, false, true)], data: down_data(HELD, &mark(5)) };
        let into = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(hers, true, true), (there, false, true)], data: deposit_data(300_000, &solana_key(&hers)) };
        let forged = message(&chain, 0, &hers, &[count(2), leave(other), to_other, into]);
        let keys = message_accounts(&forged).unwrap();
        assert!(keys.iter().position(|k| *k == other) < keys.iter().position(|k| *k == there), "its leg before the child's");
        let next = Kept::new().next(&c, &forged, &[], &[], |k| t.state.svm.get(k).map(|h| h.mark)).unwrap();
        let words = crate::core::prove_child_l1(&m, &next.batch, [13; 32]).unwrap();
        let (z, _) = prove(&c, next, [13; 32]).unwrap();
        let (mut claims, mut proofs) = (a1.batch.claims().to_vec(), a1.proofs.clone());
        let leg = proofs.iter().position(|p| matches!(p, Proof::Step(_))).unwrap();
        let ev = leg + 1;
        let Proof::Step(p) = &mut proofs[leg] else { unreachable!() };
        (p.message, p.batch, p.l1_proof) = (forged.clone(), z, Some(words));
        let Proof::Solana(e) = &mut proofs[ev] else { unreachable!("the evidence of the child's message after its leg") };
        (e.message, e.signatures) = (forged.clone(), vec![alice.sign(&forged).to_bytes()]);
        let Claim::Evidence { items, .. } = &mut claims[ev] else { unreachable!() };
        use panzk_zkvm::solana_squared::step::claims::EvItem;
        let at = items.iter().position(|x| matches!(x, EvItem::Call { .. })).unwrap();
        let EvItem::Call { moves, .. } = &mut items[at] else { unreachable!() };
        *moves = Moves::lamports(300_000);
        items.insert(at, EvItem::Call { key: short(&solana_key(&other)), commitment: [0; 4], moves: Moves::lamports(HELD as i64) });
        let refused = Shown::of(&t.member, &claims, &proofs).unwrap_err();
        assert!(refused.starts_with("claim ") && refused.ends_with(": Rule"), "an account down to a key that is not the child whose leg waits: {refused}");
    }

    // 2. Bring counter home via BRIDGE::6 + brought + child release.
    let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true)], data: release_data(HELD, &mark(9)) };
    let home = signed(message(&c.chain, 1, &hers, &[leave(BRIDGE_PROGRAM), release]), &alice);
    let up = signed(message(&chain, 2, &his, &[between(up_data(HELD, &mark(9)), there)]), &bob);
    let (home_act, _) = settles_l1(&t, &kept, up, vec![], vec![home], 12).unwrap();
    let a2 = t.batch(&[], vec![home_act], &[]);
    assert_eq!(a2.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true], "{:?}", a2.results);
    let home_shown = verify_batch(&t, &a2, true).unwrap();
    assert_eq!(home_shown.steps.len(), 1);
    assert!(home_shown.steps[0].child.is_some());
    assert_eq!(t.state.svm[&COUNTER], Held { owner: COUNTERS, data: counted(9), mark: 2 });

    // Negative controls on Shown: dropping nested child claims or mutating a step proof word must fail replay.
    let mut missing_child = home_shown.clone();
    missing_child.steps[0].child = None;
    let ctx = crate::l1_shown::ReplayCtx {
        progs: &panzk_zkvm::solana_squared::step::l1_claims::programs(&chain),
        vault_exec: t.member.execution_digest,
        step_key: Some((&key, &book)),
    };
    assert!(missing_child.whole_with(&t.member.instance, &ctx).is_err(), "dropping nested child claims must fail CLAIMS_STEP");
    let mut bad_step_proof = home_shown.clone();
    *bad_step_proof.steps[0].proof.last_mut().unwrap() ^= 1;
    assert!(bad_step_proof.whole_with(&t.member.instance, &ctx).is_err(), "tampered child L1 proof must fail CLAIMS_STEP");
    let bad_exec_ctx = crate::l1_shown::ReplayCtx {
        vault_exec: [0xEE; 32],
        ..ctx
    };
    assert!(home_shown.whole_with(&t.member.instance, &bad_exec_ctx).is_err(), "mismatched V_EXECUTION vault_keys binding must fail CLAIMS_STEP");
    let mut wrong_key = key.clone();
    wrong_key[0] ^= 1;
    let wrong_key_ctx = crate::l1_shown::ReplayCtx {
        step_key: Some((&wrong_key, &book)),
        ..ctx
    };
    assert!(home_shown.whole_with(&t.member.instance, &wrong_key_ctx).is_err(), "finished check under unregistered key must fail CLAIMS_STEP");

    // 3. Count +1 directly on parent after returning home.
    let ten = signed(message(&chain, 3, &hers, &[count(1)]), &alice);
    let a3 = t.batch(&[], vec![MempoolAction::Message { message_hex: ten.message_hex, signatures_hex: ten.signatures_hex }], &[]);
    assert_eq!(a3.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true], "{:?}", a3.results);
    assert_eq!(t.state.svm[&COUNTER].data, counted(10));
    verify_batch(&t, &a3, true);
}

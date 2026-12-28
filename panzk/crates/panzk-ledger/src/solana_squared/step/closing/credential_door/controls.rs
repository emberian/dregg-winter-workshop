// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the emitted programs with raw heaps. Native admission, prepare()
//! refusals and errors constructing a VM execution cannot pass a control.

use super::*;
use crate::solana_squared::credentials::{door, no_grants, scope_id};
use crate::solana_squared::step::{
    Auth, Batch, Keys as Signers, Ledger, Moves, StepLeg, Transaction, account,
    closing::{self, ProvenLeg, Shown, closing_book},
    fold::Keys,
};
use crate::tab::TabSigner;
use crate::uniform_blind_vc::{
    QuadMerkleTree, UNIFORM_CRED_DEPTH, UniformBlindVcWitness, issuer_pk_digest, vc_held_leaf, vc_hold,
};

const INST: Root = [11, 22, 33, 44];
const ACCOUNT: Root = [55, 66, 77, 88];
const SALT: Root = [88, 0, 0, 0];
const POLL: [u8; 32] = [0x42; 32];
const FAUCET: [u8; 32] = [0x43; 32];

fn dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier")
}

fn descriptor(name: &str) -> Descriptor {
    closing::descriptor(&dir(), name).unwrap()
}

fn witness(serial: u64) -> UniformBlindVcWitness {
    let digest = issuer_pk_digest(&TabSigner::mldsa44([0x11; 32]).verifier_key());
    let attrs = [34, 756, 1, 0, 7, serial];
    let blind = [11, 33, serial];
    let mut tree = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
    tree.set_leaf(0, vc_held_leaf(42, 7, &digest, &attrs, &vc_hold(&blind))).unwrap();
    UniformBlindVcWitness {
        schema_id: 42, issuer_epoch: 7, issuer_pk_digest: digest, attrs, holder_blind: blind,
        cred_leaf_idx: 0, cred_path: tree.path(0).unwrap(), cred_root: tree.root(),
        disclose_mask: 4, range_lo: 18, range_hi: 150, scope: Some(scope_id(&POLL, b"poll", 1)),
        root_cap: door(&POLL).cap, cap_hops: vec![], bus_link: None,
    }
}

fn genesis(w: &UniformBlindVcWitness) -> CredentialDoorState {
    let t = CredentialDoorTerms {
        schema_id: 42, must_show: 4, range_lo: 18, range_hi: 150, num_options: 2, poll_id: 1,
        shown: [0, 0, 1, 0, 0, 0], cred_desc: descriptor(CRED_CHILD_SHAPE).digest(),
        issuer_pk: words(&w.issuer_pk_digest), issuer_acct: [5, 6, 7, 8],
        poll_scope: words(&scope_id(&POLL, b"poll", 1)), poll_cap_root: words(&door(&POLL).cap.cap_id()),
        faucet_cap_root: words(&door(&FAUCET).cap.cap_id()), reg_root: words(&no_grants()),
    };
    CredentialDoorState::genesis(t, words(&scope_id(&FAUCET, b"faucet", 0)))
}

fn enroll(w: &UniformBlindVcWitness) -> CredentialWordCandidate {
    CredentialWordCandidate::prepare(&genesis(w), ACCOUNT, INST, 0, 0, 7, words(&w.cred_root),
        words(&scope_id(&FAUCET, b"faucet", 7))).unwrap()
}

fn vote(s: &CredentialDoorState, w: &UniformBlindVcWitness, nonce: u64) -> CredentialActCandidate {
    let c = UniformBlindVcCircuit::load().unwrap();
    let binding = vote_binding(INST, ACCOUNT, 1, 0, s.terms.poll_scope);
    let (st, proof) = c.prove_machine_slab(w, &door(&POLL).registry, &bytes(&binding), [17; 32]).unwrap();
    let place = Place { tx: tx_of(&SALT, &[], std::iter::once(ACCOUNT)), nonce, slot: 0, key: ACCOUNT, inst: INST };
    CredentialActCandidate::prepare(s, place, SALT, CredentialDoorMove::Vote { choice: 0 }, &c,
        &st, &proof, &descriptor(CRED_CHILD_SHAPE)).unwrap()
}

/// The transaction that a pass of these tests approves: of another account and of the door.
const OTHER: Root = [66, 7, 8, 9];
fn joint() -> Root {
    tx_of(&SALT, &[], [OTHER, ACCOUNT].into_iter())
}

fn pass(s: &CredentialDoorState, w: &UniformBlindVcWitness, nonce: u64, until: u64) -> CredentialPassCandidate {
    let c = UniformBlindVcCircuit::load().unwrap();
    let place = Place { tx: joint(), nonce, slot: 5, key: ACCOUNT, inst: INST };
    let w = UniformBlindVcWitness { scope: None, ..w.clone() };
    let (st, proof) = c.prove_machine_slab(&w, &door(&POLL).registry, &bytes(&pass_binding(INST, ACCOUNT, place.tx, until)), [21; 32]).unwrap();
    assert_eq!((st.scope, st.scope_tag), ([0; 32], [0; 32]), "a pass has a tag to be matched by");
    CredentialPassCandidate::prepare(s, place, until, &c, &st, &proof, &descriptor(CRED_CHILD_SHAPE)).unwrap()
}

fn refuse(label: &str, state: &CredentialDoorState, arena: Vec<u64>, word: bool) {
    refuse_of(label, state, arena, if word { (credential_word_program(), WORD_ENTRY) } else { (credential_act_program(), ACT_ENTRY) }, !word && label != "choice at option bound")
}

fn refuse_of(label: &str, state: &CredentialDoorState, arena: Vec<u64>, (prog, id): (&SemVmProgram, u64), child: bool) {
    let exec = prog.execute_with_args(id, 0, 0, &state.terms.commitment(), FUEL, state.commitment(), arena).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Trap, "{label}");
    assert_eq!(exec.statement.settled_root, state.commitment());
    if child {
        assert_eq!(exec.activation_counts[0], 1, "{label} never ran the child");
    }
    eprintln!("credential {label} refused by emitted entry {id}");
}

#[test]
fn credential_door_refusals() {
    let w = witness(1);
    let first = enroll(&w);
    first.execute(credential_word_program()).unwrap();
    let s = &first.after;
    let good = vote(s, &w, 0);
    let exec = good.execute(credential_act_program()).unwrap();
    assert!(SemTileCounts::of(&exec).fits(&CredentialActCandidate::room()));
    assert_eq!(good.after.tally[0], 1);
    drop(exec);

    // Every alternative statement below has a fresh proof. Check the
    // standalone verifier first. The same vote context and an empty SMT
    // make the targeted policy check the only reason for refusal.
    let c = UniformBlindVcCircuit::load().unwrap();
    let d = descriptor(CRED_CHILD_SHAPE);
    let verifier = SemVmProgram::from_lean_book_bytes(&std::fs::read(dir().join("verifier.sembook")).unwrap()).unwrap();
    let binding = bytes(&vote_binding(INST, ACCOUNT, 1, 0, s.terms.poll_scope));
    let context = UniformBlindVcCircuit::machine_context(&binding);
    let other = witness(2);
    assert_eq!(other.issuer_pk_digest, w.issuer_pk_digest);
    assert_ne!(other.cred_root, w.cred_root);
    for (label, alt) in [
        ("self-made tree, real issuer digest", other.clone()),
        ("wrong scope", UniformBlindVcWitness { scope: Some([9; 32]), ..w.clone() }),
        ("trivial range", UniformBlindVcWitness { range_lo: 0, range_hi: u64::MAX, ..w.clone() }),
        ("disclosure mask", UniformBlindVcWitness { disclose_mask: 0, ..w.clone() }),
    ] {
        let (st, proof) = c.prove_machine_slab(&alt, &door(&POLL).registry, &binding, [18; 32]).unwrap();
        let streams = hiding::streams(c.circuit(), &st.pub_io(), &context, &proof).unwrap();
        let child = verifier.execute(0, 0, 0, FUEL, ZERO, d.main_block(&streams).unwrap()).unwrap();
        assert_eq!(child.statement.outcome, SemOutcome::Ok, "{label} invalid child");
        drop(child);
        let mut arena = good.arena[..2 * 564].to_vec();
        arena[14] = d.append_main_block(&mut arena, &streams).unwrap();
        refuse(label, s, arena, false);
    }

    // Replace the enrolled leaf in the same era. Reopen the new state
    // correctly but submit the former, previously accepted proof.
    let revoke = CredentialWordCandidate::prepare(s, ACCOUNT, INST, 1, 1, 7, words(&other.cred_root), s.faucet_scope).unwrap();
    revoke.execute(credential_word_program()).unwrap();
    // A vote changes the door nonce, tally and tags, never the signed
    // issuer transition. The rebased leg must preserve that vote.
    let rebased = CredentialWordCandidate::prepare(&good.after, ACCOUNT, INST, 2, 2, 7,
        words(&other.cred_root), s.faucet_scope).unwrap();
    assert_eq!(rebased.place.tx, revoke.place.tx);
    rebased.execute(credential_word_program()).unwrap();
    assert_eq!(rebased.after.tally, good.after.tally);
    assert_eq!(rebased.after.tags.root(), good.after.tags.root());
    let mut stale = good.arena.clone();
    put_dw(&mut stale, 30, revoke.after.cred_root);
    refuse("revoked root", &revoke.after, stale, false);
    let mut era = s.clone();
    era.era += 1;
    let mut stale = good.arena.clone();
    stale[16] = era.era;
    refuse("stale epoch, same root", &era, stale, false);

    // After one vote the same siblings remain valid, but this leaf is occupied.
    let mut replay = good.arena.clone();
    replay[12] += 1;
    put_dw(&mut replay, 36, good.after.tags.root());
    replay[76..92].copy_from_slice(&good.after.tally);
    refuse("duplicate tag", &good.after, replay, false);
    let mut changed = good.arena.clone();
    changed[92] = 1;
    refuse("mutated choice", s, changed, false);

    let mut bad_index = good.arena.clone();
    bad_index[92] = s.terms.num_options;
    refuse("choice at option bound", s, bad_index, false);

    let mut substituted = first.arena.clone();
    put_dw(&mut substituted, 40, words(&other.cred_root));
    refuse("changed update after signing", &first.before, substituted, true);
    let mut unsigned = first.arena.clone();
    put_dw(&mut unsigned, 0, tx_of(&first.salt, &[], std::iter::once(ACCOUNT)));
    refuse("issuer leg omitted", &first.before, unsigned, true);

    let to = [44; 4];
    let faucet = door(&FAUCET);
    let claim = UniformBlindVcWitness { root_cap: faucet.cap, scope: Some(bytes(&s.faucet_scope)), ..w };
    let binding = claim_binding(INST, ACCOUNT, s.era, to, s.faucet_scope);
    let (st, proof) = c.prove_machine_slab(&claim, &faucet.registry, &bytes(&binding), [19; 32]).unwrap();
    let cand = CredentialActCandidate::prepare(&good.after, Place { nonce: 1, ..good.place }, SALT,
        CredentialDoorMove::Claim { to }, &c, &st, &proof, &d).unwrap();
    cand.execute(credential_act_program()).unwrap();
    assert_eq!(cand.after.claims_count, 1);
    assert_eq!(cand.after.tally, good.after.tally);
    let mut again = cand.arena.clone();
    again[12] += 1;
    again[17] = cand.after.claims_count;
    put_dw(&mut again, 34, cand.after.claims_root);
    put_dw(&mut again, 36, cand.after.tags.root());
    refuse("second claim this era", &cand.after, again, false);

    let wrong_cap = UniformBlindVcWitness { root_cap: door(&POLL).cap, ..claim };
    let (st, proof) = c.prove_machine_slab(&wrong_cap, &door(&POLL).registry, &bytes(&binding), [20; 32]).unwrap();
    let ctx = UniformBlindVcCircuit::machine_context(&bytes(&binding));
    let streams = hiding::streams(c.circuit(), &st.pub_io(), &ctx, &proof).unwrap();
    let child = verifier.execute(0, 0, 0, FUEL, ZERO, d.main_block(&streams).unwrap()).unwrap();
    assert_eq!(child.statement.outcome, SemOutcome::Ok);
    let mut cap = cand.arena[..2 * 564].to_vec();
    cap[14] = d.append_main_block(&mut cap, &streams).unwrap();
    refuse("poll capability at faucet", &good.after, cap, false);
    let mut changed = cand.arena;
    changed[96] ^= 1;
    refuse("mutated recipient", &good.after, changed, false);
}

/// A pass is of one transaction, until its slot, on the list that stands. A vote is of a transaction of the door alone.
#[test]
fn a_pass_lets_one_transaction_in_and_a_vote_lets_none() {
    let w = witness(1);
    let first = enroll(&w);
    let s = &first.after;
    let program = (credential_pass_program(), ACT_ENTRY);
    let good = pass(s, &w, 0, 9);
    let exec = good.execute(credential_pass_program()).unwrap();
    let counts = SemTileCounts::of(&exec);
    eprintln!("credential pass {counts:?}");
    assert!(counts.fits(&CredentialActCandidate::room()));
    drop(exec);

    let mut elsewhere = good.arena.clone();
    put_dw(&mut elsewhere, 0, tx_of(&[89, 0, 0, 0], &[], [OTHER, ACCOUNT].into_iter()));
    refuse_of("pass for another transaction", s, elsewhere, program, true);
    let mut longer = good.arena.clone();
    longer[2 * 46] += 1;
    refuse_of("pass drawn out", s, longer, program, true);
    let mut late = good.arena.clone();
    late[2 * 6 + 1] = 10;
    refuse_of("pass after its slot", s, late, program, false);
    let gone = CredentialWordCandidate::prepare(s, ACCOUNT, INST, 1, 1, 7, words(&witness(2).cred_root), s.faucet_scope).unwrap().after;
    let mut old = good.arena.clone();
    put_dw(&mut old, 30, gone.cred_root);
    refuse_of("pass by the list before a revocation", &gone, old, program, true);

    // The presentation of a vote, seen on its way, is no pass, though the heap says that it is.
    let cast = vote(s, &w, 0);
    let c = UniformBlindVcCircuit::load().unwrap();
    let binding = bytes(&vote_binding(INST, ACCOUNT, 1, 0, s.terms.poll_scope));
    let (st, proof) = c.prove_machine_slab(&w, &door(&POLL).registry, &binding, [17; 32]).unwrap();
    let streams = hiding::streams(c.circuit(), &st.pub_io(), &UniformBlindVcCircuit::machine_context(&binding), &proof).unwrap();
    let mut heap = good.arena[..2 * 48].to_vec();
    heap[2 * 7] = descriptor(CRED_CHILD_SHAPE).append_main_block(&mut heap, &streams).unwrap();
    refuse_of("a vote's presentation as a pass", s, heap, program, true);
    // Nor does the vote's own leg go with another account: its program opens the transaction.
    cast.execute(credential_act_program()).unwrap();
    let mut beside = cast.arena.clone();
    put_dw(&mut beside, 0, joint());
    refuse("a vote beside another account", s, beside, false);
}

#[test]
fn credential_door_closes_its_shapes() {
    let w = witness(1);
    let update = enroll(&w);
    let t = update.before.terms;
    let word = descriptor(WORD_SHAPE);
    let act = descriptor(ACT_SHAPE);
    // Both raw batch shapes must fit. A fold or a closing cannot precede
    // the action. The runtime must use the reserved first position.
    for name in ["small", "open", "fold", "closing"] {
        let fits = closing::program_call::action_fits(&act, &descriptor(name));
        assert_eq!(fits, matches!(name, "small" | "open"), "{name} beside credential action");
    }
    let passes = descriptor(PASS_SHAPE);
    // A pass and a word are programs like any: with half a room for each a batch has as many as it likes.
    let half = crate::solana_squared::step::fold::root_room();
    for (name, d) in [("word", &word), ("pass", &passes)] {
        assert!(d.block_words() <= half.arena_words, "{name}");
        assert!(closing::program_call::lanes(d).unwrap().iter().zip(&half.activations).all(|(n, most)| n <= most), "{name}");
    }
    let key = t.proven_key([word.digest(), act.digest(), passes.digest()]);
    // What keygen and every node ask of the network's manifest.
    closing::ProgramCall::credential_registry(&key.shapes).unwrap();
    for wrong in [vec![word.digest(), act.digest()], vec![word.digest(), passes.digest(), act.digest()]] {
        assert!(closing::ProgramCall::credential_registry(&wrong).is_err());
    }
    let signer = Signers::new([31; 32]);
    let keys = Keys::read(&dir()).unwrap();
    let genesis = Ledger::genesis(vec![
        (ACCOUNT, account(&key.bound_vk(), &update.before.commitment())),
        (t.issuer_acct, account(&signer.vk(), &ZERO)),
    ], &[]).unwrap();
    let shapes = key.shapes.as_slice().try_into().unwrap();
    let run = |ledger: &Ledger, post, salt, shape: Descriptor, proof, issuer: bool, work: DoorWork| {
        let mut batch = Batch::new(INST, ledger);
        let moves = Moves::default();
        let mut legs = vec![StepLeg { key: ACCOUNT, commitment: post, moves, auth: Auth::Claimed }];
        if issuer {
            let msg = batch.leg_digest(&update.place.tx, &t.issuer_acct, &ZERO, &moves).unwrap();
            let auth = Auth::Signed(signer.sign(0, &msg).unwrap());
            legs.push(StepLeg { key: t.issuer_acct, commitment: ZERO, moves, auth });
        }
        batch.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
        let claim = batch.claims()[0].clone();
        let raw = if issuer { "small" } else { "open" };
        let plan = closing::ProgramPlan::new(&keys, raw, usize::from(!issuer)).unwrap();
        let (child, after) = batch.prove_child(raw, [71; 32]).unwrap();
        let leg = ProvenLeg { key: key.clone(), shape, proof };
        let encoded = leg.node_bytes().unwrap();
        eprintln!("credential issuer={issuer} program call {} bytes", encoded.len());
        let wire = closing::ProgramCall::from_node_bytes(&encoded).unwrap();
        assert_eq!(wire.node_bytes(), encoded);
        wire.check_node(&INST, &claim).unwrap();
        assert_eq!(wire.requires_first(), !issuer);
        let measured = plan.program(&wire, closing::Companion::Raw).unwrap();
        let predicted = plan.door(&work, closing::Companion::Raw).unwrap();
        assert_eq!(measured, predicted);
        assert_eq!((measured.wire.min, measured.wire.max), (encoded.len(), encoded.len()));
        eprintln!("credential issuer={issuer} fixed demand {measured:?}");
        if !issuer {
            // SSQREG01 + count + three names, followed by the local stream codec.
            assert_eq!(&encoded[112..120], b"SSQVC001");
            let mut other_registry = encoded.clone();
            other_registry[16] ^= 1;
            assert!(closing::ProgramCall::from_node_bytes(&other_registry).is_err());
            assert!(closing::ProgramCall::from_node_bytes(&encoded[..encoded.len() - 8]).is_err());
            let mut long = encoded.clone();
            long.extend([0; 8]);
            assert!(closing::ProgramCall::from_node_bytes(&long).is_err());
            let mut swapped = encoded.clone();
            swapped[16..112].rotate_left(32);
            assert!(closing::ProgramCall::from_node_bytes(&swapped).is_err());
            assert!(closing::ProgramCall::from_node_bytes(&encoded[112..]).is_err());
            let mut corrupted = encoded.clone();
            corrupted[120] ^= 1;
            let bad = closing::ProgramCall::from_node_bytes(&corrupted).unwrap();
            assert!(bad.check_node(&INST, &claim).is_err());
        }
        let book = closing_book();
        let exec = book.run(&INST, &keys, &child, &[Shown::Bound(&claim, &leg)]).unwrap();
        let counts = SemTileCounts::of(&exec);
        eprintln!("credential issuer={issuer} lane 18 {counts:?}");
        assert!(counts.fits(&closing::room()));
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.activation_counts[18], 1);
        assert_eq!(exec.statement.outs[1..5], ZERO);
        drop(exec);
        let delivered = book.run(&INST, &keys, &child, &[Shown::Transmitted(&claim, &wire)]).unwrap();
        assert!(SemTileCounts::of(&delivered).fits(&closing::room()));
        let raw = closing::program_call::lanes(keys.get(child.key).unwrap()).unwrap();
        let program = closing::program_call::lanes(&leg.shape).unwrap();
        let expected: [usize; 9] = std::array::from_fn(|i| raw[i] + program[i]);
        assert_eq!(delivered.activation_counts[..9], expected);
        assert_eq!(measured.pair.lanes, expected);
        assert!(delivered.arena_words.len() <= measured.pair.arena_words);
        assert_eq!(delivered.activation_counts[18], 1);
        assert_eq!(delivered.statement.outs[1..5], ZERO);
        drop(delivered);
        assert!(book.run(&INST, &keys, &child, &[Shown::Proven(&claim, &leg)]).is_err());
        let mut changed = claim;
        let closing::Claim::Leg { moves, .. } = &mut changed else { panic!("expected a leg") };
        moves.lamports = 1;
        assert!(book.run(&INST, &keys, &child, &[Shown::Bound(&changed, &leg)]).is_err());
        after
    };
    let enrolled = run(&genesis, update.after.commitment(), update.salt, word,
        update.prove(credential_word_program(), [32; 32]).unwrap(), true, update.work(shapes));
    let cast = vote(&update.after, &w, 1);
    run(&enrolled, cast.after.commitment(), SALT, act,
        cast.prove(credential_act_program(), [34; 32]).unwrap(), false, cast.work(shapes));
}

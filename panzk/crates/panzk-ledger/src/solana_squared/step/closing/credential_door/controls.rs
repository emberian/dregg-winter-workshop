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
    CredentialActCandidate::prepare(s, place, CredentialDoorMove::Vote { choice: 0 }, &c,
        &st, &proof, &descriptor(CRED_CHILD_SHAPE)).unwrap()
}

fn refuse(label: &str, state: &CredentialDoorState, arena: Vec<u64>, word: bool) {
    let (prog, id) = if word { (credential_word_program(), WORD_ENTRY) } else { (credential_act_program(), ACT_ENTRY) };
    let exec = prog.execute_with_args(id, 0, 0, &state.terms.commitment(), FUEL, state.commitment(), arena).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Trap, "{label}");
    assert_eq!(exec.statement.settled_root, state.commitment());
    if !word && label != "choice at option bound" {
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
        let mut arena = good.arena[..2 * 562].to_vec();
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
    let cand = CredentialActCandidate::prepare(&good.after, Place { nonce: 1, ..good.place },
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
    let mut cap = cand.arena[..2 * 562].to_vec();
    cap[14] = d.append_main_block(&mut cap, &streams).unwrap();
    refuse("poll capability at faucet", &good.after, cap, false);
    let mut changed = cand.arena;
    changed[96] ^= 1;
    refuse("mutated recipient", &good.after, changed, false);
}

#[test]
fn credential_door_closes_both_shapes() {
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
    let key = t.proven_key(word.digest(), act.digest());
    let signer = Signers::new([31; 32]);
    let keys = Keys::read(&dir()).unwrap();
    let genesis = Ledger::genesis(vec![
        (ACCOUNT, account(&key.bound_vk(), &update.before.commitment())),
        (t.issuer_acct, account(&signer.vk(), &ZERO)),
    ], &[]).unwrap();
    let run = |ledger: &Ledger, post, salt, shape: Descriptor, proof, issuer: bool| {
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
        let (child, after) = batch.prove_child(if issuer { "small" } else { "open" }, [71; 32]).unwrap();
        let leg = ProvenLeg { key: key.clone(), shape, proof };
        let encoded = leg.node_bytes().unwrap();
        eprintln!("credential issuer={issuer} program call {} bytes", encoded.len());
        let wire = closing::ProgramCall::from_node_bytes(&encoded).unwrap();
        assert_eq!(wire.node_bytes(), encoded);
        wire.check_node(&INST, &claim).unwrap();
        assert_eq!(wire.requires_first(), !issuer);
        if !issuer {
            // SSQREG01 + count + two names, followed by the local stream codec.
            assert_eq!(&encoded[80..88], b"SSQVC001");
            let mut other_registry = encoded.clone();
            other_registry[16] ^= 1;
            assert!(closing::ProgramCall::from_node_bytes(&other_registry).is_err());
            assert!(closing::ProgramCall::from_node_bytes(&encoded[..encoded.len() - 8]).is_err());
            let mut long = encoded.clone();
            long.extend([0; 8]);
            assert!(closing::ProgramCall::from_node_bytes(&long).is_err());
            let mut swapped = encoded.clone();
            swapped[16..80].rotate_left(32);
            assert!(closing::ProgramCall::from_node_bytes(&swapped).is_err());
            assert!(closing::ProgramCall::from_node_bytes(&encoded[80..]).is_err());
            let mut corrupted = encoded.clone();
            corrupted[88] ^= 1;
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
        update.prove(credential_word_program(), [32; 32]).unwrap(), true);
    let cast = vote(&update.after, &w, 1);
    run(&enrolled, cast.after.commitment(), SALT, act,
        cast.prove(credential_act_program(), [34; 32]).unwrap(), false);
}

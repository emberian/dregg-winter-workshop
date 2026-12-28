// SPDX-License-Identifier: AGPL-3.0-or-later
//! The proofs of a paid registration and of the clock transaction before it, and which of them the directory's key takes.

use super::*;
use panzk_zkvm::solana_squared::step::closing::directory::{
    DirectoryWork, DirectoryWorkKind as Kind, clock::Profile,
};

fn legs(a: &Assembled) -> Vec<(usize, &DirectoryWork)> {
    taken_in(&a.proofs).map(|(i, proof)| {
        let Proof::Directory(work) = proof else { panic!("unexpected recursive claim {i}") };
        work.check(&a.tape.inst, &a.batch.claims()[i]).unwrap();
        (i, work.as_ref())
    }).collect()
}

fn prove_and_check(m: &NetworkManifest, a: &Assembled, path: &str) {
    let L1ExecutionKind::L1ZkProof { root: Some(root), .. } = &m.execution else { panic!("missing L1 key") };
    assert_eq!(a.exits.len(), 1);
    let key = crate::core::root_key().unwrap();
    let takes = Takes::of(m).unwrap();
    let claim = Claimed {
        header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox,
        deposits: &a.tape.deposits, exits: &a.tape.exits, shown: None,
    };
    let verify = |proof: &[u64], of: &Claimed<'_>| check(&takes, Words { key: &key[0], book: &key[1], proof }, of);
    eprintln!("directory-clock begin {path}");
    let started = std::time::Instant::now();
    let mut proof = prove_recursive_root(m, root, a, 100);
    eprintln!("directory-clock end {path} elapsed={:?} root_words={}", started.elapsed(), proof.len());
    verify(&proof, &claim).unwrap();
    assert!(verify(&proof, &Claimed { exits: &[], ..claim }).is_err());
    let mid = proof.len() / 2;
    proof[mid] ^= 1;
    assert!(verify(&proof, &claim).is_err());
}

fn signed_lease(t: &mut Two, keys_dir: &std::path::Path) -> (Setup, Root, [u8; 50], MempoolAction) {
    let (setup, action) = configure(t, keys_dir);
    let payer_keys = Keys::new([0x31; 32]);
    let payer = home_of(&payer_keys.vk(), None, &PLAIN, 0);
    let create = MempoolAction::CreateAccount {
        vk: payer_keys.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None,
    };
    let setup_batch = t.batch(&[], vec![action], &[]);
    assert!(setup_batch.results[0].is_ok());
    assert_eq!(legs(&setup_batch)[0].1.kind(), Kind::Seal);
    let fund = t.batch(&[(address_of(&payer), 10_000_000)], vec![create], &[]);
    assert!(fund.results[0].is_ok());
    let (key, name) = paid_registration(t, keys_dir, &setup, "alice", &payer_keys, payer);
    (setup, payer, key, name)
}

/// A new network's setup of the directory, which every name waits for, is one proof for L1: the closing that takes the seal in, with no root over it.
#[test]
#[ignore = "a closing's proof, of some 100 CPU seconds; see directory-setup-closes.tsv"]
fn a_setup_settles_by_its_closing_alone() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, slot_len: 1, pool: false,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    let mut t = Two::proof(m, dir.path());
    let (_, action) = configure(&t, &made.keys_dir);
    let a = t.batch(&[], vec![action], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert_eq!(legs(&a).iter().map(|l| l.1.kind()).collect::<Vec<_>>(), [Kind::Seal]);

    let L1ExecutionKind::L1ZkProof { closing: Some(closing), .. } = &m.execution else { panic!("a new network names the key of closings") };
    let job = ProverJob::Child {
        job_id: 7,
        seq: a.header.seq,
        room_name: crate::core::SPAN_ROOM.into(),
        tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
        inside: taken_in(&a.proofs).map(|(i, p)| (i as u32, hex::encode(encode_claim_proof(p).unwrap()))).collect(),
        closing_key: Some(closing.clone()),
    };
    let started = std::time::Instant::now();
    let made = crate::core::execute_prover_job(&job, m.bin_profile(), 0, false).unwrap();
    eprintln!("the setup's proof: {:?}", started.elapsed());
    let ProverOutput::L1TransparentSpan { first_seq, last_seq, key_hex, proof_words, post_root, .. } = made else {
        panic!("a batch and the directory's seal fit one closing for L1")
    };
    assert_eq!((first_seq, last_seq, &key_hex, post_root), (a.header.seq, a.header.seq, closing, a.tape.post));

    let (takes, [key, book]) = (Takes::of(m).unwrap(), crate::core::closing_key().unwrap());
    let claim = Claimed {
        header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox,
        deposits: &a.tape.deposits, exits: &a.tape.exits, shown: None,
    };
    let verify = |proof: &[u64], of: &Claimed<'_>| check(&takes, Words { key: &key, book: &book, proof }, of);
    verify(&proof_words, &claim).unwrap();
    // Of the state that this batch began from, and of no other.
    assert!(verify(&proof_words, &Claimed { pre: &a.header.post_state, ..claim }).is_err());
    let [roots, rows] = crate::core::root_key().unwrap();
    assert!(check(&takes, Words { key: &roots, book: &rows, proof: &proof_words }, &claim).is_err(), "a closing under the key of roots");
    let mut damaged = proof_words.clone();
    damaged[proof_words.len() / 2] ^= 1;
    assert!(verify(&damaged, &claim).is_err());
}

#[test]
fn ordinary_paid_edit_positions_and_refusals() {
    use crate::core::{SPAN_ROOM, directory_proofs::next_edit, inside, plan, tree_keys};
    let dir = tempfile::tempdir().unwrap();
    // A network of before, whose key takes an edit as two proofs.
    let made = crate::cli::generate_with_edit_clock(&KeygenOptions {
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, slot_len: 1,
        pool: false, tickets: 8, seats: 20, producers: vec![30, 25, 20, 15, 10],
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let mut t = Two::proof(&made.manifest, dir.path());
    assert!(!t.sequencer.bound_names.direct_clock);
    let (setup, _, key, name) = signed_lease(&mut t, &made.keys_dir);
    let a = t.batch(&[], vec![name], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert_eq!(a.after.names.v2.machine.entry(&key).unwrap().seq, 1);
    let lease = setup.lease.unwrap();
    assert_eq!((a.exits.len(), a.exits[0].recipient, a.exits[0].amount), (1, lease.treasury, lease.lamports));
    let legs = legs(&a);
    assert_eq!(legs.iter().map(|(i, w)| (*i, w.kind())).collect::<Vec<_>>(),
        [(0, Kind::Edit), (1, Kind::Edit)]);
    let keys = tree_keys().unwrap();
    let mut shown = taken_in(&a.proofs).collect::<Vec<_>>();
    let plan = plan::preflight(inside(&shown).unwrap(), &a.tape.inst, &a.tape.claims, SPAN_ROOM, &keys).unwrap();
    let (index, register) = next_edit(0, legs[0].1, plan.steps.get(1)).unwrap();
    assert_eq!(index, 1);
    assert!(std::ptr::eq(register, legs[1].1));
    assert_eq!(plan.steps.len(), 2);
    assert!(next_edit(1, register, None).is_none());
    assert!(next_edit(0, legs[0].1, None).is_none());
    // The same keys and slot cannot justify swapped or repeated claims.
    let clock = shown[0].1;
    shown[0].1 = shown[1].1;
    shown[1].1 = clock;
    assert!(plan::preflight(inside(&shown).unwrap(), &a.tape.inst, &a.tape.claims, SPAN_ROOM, &keys).is_err());
    shown[0] = shown[1];
    assert!(plan::preflight(inside(&shown).unwrap(), &a.tape.inst, &a.tape.claims, SPAN_ROOM, &keys).is_err());
}

/// The whole of a paid name as a new network proves it: the clock and the edit are one proof each and one closing takes both.
#[test]
#[ignore = "a recursive proof of a minute or more; see directory-clock.tsv"]
fn paid_name_is_two_proofs_and_one_closing() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, slot_len: 1,
        pool: false, tickets: 8, seats: 20, producers: vec![30, 25, 20, 15, 10],
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    let mut t = Two::proof(m, dir.path());
    let (setup, payer, key, name) = signed_lease(&mut t, &made.keys_dir);
    let lease = setup.lease.as_ref().unwrap();
    assert_eq!(t.state.names.v2.machine.queue_indices(), (0, 0));
    let a = t.batch(&[], vec![name], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert!(OnL1::of(&t.member, a.batch.claims(), &a.proofs).unwrap().is_none());
    assert_eq!((a.exits.len(), a.exits[0].recipient, a.exits[0].amount), (1, lease.treasury, lease.lamports));
    assert_eq!(net(&a.after.ledger.get(&payer).unwrap().holds(), NATIVE), 10_000_000 - i128::from(lease.lamports));
    let names = &a.after.names.v2;
    let entry = names.machine.entry(&key).unwrap();
    assert_eq!(entry.seq, 1);
    // The clock brought the directory to the batch's slot, so no seal follows, and a restart reads the same state.
    assert_eq!((names.machine.slot(), names.bound_meta_slot), (a.after.ledger.slot, a.after.ledger.slot));
    assert!(DeskState::from_bytes(&t.member, &a.after.to_bytes()).unwrap().to_bytes() == a.after.to_bytes());
    assert!(!names.expires(entry.lease_expiry - 1));
    assert!(names.expires(entry.lease_expiry));
    let expired = names.closed(&Names::scope(&t.member.inst), entry.lease_expiry).unwrap();
    assert!(expired.machine.entry(&key).is_none());
    assert!(expired.machine.entry_raw(&key).is_some());

    let shown = legs(&a);
    assert_eq!(shown.iter().map(|(_, w)| w.kind()).collect::<Vec<_>>(), [Kind::Clock, Kind::Name]);
    let claims = a.batch.claims();
    for (n, (i, w)) in shown.iter().enumerate() {
        let other = shown[1 - n].0;
        assert!(w.check(&a.tape.inst, &claims[other]).is_err());
        let bytes = w.to_bytes();
        // Behind the tag, the nonce, the slot, twelve digests and the length of the heap: of a clock the dispatch, the edit's
        // operation, deadline, digest, queue, states, metadata, home, price and roster; of an edit also the transaction, the
        // cell of its fact and that fact, a sibling of each climb, the name's key and a word of the owner's signature.
        let len = u64::from_le_bytes(bytes[8 * 51..8 * 52].try_into().unwrap()) as usize;
        let words: &[usize] = match w.kind() {
            Kind::Clock => &[11, 64, 77, 80, 105, 134, 236, 244, 348, 370, 384],
            _ => &[0, 10, 60, 64, 80, 105, 134, 184, 216, 248, 348, 370, 384, 432, 656, 880, 1552, 1808, 2064, 2320, 2840, len - 1],
        };
        for &word in words {
            let mut bad = bytes.clone();
            bad[8 * (52 + word)] ^= 1;
            let changed = DirectoryWork::from_bytes(&bad).unwrap();
            assert!(changed.check(&a.tape.inst, &claims[*i]).is_err(), "accepted {:?} with another word {word}", w.kind());
        }
    }
    prove_and_check(m, &a, "name");
}

/// Use the same receiver and target slot on either side of a real enqueue.
/// At the next slot the pending item is due and no clock may advance.
#[test]
fn queued_clock_keeps_the_edit_receiver() {
    use names::bound::{prepare_edit, show_pending_edit, test_env_for};
    use od::{Action, Forced, Mode, NotarylessJudge, ReceiptRoster, Registration};

    let inst = [7; 4];
    let env = test_env_for(inst, Profile::Direct);
    let judge = NotarylessJudge::new(env.home);
    let mut dir = env.genesis_directory();
    let studio = names::studio();
    let slot = od::FORCE_WINDOW - 1;
    let action = Action::AdvanceClock(slot);
    let tick = |dir: &od::Directory| {
        let replay = Replay::new(dir, &judge, &action).unwrap();
        let mut after = dir.clone();
        after.step(&judge, &action).unwrap();
        let m = DirectoryMeta::of_directory(dir, 2, [3; 4], [4; 4]);
        let edit = replay.opening().unwrap().1[16..20].try_into().unwrap();
        let n = DirectoryMeta { meta_slot: slot, v2_chain: step::h(m.v2_chain, edit), ..m };
        let from = env.frame_for(dir, &m, &studio);
        let to = env.frame_for(&after, &n, &studio);
        let claim = Claim::Leg {
            key: names::account(), vk: env.key.bound_vk(), tx: [8; 4], before: from.commitment(),
            commitment: to.commitment(), moves: Moves::lamports(0), nonce: 2, slot,
        };
        let witness = EditWitness::from_action(
            dir, &after, &action, env.home, env.lease, ReceiptRoster::EMPTY, step::ZERO, step::ZERO,
        ).unwrap();
        let pending = prepare_edit(&env, &inst, 0, &claim, from, to, m, n, replay, witness, true).unwrap();
        let Proof::Directory(work) = show_pending_edit(&env, &inst, &claim, &pending).unwrap() else { unreachable!() };
        work.kind()
    };
    assert_eq!(tick(&dir), Kind::Clock);
    let owner = owner_key(23);
    let reg = Registration {
        name_key: NotarylessJudge::scoped_secret_key(owner.verifying_key().encode().as_slice()),
        mode: Mode::ScopedSecret, owner_pin: owner_pin(&owner), ciphertext_digest: [1; 32],
        blob_digest: [2; 32], lease_expiry: 0, fee_nullifier: [3; 32],
    };
    let mut cert = vec![0];
    cert.extend(mldsa_sign(&owner, &reg.statement(&env.home, &env.toprf_key_commit), od::SSEC_REGISTER_CONTEXT));
    let forced = Forced { enqueued_slot: 0, of: reg, payload_digest: Forced::digest(&cert) };
    dir.step(&judge, &Action::EnqueueForced(forced, cert, false)).unwrap();
    assert_eq!(dir.last_clock(), slot);
    assert_eq!(tick(&dir), Kind::Name);
    assert!(Replay::new(&dir, &judge, &Action::AdvanceClock(slot + 1)).is_err());
}

/// Load keys from the two networks in alternating order, including a
/// sequencer and a prover reopening their on-disk configs and logs.
#[test]
fn genesis_pins_each_network_across_restarts() {
    use crate::config::{RoleConfig, RoleKind};
    use crate::core::{NodeCore, check_keys};
    let tmp = tempfile::tempdir().unwrap();
    let options = |name: &str| KeygenOptions {
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, pool: false, tickets: 8,
        seats: 20, producers: vec![30, 25, 20, 15, 10],
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(tmp.path().join(name))
    };
    let ordinary = crate::cli::generate_with_edit_clock(&options("ordinary")).unwrap();
    let joint = generate_cluster_configs(&options("joint")).unwrap();
    let open = |made: &crate::cli::GeneratedCluster, direct: bool| {
        let manifest = NetworkManifest::load(&made.network).unwrap();
        let inst = manifest.step_chain().unwrap().instance();
        let key = BoundDirectoryEnv::load(&manifest, inst).unwrap().key;
        assert_eq!(key.shapes.len(), 6);
        let ledger = manifest.genesis_ledger().unwrap();
        assert_eq!(ledger.get(&names::account()).unwrap().as_vk().unwrap().vk, wide(&key.bound_vk()));
        for path in [&made.sequencer, &made.provers[0]] {
            let cfg = RoleConfig::load(path).unwrap();
            let node = NodeCore::open(&cfg, &NetworkManifest::load(&cfg.network_manifest).unwrap()).unwrap();
            assert_eq!(node.env().bound_names.direct_clock, direct);
            assert_eq!(node.env().bound_names.key, key);
        }
        key.shapes
    };
    let standard = open(&ordinary, false);
    let selected = open(&joint, true);
    assert_ne!(standard[0], selected[0]);
    assert_ne!(standard[1], selected[1]);
    assert_eq!(standard[2..], selected[2..]);
    assert_eq!(open(&ordinary, false), standard);
    assert_eq!(open(&joint, true), selected);
    let mut wrong = joint.manifest.clone();
    wrong.directory_epoch += 1;
    for role in [RoleKind::Sequencer, RoleKind::Prover] {
        assert!(check_keys(&wrong, role, false).unwrap_err().contains("genesis directory"));
    }
    let mut changed = joint.manifest.clone();
    changed.genesis_ledger_hex = ordinary.manifest.genesis_ledger_hex.clone();
    assert!(crate::core::proves_for(&changed, false).unwrap_err().contains("genesis directory"));
}

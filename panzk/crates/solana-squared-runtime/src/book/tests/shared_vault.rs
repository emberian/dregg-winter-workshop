// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the ordinary node / venues-room vault boundary. L1 checks
//! the batch changing the shared commitment here. Guest and directory
//! receiver omission is tested separately in step::closing::directory.
use super::*;
use crate::credentials::Office;
use crate::doors::DoorAct;
use crate::l1_proof::{Claimed, Takes, Words, check};
use crate::wire::{ProverJob, ProverOutput, encode_proving_tape};
use panzk_zkvm::solana_squared::collection::{CollectionKey, Given, NewPiece, STUDIO, Secret};
use panzk_zkvm::solana_squared::credentials::vote_subject;
use panzk_zkvm::uniform_blind_vc::vc_hold;

#[path = "../../../../solana-squared-node/tests/holder/mod.rs"]
mod holder;

#[test]
fn a_shared_account_batch_requires_its_venues_proof() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        execution: L1ExecutionKind::in_room(mosaic::ROOM), pool: false, credentials: true, gated_pool: false,
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&options).unwrap();
    let m = generated.manifest;
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    assert!(t.member.proved && t.member.venues);

    let scope = t.state.names.dir.directory_scope();
    let authority = load_ed25519_signing_key(generated.keys_dir.join("authority.key")).unwrap();
    let setup = Setup {
        authority: pk(&authority), web: None, lease: None, threshold: 0, schedules: vec![], toprf_key_commit: hex::encode([0; 50]), params: String::new(),
    };
    let setup = Op::Configure { signature: sig(&authority, &setup.message(&scope)), setup };
    let (key, first) = browser(scope, false, 1, 0);
    let (_, replacement) = browser(scope, false, 2, 0);

    let piece = NewPiece::make(&CollectionKey::new(STUDIO), &names::studio_of(&t.member.inst), 1,
        &Secret { seed: [41, 42, 43, 44], settings: 5 }, false, &dsig_realcrypto::mlkem_diversified::Address(payment(1)),
        t.member.of.profile, &[81; 32], [82; 32]).unwrap();
    let process = piece.process();
    let mint = MempoolAction::Piece { given_hex: hex::encode(Given::New(Box::new(piece)).to_bytes()), word_proof_hex: None };

    // Construct the presentation from the issuer's next tree, exactly as
    // a holder would after seeing that word. The vote follows it in order.
    let config = crate::config::RoleConfig::load(&generated.sequencer).unwrap().credentials.unwrap();
    let mut issuer = Office::open(&config, 20_000).unwrap();
    let (attrs, blind) = ([34, 756, 1, 0, 20_000, 0xa11ce], [1, 2, 3]);
    let slot = issuer.enroll(attrs, vc_hold(&blind)).unwrap();
    let mut doors = t.state.doors.as_deref().unwrap().clone();
    let rules = t.member.doors.as_ref().unwrap();
    let word = issuer.next(&doors.told(), &t.member.inst, 20_000).unwrap().unwrap();
    let enroll = DoorAct::Word { word_hex: hex::encode(word.to_bytes()) };
    doors.act(rules, &enroll).unwrap();
    let told = doors.describe(rules);
    let credential = holder::credential(&told, &doors.tree().unwrap(), slot, attrs, blind);
    let proof = holder::act(&holder::policy(&told, "poll"), &credential, b"poll", 1, &vote_subject(1, 1), 23).unwrap();
    let vote = DoorAct::Vote { poll: 1, choice: 1, admission_hex: hex::encode(proof.to_bytes().unwrap()) };
    let a = t.batch(&[], vec![
        item(setup), item(first), item(replacement), mint,
        MempoolAction::Door { act: enroll }, MempoolAction::Door { act: vote },
    ], &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    assert_eq!(t.state.names.v2.machine.entry(&key).unwrap().seq, 2);
    assert_eq!(t.state.studio.process(0), Some(&process));
    assert_eq!(a.results[5].as_ref().unwrap()["tally"], json!([0, 1]));
    assert_eq!(t.commitment(&names::account()), wide(&names::commitment(&t.state.names, &t.state.studio, &t.state.doors_digest(&t.member))));

    let job = ProverJob::L1TransparentSpan {
        job_id: 1, first_seq: a.header.seq, last_seq: a.header.seq, room_name: room.clone(), tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
    };
    let out = crate::core::execute_prover_job(&job, m.bin_profile(), 0, false).unwrap();
    let ProverOutput::L1TransparentSpan { proof_words, post_root, .. } = out else { unreachable!() };
    assert_eq!(post_root, a.tape.post);
    let [key, book] = crate::core::vault_key(&m).unwrap();
    let takes = Takes::of(&m).unwrap();
    let claimed = Claimed { header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox,
        deposits: &a.tape.deposits, exits: &a.tape.exits, shown: None };
    let verify = |proof| check(&takes, Words { key: &key, book: &book, proof }, &claimed);
    verify(&proof_words).unwrap();
    assert!(verify(&[]).is_err());
    let mut damaged = proof_words.clone();
    damaged[proof_words.len() / 2] ^= 1;
    assert!(verify(&damaged).is_err());
    crate::l1::tests::settle_all(dir, generated.keys_dir, m, [key, book], vec![(&a, proof_words, None)]);
}

/// Browser job to raw ENQUEUE accounts. No injected Deposit and no
/// manually assembled owner signature, locator token or upload header.
#[cfg(feature = "litesvm-backend")]
#[test]
fn browser_global_lease_credits_the_treasury_through_the_vault() {
    use crate::l1::{L1Adapter as _, clean::Kind};
    use panzk_zkvm::solana_squared::net;
    use serde_json::Value;

    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        execution: L1ExecutionKind::in_room(mosaic::ROOM), pool: false, custody: true,
        max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let mut made = generate_cluster_configs(&options).unwrap();
    // Like a_name_through_the_vaults_program_comes_before_the_sequencers,
    // exercise ingress only. No settlement depends on these fixture pins.
    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.epoch_key_hash) = ([0x77; 32], [0xE3; 32], [0x5E; 32]);
    let m = &made.manifest;
    let so = crate::vault_program::of(m, None).unwrap();
    assert!(*so == *crate::vault_program::LEAN);
    let checker = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so")).unwrap();
    let vault = crate::cli::bootstrap_l1_with_verifier(m, &so, &made.keys_dir, Some(&checker)).unwrap();
    let env = |i: u8| Env::new(m, None, &dir.path().join(i.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), m).unwrap());
    let scope = t.state.names.dir.directory_scope();
    let authority = load_ed25519_signing_key(made.keys_dir.join("authority.key")).unwrap();
    let committee = ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[42; 32]).unwrap();
    let top = hex::encode(committee.public.key_commit());
    let params = committee.public.to_bytes();
    let treasury = [71; 32];
    let setup = Setup {
        authority: pk(&authority), web: None, threshold: 0, schedules: vec![],
        lease: Some(names::v2::Lease { treasury, lamports: 101, slots: 1000, grace_slots: 0 }),
        toprf_key_commit: top.clone(), params: hex::encode(&params),
    };
    one(&mut t, Op::Configure { signature: sig(&authority, &setup.message(&scope)), setup });

    let mut desk = solana2_names::Desk::default();
    let meta = t.state.names.v2_metadata(false).unwrap();
    let instance = hex::encode(&wide(&t.member.inst)[..32]);
    let quote = |v: Value| serde_json::to_vec(&json!({"v2":{"terms":{
        "instance":instance, "lettersChain":hex::encode(t.state.names.mail().0), "v2":v,
    }}})).unwrap();
    let (terms,_) = desk.call(&quote(meta.clone()),&params).unwrap();
    assert_eq!(terms["lamports"],"101");
    assert_eq!(terms["slots"],"1000");
    assert_eq!(terms["treasury"],hex::encode(treasury));
    assert_eq!(terms["threshold"],2);
    for i in [0, 8, 16, 17, 49, 57] {
        let mut changed = meta.clone();
        let mut bytes = hex::decode(meta["terms"].as_str().unwrap()).unwrap();
        bytes[i] ^= 1;
        changed["terms"] = json!(hex::encode(bytes));
        assert!(desk.call(&quote(changed),&params).is_err());
    }
    let mut swapped = params.clone();
    *swapped.last_mut().unwrap() ^= 1;
    assert!(desk.call(&quote(meta),&swapped).is_err());
    let mut call = |op: Value, data: &[u8]| desk.call(&serde_json::to_vec(&json!({ "v2":op })).unwrap(), data).unwrap().1;
    let issuer = RateIssuer::new([4; 32]);
    let ticket = issuer.issue(7, &[0, 1], [7; 32]).unwrap();
    let request = call(json!({ "begin":{
        "instance":hex::encode(&wide(&t.member.inst)[..32]), "locator":{"kind":"GlobalHandle", "handle":"alice"},
        "random":hex::encode([3; 32]), "committee":top, "token":hex::encode(&ticket.to_bytes()[..]),
    }}), &params);
    let request = ToprfBlindRequest::from_bytes(&request).unwrap();
    let mut replies = Vec::new();
    for seat in &committee.seats[..2] {
        let mut meter = RateTokenAdmission::new(7, issuer.issuer_pin());
        replies.extend(seat.evaluate_blind(&committee.public, &request, &[0, 1], &mut meter).unwrap().to_bytes());
    }
    let issue = call(json!({"issue":{"random":"55".repeat(32)}}),&replies);
    let receipts = committee.seats[..2].iter().flat_map(|s| s.certify(&committee.public,&issue).unwrap()).collect::<Vec<_>>();
    assert!(call(json!("certified"), &receipts).is_empty());
    let job = oblivious_naming::job::Job {
        secret: [11; 32], random: [1; 32], scope, guardians: [0; 32], replaces: None,
        account: [33; 32], solana: [44; 32], payment: [55; 1584], name: "alice".into(),
    };
    let meta = serde_json::to_vec(&json!({
        "slot":"0", "expiry":"500", "mode":"global_handle", "toprfKeyCommit":top,
    })).unwrap();
    let mut body = b"DRGNV2J1".to_vec();
    body.extend((meta.len() as u32).to_le_bytes());
    body.extend(meta);
    body.extend(job.to_bytes());
    let signed: Value = serde_json::from_slice(&call(json!("register"), &body)).unwrap();
    let key: Digest = names::v2::bytes(signed["nameKey"].as_str().unwrap()).unwrap();
    let id: Hash = names::v2::bytes(signed["leaseUpload"]["id"].as_str().unwrap()).unwrap();
    let parts = signed["leaseUpload"]["parts"].as_array().unwrap();
    assert!(parts.len() > 1);
    for (i, part) in parts.iter().enumerate() {
        let payload = hex::decode(part.as_str().unwrap()).unwrap();
        vault.enqueue(Kind::EpochEnvelope, treasury, if i == 0 { 101 } else { 0 }, None, &payload, None).unwrap();
    }
    let records = vault.observe_vault().unwrap().pending_deposits;
    assert_eq!(records.len(), parts.len());
    for (i, d) in records.iter().enumerate() {
        let entry = d.to_entry().unwrap();
        assert_eq!(entry.of.kind, KIND_SEAL);
        assert_eq!(entry.of.amount, if i == 0 { 101 } else { 0 });
        let a = t.take(vec![entry], vec![], &[]);
        let done = i + 1 == parts.len();
        assert_eq!(t.state.names.v2.machine.entry(&key).is_some(), done);
        if done { assert_eq!(names_of(&a.data).unwrap().ordered, [(id, names::Outcome::Done)]); }
    }
    assert_eq!(net(&t.state.ledger.get(&key_of(&treasury)).unwrap().holds(), NATIVE), 101);
}

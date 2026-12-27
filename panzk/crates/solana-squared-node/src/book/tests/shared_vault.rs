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

#[path = "../../../tests/holder/mod.rs"]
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
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution else { unreachable!() };
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    assert!(t.member.proved && t.member.venues);

    let scope = t.state.names.dir.directory_scope();
    let authority = load_ed25519_signing_key(generated.keys_dir.join("authority.key")).unwrap();
    let notary = SigningKey::from_bytes(&[83; 32]);
    let setup = Setup {
        authority: pk(&authority), notary: pk(&notary), fact_notary: hex::encode(signing_key(84).verifying_key().encode()),
        web_notaries: None, threshold: 0, schedules: vec![], toprf_key_commit: hex::encode([0; 50]), params: String::new(),
    };
    let setup = Op::Configure { signature: sig(&authority, &setup.message(&scope)), setup };
    let owner = principal(7);
    let key = [17; 50];
    let first = register(&scope, &owner, &notary, key, vec![]);
    let record = LivingPrincipalRecord { record_seq: 2, principal_pin: owner_pin(&owner), edge_label: None, slots: vec![] };
    let replacement = seal_living_record(&[6; 32], &scope, &key, 0, 0, 0, &record, [9; 24]).unwrap();

    let piece = NewPiece::make(&CollectionKey::new(STUDIO), &names::studio_of(&t.member.inst), 1,
        &Secret { seed: [41, 42, 43, 44], settings: 5 }, false, &dsig_realcrypto::mlkem_diversified::Address(payment(1)),
        t.member.of.profile, &[81; 32], [82; 32]).unwrap();
    let process = piece.process();
    let mint = MempoolAction::Piece { given_hex: hex::encode(Given::New(Box::new(piece)).to_bytes()) };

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
        item(setup), item(first), item(signed_update(&scope, &owner, &replacement)), mint,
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

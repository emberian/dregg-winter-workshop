// SPDX-License-Identifier: AGPL-3.0-or-later
//! An issuer's word and a vote, each in a batch that a prover closes and that the vault's program settles by the proof alone.
use super::*;
use crate::credentials::Office;
use crate::doors::DoorAct;
use panzk_zkvm::solana_squared::credentials::vote_subject;
use panzk_zkvm::uniform_blind_vc::vc_hold;

#[path = "../../../../solana-squared-node/tests/holder/mod.rs"]
mod holder;

#[test]
fn the_vault_settles_an_issuers_word_and_a_vote_by_their_proofs() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), pool: false, credentials: true,
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&options).unwrap();
    let m = generated.manifest;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    assert!(t.member.proved && t.member.venues);

    let config = crate::config::RoleConfig::load(&generated.sequencer).unwrap().credentials.unwrap();
    let mut issuer = Office::open(&config, 20_000).unwrap();
    let (attrs, blind) = ([34, 756, 1, 0, 20_000, 0xa11ce], [1, 2, 3]);
    let slot = issuer.enroll(attrs, vc_hold(&blind)).unwrap();
    let bound_account = t
        .member
        .doors
        .as_ref()
        .unwrap()
        .bound
        .as_ref()
        .expect("bound credential door enabled on L1ZkProof")
        .account;
    let modes = crate::core::venue_modes::venue_proofs(&t.member, &t.state);
    assert!(
        modes.iter().any(|v| v["venue"] == "credentials"
            && v["address"] == hex::encode(address_of(&bound_account))
            && v["proofMode"] == "l1_proof"
            && v["l1Proved"] == true),
        "{modes:?}"
    );
    let issued_before = {
        let rules = t.member.doors.as_ref().unwrap();
        t.state.doors.as_ref().unwrap().told_with(rules, &t.state.ledger)
    };
    let enroll = issuer.next_act(&issued_before, &t.member.inst, 20_000).unwrap().unwrap();
    let t0 = std::time::Instant::now();
    let b_word = t.batch(&[], vec![MempoolAction::Door { act: enroll }], &[]);
    eprintln!("a word's batch is made in {:.2} s", t0.elapsed().as_secs_f64());
    assert!(b_word.results[0].is_ok(), "{:?}", b_word.results);
    assert_eq!(b_word.proofs.len(), 1);
    assert!(matches!(b_word.proofs[0], Proof::Door(_)));

    let told = {
        let rules = t.member.doors.as_ref().unwrap();
        t.state.doors.as_ref().unwrap().describe_with(rules, &t.member, &t.state.ledger)
    };
    assert_eq!(told["account"], json!(hex::encode(address_of(&bound_account))));
    let credential = holder::credential(&told, &t.state.doors.as_ref().unwrap().tree().unwrap(), slot, attrs, blind);
    // Legacy Standard128 presentation must be refused on a bound L1-proved credential door.
    let legacy = holder::act(&holder::policy(&told, "poll"), &credential, b"poll", 1, &vote_subject(1, 1), 22).unwrap();
    let legacy_vote = DoorAct::Vote { poll: 1, choice: 1, admission_hex: hex::encode(legacy.to_bytes().unwrap()) };

    let bound_proof = holder::act_vote_bound(&holder::policy(&told, "poll"), &credential, t.member.inst, bound_account, 1, 1, &vote_subject(1, 1), 23).unwrap();
    let vote = DoorAct::Vote { poll: 1, choice: 1, admission_hex: hex::encode(bound_proof.to_bytes().unwrap()) };
    let t1 = std::time::Instant::now();
    // Even an all-refused batch advances Two's tip. Put the rejected
    // presentation first in the same batch so the vault sees every header.
    let b_vote = t.batch(&[], vec![
        MempoolAction::Door { act: legacy_vote },
        MempoolAction::Door { act: vote },
    ], &[]);
    eprintln!("a vote's batch is made in {:.2} s, and its proof is a prover's", t1.elapsed().as_secs_f64());
    assert_eq!(b_vote.header.seq, b_word.header.seq + 1);
    assert_eq!(b_vote.header.prev_state, b_word.header.post_state);
    assert!(b_vote.results[0].as_ref().unwrap_err().contains("does not take this kind of credential"));
    assert!(b_vote.results[1].is_ok(), "{:?}", b_vote.results);
    assert_eq!(b_vote.results[1].as_ref().unwrap()["tally"], json!([0, 1]));
    assert_eq!(b_vote.results[1].as_ref().unwrap()["proofMode"], json!("l1_proof"));
    assert_eq!(b_vote.proofs.len(), 1);
    assert!(matches!(b_vote.proofs[0], Proof::Door(_)));

    // Close both bound credential batches through ClosingBook lane 18 (`prove_span`) ->
    // `ProverJob::Root` (`root_book().prove_l1`) and settle them on the real
    // LiteSVM vault, asserting on-chain refusal of omitted and single-word-corrupted proofs.
    let root_k = crate::core::root_key().unwrap();
    let fold_keys = crate::core::tree_keys().unwrap();
    let rbook = crate::core::root_book().unwrap();
    let root_prove = |label: &str, batch: &Assembled, seed: [u8; 32]| -> Vec<u64> {
        let inside = crate::core::taken_in(&batch.proofs).collect::<Vec<_>>();
        let child = crate::core::prove_span(&batch.tape, crate::core::SPAN_ROOM, &inside, false).unwrap();
        assert!(child.claims.is_empty(), "{label} closing left claims");
        rbook
            .prove_l1(&batch.tape.inst, &fold_keys, &child, panzk_zkvm::solana_squared::step::l1::Opening1::EVERYDAY, seed)
            .unwrap()
            .words()
            .unwrap()
    };
    let word_root_words = root_prove("word", &b_word, [91; 32]);
    let vote_root_words = root_prove("vote", &b_vote, [92; 32]);
    crate::l1::tests::settle_batches(
        dir,
        generated.keys_dir,
        m,
        vec![
            (root_k.clone(), &b_word, word_root_words, None),
            (root_k, &b_vote, vote_root_words, None),
        ],
        true,
    );
}

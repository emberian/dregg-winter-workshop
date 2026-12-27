// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::l1_proof::{Claimed, Takes, Words, check};
use crate::wire::{ProverJob, ProverOutput, encode_proving_tape};
use panzk_zkvm::solana_squared::collection::{Given, NewPiece, Secret};

/// Bound-key Studio handover (`studio_move_bound`) discharges through `ClosingBook` lane 18
/// (`Proof::Proven(ProgramCall)`, `SSQREG01`) and settles on the real `LiteSVM` L1 proof vault
/// with zero remaining L1 claims, while refusing unproved Mints, missing/tampered `word_proof_hex`,
/// and tampered `ProgramCall` / L1 root proofs.
#[test]
fn studio_handover_closes_in_lane18_and_settles_on_l1_vault() {
    use crate::core::{execute_prover_job, is_taken_in, root_key, taken_in, venue_modes};
    use crate::l1_shown::Shown as OnL1;
    use crate::wire::{encode_claim_proof, encode_told};
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::Wallet;
    use panzk_zkvm::solana_squared::collection::Handover;
    use panzk_zkvm::solana_squared::evidence::Proof;
    use panzk_zkvm::solana_squared::step::closing::ProgramCall;

    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        directory: true,
        relays: Some(0),
        slot_len: 1,
        pool: false,
        credentials: false,
        gated_pool: false,
        max_seqs: 8,
        max_rounds: 1,
        ticket_bits: 0,
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&options).unwrap();
    let m = generated.manifest;
    let L1ExecutionKind::L1ZkProof { root: Some(root_hex), .. } = m.execution.clone() else {
        panic!("expected L1ZkProof with recursive root");
    };

    // Mint from the empty collection on the proved directory account.
    let inst = m.step_chain().unwrap().instance();
    let studio_acct = names::studio_of(&inst);
    let profile = m.bin_profile();
    let ben_sk = [29u8; 32];
    let ben_pk = pool5_pk_prf(&ben_sk);
    let ben_wallet = Wallet::from_seed(&[42; 32], &ben_pk);
    let ben_to = ben_wallet.address(&ben_wallet.index(&[43; 8]));
    let ana_sk = [77u8; 32];
    let ana_pk = pool5_pk_prf(&ana_sk);
    let ana_wallet = Wallet::from_seed(&[88; 32], &ana_pk);
    let ana_to = ana_wallet.address(&ana_wallet.index(&[89; 8]));

    let initial_studio = names::studio();
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    assert!(t.member.proved && t.member.venues && t.member.bound_names.is_some());

    // 1. Honesty check: BOTH `studio` and `studioMove` report `l1_proof` on `names::account()`
    //    only because all 3 drawing guests + move + studio_mint_bound + studio_move_bound are pinned.
    let modes = venue_modes::venue_proofs(&t.member, &t.state);
    for venue_name in ["studio", "studioMove"] {
        let row = modes
            .iter()
            .find(|v| v["venue"] == venue_name)
            .unwrap_or_else(|| panic!("missing {venue_name} in {modes:?}"));
        assert_eq!(row["proofMode"], json!("l1_proof"));
        assert_eq!(row["l1Proved"], json!(true));
        assert_eq!(row["address"], hex::encode(address_of(&names::account())));
    }

    // 2. Build a real private-seed Bloom mint (`kind = 1`) + its hiding `WordGuest` proof.
    let mint_secret = Secret { seed: [3, 4, 5, 6], settings: 91 };
    let mint_piece = NewPiece::make(
        &initial_studio.key, &studio_acct, 1, &mint_secret, false, &ben_to, profile, &[7; 32], [8; 32],
    ).unwrap();
    let mint_wp = names::studio_bound::drawing_guest(1)
        .unwrap()
        .mint(&initial_studio.key, &studio_acct, &mint_piece, &mint_secret, [29; 32])
        .unwrap();
    let mint_wp_bytes = mint_wp.to_wire_bytes();
    println!("Studio Bloom mint WordGuest proof bytes: {}", mint_wp_bytes.len());
    let mint_given_hex = hex::encode(Given::New(Box::new(mint_piece)).to_bytes());
    let mint_wp_hex = hex::encode(&mint_wp_bytes);

    // 3. Negative controls on Mint admission:
    //    (a) Mint without `word_proof_hex` refused fail-closed;
    //    (b) Mint with 1-bit flipped `word_proof_hex` refused;
    let mut bad_mint_wp = mint_wp_bytes.clone();
    bad_mint_wp[mint_wp_bytes.len() / 2] ^= 1;
    let bad = t.batch(
        &[],
        vec![
            MempoolAction::Piece { given_hex: mint_given_hex.clone(), word_proof_hex: None },
            MempoolAction::Piece { given_hex: mint_given_hex.clone(), word_proof_hex: Some(hex::encode(&bad_mint_wp)) },
        ],
        &[],
    );
    assert!(bad.results[0].is_err(), "mint without word_proof_hex must be refused");
    assert!(bad.results[1].is_err(), "mint with tampered word_proof_hex must be refused");
    assert!(t.state.studio.records.is_empty());

    // 4. Honest private-seed Mint batch (`studio_mint_bound` -> ClosingBook lane 18):
    //    proposer (`prove == true`) and follower (`prove == false`) agree!
    let minted_batch = t.batch(
        &[],
        vec![MempoolAction::Piece {
            given_hex: mint_given_hex,
            word_proof_hex: Some(mint_wp_hex),
        }],
        &[],
    );
    assert!(minted_batch.results[0].is_ok(), "bound studio mint failed: {:?}", minted_batch.results);
    assert_eq!(minted_batch.results[0].as_ref().unwrap()["piece"], json!("0"));
    assert_eq!(t.state.studio.records.len(), 1);
    let held = t.state.studio.envelopes[0]
        .open(&ben_wallet, &ben_pk, &t.state.studio.records[0])
        .expect("ben must open the newly minted private piece");
    assert_eq!(minted_batch.batch.claims().len(), 1);
    assert_eq!(minted_batch.proofs.len(), 1);
    assert!(matches!(minted_batch.proofs[0], Proof::Proven(_)) && is_taken_in(&minted_batch.proofs[0]));
    assert!(OnL1::of(&t.member, minted_batch.batch.claims(), &minted_batch.proofs).unwrap().is_none());
    all_shown(&mut t.member, minted_batch.batch.claims(), &minted_batch.proofs, None).unwrap();

    // 5. Build a real handover from `ben` to `ana` (`gen_art_move` -> `studio_move_bound`).
    let moved = Handover::make(
        &t.state.studio.key, &studio_acct, &[0; 50], 0, &t.state.studio.records[0],
        &held, &ben_sk, &ana_to, profile, &[9; 32], [10; 32],
    ).unwrap();
    let word_hp = names::studio_bound::move_word_guest().unwrap()
        .handover(&t.state.studio.key, &studio_acct, &moved, &held, &ben_sk, [37; 32])
        .unwrap();
    let move_given_hex = hex::encode(Given::On(Box::new(moved)).to_bytes());
    let word_proof_bytes = word_hp.proof.to_wire_bytes();
    println!("Studio Move WordGuest proof bytes: {}", word_proof_bytes.len());
    let word_proof_hex = hex::encode(&word_proof_bytes);

    // 6. Negative controls on Handover admission + honest Handover batch:
    let mut bad_wp = word_proof_bytes.clone();
    bad_wp[word_proof_bytes.len() / 2] ^= 1;
    let a = t.batch(
        &[],
        vec![
            MempoolAction::Piece { given_hex: move_given_hex.clone(), word_proof_hex: None },
            MempoolAction::Piece { given_hex: move_given_hex.clone(), word_proof_hex: Some(hex::encode(&bad_wp)) },
            MempoolAction::Piece { given_hex: move_given_hex, word_proof_hex: Some(word_proof_hex) },
        ],
        &[],
    );
    assert!(a.results[0].is_err(), "handover without word_proof_hex must be refused");
    assert!(a.results[1].is_err(), "handover with tampered word_proof_hex must be refused");
    assert!(a.results[2].is_ok(), "bound studio handover failed: {:?}", a.results);
    assert_eq!(a.results[2].as_ref().unwrap()["piece"], json!("0"));
    assert_eq!(t.state.studio.records[0].moves, 1);
    assert!(
        t.state.studio.envelopes[0].open(&ana_wallet, &ana_pk, &t.state.studio.records[0]).is_some(),
        "ana must be able to open the transferred piece"
    );
    assert_eq!(a.batch.claims().len(), 1);
    assert_eq!(a.proofs.len(), 1);
    assert!(matches!(a.proofs[0], Proof::Proven(_)) && is_taken_in(&a.proofs[0]));
    assert!(OnL1::of(&t.member, a.batch.claims(), &a.proofs).unwrap().is_none(), "leaked external claim");
    all_shown(&mut t.member, a.batch.claims(), &a.proofs, None).unwrap();

    // Restoring a snapshot checks the Studio together with the directory account.
    let encoded = t.state.to_bytes();
    let restored = DeskState::from_bytes(&t.member, &encoded).unwrap();
    assert_eq!(restored.studio.state().commitment(), t.state.studio.state().commitment());
    let mut wrong = t.state.clone();
    wrong.studio = std::sync::Arc::new(names::studio());
    assert!(DeskState::from_bytes(&t.member, &wrong.to_bytes()).is_err());

    // 7. Negative controls on BOTH Mint & Handover `ProgramCall` (`SSQREG01`):
    for (label, batch) in [("studio_mint_bound", &minted_batch), ("studio_move_bound", &a)] {
        let Proof::Proven(call) = &batch.proofs[0] else { unreachable!() };
        let mut mutated_call = call.node_bytes();
        let mid = mutated_call.len() / 2;
        mutated_call[mid] ^= 1;
        assert!(
            ProgramCall::from_node_bytes(&mutated_call)
                .and_then(|c| c.check_node(&batch.tape.inst, &batch.batch.claims()[0]))
                .is_err(),
            "1-bit mutated {label} ProgramCall must be rejected"
        );
        let unclosed = crate::core::prove_span(&batch.tape, crate::core::SPAN_ROOM, &[], false).unwrap();
        assert_eq!(unclosed.claims.len(), 1, "omitting Proof::Proven for {label} must leave the claim unclosed");
    }

    // 8. Prove batch 0 (empty), batch 1 (private Mint via `studio_mint_bound`), and batch 2
    //    (Handover via `studio_move_bound`) through `ProverJob::Child` (ClosingBook lane 18) ->
    //    `ProverJob::Root` (zero residual claims) and settle ALL THREE on the real `LiteSVM`
    //    Solana L1 proof vault!
    let prove_root = |job_base: u64, batch: &Assembled| -> Vec<u64> {
        let inside: Vec<(u32, String)> = taken_in(&batch.proofs)
            .map(|(at, p)| (at as u32, hex::encode(encode_claim_proof(p).unwrap())))
            .collect();
        let child_job = ProverJob::Child {
            job_id: job_base,
            seq: batch.header.seq,
            room_name: crate::core::SPAN_ROOM.into(),
            tape_wire_hex: hex::encode(encode_proving_tape(&batch.tape)),
            inside,
        };
        let ProverOutput::Folded { child, .. } =
            execute_prover_job(&child_job, m.bin_profile(), 0, false).unwrap()
        else {
            unreachable!()
        };
        let mut told = batch.tape.told().unwrap();
        told.claims.clear();
        let root_job = ProverJob::Root {
            job_id: job_base + 1,
            first_seq: batch.header.seq,
            last_seq: batch.header.seq,
            root_key: root_hex.clone(),
            told_hex: hex::encode(encode_told(&told)),
            span_hex: hex::encode(&child),
        };
        let ProverOutput::L1TransparentSpan { proof_words, post_root, .. } =
            execute_prover_job(&root_job, m.bin_profile(), 0, false).unwrap()
        else {
            unreachable!()
        };
        assert_eq!(post_root, batch.tape.post);
        proof_words
    };
    let proof0 = prove_root(1, &bad);
    let proof1 = prove_root(3, &minted_batch);
    let proof2 = prove_root(5, &a);
    let [vk_words, book_words] = root_key().unwrap();
    let takes = Takes::of(&m).unwrap();
    for (batch, proof_words) in [(&bad, &proof0), (&minted_batch, &proof1), (&a, &proof2)] {
        let claimed = Claimed {
            header: &batch.header,
            place: &batch.place,
            pre: &batch.header.prev_state,
            inbox: batch.inbox,
            deposits: &batch.tape.deposits,
            exits: &batch.tape.exits,
            shown: None,
        };
        let verify = |proof| check(&takes, Words { key: &vk_words, book: &book_words, proof }, &claimed);
        verify(proof_words).unwrap();
        assert!(verify(&[]).is_err());
        let mut damaged = proof_words.clone();
        damaged[proof_words.len() / 2] ^= 1;
        assert!(verify(&damaged).is_err());
    }
    let keys = [vk_words, book_words];
    crate::l1::tests::settle_batches(
        dir, generated.keys_dir, m,
        vec![
            (keys.clone(), &bad, proof0, None),
            (keys.clone(), &minted_batch, proof1, None),
            (keys, &a, proof2, None),
        ],
        true,
    );
}

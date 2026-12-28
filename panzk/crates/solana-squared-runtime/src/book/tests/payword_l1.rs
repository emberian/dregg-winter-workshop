// SPDX-License-Identifier: AGPL-3.0-or-later
//! Payment channels out of private notes, from the account's creation to the vault on Solana (`step::closing::payword`).

use super::*;
use crate::book::private_notes;
use crate::wire::{
    ProverJob, ProverOutput, encode_claim_proof, encode_proving_tape, encode_told,
};
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use dreggference_wire::pool5_payword::{PAYWORD_SETTLE_MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS};
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::global_nullifiers::GlobalArchive;
use panzk_zkvm::solana_squared::shielded_amm::{Owned, ShieldedKey, Spending, View, note_asset, owner_of};
use panzk_zkvm::solana_squared::shielded_note::renew_binding;
use panzk_zkvm::solana_squared::shielded_payword::{
    PayWordSettling, PayWordStreamPayer, PayWordStreamVerifier, payword_binding, payword_open_notes_from_total,
};
use panzk_zkvm::solana_squared::step::closing::{Place, payword as closing_payword};
use panzk_zkvm::solana_squared::step::home_of;

/// One account that takes proofs alone holds a pool of notes. Alice opens a channel out of her note, the payee settles ten of its
/// sixteen ticks, spends what it was paid as an ordinary note, and Alice takes a second channel back once it has run out. Every
/// batch is proved with its leg inside the closing proof and settles on the vault without a claim left for Solana to check. The
/// vault refuses each batch without its proof and with one word of the proof changed.
///
/// Refused on the way: a refund stamped before the channel runs out; a refund proved for a later slot and handed in now; a second
/// settlement of a channel, and any other spend of its nullifier.
#[cfg(feature = "litesvm-backend")]
#[test]
fn a_payment_channel_out_of_a_note_settles_on_the_proof_vault() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 8,
        max_rounds: 1,
        ticket_bits: 0,
        slot_len: 1,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();
    let m = made.manifest;
    let L1ExecutionKind::L1ZkProof { room, root: Some(root_hex), .. } = &m.execution else {
        panic!("expected L1ZkProof with pinned root key");
    };
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    assert!(t.member.proved && t.member.claimless);

    let shielded_key = ShieldedKey {
        asset: NATIVE,
        pool: [0; 50],
        slack: [0, 0],
        floor: 1,
        epoch_slots: 1,
        out: None,
    };
    let pw_vk = private_notes::payword_vk(&shielded_key).unwrap();

    let payer_sk = [0x21; 32];
    let payer_guard = [0x22; 32];
    let payee_sk = [0x31; 32];
    let payee_guard = [0x32; 32];
    let payer_owner = owner_of(&payer_sk, &payer_guard);
    let payee_owner = owner_of(&payee_sk, &payee_guard);

    // The account begins with Alice's note in it.
    let funded_note = DrgPool5Note::standard(note_asset(0), 2 * SOL, payer_owner, [0x41; 24]);
    let mut view = View::new();
    let mut archive = GlobalArchive::new();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (funded_at, _) = tree.insert(funded_note.commitment()).unwrap();
    view.notes.push(&funded_note.commitment()).unwrap();
    view.anchors.push(tree.root());

    let pw_account = home_of(&pw_vk, None, &view.commitment(), 0);
    let pool_scope = panzk_zkvm::solana_squared::shielded_note::scope(&t.member.inst, &pw_account);

    // Batch 0: the account is created. The network's own deposits are first, as its keygen has them made: they go back to the payer.
    let payer_back = {
        use solana_signer::Signer as _;
        crate::config::load_solana_keypair(made.keys_dir.join("payer.key")).unwrap().pubkey().to_bytes()
    };
    let mut deposits0: Vec<([u8; 32], u64)> = m
        .genesis_pool
        .as_ref()
        .unwrap()
        .deposits()
        .unwrap()
        .iter()
        .map(|(k, n)| (k[..32].try_into().unwrap(), *n))
        .collect();
    deposits0.extend(m.genesis_markets.as_ref().unwrap().deposits().unwrap());
    deposits0.extend(m.genesis_agent.as_ref().map(|a| a.deposit()).transpose().unwrap());
    deposits0.push((address_of(&pw_account), 2 * SOL));
    let entries0 = deposits0.iter().map(|(to, n)| Entry { of: Deposit { back: payer_back, ..Deposit::value(*n, solana_key(to)) }, brings: vec![] });
    let a0 = t.take(
        entries0.collect(),
        vec![MempoolAction::CreateAccount {
            vk: pw_vk,
            commitment: view.commitment(),
            number: 0,
            signer_pubkey_hex: None,
        }],
        &[],
    );
    assert!(a0.results.iter().all(Result::is_ok), "{:?}", a0.results);
    assert!(a0.batch.claims().is_empty());

    let prove_l1_span = |a: &Assembled, job_id: u64| -> Vec<u64> {
        if a.batch.claims().is_empty() {
            let job = ProverJob::L1TransparentSpan {
                job_id,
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
            proof_words
        } else {
            let inside: Vec<(u32, String)> = crate::core::taken_in(&a.proofs)
                .map(|(idx, p)| (idx as u32, hex::encode(encode_claim_proof(p).unwrap())))
                .collect();
            let child_job = ProverJob::Child {
                job_id,
                seq: a.header.seq,
                room_name: crate::core::SPAN_ROOM.into(),
                tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
                inside,
                closing_key: None,
            };
            let ProverOutput::Folded { child, .. } =
                crate::core::execute_prover_job(&child_job, m.bin_profile(), 0, false).unwrap()
            else {
                unreachable!()
            };
            let mut told = a.tape.told().unwrap();
            told.claims.clear();
            let root_job = ProverJob::Root {
                job_id: job_id + 100,
                first_seq: a.header.seq,
                last_seq: a.header.seq,
                root_key: root_hex.clone(),
                told_hex: hex::encode(encode_told(&told)),
                span_hex: hex::encode(&child),
            };
            let ProverOutput::L1TransparentSpan { proof_words, post_root, .. } =
                crate::core::execute_prover_job(&root_job, m.bin_profile(), 0, false).unwrap()
            else {
                unreachable!()
            };
            assert_eq!(post_root, a.tape.post);
            proof_words
        }
    };

    let proof0 = prove_l1_span(&a0, 1);
    let vault_key = crate::core::vault_key(&m).unwrap();
    let root_key = crate::core::root_key().unwrap();

    // Batch 1: channel A is opened out of Alice's note.
    let expiry_a = t.state.ledger.slot + 10;
    let mut stream_a = PayWordStreamPayer::new(
        [0x55; 32], pool_scope, 16, 1_000, 50_000, expiry_a, payee_owner, payer_owner,
    )
    .unwrap();
    let pw_terms_a = *stream_a.terms();
    let chan_secret_a = [0x65; 32];
    let chan_salt_a = [0x75; 24];
    let open_notes_a = payword_open_notes_from_total(
        note_asset(0), 2 * SOL, 800_000, &pw_terms_a, &chan_secret_a, chan_salt_a,
        (payer_owner, [0x76; 24]),
    )
    .unwrap();
    let funded_owned = Owned { key: payer_sk, guard: payer_guard, note: funded_note };
    let spend_a = Spending::new(
        pool_scope, renew_binding(&pool_scope), &funded_owned, funded_at, &tree, open_notes_a, 0,
    )
    .unwrap()
    .prove_machine([0x22; 32])
    .unwrap();
    let (archive1, runs1) = closing_payword::stage_open(&archive, &spend_a).unwrap();
    let open_salt_a = [0x20, 0, 0, 0];
    let op1 = closing_payword::PayWordLegOp::OpenTab {
        spend: Box::new(spend_a),
        salt: open_salt_a,
    };
    let slot1 = t.state.ledger.slot + 1;
    let (cand1, leg1) = private_notes::payword(&view, &shielded_key, Place { tx: op1.tx(pw_account), nonce: 0, slot: slot1, key: pw_account, inst: t.member.inst }, &op1, &runs1, [0x23; 32]).unwrap();
    let a1 = t.batch(
        &[],
        vec![MempoolAction::AcrossInstances {
            salt: open_salt_a,
            fee: 0,
            legs: vec![leg1],
        }],
        &[],
    );
    assert!(a1.results[0].is_ok(), "channel A is opened: {:?}", a1.results);
    let proof1 = prove_l1_span(&a1, 2);
    let (chan_a_at, _) = tree.insert(open_notes_a[0].commitment()).unwrap();
    let (change_a_at, _) = tree.insert(open_notes_a[1].commitment()).unwrap();
    tree.insert(open_notes_a[2].commitment()).unwrap();
    view = cand1;
    archive = archive1;

    // 10,500 small ticks between the two alone: the last whole one that settles is the tenth.
    let mut verifier_a = PayWordStreamVerifier::new(stream_a.opening().clone(), 16).unwrap();
    for tick in 1..=10_500u64 {
        verifier_a
            .verify_wire_tick(&stream_a.issue_tick(tick).unwrap().to_wire_bytes())
            .unwrap();
    }
    let voucher_a = verifier_a.settlement_voucher();
    assert_eq!(voucher_a.tick, 10);

    // A refund before the channel runs out: the leg refuses the slot.
    let pw_bind = payword_binding(&pool_scope);
    let refund_a_machine = PayWordSettling::new(
        pool_scope, pw_bind, note_asset(0), 800_000, chan_salt_a, chan_a_at, &tree,
        chan_secret_a, pw_terms_a, 0, pw_terms_a.pay_root, [0; 24], payer_sk, payer_guard,
    )
    .unwrap()
    .prove_machine([0x30; 32])
    .unwrap();
    let (_, refund_run_a) = closing_payword::stage_settle(&archive, &refund_a_machine).unwrap();
    let bad_salt = [0x39, 0, 0, 0];
    let bad_op = closing_payword::PayWordLegOp::SettleTab {
        settlement: Box::new(refund_a_machine.clone()),
        salt: bad_salt,
    };
    assert!(
        private_notes::payword(&view, &shielded_key, Place { tx: bad_op.tx(pw_account), nonce: 1, slot: expiry_a - 1, key: pw_account, inst: t.member.inst }, &bad_op, &[refund_run_a.clone()], [0x37; 32])
        .is_err(),
        "a refund before the channel runs out"
    );
    // One proved for the slot at which it runs out is a good proof, and the batch refuses it now.
    let (_, future_leg) = private_notes::payword(&view, &shielded_key, Place { tx: bad_op.tx(pw_account), nonce: 1, slot: expiry_a, key: pw_account, inst: t.member.inst }, &bad_op, &[refund_run_a], [0x38; 32]).unwrap();
    assert!(t.state.ledger.slot + 1 < expiry_a);
    let b_future_reject = t.batch(
        &[],
        vec![MempoolAction::AcrossInstances {
            salt: bad_salt,
            fee: 0,
            legs: vec![future_leg],
        }],
        &[],
    );
    println!("a refund of a later slot: {:?}", b_future_reject.results[0]);
    assert!(
        b_future_reject.results[0].is_err(),
        "a refund proved for a later slot was taken early"
    );
    let proof_refused = prove_l1_span(&b_future_reject, 7);

    // Batch 2: the payee settles ten ticks. 500,000 are its own, 300,000 go back to Alice.
    let payee_salt_a = [0x77; 24];
    let settle_a = PayWordSettling::new(
        pool_scope, pw_bind, note_asset(0), 800_000, chan_salt_a, chan_a_at, &tree,
        chan_secret_a, pw_terms_a, u64::from(voucher_a.tick), voucher_a.preimage, payee_salt_a,
        payee_sk, payee_guard,
    )
    .unwrap()
    .prove_machine([0x31; 32])
    .unwrap();
    assert_eq!(settle_a.settle_mode, PAYWORD_SETTLE_MODE_TICKS);
    let (archive2, run2) = closing_payword::stage_settle(&archive, &settle_a).unwrap();
    // The channel's nullifier is in the one archive of the account: neither a settlement nor a spend takes it again.
    assert!(closing_payword::stage_settle(&archive2, &settle_a).is_err());
    assert!(archive2.clone().insert(&settle_a.nullifier).is_err());

    let settle_salt_a = [0x30, 0, 0, 0];
    let op2 = closing_payword::PayWordLegOp::SettleTab {
        settlement: Box::new(settle_a.clone()),
        salt: settle_salt_a,
    };
    let slot2 = t.state.ledger.slot + 1;
    let (cand2, leg2) = private_notes::payword(&view, &shielded_key, Place { tx: op2.tx(pw_account), nonce: 1, slot: slot2, key: pw_account, inst: t.member.inst }, &op2, &[run2], [0x32; 32]).unwrap();
    let a2 = t.batch(
        &[],
        vec![MempoolAction::AcrossInstances {
            salt: settle_salt_a,
            fee: 0,
            legs: vec![leg2],
        }],
        &[],
    );
    assert!(a2.results[0].is_ok(), "channel A is settled: {:?}", a2.results);
    let proof2 = prove_l1_span(&a2, 3);
    let (payee_proceeds_at, _) = tree.insert(settle_a.payee_proceeds_cm).unwrap();
    tree.insert(settle_a.payer_refund_cm).unwrap();
    view = cand2;
    archive = archive2;

    // Batch 3: the payee spends what it was paid as an ordinary note.
    let payee_note = pw_terms_a.payee_proceeds_note(note_asset(0), 500_000, payee_salt_a);
    assert_eq!(payee_note.commitment(), settle_a.payee_proceeds_cm);
    let payee_owned = Owned { key: payee_sk, guard: payee_guard, note: payee_note };
    let payee_re_out = [
        DrgPool5Note::standard(note_asset(0), 500_000, payee_owner, [0x88; 24]),
        DrgPool5Note::standard(note_asset(0), 0, payee_owner, [0x89; 24]),
        DrgPool5Note::standard(note_asset(0), 0, payee_owner, [0x8A; 24]),
    ];
    let payee_spend = Spending::new(
        pool_scope, renew_binding(&pool_scope), &payee_owned, payee_proceeds_at, &tree, payee_re_out, 0,
    )
    .unwrap()
    .prove_machine([0x33; 32])
    .unwrap();
    let (archive3, runs3) = closing_payword::stage_open(&archive, &payee_spend).unwrap();
    let payee_salt = [0x40, 0, 0, 0];
    let op3 = closing_payword::PayWordLegOp::OpenTab {
        spend: Box::new(payee_spend),
        salt: payee_salt,
    };
    let slot3 = t.state.ledger.slot + 1;
    let (cand3, leg3) = private_notes::payword(&view, &shielded_key, Place { tx: op3.tx(pw_account), nonce: 2, slot: slot3, key: pw_account, inst: t.member.inst }, &op3, &runs3, [0x34; 32]).unwrap();
    let a3 = t.batch(
        &[],
        vec![MempoolAction::AcrossInstances {
            salt: payee_salt,
            fee: 0,
            legs: vec![leg3],
        }],
        &[],
    );
    assert!(a3.results[0].is_ok(), "what the payee was paid is spent: {:?}", a3.results);
    let proof3 = prove_l1_span(&a3, 4);
    for cm in payee_re_out.map(|n| n.commitment()) {
        tree.insert(cm).unwrap();
    }
    view = cand3;
    archive = archive3;

    // Batch 4: channel B is opened out of Alice's change, and runs out in the slot after.
    let expiry_b = t.state.ledger.slot + 2;
    let stream_b = PayWordStreamPayer::new(
        [0x56; 32], pool_scope, 4, 1, 100_000, expiry_b, payee_owner, payer_owner,
    )
    .unwrap();
    let pw_terms_b = *stream_b.terms();
    let chan_secret_b = [0x66; 32];
    let chan_salt_b = [0x78; 24];
    let change_a_note = open_notes_a[1];
    let change_a_owned = Owned { key: payer_sk, guard: payer_guard, note: change_a_note };
    let open_notes_b = payword_open_notes_from_total(
        note_asset(0), change_a_note.amount, 400_000, &pw_terms_b, &chan_secret_b, chan_salt_b,
        (payer_owner, [0x79; 24]),
    )
    .unwrap();
    let spend_b = Spending::new(
        pool_scope, renew_binding(&pool_scope), &change_a_owned, change_a_at, &tree, open_notes_b, 0,
    )
    .unwrap()
    .prove_machine([0x35; 32])
    .unwrap();
    let (archive4, runs4) = closing_payword::stage_open(&archive, &spend_b).unwrap();
    let open_salt_b = [0x50, 0, 0, 0];
    let op4 = closing_payword::PayWordLegOp::OpenTab { spend: Box::new(spend_b), salt: open_salt_b };
    let slot4 = t.state.ledger.slot + 1;
    let (cand4, leg4) = private_notes::payword(&view, &shielded_key, Place { tx: op4.tx(pw_account), nonce: 3, slot: slot4, key: pw_account, inst: t.member.inst }, &op4, &runs4, [0x36; 32]).unwrap();
    let a4 = t.batch(
        &[],
        vec![MempoolAction::AcrossInstances {
            salt: open_salt_b,
            fee: 0,
            legs: vec![leg4],
        }],
        &[],
    );
    assert!(a4.results[0].is_ok(), "channel B is opened: {:?}", a4.results);
    let proof4 = prove_l1_span(&a4, 5);
    let (chan_b_at, _) = tree.insert(open_notes_b[0].commitment()).unwrap();
    tree.insert(open_notes_b[1].commitment()).unwrap();
    tree.insert(open_notes_b[2].commitment()).unwrap();
    view = cand4;
    archive = archive4;

    // Batch 5: Alice takes it back alone, at that slot.
    let slot5 = t.state.ledger.slot + 1;
    assert_eq!(slot5, expiry_b);
    let refund_b = PayWordSettling::new(
        pool_scope, pw_bind, note_asset(0), 400_000, chan_salt_b, chan_b_at, &tree,
        chan_secret_b, pw_terms_b, 0, pw_terms_b.pay_root, [0; 24], payer_sk, payer_guard,
    )
    .unwrap()
    .prove_machine([0x37; 32])
    .unwrap();
    assert_eq!(refund_b.settle_mode, PAYWORD_SETTLE_MODE_REFUND);
    let (_archive5, run5) = closing_payword::stage_settle(&archive, &refund_b).unwrap();
    let refund_salt_b = [0x60, 0, 0, 0];
    let op5 = closing_payword::PayWordLegOp::SettleTab {
        settlement: Box::new(refund_b),
        salt: refund_salt_b,
    };
    let (cand5, leg5) = private_notes::payword(&view, &shielded_key, Place { tx: op5.tx(pw_account), nonce: 4, slot: slot5, key: pw_account, inst: t.member.inst }, &op5, &[run5], [0x39; 32]).unwrap();
    let a5 = t.batch(
        &[],
        vec![MempoolAction::AcrossInstances {
            salt: refund_salt_b,
            fee: 0,
            legs: vec![leg5],
        }],
        &[],
    );
    assert!(a5.results[0].is_ok(), "channel B is taken back: {:?}", a5.results);
    let proof5 = prove_l1_span(&a5, 6);

    // All of them on the vault, the one with the refused refund too, each refused first without its proof and with a word of it changed.
    crate::l1::tests::settle_batches(
        dir,
        made.keys_dir,
        m,
        vec![
            (vault_key.clone(), &a0, proof0, None),
            (root_key.clone(), &a1, proof1, None),
            (vault_key.clone(), &b_future_reject, proof_refused, None),
            (root_key.clone(), &a2, proof2, None),
            (root_key.clone(), &a3, proof3, None),
            (root_key.clone(), &a4, proof4, None),
            (root_key.clone(), &a5, proof5, None),
        ],
        true,
    );
}

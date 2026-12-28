// SPDX-License-Identifier: AGPL-3.0-or-later
//! The committee of a custody vault as a key of several of the ledger's one-time keys: from keygen's files, over a restart of every seat, to the next generation on L1 by one settlement.
//!
//! The verifier here is of a circuit of the hand-over's schedule and not of the custody book, so what the seats sign is checked beside it as the book checks it (`Approval::check`).
use super::qax_tests::{handover_circuit, refused};
use super::*;
use crate::book::{DeskState, Env, PublicPart, assemble};
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::config::{RoleConfig, load_ed25519_signing_key};
use crate::quorum_seat::{NextKey, Quorum, SeatKeys, nonce_of, settlement};
use crate::vault_program;
use dsig_solana_wire::field::Ext3;
use panzk_zkvm::solana_squared::step::approval::settlement_word;
use dsig_solana_wire::ledger_run::GENERATION;
use panzk_zkvm::solana_squared::step::Root;
use sha2::{Digest as _, Sha256};
use std::collections::BTreeMap;

#[test]
fn the_seats_hand_the_vault_to_their_next_keys() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([0x39; 32]),
        pool: false,
        custody: true,
        execution: crate::config::L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 2,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let (shares, quorum) = (m.vault_shares(), u64::from(m.handoff().unwrap().quorum));
    let files: Vec<_> = made.committee.iter().map(|c| RoleConfig::load(c).unwrap().step_key_file.unwrap()).collect();
    // The vault is opened with a key of envelopes. This network's members have none for the next epoch, so the vault is handed none with their successors: nobody could open what is sealed to an old one.
    m.custody.as_mut().unwrap().epoch_key_hash = [0x5e; 32];
    m.forced_windows = None;
    let mut env = Env::new(m, None, &made.keys_dir).unwrap();
    let inst: Root = env.inst;
    // Every use of the seats is one more start of all of them.
    let seats = || files.iter().map(|f| SeatKeys::open(f, &inst).unwrap()).collect::<Vec<_>>();
    let of = |generation| Quorum::each(seats().iter_mut().map(|s| s.vk(generation)).collect(), quorum).unwrap();
    let committees = [of(0), of(1)];
    let [root, next] = committees.each_ref().map(Quorum::root);
    let rotation = Rotation { committee: next, epoch_key_hash: [0; 32] };
    let words: Vec<_> = (0..)
        .zip(&made.committee)
        .map(|(i, c)| NextKey::sign(&load_ed25519_signing_key(RoleConfig::load(c).unwrap().secret_key_file.unwrap()).unwrap(), &env.instance, 1, i, &committees[1].members[i as usize].0))
        .collect();
    let hexed = |k: &NextKey| k.to_bytes().into();

    let circuit = handover_circuit(rotation.commitment());
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = (circuit.key_id(|b| Sha256::digest(b).into()), [0x63; 32]);
    let verifier = vault_program::decider_of(None).unwrap().expect("emit solift/decider");
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    let mut state = DeskState::genesis(&env, m).unwrap();
    for seq in 0..3u64 {
        let epoch = usize::from(seq == 2);
        // The ledger's clock is Solana's, and each batch is of a slot that is there.
        l.warp_slots(m.slot_len).unwrap();
        let before = l.head().unwrap();
        assert_eq!((before.batch, before.epoch, before.committee), (seq, epoch as u64, [root, next][epoch]));
        l.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
        let entry = l.inbox_record(seq).unwrap().wire().to_entry().unwrap();
        let public = PublicPart { slot: seq + 1, inbox: seq, deposits: vec![entry.to_bytes().into()], prices: [1, 1, 1000], rotation: (seq == 1).then_some(rotation), step_keys: if seq == 0 { words.iter().map(hexed).collect() } else { vec![] }, ..PublicPart::default() };
        // Whom it hands over to is what the state says, and a batch that names somebody else, or nobody, is none.
        assert_eq!(state.seats.rotation(&env, seq).unwrap(), public.rotation);
        for other in [None, Some(Rotation { committee: root, ..rotation }), Some(Rotation { epoch_key_hash: [1; 32], ..rotation })] {
            if other != public.rotation {
                assert!(assemble(&mut env, &state, &PublicPart { rotation: other, ..public.clone() }, &[], false).is_err());
            }
        }
        if seq == 0 {
            // Without the members' words there is nobody to hand over to; one that another signed, or of another epoch, is passed over.
            let mut forged = words.clone();
            forged[0].signature = words[1].signature;
            forged[1].epoch = 2;
            let lacks = assemble(&mut env, &state, &PublicPart { step_keys: forged.iter().map(hexed).collect(), ..public.clone() }, &[], false).unwrap().after;
            assert_eq!([0, 1, 2, 3].map(|i| lacks.seats.has_step(1, i)), [false, false, true, true]);
            assert_eq!(lacks.seats.key_ready_ok(&env, 1, |_| false), (false, 2, 4));
            assert_eq!(
                lacks.seats.rotation(&env, 1).unwrap_err(),
                "the vault cannot go over to its epoch 1: key-ready stake 2 of 4 is at most two thirds"
            );
        }
        let batch = assemble(&mut env, &state, &public, &[], false).unwrap();
        // Every node makes the settlement of the batch and what it sees of L1, and it is the one that the vault's own state gives, of an earlier slot that the vault takes too.
        let mut frame = batch.settlement_to_sign(&l).unwrap();
        let made = settlement(&committees[epoch], &shares, &inst, &batch, &l.observe_vault().unwrap()).unwrap().unwrap();
        assert!(made.statement.l1_ref_slot <= frame.statement.l1_ref_slot && made.statement.l1_ref_slot >= before.last_ref);
        frame.statement.l1_ref_slot = made.statement.l1_ref_slot;
        assert_eq!(made.statement, frame.statement);
        assert_eq!((frame.statement.proved_committee_root, frame.rotation), (before.committee, public.rotation));

        // The numbers are of the epoch's generation.
        let nonce = nonce_of(&shares, seq, 0).unwrap();
        let data = panzk_zkvm::solana_squared::batch::data_root(&batch.header.zoda);
        assert_eq!(nonce / GENERATION, before.epoch);
        let word = settlement_word(&frame.statement, &data, nonce, &inst);
        assert_eq!((made.nonce, made.word), (nonce, word));
        let mut by = BTreeMap::new();
        for (i, s) in seats().iter_mut().enumerate().take(quorum as usize) {
            by.insert(i as u32, s.sign(nonce, &word).unwrap());
        }
        committees[epoch].approval(&by, nonce).unwrap().check(&before.committee, &word).unwrap();
        // Started again, no seat signs that this batch settles at another slot or hands over to somebody else.
        for bent in [
            vault::SettleStatementV3 { l1_ref_slot: frame.statement.l1_ref_slot + 1, ..frame.statement },
            vault::SettleStatementV3 { next_committee_or_enc_update: [9; 32], ..frame.statement },
        ] {
            assert!(seats()[0].sign(nonce, &settlement_word(&bent, &data, nonce, &inst)).unwrap_err().contains("another settlement"));
        }
        // Nor that it publishes other data.
        assert!(seats()[0].sign(nonce, &settlement_word(&frame.statement, &[9; 32], nonce, &inst)).unwrap_err().contains("another settlement"));

        let mut witness = [Ext3::ZERO; 32];
        witness[0] = if frame.rotation.is_some() { Ext3::ONE } else { Ext3::ZERO };
        let proof = l.prove_decider_settlement(&frame, &circuit, &witness).unwrap();
        let at = l.verify_external(&proof, vault::VERIFIED_RECEIPT_V3_MIN_LEN, false).unwrap();
        let ix = l.settlement_ix(at, &frame).unwrap();
        if seq == 1 {
            // One instruction of 65 bytes has both successors, and the vault opens the signed commitment with them.
            assert_eq!(ix.data, [&[3][..], &next, &rotation.epoch_key_hash].concat());
            let mut bad = ix.clone();
            bad.data[1] ^= 1;
            refused(&l, bad, 331);
        } else {
            assert_eq!(ix.data, [3]);
        }
        l.settle_receipt(at, &frame).unwrap();
        // Of a number that L1 has settled nobody signs anything more.
        assert!(settlement(&committees[epoch], &shares, &inst, &batch, &l.observe_vault().unwrap()).unwrap().is_none());
        l.close_receipt(at).unwrap();
        let after = l.head().unwrap();
        assert_eq!((after.epoch, after.committee, after.epoch_key_hash), if seq == 0 { (0, root, [0x5e; 32]) } else { (1, next, [0; 32]) });
        state = batch.after;
    }
}

#[path = "l1_custody_soak.rs"]
mod custody_soak;

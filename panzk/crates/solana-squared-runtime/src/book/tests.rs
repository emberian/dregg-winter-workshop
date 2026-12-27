// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;

mod across_tests;
mod epoch_rotation;
mod child_tests;
mod directory_l1_proof;
mod naming;
mod port_tests;
mod doors_tests;
mod flow_orders_tests;
mod locked_generated;
mod locked_tests;
mod private_lane;
mod proved_tests;
mod proved_vault;
mod studio_l1_proof;
mod sweep;
mod venues_replay;
mod work_parity;
use crate::cli::{KeygenOptions, generate_cluster_configs};
use crate::config::load_ed25519_signing_key;
use crate::wire::AcrossLeg;
use dreggference_wire::pool5::pool5_pk_prf;
use panzk_zkvm::solana_squared::flow_curve::{FlowKeyDeal, FlowSeatSecret};
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_zkvm::solana_squared::shielded_amm::NoteRecord;

use crate::holder::Holder;
use panzk_zkvm::solana_squared::shielded_note::{FlowOrderCrowd, flow_order_binding_with, flow_order_digest};
use panzk_zkvm::solana_squared::step::Keys;

const SOL: u64 = 1_000_000_000;

#[test]
fn note_history_shares_completed_pages_and_seeks_across_epochs() {
    let rows: Vec<_> = (0u64..4353).map(|i| {
        let mut nf = [0u8; 32];
        nf[..8].copy_from_slice(&i.to_le_bytes());
        (nf, i / 163)
    }).collect();
    let mut log = Arc::new(NoteLog::default());
    for chunk in rows.chunks(119) {
        let prefix = log.clone();
        Arc::make_mut(&mut log).append(chunk);
        assert!(prefix.iter().eq(rows[..prefix.len()].iter()));
        assert!(log.iter().eq(rows[..log.len()].iter()));
        if prefix.len() >= 128 {
            assert!(std::ptr::eq(prefix.iter().next().unwrap(), log.iter().next().unwrap()));
        }
        for offset in [0, 127, 128, 511, 4095, log.len(), usize::MAX] {
            assert!(log.iter().skip(offset).eq(rows[..log.len()].iter().skip(offset)));
        }
        for epoch in 0..30 {
            let before = |x: &(Hash, u64)| x.1 < epoch;
            assert_eq!(log.partition_point(before), rows[..log.len()].partition_point(before));
        }
    }
}

#[test]
fn draft_membership_matches_ordered_spends_across_rollback_and_epochs() {
    let prefix = vec![([1; 32], 0), ([2; 32], 0), ([3; 32], 1)];
    let existing = NoteLog::from(prefix.clone());
    let mut accepted = DraftHistory::default();
    let mut trial = accepted.clone();
    assert!(trial.prefix.get().is_none());
    let check = |history: &DraftHistory, log: &[(Hash, u64)]| {
        for n in 0..=9 {
            let nf = [n; 32];
            assert_eq!(history.contains(&existing, &nf), log.iter().any(|x| x.0 == nf));
        }
    };
    check(&trial, &prefix);
    let index = Arc::clone(&accepted.prefix);
    assert!(index.get().is_some());
    trial.spend([[4; 32], [5; 32]], 1);
    let mut log = prefix.clone();
    log.extend([([4; 32], 1), ([5; 32], 1)]);
    check(&trial, &log);
    check(&accepted, &prefix);
    accepted = trial;
    let mut discarded = accepted.clone();
    discarded.spend([[6; 32], [7; 32]], 2);
    assert!(discarded.contains(&existing, &[7; 32]));
    drop(discarded);
    check(&accepted, &log);
    accepted.spend([[8; 32], [9; 32]], 2);
    log.extend([([8; 32], 2), ([9; 32], 2)]);
    check(&accepted, &log);
    assert!(Arc::ptr_eq(&index, &accepted.prefix));
    assert_eq!(accepted.added.spent, log[prefix.len()..]);
}

#[test]
fn ordinary_trials_share_history_and_idle_net_still_prunes() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: true, ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let mut env = Env::new(&m, None, dir.path()).unwrap();
    let mut pre = DeskState::genesis(&env, &m).unwrap();
    pre.window.push(Resting { intent: [9; 32], until: 0, crowd: FlowOrderCrowd::Private });
    let mut d = Draft::new(&mut env, &pre, &[]).unwrap();
    let shared = |w: &Work| {
        assert!(Arc::ptr_eq(w.state.notes.as_ref().unwrap(), pre.notes.as_ref().unwrap()));
        assert!(Arc::ptr_eq(&w.state.leaves, &pre.leaves));
        assert!(Arc::ptr_eq(&w.state.spent, &pre.spent));
        assert!(w.history.prefix.get().is_none());
    };
    tried(&mut env, &mut d.w, |_, w| {
        shared(w);
        w.batch.tick();
        Ok(())
    }).unwrap();
    shared(&d.w);
    assert_eq!(d.w.state.window.len(), 1);
    d.net(&mut env, &PublicPart::default(), false).unwrap();
    assert!(d.w.state.window.is_empty());
    assert_eq!(pre.window.len(), 1);

    // Exercise the log boundary with synthetic commitments and nullifiers.
    // The state before clearing keeps its own prefix and its accepted draft tail.
    let mut w = d.w;
    w.state.leaves = Arc::new(vec![[1; 32]].into());
    w.state.spent = Arc::new(vec![([2; 32], 0)].into());
    let original = w.state.clone();
    let before = original.to_bytes();
    let append = |w: &mut Work, n: u8| {
        let cm = [n; 32];
        let notes = w.state.notes.as_deref().unwrap().clone();
        w.notes_made(&env, notes, [cm], vec![a_record(&cm)], true);
        w.history.spend([[n + 1; 32]], 1);
    };
    append(&mut w, 3);
    let mut clearing = w.clone();
    append(&mut clearing, 5);
    assert!(clearing.is_spent(&[6; 32]));
    drop(clearing);
    append(&mut w, 7);
    assert!(!w.is_spent(&[6; 32]));
    assert_eq!(w.state.records.pool.iter().map(|r| r.leaf_index).collect::<Vec<_>>(), [1, 2]);
    let mut expected = w.state.clone();
    expected.leaves = Arc::new(vec![[1; 32], [3; 32], [7; 32]].into());
    expected.spent = Arc::new(vec![([2; 32], 0), ([4; 32], 1), ([8; 32], 1)].into());
    w.history.finish(&mut w.state);
    assert_eq!(w.state.to_bytes(), expected.to_bytes());
    assert_eq!(original.to_bytes(), before);
}

#[test]
fn envelope_fee_is_signed_debited_once_and_required_before_execution() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
    let member = env(2);
    let state = DeskState::genesis(&member, &made.manifest).unwrap();
    let mut t = Two::new(env(1), member, state);
    let signer = SigningKey::from_bytes(&[0x31; 32]);
    let payer = signer.verifying_key().to_bytes();
    let vk = vk_of(&VkDesc::Signer(payer));
    let key = home_of(&vk, None, &PLAIN, 0);
    let create = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(payer)) };
    t.batch(&[(address_of(&key), SOL)], vec![create], &[]);
    let pre = &t.state;
    let wire = SingleUseTicketEnvelope { epoch: 1, slab_id: 0, ticket_j: 4, blind_token: None, ciphertext: vec![42; 32], owned: None }.to_bytes();
    let message = |slot, fee| envelope_fee_message(&t.member.inst, &pre.ledger, slot, &payer, &wire, fee);
    let fee = 7_001;
    let slot = pre.ledger.slot + 1;
    let sig = hex::encode(signer.sign(&message(slot, fee).unwrap()).to_bytes());
    let pk = hex::encode(payer);
    let envelope = |bytes: &[u8], payer_pubkey_hex, fee, fee_signature_hex| PublicItem::from(MempoolAction::SealedGgEnvelope {
        envelope_wire_hex: hex::encode(bytes), payer_pubkey_hex, fee, fee_signature_hex,
    });
    let item = envelope(&wire, Some(pk.clone()), fee, Some(sig.clone()));
    let recipient = [0x74; 32];
    let new_vk = vk_of(&VkDesc::Signer(recipient));
    let new_key = home_of(&new_vk, None, &PLAIN, 0);
    let inner = MempoolAction::CreateAccount { vk: new_vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(recipient)) };
    let public = PublicPart {
        slot: pre.tip.slot + 1, inbox: pre.ledger.inbox, items: vec![item.clone()], open_tickets: vec![4],
        opened_ggm_hex: vec![serde_json::to_vec(&inner).unwrap().into()], ..PublicPart::default()
    };
    let balance = |state: &DeskState| {
        let a = vk_account(&state.ledger, &key).unwrap();
        (net(&a.port, NATIVE), a.nonce, state.ledger.fees)
    };
    let mut other = wire.clone();
    *other.last_mut().unwrap() ^= 1;
    let wrong = hex::encode(signer.sign(&message(slot + 1, fee).unwrap()).to_bytes());
    for bad in [
        envelope(&wire, None, fee, Some(sig.clone())),
        envelope(&wire, Some(pk.clone()), fee, None),
        envelope(&wire, Some(pk.clone()), 0, Some(sig.clone())),
        envelope(&wire, Some(pk.clone()), fee + 1, Some(sig.clone())),
        envelope(&wire, Some(pk.clone()), SOL + 1, Some(sig.clone())),
        envelope(&wire, Some(pk.clone()), fee, Some(wrong)),
        envelope(&other, Some(pk.clone()), fee, Some(sig.clone())),
    ] {
        let p = PublicPart { items: vec![bad, item.clone()], ..public.clone() };
        let rejected = assemble(&mut t.sequencer, pre, &p, &[], true).unwrap();
        assert!(rejected.results.iter().all(Result::is_err));
        assert_eq!(balance(&rejected.after), balance(pre));
        assert!(rejected.after.ledger.get(&new_key).is_none());
    }
    assert!(message(slot, SOL + 1).is_err());
    let anonymous: MempoolAction = serde_json::from_value(json!({
        "kind": "sealed_gg_envelope", "envelope_wire_hex": hex::encode(&wire)
    })).unwrap();
    let legacy = PublicPart { items: vec![anonymous.into()], ..public.clone() };
    let free = assemble(&mut t.sequencer, pre, &legacy, &[], true).unwrap();
    assert!(free.results[0].is_ok() && free.after.ledger.get(&new_key).is_some());
    assert_eq!(balance(&free.after), balance(pre));
    let absent = PublicPart { opened_ggm_hex: vec![], ..public.clone() };
    assert_eq!(balance(&assemble(&mut t.sequencer, pre, &absent, &[], true).unwrap().after), balance(pre));
    let empty = PublicPart { opened_ggm_hex: vec![HexBytes::default()], ..public.clone() };
    let void = assemble(&mut t.sequencer, pre, &empty, &[], true).unwrap();
    assert!(void.results[0].is_err());
    assert_eq!(fees_collected(pre, &void.after), fee, "opening consumes the fee even for an empty payload");
    let paid = assemble(&mut t.sequencer, pre, &public, &[], true).unwrap();
    assert!(paid.results[0].is_ok(), "{:?}", paid.results);
    assert!(paid.after.ledger.get(&new_key).is_some());
    let (before, nonce, fees) = balance(pre);
    assert_eq!(balance(&paid.after), (before - i128::from(fee), nonce + 1, fees + fee));
    let replay = assemble(&mut t.member, pre, &public, &[], false).unwrap();
    assert_eq!(paid.header, replay.header);
    let next = PublicPart { slot: paid.after.tip.slot + 1, ..public };
    let stale = assemble(&mut t.sequencer, &paid.after, &next, &[], true).unwrap();
    assert!(stale.results[0].is_err());
    assert_eq!(balance(&stale.after), balance(&paid.after));
}

#[test]
fn snapshot_changes_only_detach_the_edited_slab() {
    let mut old = Seats::default();
    for id in [1, 2] {
        Arc::make_mut(&mut old.slabs).insert(id, Arc::new(Slab { words: [(0, vec![7; 128])].into(), ..Default::default() }));
    }
    let mut next = old.clone();
    assert!(Arc::ptr_eq(&old.slabs, &next.slabs));
    Arc::make_mut(Arc::make_mut(&mut next.slabs).get_mut(&1).unwrap()).words.insert(1, vec![9; 128]);
    assert!(Arc::ptr_eq(&old.slabs[&2], &next.slabs[&2]));
    assert!(!old.has_slab(1, 1) && next.has_slab(1, 1));
}

#[test]
fn offered_tickets_track_the_current_draft() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
    let manifest = generate_cluster_configs(&options).unwrap().manifest;
    let mut env = Env::new(&manifest, None, dir.path()).unwrap();
    let pre = DeskState::genesis(&env, &manifest).unwrap();
    let mut draft = Draft::new(&mut env, &pre, &[]).unwrap();
    for ticket_j in 0..1000 {
        let e = SingleUseTicketEnvelope { epoch: 1, slab_id: 2, ticket_j, blind_token: None, ciphertext: vec![42; 2471], owned: None };
        let bytes = e.to_bytes();
        assert_eq!(bytes.len(), 2500);
        let item = MempoolAction::SealedGgEnvelope {
            envelope_wire_hex: hex::encode(bytes), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
        };
        assert!(!draft.has_offered_ticket((2, ticket_j)));
        draft.offer(&mut env, item.into()).unwrap();
        assert!(draft.has_offered_ticket((2, ticket_j)));
    }
    assert!(draft.has_offered_ticket((2, 417)));
    assert!(!draft.has_offered_ticket((1, 417)));
    let mut rebuilt = Draft::new(&mut env, &pre, &[]).unwrap();
    for item in draft.items().iter().step_by(2) {
        rebuilt.offer(&mut env, item.clone()).unwrap();
    }
    for j in 0..1000 {
        assert_eq!(rebuilt.has_offered_ticket((2, j)), j % 2 == 0);
    }
    let mut replay = Draft::new(&mut env, &pre, &[]).unwrap();
    for item in draft.items() {
        replay.apply_item(&mut env, Cow::Borrowed(item)).unwrap();
    }
    assert!(!replay.is_empty());
    assert!(replay.items().is_empty());
    assert_eq!(replay.results, draft.results);
    assert_eq!(replay.bytes, draft.bytes);
}

#[test]
fn shared_public_bytes_keep_the_original_json_and_lock() {
    let sealed = br#"{"slot":17,"inbox":3,"deposits":["00ff"],"items":[],"prices":[1,2,3],"keys":["ab"],"seats":["cd"],"slabs":["ef"],"step_keys":["10"],"silent_words":[[4,"ac"]],"tables":[[8,"20"]],"flow_items":[2],"open_tickets":[11],"flow_board":["0f"]}"#;
    let opened = br#"{"slot":17,"inbox":3,"deposits":["00ff"],"items":[],"prices":[1,2,3],"keys":["ab"],"seats":["cd"],"slabs":["ef"],"step_keys":["10"],"silent_words":[[4,"ac"]],"tables":[[8,"20"]],"flow_items":[2],"open_tickets":[11],"flow_shares_hex":["01"],"flow_clearing_hex":"0e","flow_paid_hex":"02","opened_ggm_hex":["","03"],"flow_board":["0f"]}"#;
    let p = PublicPart::from_bytes(opened).unwrap();
    assert_eq!(p.to_bytes(), opened);
    assert_eq!(p.with_items(&p.items).to_bytes(), opened);
    assert_eq!(p.inputs(), sealed);
    assert_eq!(PublicPart::locked(opened).unwrap(), digest50_framed(b"solana-squared.public-part/v1", &[sealed]));
    let mixed = |bytes: &[u8]| std::str::from_utf8(bytes).unwrap().replace("00ff", " 00fF ").replace("ac", "aC").replace("\"ab\"", "\"Ab\"").replace("\"0e\"", "\"0E\"").replace("\"0f\"", "\"0F\"");
    let legacy = mixed(opened);
    let inputs = mixed(sealed);
    let read = PublicPart::from_bytes(legacy.as_bytes()).unwrap();
    assert_eq!(read.to_bytes(), legacy.as_bytes());
    assert_eq!(PublicPart::locked(legacy.as_bytes()).unwrap(), PublicPart::digest(inputs.as_bytes()));
    // Invalid hex used to be rejected only by the relevant consumer.
    // The spelling still participates in hashes and omitted updates.
    let words = br#"{"slot":1,"inbox":0,"deposits":["zz"],"items":[],"prices":[0,0,0],"keys":["123","z0"," 00 ","AB"],"silent_words":[[1,"123"],[2,"zz"],[3," Ab "],[4,"Ab"]],"tables":[[1,"!"]],"flow_clearing_hex":"x","flow_paid_hex":"x","opened_ggm_hex":[" 00 "],"flow_board":[" 00 ","zz","AB"]}"#;
    let legacy = PublicPart::from_bytes(words).unwrap();
    assert_eq!(legacy.to_bytes(), words);
    assert_eq!(PublicPart::locked(words).unwrap(), PublicPart::digest(&legacy.inputs()));
    assert_eq!(legacy.silent_words.iter().map(|(_, s)| s.hex_len()).collect::<Vec<_>>(), [3, 2, 4, 2]);
    assert!(legacy.entries().is_err() && legacy.tables().is_err());
    assert!(legacy.keys[..3].iter().all(|k| k.strict().is_none()));
    assert_eq!(legacy.keys[3].strict(), Some([0xab].as_slice()));
    assert!(legacy.silent_words[..3].iter().all(|(_, s)| s.strict().is_none()));
    assert_eq!(legacy.silent_words[3].1.strict(), Some([0xab].as_slice()));
    assert!(legacy.flow_clearing_hex.unwrap().strict().is_none());
    assert!(legacy.flow_paid_hex.unwrap().trimmed().is_err());
    assert!(legacy.opened_ggm_hex[0].strict().is_none());
    assert!(legacy.flow_board[..2].iter().all(|b| b.strict().is_none()));
    assert_eq!(legacy.flow_board[2].strict(), Some([0xab].as_slice()));
    // Edge-case matrix for the converted clearing/board fields: missing, null, empty, uppercase, and invalid null array.
    let base_min = br#"{"slot":1,"inbox":0,"deposits":[],"items":[],"prices":[0,0,0]}"#;
    let missing = PublicPart::from_bytes(base_min).unwrap();
    assert!(missing.flow_clearing_hex.is_none() && missing.flow_board.is_empty());
    let null_clear = PublicPart::from_bytes(br#"{"slot":1,"inbox":0,"deposits":[],"items":[],"prices":[0,0,0],"flow_clearing_hex":null,"flow_board":[]}"#).unwrap();
    assert!(null_clear.flow_clearing_hex.is_none() && null_clear.flow_board.is_empty());
    assert_eq!(null_clear.to_bytes(), base_min);
    let empty_clear = PublicPart::from_bytes(br#"{"slot":1,"inbox":0,"deposits":[],"items":[],"prices":[0,0,0],"flow_clearing_hex":""}"#).unwrap();
    assert_eq!(empty_clear.flow_clearing_hex.as_ref().and_then(|c| c.strict()), Some(&[][..]));
    assert_eq!(empty_clear.to_bytes(), br#"{"slot":1,"inbox":0,"deposits":[],"items":[],"prices":[0,0,0],"flow_clearing_hex":""}"#);
    let upper_clear = PublicPart::from_bytes(br#"{"slot":1,"inbox":0,"deposits":[],"items":[],"prices":[0,0,0],"flow_clearing_hex":"AB"}"#).unwrap();
    assert_eq!(upper_clear.flow_clearing_hex.as_ref().and_then(|c| c.strict()), Some([0xab].as_slice()));
    assert_eq!(upper_clear.to_bytes(), br#"{"slot":1,"inbox":0,"deposits":[],"items":[],"prices":[0,0,0],"flow_clearing_hex":"AB"}"#);
    assert!(PublicPart::from_bytes(br#"{"slot":1,"inbox":0,"deposits":[],"items":[],"prices":[0,0,0],"flow_board":null}"#).is_err());
    let copy = p.clone();
    let fields = |p: PublicPart| [
        p.deposits[0].clone(), p.keys[0].clone(), p.seats[0].clone(), p.slabs[0].clone(),
        p.step_keys[0].clone(), p.silent_words[0].1.clone(), p.tables[0].1.clone(), p.flow_shares_hex[0].clone(),
        p.flow_clearing_hex.unwrap(), p.flow_paid_hex.unwrap(), p.opened_ggm_hex[1].clone(),
        p.flow_board[0].clone(),
    ];
    for (a, b) in fields(p).iter().zip(fields(copy)) {
        assert!(Arc::ptr_eq(&a.shared(), &b.shared()));
    }
    let bytes = (0..=255).cycle().take(16_385).collect::<Vec<u8>>();
    let blob = HexBytes::from(bytes.clone());
    let json = serde_json::to_vec(&blob).unwrap();
    assert_eq!(json, serde_json::to_vec(&hex::encode(&bytes)).unwrap());
    assert_eq!(serde_json::from_slice::<HexBytes>(&json).unwrap(), blob);
    let raw = bincode::serialize(&blob).unwrap();
    assert_eq!(&raw[8..], bytes);
    assert_eq!(bincode::deserialize::<HexBytes>(&raw).unwrap(), blob);
    for invalid in [r#""0""#, r#""zz""#, r#"[1,2]"#] {
        assert!(serde_json::from_str::<HexBytes>(invalid).is_err());
    }
}

#[test]
fn ticket_receipts_and_json_lengths_match_the_wire_oracles() {
    let envelope = |slab_id, ticket_j| {
        let e = SingleUseTicketEnvelope { epoch: 1, slab_id, ticket_j, blind_token: None, ciphertext: vec![42; 32], owned: None };
        PublicItem::from(MempoolAction::SealedGgEnvelope {
            envelope_wire_hex: hex::encode(e.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
        })
    };
    let mut plain = PublicItem::from(MempoolAction::CreateAccount { vk: [1; 4], commitment: [2; 4], number: 3, signer_pubkey_hex: None });
    plain.seed_hex = Some(String::from("escaped\n\"雪"));
    plain.paid_hex = Some(String::new());
    let items = vec![plain.clone(), envelope(0, 1), plain, envelope(2, 1), envelope(0, 1), envelope(2, 1), envelope(0, 4)];
    let placed = [false, false, true, true, true, true, true];
    let map = ticket_results(&items, &placed);
    assert_eq!(map.get(&1), Some(&None));
    for ticket in [4, tickets::number((2, 1)), 1, 7] {
        let old = items.iter().position(|i| envelope_of(&i.action).is_some_and(|e| tickets::number(tickets::ticket_of(&e)) == ticket));
        assert_eq!(map.get(&ticket).copied(), old.map(|i| placed[i].then(|| placed[..i].iter().filter(|p| **p).count())));
    }
    for item in &items {
        assert_eq!(item_size(item).unwrap(), serde_json::to_vec(item).unwrap().len());
    }
    let all = PublicPart {
        slot: 1, inbox: 2, deposits: vec![vec![0xab].into()], items, prices: [3, 4, 5],
        rotation: Some(crate::l1::clean::Rotation { committee: [6; 32], epoch_key_hash: [7; 32] }),
        keys: vec![vec![0xcd].into()], seats: vec![vec![0xef].into()], slabs: vec![vec![0x01].into()], tickets_given: Some((8, 9)),
        tables: vec![(10, vec![0x23].into())], flow_items: vec![1, 2], open_tickets: vec![4, 5],
        ..PublicPart::default()
    };
    for mut p in [PublicPart::default(), all] {
        let sealed = p.to_bytes();
        assert_eq!(p.inputs(), sealed);
        p.flow_paid_hex = Some(vec![0x45].into());
        assert_eq!(p.inputs(), sealed);
        p.flow_shares_hex.push(vec![0x67].into());
        p.opened_ggm_hex.push(vec![0x89].into());
        assert_eq!(p.inputs(), sealed);
    }
}

/// The sequencer, which proves, and a member, which has neither the faucet's key nor the proofs, make the same header of a batch; its
/// data says what it took in and paid; and its state reads back.
struct Two {
    sequencer: Env,
    member: Env,
    state: DeskState,
    /// Of every batch so far, as a wallet's server has them.
    records: Vec<ShieldedRecordWire>,
    /// The members' shares of the key that orders of the flow curve are encrypted to.
    seats: Vec<FlowSeatSecret>,
}

impl Two {
    /// Use the unmodified proof environment for admission checks alongside native transitions.
    fn proof(m: &crate::config::NetworkManifest, dir: &std::path::Path) -> Self {
        let env = |role: &str| Env::new(m, None, &dir.join(role)).unwrap();
        let member = env("proof-member");
        let state = DeskState::genesis(&member, m).unwrap();
        Self::new(env("proof-sequencer"), member, state)
    }

    fn new(mut sequencer: Env, mut member: Env, state: DeskState) -> Self {
        let deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
        [&mut sequencer, &mut member].into_iter().filter_map(|e| e.pool.as_mut()).for_each(|p| p.flow_key = Some(deal.epoch_key.clone()));
        Two { sequencer, member, state, records: vec![], seats: deal.seat_secrets }
    }

    fn batch(&mut self, deposits: &[([u8; 32], u64)], actions: Vec<MempoolAction>, blind: &[Unsealed]) -> Assembled {
        self.take(deposits.iter().map(|(to, n)| Entry { of: Deposit::value(*n, solana_key(to)), brings: vec![] }).collect(), actions, blind)
    }

    fn take(&mut self, entries: Vec<Entry>, actions: Vec<MempoolAction>, blind: &[Unsealed]) -> Assembled {
        // The faucet signs for its payment's place among the others.
        let faucet = |a: &MempoolAction| matches!(a, MempoolAction::ShieldedFaucet { .. });
        let flows = |a: &MempoolAction| matches!(a, MempoolAction::FlowCurveOrder { .. });
        let mut draft = actions.iter().any(|a| faucet(a) || flows(a)).then(|| Draft::new(&mut self.sequencer, &self.state, &entries).unwrap());
        // The places in the batch of what the draft took: a sequencer's batch has nothing else.
        let (mut items, mut placed) = (Vec::new(), Vec::new());
        for action in actions {
            let seed = faucet(&action).then(|| hex::encode([3; 32]));
            let item = draft.as_ref().map_or_else(|| Ok(action.clone().into()), |d| d.item(&self.sequencer, action.clone(), seed)).unwrap();
            // One that is refused is in the batch all the same, where it does nothing.
            match draft.as_mut().map(|d| d.offer(&mut self.sequencer, item.clone())) {
                Some(Ok(())) => placed.push(items.len() as u32),
                Some(Err(e)) => println!("item {} is refused: {e}", items.len()),
                None => {}
            }
            items.push(item);
        }
        // What the owners gave the sequencer to pay them by, no batch has.
        let slot = self.state.tip.slot + 1;
        items.iter_mut().for_each(|i| drop(self.sequencer.keep_cap(&mut i.action, slot)));
        assert!(items.iter().all(|i| !matches!(&i.action, MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(_), .. })));
        let mut public = PublicPart {
            slot,
            inbox: self.state.ledger.inbox,
            deposits: entries.iter().map(|e| e.to_bytes().into()).collect(),
            prices: [1, 1, 1_000],
            keys: vec![],
            seats: vec![],
            tables: self.sequencer.tables_in(&items),
            items,
            ..PublicPart::default()
        };
        // Three of the four seats open the sum of the orders that can be paid.
        public.flow_items = draft.as_ref().map(|d| d.flow_items(&self.sequencer, &BTreeSet::new())).unwrap_or_default().into_iter().map(|i| placed[i as usize]).collect();
        if let Some((sum, _)) = sum_of(&self.member, &public).unwrap() {
            let pool_env = self.member.pool.as_ref().unwrap();
            if pool_env.zero_leak_clearing {
                let deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
                let reserve = !pool_env.shielded.on_l1();
                let (cert, _, _) = panzk_zkvm::solana_squared::flow_zero_leak::run_zero_leak_clearing(
                    &deal,
                    &[1, 2, 3],
                    &sum,
                    self.state.seq,
                    &pool_env.ladder,
                    reserve,
                    &[0xA1; 32],
                )
                .unwrap();
                assert!(public.flow_shares_hex.is_empty());
                public.flow_clearing_hex = Some(cert.to_bytes().into());
                public.flow_paid_hex = assemble(&mut self.sequencer, &self.state, &public, blind, true).unwrap().flow_paid.map(Into::into);
            } else {
                public.flow_shares_hex = self.seats[1..].iter().map(|s| s.partial_decrypt(&sum, self.state.seq).unwrap().to_bytes().into()).collect();
                let shares: Vec<_> = self.seats[1..].iter().map(|s| s.partial_decrypt(&sum, self.state.seq).unwrap()).collect();
                let demand = reconstruct_excess_demand(pool_env.flow_key.as_ref().unwrap(), &sum, self.state.seq, &shares).unwrap();
                println!("{} orders, lots at the clearing tick: {}", public.flow_items.len(), FlowClearedSummary::from_excess_demand(&demand, 0).matched_lots);
                public.flow_paid_hex = assemble(&mut self.sequencer, &self.state, &public, blind, true).unwrap().flow_paid.map(Into::into);
            }
        }
        // The member has its proofs checked beside it: it comes to all of them in one pass, and makes the batch in the next.
        let read = PublicPart::from_bytes(&public.to_bytes()).unwrap();
        let mut pass = || checked::deferring(|| assemble(&mut self.member, &self.state, &read, blind, false));
        let b = pass().or_else(|jobs| {
            jobs.into_iter().for_each(checked::Job::run);
            pass()
        });
        let b = b.expect("the first pass comes to every proof").unwrap();
        let a = assemble(&mut self.sequencer, &self.state, &public, blind, true).unwrap();
        assert_eq!(a.header, b.header);
        if self.sequencer.venues {
            let began = std::time::Instant::now();
            a.replays(&mut self.sequencer, &self.state, &public, blind, NonZeroU64::MAX).unwrap();
            println!("made again by both ways in {:?}", began.elapsed());
        }
        // The member has the whole state after it, though it proved nothing, and so has whoever is told what the checks came to.
        let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
        let c = again(&mut self.member, &self.state, &told, &a.header).unwrap();
        assert_eq!((b.after.to_bytes(), c.to_bytes()), (a.after.to_bytes(), a.after.to_bytes()));
        // Whoever opened the sum with other members' shares, and has randomness of its own, has the same state after it. Where a keeper pays the orders its proof is another; and where their owners settle them
        // there is none, and what the batch cleared at is the same to the byte.
        if !public.flow_shares_hex.is_empty() {
            let (sum, _) = sum_of(&self.member, &public).unwrap().unwrap();
            let mut other = PublicPart { flow_paid_hex: None, ..public.clone() };
            other.flow_shares_hex = self.seats[..3].iter().map(|s| s.partial_decrypt(&sum, self.state.seq).unwrap().to_bytes().into()).collect();
            let own = std::mem::replace(&mut self.sequencer.entropy, [0x5A; 32]);
            other.flow_paid_hex = assemble(&mut self.sequencer, &self.state, &other, blind, true).unwrap().flow_paid.map(Into::into);
            let o = assemble(&mut self.sequencer, &self.state, &other, blind, true).unwrap();
            self.sequencer.entropy = own;
            assert!(other.flow_shares_hex != public.flow_shares_hex && (public.flow_paid_hex.is_none() || (other.flow_paid_hex != public.flow_paid_hex) == self.member.keeps_caps()));
            assert_eq!((o.header, o.after.to_bytes()), (a.header, a.after.to_bytes()));
            // Without the shares it is another state, or none.
            let shut = PublicPart { flow_shares_hex: vec![], ..public.clone() };
            let bare = Script { public: shut.to_bytes(), ..told.clone() };
            assert!(again(&mut self.member, &self.state, &bare, &a.header).map_or(true, |s| s.made != a.after.made));
        }
        if public.flow_clearing_hex.is_some() {
            let (sum, _) = sum_of(&self.member, &public).unwrap().unwrap();
            let pool_env = self.member.pool.as_ref().unwrap();
            let deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
            let reserve = !pool_env.shielded.on_l1();
            let (other_cert, _, _) = panzk_zkvm::solana_squared::flow_zero_leak::run_zero_leak_clearing(
                &deal,
                &[0, 1, 2],
                &sum,
                self.state.seq,
                &pool_env.ladder,
                reserve,
                &[0xB2; 32],
            )
            .unwrap();
            let mut other = PublicPart { flow_paid_hex: None, flow_clearing_hex: Some(other_cert.to_bytes().into()), ..public.clone() };
            let own = std::mem::replace(&mut self.sequencer.entropy, [0x5A; 32]);
            other.flow_paid_hex = assemble(&mut self.sequencer, &self.state, &other, blind, true).unwrap().flow_paid.map(Into::into);
            let o = assemble(&mut self.sequencer, &self.state, &other, blind, true).unwrap();
            self.sequencer.entropy = own;
            assert_ne!(other.flow_clearing_hex, public.flow_clearing_hex);
            assert_eq!((o.header, o.after.to_bytes()), (a.header, a.after.to_bytes()));
            // Without the zero-leak certificate it is another state, or none.
            let shut = PublicPart { flow_clearing_hex: None, ..public.clone() };
            let bare = Script { public: shut.to_bytes(), ..told.clone() };
            assert!(again(&mut self.member, &self.state, &bare, &a.header).map_or(true, |s| s.made != a.after.made));
        }
        // Another script makes another state, or none.
        let bends: [fn(&mut Script); 2] = [|s| s.checks.push(true), |s| s.checks.iter_mut().for_each(|c| *c = !*c)];
        for bend in bends {
            let mut other = told.clone();
            bend(&mut other);
            assert!(again(&mut self.member, &self.state, &other, &a.header).map_or(true, |s| s.made != a.after.made));
        }
        assert_eq!(a.meter, b.meter);
        assert_eq!((&a.ran, a.results.iter().map(Result::is_ok).collect::<Vec<_>>()), (&b.ran, b.results.iter().map(Result::is_ok).collect()));
        assert_eq!(flows_of(&a.data).unwrap(), (a.tape.deposits.clone(), a.exits.clone()));
        let bytes = a.after.to_bytes();
        let again = DeskState::from_bytes(&self.member, &bytes).unwrap();
        assert_eq!((again.to_bytes(), again.ledger.commitment()), (bytes, a.header.post_state));
        // Whoever has the data has the accounts that the batch changed, as the state has them.
        let accounts = accounts_of(&a.data).unwrap();
        assert!(accounts.iter().all(|(k, h)| a.after.svm.get(k) == Some(h) || a.exits.iter().any(|x| x.recipient == *k && x.data == h.digest())));
        // The claims of the batch have their proofs, as the others read them: each is of the kind that was written, and writes itself again.
        let written: Vec<Vec<u8>> = a.proofs.iter().map(|p| crate::wire::encode_claim_proof(p).unwrap()).collect();
        let proofs: Vec<Proof> = written.iter().map(|b| crate::wire::decode_claim_proof(b).expect("a proof that reads back")).collect();
        assert!(proofs.iter().zip(&written).all(|(p, b)| crate::wire::encode_claim_proof(p).unwrap() == *b));
        self.member.prepare(a.batch.claims().iter().zip(&proofs)).unwrap();
        assert!(self.member.with_tables(&read, |env| stripped(&env.world, &env.of, a.batch.claims(), &proofs)).unwrap().is_empty());
        self.state = a.after.clone();
        self.records.extend(a.after.records.pool.clone());
        a
    }

    fn commitment(&self, k: &Root) -> Digest {
        self.state.ledger.get(k).unwrap().as_vk().unwrap().commitment
    }
}

const COUNTERS: [u8; 32] = [0xC0; 32];
const COUNTER: [u8; 32] = [0xC1; 32];
const HELD: u64 = 5_000_000;

/// The counter goes down, is counted on by messages of a signer here and of L1's queue, and leaves. What the program or the ledger refuses changes
/// nothing, and an entry that cannot be here goes back.
/// Whoever is paid by a link has no account: it is made with the payment, and so is that of whoever takes it. A payment to an account that is there asks for none.
#[test]
fn an_account_is_made_with_the_payment_into_it() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &made.manifest).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let (inst, plain) = (t.member.inst, [1, 0, 0, 0]);
    let of = |n: u8| {
        let k = Keys::new([n; 32]);
        (home_of(&k.vk(), None, &plain, 0), k)
    };
    let (a, link, b) = (of(1), of(2), of(3));
    let pays = |from: &(Root, Keys), to: &(Root, Keys), nonces: [u64; 2], slot: u64, n: u64, made: bool| {
        let (salt, keys) = ([n, slot, 7, 7], [from.0, to.0]);
        let tx = tx_of(&salt, &[], keys.into_iter());
        let sign = |k: &(Root, Keys), nonce: u64, n: i64| {
            let leg = Claim::Leg { tx, key: k.0, commitment: plain, moves: Moves::lamports(n), before: plain, vk: k.1.vk(), nonce, slot };
            hex::encode(k.1.sign(nonce, &leg.digest(&inst).unwrap()).unwrap().to_bytes())
        };
        MempoolAction::TransferOrExit {
            salt, from: from.0, from_new_commitment: plain, to: Some(to.0), to_new_commitment: Some(plain), to_new_vk: made.then(|| to.1.vk()), exit_recipient_hex: None,
            lamports: n, asset: NATIVE, token_amount: 0, fee: 0, auth_hex: [sign(from, nonces[0], -(n as i64)), sign(to, nonces[1], n as i64)].join(","), signer_pubkey_hex: None,
        }
    };
    let create = MempoolAction::CreateAccount { vk: a.1.vk(), commitment: plain, number: 0, signer_pubkey_hex: None };
    t.batch(&[], vec![create], &[]);
    let slot = t.state.ledger.slot + 1;
    t.batch(&[(address_of(&a.0), 9_000)], vec![pays(&a, &link, [0, 0], slot, 5_000, true), pays(&link, &b, [1, 0], slot, 5_000, true)], &[]);
    let holds = |t: &Two, k: &Root| panzk_zkvm::solana_squared::net(&t.state.ledger.get(k).unwrap().holds(), NATIVE);
    assert_eq!([&a, &link, &b].map(|k| holds(&t, &k.0)), [4_000, 0, 5_000]);
    // An account that is there is not made again, so nobody's key is put in the place of another's.
    let slot = t.state.ledger.slot + 1;
    t.batch(&[], vec![pays(&a, &b, [1, 1], slot, 1_000, false)], &[]);
    assert_eq!([&a, &b].map(|k| holds(&t, &k.0)), [3_000, 6_000]);
    let slot = t.state.ledger.slot + 1;
    let public = PublicPart { slot: t.state.tip.slot + 1, inbox: t.state.ledger.inbox, deposits: vec![], items: vec![pays(&a, &b, [2, 2], slot, 1_000, true).into()], prices: [1, 1, 1_000], ..PublicPart::default() };
    let refused = assemble(&mut t.sequencer, &t.state, &public, &[], true).expect("the batch containing the duplicate create must assemble");
    assert!(matches!(refused.results.as_slice(), [Err(_)]));
    for key in [&a.0, &b.0] {
        assert_eq!(refused.after.ledger.get(key), t.state.ledger.get(key));
    }
    // Nor does anything leave for the vault itself, which Solana would never pay.
    let mut out = pays(&a, &b, [2, 2], slot, 1_000, false);
    if let MempoolAction::TransferOrExit { to, to_new_commitment, exit_recipient_hex, .. } = &mut out {
        (*to, *to_new_commitment, *exit_recipient_hex) = (None, None, Some(hex::encode(made.manifest.vault_address().unwrap())));
    }
    let public = PublicPart { items: vec![out.into()], ..public };
    let why = match assemble(&mut t.sequencer, &t.state, &public, &[], true) {
        Ok(a) => a.results[0].clone().unwrap_err(),
        Err(e) => e,
    };
    assert!(why.contains("the vault's own address"), "{why}");

    // A blind payment making a new receiver reserves the same steps as
    // a public one, including registration and creation.
    let c = of(4);
    let fresh = pays(&a, &c, [2, 0], slot, 1_000, true);
    let bits = crate::inclusion::usage(&fresh, 0).bits;
    assert_eq!(bits, transfer_bits(2, 0) + trace_bits(2, 0));
    let payload = Payload { message: serde_json::to_vec(&fresh).unwrap(), signatures: vec![] };
    let mut d = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    assert!(d.run_blind(&mut t.sequencer, bits - 1, &payload).unwrap_err().contains("trace bits"));
    assert!(d.ledger().get(&c.0).is_none());
    d.run_blind(&mut t.sequencer, bits, &payload).unwrap();
    assert!(d.ledger().get(&c.0).is_some());
}

/// **A payment that is signed once is taken while the ledger goes on.** Its signatures name the last slot that they are good in. Whichever of the next batches it comes to would take it, and
/// four go by before one has it: that one takes it, and each account has used one one-time key. It is not taken again in a slot that it still names. One that names a slot which is over is
/// refused, and so is one whose action names a later slot than was signed.
#[test]
fn a_payment_signed_once_is_taken_in_a_later_batch() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &made.manifest).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let (inst, plain) = (t.member.inst, [1, 0, 0, 0]);
    let of = |n: u8| {
        let k = Keys::new([n; 32]);
        (home_of(&k.vk(), None, &plain, 0), k)
    };
    let (a, b) = (of(1), of(3));
    // `a` pays `b`, each for its nonce. The signatures are of the slot `signed`: the one batch's, or with `names` the last that they are good in, which the action then says.
    let pays = |nonces: [u64; 2], signed: u64, names: Option<u64>, n: u64, made: bool| {
        let (salt, keys) = ([n, signed, 7, 9], [a.0, b.0]);
        let tx = tx_of(&salt, &[], keys.into_iter());
        let sign = |k: &(Root, Keys), nonce: u64, n: i64| {
            let leg = Claim::Leg { tx, key: k.0, commitment: plain, moves: Moves::lamports(n), before: plain, vk: k.1.vk(), nonce, slot: signed };
            let s = k.1.sign(nonce, &leg.digest(&inst).unwrap()).unwrap();
            hex::encode(names.map_or_else(|| s.to_bytes(), |last| s.to_bytes_until(last)))
        };
        MempoolAction::TransferOrExit {
            salt, from: a.0, from_new_commitment: plain, to: Some(b.0), to_new_commitment: Some(plain), to_new_vk: made.then(|| b.1.vk()), exit_recipient_hex: None,
            lamports: n, asset: NATIVE, token_amount: 0, fee: 0, auth_hex: [sign(&a, nonces[0], -(n as i64)), sign(&b, nonces[1], n as i64)].join(","), signer_pubkey_hex: None,
        }
    };
    // What the next batch would say of `action`, were it the one to have it. Nothing is kept.
    let would = |t: &mut Two, action: &MempoolAction| {
        let public = PublicPart { slot: t.state.tip.slot + 1, inbox: t.state.ledger.inbox, deposits: vec![], items: vec![action.clone().into()], prices: [1, 1, 1_000], ..PublicPart::default() };
        match assemble(&mut t.sequencer, &t.state, &public, &[], true) {
            Ok(a) => a.results[0].clone().map(drop),
            Err(e) => Err(e),
        }
    };
    let stands = |t: &Two| {
        let at = |k: &Root| t.state.ledger.get(k).unwrap();
        [&a.0, &b.0].map(|k| (panzk_zkvm::solana_squared::net(&at(k).holds(), NATIVE), at(k).as_vk().unwrap().nonce))
    };
    let create = MempoolAction::CreateAccount { vk: a.1.vk(), commitment: plain, number: 0, signer_pubkey_hex: None };
    t.batch(&[], vec![create], &[]);
    let slot = t.state.ledger.slot + 1;
    t.batch(&[(address_of(&a.0), 9_000)], vec![pays([0, 0], slot, None, 1_000, true)], &[]);
    assert_eq!(stands(&t), [(8_000, 1), (1_000, 1)]);
    // Signed now, once: good in the next five slots.
    let last = t.state.ledger.slot + 5;
    let once = pays([1, 1], last, Some(last), 2_000, false);
    // What is signed for the next batch alone is over when that has gone by.
    let exact = pays([1, 1], slot + 1, None, 2_000, false);
    assert_eq!(would(&mut t, &exact), Ok(()));
    for gone in 0..4 {
        assert_eq!(would(&mut t, &once), Ok(()), "after {gone} batches");
        t.batch(&[], vec![], &[]);
        assert!(would(&mut t, &exact).is_err());
    }
    assert_eq!((t.state.ledger.slot + 1, stands(&t)), (last, [(8_000, 1), (1_000, 1)]));
    // The fifth batch, of the last slot that it names, has it.
    let took = t.batch(&[], vec![once.clone()], &[]);
    assert!(took.results.iter().all(Result::is_ok), "{:?}", took.results);
    assert_eq!(stands(&t), [(6_000, 2), (3_000, 2)]);
    // A second, good for five slots, goes into the next batch; in the slots that it still names it is not taken again.
    let far = t.state.ledger.slot + 5;
    let second = pays([2, 2], far, Some(far), 500, false);
    let took = t.batch(&[], vec![second.clone()], &[]);
    assert!(took.results.iter().all(Result::is_ok), "{:?}", took.results);
    assert_eq!(stands(&t), [(5_500, 3), (3_500, 3)]);
    for _ in 0..2 {
        assert!(would(&mut t, &second).is_err());
        let again = t.batch(&[], vec![second.clone()], &[]);
        assert!(again.results.iter().all(Result::is_err));
        assert_eq!(stands(&t), [(5_500, 3), (3_500, 3)]);
    }
    // One slot after the last that it names, a signature is none; and an action that names a later slot than was signed is refused by the program, which reads the signature.
    let short = t.state.ledger.slot + 1;
    let late = pays([3, 3], short, Some(short), 500, false);
    let stretched = pays([3, 3], short, Some(short + 4), 500, false);
    assert_eq!(would(&mut t, &late), Ok(()));
    t.batch(&[], vec![], &[]);
    let over = would(&mut t, &late).unwrap_err();
    assert!(over.contains("a slot that is over"), "{over}");
    let none = would(&mut t, &stretched).unwrap_err();
    assert!(none.contains("is not one of the account"), "{none}");
    assert_eq!(stands(&t), [(5_500, 3), (3_500, 3)]);
}

/// What L1 deposits to a note's box becomes that note by an action that nobody signs, once, for the fee in the box's address. The account need not be there before.
#[test]
fn a_box_lands_its_note_and_nobody_signs() {
    let dir = tempfile::tempdir().unwrap();
    let m = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap().manifest;
    let env = |n: u8| Env::local_steps(&m, &dir.path().join(n.to_string()));
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let (note, fee) = (DrgPool5Note::standard([0; 32], SOL, [0x21; 32], [0x43; 24]), 5_000);
    let b = NoteBox { notes: t.member.pool.as_ref().unwrap().notes, note: note.commitment(), lamports: SOL, fee, memo: [0; 32] };
    let land = |fee| MempoolAction::LandNote {
        salt: amm::shield_salt(&[note], 0), memo: b.memo,
        note: PaidNote { asset: 0, amount: SOL, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) }, fee, record: None,
    };
    let finds = |t: &Two| t.state.notes.as_ref().unwrap().find(&b.note);
    let begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    assert!(t.batch(&begins, vec![land(fee)], &[]).results[0].is_err());
    t.batch(&[(address_of(&b.address()), SOL + fee)], vec![], &[]);
    assert_eq!(finds(&t), None);
    // Another fee is another box, which has nothing.
    let mut wrong_salt = land(fee);
    let MempoolAction::LandNote { salt, .. } = &mut wrong_salt else { unreachable!() };
    salt[0] ^= 1;
    let mut missing_memo = land(fee);
    let MempoolAction::LandNote { memo, .. } = &mut missing_memo else { unreachable!() };
    memo[0] = 1;
    let bad = t.batch(&[], vec![wrong_salt, missing_memo], &[]);
    assert!(bad.results[0].as_ref().is_err_and(|e| e.contains("salt")), "{:?}", bad.results);
    assert!(bad.results[1].as_ref().is_err_and(|e| e.contains("memo")), "{:?}", bad.results);
    let a = t.batch(&[], vec![land(fee + 1), land(fee)], &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, true], "{:?}", a.results);
    assert!(finds(&t).is_some());
    assert_eq!(net(&t.state.ledger.get(&b.address()).unwrap().holds(), NATIVE), 0);
    assert!(t.batch(&[], vec![land(fee)], &[]).results[0].is_err());
}

#[test]
fn land_note_preserves_recipient_discovery() {
    let dir = tempfile::tempdir().unwrap();
    let m = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap().manifest;
    let env = |n: u8| Env::local_steps(&m, &dir.path().join(n.to_string()));
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let mut recipient = Trader::new(7);
    let (note, r) = amm::pay_to(&recipient.payee(), NATIVE, SOL, &[0x43; 32]).unwrap();
    let memo = panzk_zkvm::solana_squared::evm_onboarding::memo_digest(&r.kem[..], &r.body);
    let b = NoteBox { notes: t.member.pool.as_ref().unwrap().notes, note: note.commitment(), lamports: SOL, fee: 5_000, memo };
    let mut deposits: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    deposits.push((address_of(&b.address()), SOL + b.fee));
    t.batch(&deposits, vec![], &[]);
    let land = |memo, record| MempoolAction::LandNote {
        salt: amm::shield_salt(&[note], 0), memo, fee: b.fee, record,
        note: PaidNote { asset: NATIVE, amount: SOL, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) },
    };
    let mut changed = r.clone();
    changed.kem[0] ^= 1;
    let mut wrong_body = r.clone();
    wrong_body.body[0] ^= 1;
    let swap = ShieldedRecordWire { sealed_hex: Some("00".repeat(16)), ..wired(&r) };
    let bad = t.batch(&[], vec![
        land(memo, None), land(memo, Some(wired(&changed))), land(memo, Some(wired(&wrong_body))),
        land(memo, Some(a_record(&[9; 32]))), land(memo, Some(swap)), land([0; 32], None),
    ], &[]);
    assert!(bad.results.iter().all(Result::is_err), "{:?}", bad.results);
    assert_eq!(net(&t.state.ledger.get(&b.address()).unwrap().holds(), NATIVE), i128::from(SOL + b.fee));
    assert!(t.state.notes.as_ref().unwrap().find(&b.note).is_none() && t.records.is_empty());
    // Native discovery does not put a note-box claim in the proof book.
    let mut proof = Two::proof(&m, dir.path());
    proof.batch(&deposits, vec![], &[]);
    let denied = proof.batch(&[], vec![land(memo, Some(wired(&r)))], &[]);
    assert!(denied.results[0].as_ref().is_err_and(|why| why.contains("nothing here shows L1 this claim")), "{:?}", denied.results);
    assert_eq!(net(&proof.state.ledger.get(&b.address()).unwrap().holds(), NATIVE), i128::from(SOL + b.fee));
    assert!(proof.state.notes.as_ref().unwrap().find(&b.note).is_none() && proof.records.is_empty());

    let good = t.batch(&[], vec![land(memo, Some(wired(&r)))], &[]);
    assert!(good.results[0].is_ok(), "{:?}", good.results);
    assert_eq!(t.records.len(), 1);
    assert_eq!(t.records[0].leaf_index, t.state.notes.as_ref().unwrap().find(&b.note).unwrap() as u64);
    assert_eq!(recipient.notes(&t, NATIVE)[0].note, note);
}

#[cfg(feature = "last-proof")]
#[test]
fn custody_refuses_a_leg_that_only_the_separate_claim_checker_takes() {
    use panzk_zkvm::solana_squared::step::account;
    let payer = SigningKey::from_bytes(&[0x31; 32]);
    let desc = VkDesc::Signer(payer.verifying_key().to_bytes());
    let vk = vk_of(&desc);
    let key = home_of(&vk, None, &PLAIN, 0);
    let ledger = Ledger::genesis(vec![(key, account(&vk, &PLAIN))], &[]).unwrap();
    for (room, custody) in [("open", false), ("custody", true)] {
        let dir = tempfile::tempdir().unwrap();
        let execution = L1ExecutionKind::in_room(format!("{room}:{}", hex::encode([7; 32])));
        let made = generate_cluster_configs(&KeygenOptions {
            custody, execution, pool: false, max_seqs: 4, ticket_bits: 0, tickets: 0, relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let env = Env::new(&made.manifest, None, &made.keys_dir).unwrap();
        let mut b = Batch::new(env.inst, &ledger);
        b.tick();
        b.deposit(key, 9_000).unwrap();
        env.has_room(&mut b, 0).unwrap();
        b.transaction(&Transaction {
            salt: [4; 4], legs: vec![leg(key, PLAIN, -1_000, (NATIVE, 0), Auth::Claimed)],
            exits: vec![Crossing::value([7; 4], 1_000)], ..Transaction::default()
        }).unwrap();
        let [claim @ Claim::Leg { .. }] = b.claims() else { panic!("expected one payment leg") };
        let signature = payer.sign(&wide(&claim.digest(&env.inst).unwrap())).to_bytes();
        let proofs = [Proof::Signed { desc: desc.clone(), signature }];
        assert!(crate::l1_shown::Shown::of(&env, b.claims(), &proofs).unwrap().is_some());
        let expected = if custody { Err(CUSTODY_CLAIM.to_owned()) } else { Ok(()) };
        assert_eq!(env.shows(b.claims(), &proofs), expected);
        assert_eq!(env.has_room(&mut b, 0), expected);
    }
}

/// A change of key and the payment that the next key signs are one action, on a vault whose batches Solana checks by proof: both are in the batch, without a claim, or neither. Afterwards the
/// account is where it was and its next key signs for it.
#[test]
fn a_change_of_key_goes_with_what_it_signs() {
    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
    let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    assert!(t.member.claimless);
    let (inst, first, to) = (t.member.inst, Keys::new([1; 32]), [0xE1; 32]);
    let at = home_of(&first.vk(), None, &PLAIN, 0);
    // Lamports out to L1, by `keys` for `nonce`.
    let leaves = |keys: &Keys, nonce: u64, slot: u64, n: u64| {
        let salt = [n, slot, nonce, 7];
        let tx = tx_of(&salt, &[Crossing::value(key_of(&to), n)], std::iter::once(at));
        let leg = Claim::Leg { tx, key: at, commitment: PLAIN, moves: Moves::lamports(-(n as i64)), before: PLAIN, vk: keys.vk(), nonce, slot };
        MempoolAction::TransferOrExit {
            salt, from: at, from_new_commitment: PLAIN, to: None, to_new_commitment: None, to_new_vk: None, exit_recipient_hex: Some(hex::encode(to)), lamports: n, asset: NATIVE, token_amount: 0,
            fee: 0, auth_hex: hex::encode(keys.sign(nonce, &leg.digest(&inst).unwrap()).unwrap().to_bytes()), signer_pubkey_hex: None,
        }
    };
    let change = |from: &Keys, next: &Keys, nonce: u64, then: Option<MempoolAction>| MempoolAction::ChangeKey {
        account: at, next: next.vk(), auth_hex: hex::encode(from.changes(&at, &next.vk(), nonce, &inst).unwrap().to_bytes()), then: then.map(Box::new),
    };
    t.batch(&[], vec![MempoolAction::CreateAccount { vk: first.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }], &[]);
    let slot = t.state.ledger.slot + 1;
    t.batch(&[(address_of(&at), 9_000)], vec![leaves(&first, 0, slot, 1_000)], &[]);
    let has = |t: &Two| {
        let v = t.state.ledger.get(&at).unwrap().as_vk().unwrap();
        (narrow(&v.vk).unwrap(), v.nonce, net(&v.port, NATIVE))
    };
    assert_eq!(has(&t), (first.vk(), 1, 8_000));
    let next = first.next(1, 0).unwrap();
    // More than there is, or signed by the old key: the change is not made either.
    let slot = t.state.ledger.slot + 1;
    let bad = [change(&first, &next, 1, Some(leaves(&next, 1_024, slot, 8_001))), change(&first, &next, 1, Some(leaves(&first, 1, slot, 10)))];
    // And one with something that waits for the batch's end.
    let waits = change(&first, &next, 1, Some(MempoolAction::NameLetter { envelope_hex: String::new() }));
    let a = t.batch(&[], bad.into_iter().chain([waits]).collect(), &[]);
    assert!(a.results.iter().all(Result::is_err), "{:?}", a.results);
    assert_eq!(has(&t), (first.vk(), 1, 8_000));
    let slot = t.state.ledger.slot + 1;
    let a = t.batch(&[], vec![change(&first, &next, 1, Some(leaves(&next, 1_024, slot, 3_000)))], &[]);
    assert!(a.results.iter().all(Result::is_ok) && a.batch.claims().is_empty(), "{:?}", a.results);
    assert_eq!((a.exits.len(), has(&t)), (1, (next.vk(), 1_025, 5_000)));
    // What whoever settles the batch reads of its data has the exit after the change.
    assert_eq!(flows_of(&a.data).unwrap().1.len(), 1);
    // The next one alone; and the old key signs no more.
    let (slot, third) = (t.state.ledger.slot + 1, next.next(1_025, 3).unwrap());
    let a = t.batch(&[], vec![leaves(&next, 1_025, slot, 5), change(&next, &third, 1_026, None)], &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    assert_eq!(has(&t), (third.vk(), 2_048, 4_995));
    let slot = t.state.ledger.slot + 1;
    assert!(t.batch(&[], vec![leaves(&first, 1, slot, 5)], &[]).results[0].is_err());
}

/// **A payment into a note is taken after signatures that were lost, and after a change of key**: the salt of its transaction has the account's number in it, and those leave the account where it was.
/// One that is signed for another slot says so.
#[test]
fn a_payment_into_a_note_is_taken_after_a_lost_signature() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let env = |n: u8| Env::new(&made.manifest, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &made.manifest).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let (inst, pool, mut w) = (t.member.inst, t.member.pool.as_ref().unwrap().notes, Trader::new(9));
    let h = Holder::new([9; 32], &inst);
    h.opened().unwrap();
    t.batch(&[], vec![MempoolAction::CreateAccount { vk: h.first, commitment: PLAIN, number: 0, signer_pubkey_hex: None }], &[]);
    t.batch(&[(address_of(&h.account), SOL)], vec![], &[]);
    let account = |t: &Two| t.state.ledger.get(&h.account).unwrap().as_vk().unwrap().clone();
    let mut pays = |t: &Two, by: &Holder, slot: u64| {
        let (note, record) = amm::pay_to(&w.payee(), NATIVE, 1_000, &[slot as u8; 32]).unwrap();
        by.turn(&account(t), 0).unwrap().shields(&inst, pool, (&note, &record), 9, slot).unwrap()
    };
    // Good until the batch before: it had closed when this came.
    let slot = t.state.ledger.slot;
    let late = pays(&t, &h, slot);
    let a = t.batch(&[], vec![late], &[]);
    assert!(a.results[0].as_ref().is_err_and(|e| e.contains("a signature of a slot that is over")), "{:?}", a.results);
    let next = pays(&t, &h, t.state.ledger.slot + 1);
    assert!(matches!(next, MempoolAction::Shield { .. }));
    let a = t.batch(&[], vec![next], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert_eq!((account(&t).nonce, net(&account(&t).port, NATIVE)), (2, i128::from(SOL - 1_009)));
    // Another device with the secret does not know what was signed, and goes over to another key first, of which it takes any.
    let next = pays(&t, &Holder::new([9; 32], &inst), t.state.ledger.slot + 1);
    assert!(matches!(next, MempoolAction::ChangeKey { .. }));
    let a = t.batch(&[], vec![next], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert!(account(&t).nonce > 1_024 && net(&account(&t).port, NATIVE) == i128::from(SOL - 2_018));
    assert_eq!(net(&t.state.ledger.get(&pool).unwrap().holds(), NATIVE), 2_000);
}

/// Names on a vault whose batches Solana checks by proof: a batch that registers some leaves nothing to be shown, its proof has room, a member that makes it again gets
/// the same root, and a ledger with another directory beside it does not read.
#[test]
fn a_batch_that_registers_names_leaves_their_root_and_no_claim() {
    use oblivious_naming::job::Job;
    use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
    let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    assert!(t.member.claimless);
    let scope = t.state.names.dir.directory_scope();
    use dsig_slab::micro_voleith::MicroVoleithProfile::{Fast128, Qrom128};
    let by = |tier, name: &str, n: u8, replaces: Option<u64>| {
        let job = Job { secret: [n; 32], random: [n ^ 0x40; 32], scope, guardians: [0; 32], replaces, account: [n; 32], solana: [n; 32], payment: payment(n), name: name.into() };
        let tx = ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::MicroVoleith(tier)).unwrap();
        MempoolAction::Name { tx_hex: hex::encode(tx.to_bytes()) }
    };
    let name = |name: &str, n: u8, replaces: Option<u64>| by(Qrom128, name, n, replaces);
    let before = t.state.names.clone();
    // Deposits to addresses that begin like the directory's account, before anybody has a name, do not take its place.
    let like = |n: u8| {
        let mut a = [0; 32];
        a[..4].copy_from_slice(&crate::book::address_of(&names::account())[..4]);
        a[31] = n;
        a
    };
    t.batch(&[(like(1), 1), (like(2), 1)], vec![], &[]);
    let funded = |t: &Two| {
        for n in [1, 2] {
            let held = t.state.ledger.get(&key_of(&like(n))).unwrap().holds();
            assert_eq!(net(&held, NATIVE), 1);
        }
    };
    funded(&t);
    let a = t.batch(&[], vec![name("alice", 1, None), name("alice", 2, None), name("bob", 2, None), by(Fast128, "carol", 3, None)], &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, true, false], "a name is one owner's, and its proof is as strong as the network's");
    assert!(a.results[3].as_ref().unwrap_err().contains("Fast128"));
    assert!(a.batch.claims().is_empty());
    let entries = names_of(&a.data).unwrap().entries;
    assert_eq!(entries.len(), 2);
    funded(&t);
    let key = names::account();
    assert_eq!(t.commitment(&key), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
    // A batch without names keeps the root, and the next with some moves it again.
    let kept = t.commitment(&key);
    t.batch(&[([9; 32], 7_000)], vec![], &[]);
    assert_eq!(t.commitment(&key), kept);
    t.batch(&[], vec![name("alice", 1, Some(0))], &[]);
    assert_ne!(t.commitment(&key), kept);
    let mut other = t.state.clone();
    other.names = before;
    assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
}

/// A name that no sequencer takes in goes by L1's queue. It is there before any action of the batch that takes in its last part, so nobody who sees it come has the name first, and a member
/// that has the state between the two batches goes on from it.
#[test]
fn a_name_by_l1s_queue_comes_before_the_batchs_own() {
    use oblivious_naming::forced::upload;
    use oblivious_naming::job::Job;
    use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
    let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let scope = t.state.names.dir.directory_scope();
    let tx = |n: u8| {
        let job = Job { secret: [n; 32], random: [n ^ 0x40; 32], scope, guardians: [0; 32], replaces: None, account: [n; 32], solana: [n; 32], payment: payment(n), name: "alice".into() };
        ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::UniformPlan(BinZkProfile::Standard128)).unwrap()
    };
    let (alice, eve) = (tx(1), tx(2));
    let (id, parts) = upload(&alice.to_bytes()).unwrap();
    let entries: Vec<Entry> = parts.into_iter().map(|brings| {
        let what = dsig_solana_wire::claim_run::dg(&HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]));
        Entry { of: Deposit { asset: NATIVE, amount: 0, to: solana_key(&[8; 32]), kind: KIND_SEAL, back: [8; 32], what }, brings }
    }).collect();
    let (last, before) = entries.split_last().unwrap();
    let first = t.state.ledger.inbox;
    // As many at once as a sequencer finds room for in a batch's proof.
    let (mut rest, mut batches) = (before, 0);
    while !rest.is_empty() {
        let mut n = rest.len();
        while let Err(e) = Draft::new(&mut t.sequencer, &t.state, &rest[..n]) {
            println!("{n} entries: {e}");
            n = n.checked_sub(1).filter(|n| *n > 0).expect("a batch takes in one");
        }
        let at = t.state.ledger.inbox;
        let a = t.take(rest[..n].to_vec(), vec![], &[]);
        assert_eq!(t.state.ledger.inbox, at + n as u64);
        assert!(names_of(&a.data).unwrap().ordered.is_empty());
        println!("a batch took {n}");
        (rest, batches) = (&rest[n..], batches + 1);
        t.state = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    }
    println!("{batches} batches before the one with the last part");
    let theirs = MempoolAction::Name { tx_hex: hex::encode(eve.to_bytes()) };
    let a = t.take(vec![last.clone()], vec![theirs], &[]);
    assert!(a.results[0].as_ref().unwrap_err().contains("NameAlreadyRegistered"), "{:?}", a.results);
    let told = names_of(&a.data).unwrap();
    assert_eq!(told.ordered, [(id, names::Outcome::Done)]);
    assert_eq!(told.entries.iter().map(|e| e.owner_auth_root).collect::<Vec<_>>(), [alice.statement.new_owner_auth_root]);
    assert_eq!(t.state.ledger.inbox, first + entries.len() as u64);
    assert!(a.script.epoch_openings.iter().all(Option::is_none));
    assert_eq!(t.commitment(&names::account()), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
}

/// The same through the vault's own program, the one that Lean compiles and a proof network deploys: each entry is a transaction to it, and what the batches take in is read from the
/// accounts that it wrote. Others' entries are among the parts, and the parts are not in their order. The batch with the last part registers the name before the sequencer's own for
/// the same handle, says so in its data, and the first batch is the next prefix of the vault's queue as the vault has it.
#[cfg(feature = "litesvm-backend")]
#[test]
fn a_name_through_the_vaults_program_comes_before_the_sequencers() {
    use crate::l1::L1Adapter as _;
    use crate::l1::clean::Kind;
    use oblivious_naming::forced::{PAYLOAD, upload};
    use oblivious_naming::job::Job;
    use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
    // Keep the whole upload in the first custody epoch, even when it takes several batches.
    let options = KeygenOptions { max_rounds: 1, ticket_bits: 0, pool: false, custody: true, execution, ..KeygenOptions::new(dir.path().join("net")) };
    let mut made = generate_cluster_configs(&options).unwrap();
    // The vault asks for two circuits with two names. No batch is settled here, so the names are of none.
    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.epoch_key_hash) = ([0x77; 32], [0xE3; 32], [0x5E; 32]);
    let m = &made.manifest;
    let so = crate::vault_program::of(m, None).unwrap();
    assert!(*so == *crate::vault_program::LEAN, "a proof network's vault is Lean's program");
    let checker = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so")).unwrap();
    let l = crate::cli::bootstrap_l1_with_verifier(m, &so, &made.keys_dir, Some(&checker)).unwrap();

    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let scope = t.state.names.dir.directory_scope();
    let tx = |n: u8| {
        let job = Job { secret: [n; 32], random: [n ^ 0x40; 32], scope, guardians: [0; 32], replaces: None, account: [n; 32], solana: [n; 32], payment: payment(n), name: "alice".into() };
        ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::UniformPlan(BinZkProfile::Standard128)).unwrap()
    };
    let (alice, eve) = (tx(1), tx(2));
    let (id, mut parts) = upload(&alice.to_bytes()).unwrap();
    assert!(parts.len() > 40 && parts.iter().all(|p| p.len() <= PAYLOAD));
    // The manifest, then the parts from the last to the first, so that the one with the statement comes last of all.
    parts[1..].reverse();
    let first = l.head().unwrap().total;
    assert_eq!((first, t.state.ledger.inbox), (0, 0));
    let sends = |payload: &[u8]| l.enqueue(Kind::EpochEnvelope, [8; 32], 0, None, payload, None).unwrap();
    for (i, part) in parts.iter().enumerate() {
        sends(part);
        match i {
            // Somebody's deposit, a part that is not what the manifest says, and a manifest of nothing.
            3 => drop(l.deposit(1_000, &solana_key(&[9; 32]), None).unwrap()),
            7 => {
                let mut spoilt = parts[5].clone();
                *spoilt.last_mut().unwrap() ^= 1;
                drop(sends(&spoilt));
            }
            11 => drop(sends(&[&b"DRGNFRM1"[..], &[0x5A; 32]].concat())),
            _ => {}
        }
    }
    let sent = parts.len() as u64 + 3;
    // What the program wrote: the vault's count, and an account an entry with the bytes that were sent.
    let on_l1 = l.observe_vault().unwrap();
    assert_eq!((l.head().unwrap().total, on_l1.pending_deposits.len() as u64), (sent, sent));
    let entries: Vec<Entry> = on_l1.pending_deposits.iter().map(|d| d.to_entry().unwrap()).collect();
    assert_eq!(entries.iter().filter(|e| e.of.kind == KIND_SEAL).map(|e| e.brings.clone()).filter(|b| parts.contains(b)).collect::<Vec<_>>(), parts);
    assert!(entries.iter().all(|e| e.of.kind != KIND_SEAL || e.epoch_digest().is_some()));

    let (last, before) = entries.split_last().unwrap();
    let (mut rest, mut batches) = (before, 0);
    while !rest.is_empty() {
        let mut n = rest.len();
        while let Err(e) = Draft::new(&mut t.sequencer, &t.state, &rest[..n]) {
            println!("{n} entries: {e}");
            n = n.checked_sub(1).filter(|n| *n > 0).expect("a batch takes in one");
        }
        let at = t.state.ledger.inbox;
        let a = t.take(rest[..n].to_vec(), vec![], &[]);
        assert_eq!((a.inbox, t.state.ledger.inbox), (at, at + n as u64));
        assert!(names_of(&a.data).unwrap().ordered.is_empty());
        // Every entry that the batch took is the vault's record at that place.
        for (seq, d) in (at..).zip(&a.deposits) {
            assert!(l.inbox_record(seq).unwrap().wire().to_entry().unwrap().of == *d, "entry {seq}");
        }
        if batches == 0 {
            // The vault has settled nothing, so this batch is the one that it takes next, and its statement names the prefix that the vault's chain has there.
            let f = a.root_public_frame(&l, None).unwrap();
            assert_eq!((f.statement.consumed_to, f.statement.consumed_inbox_chain), (n as u64, l.inbox_record(n as u64 - 1).unwrap().chain));
        }
        println!("a batch took {n}");
        (rest, batches) = (&rest[n..], batches + 1);
        t.state = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    }
    assert_eq!((t.state.names.dir.uploads(), t.state.names.dir.registered_count()), (2, 0), "the name's upload and the manifest of nothing wait");

    let theirs = MempoolAction::Name { tx_hex: hex::encode(eve.to_bytes()) };
    let a = t.take(vec![last.clone()], vec![theirs], &[]);
    assert!(a.results[0].as_ref().unwrap_err().contains("NameAlreadyRegistered"), "{:?}", a.results);
    // The batch's data is what its header commits to, and it says what came of the upload.
    assert_eq!(publish(&a.data).unwrap().0, a.header.zoda);
    let told = names_of(&a.data).unwrap();
    assert_eq!(told.ordered, [(id, names::Outcome::Done)]);
    assert_eq!(told.entries.iter().map(|e| e.owner_auth_root).collect::<Vec<_>>(), [alice.statement.new_owner_auth_root]);
    assert_eq!((t.state.ledger.inbox, a.header.inbox), (sent, sent));
    assert_eq!((t.state.names.dir.uploads(), t.state.names.dir.registered_count()), (1, 1));
    assert_eq!(t.commitment(&names::account()), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
}

/// Pieces of the studio on a vault whose batches Solana checks by proof: they leave no claim, a batch's proof has room for as many as one takes, with a name beside
/// them, and the root of both is in the one account.
#[test]
fn a_batch_that_mints_pieces_has_room_in_its_proof_and_leaves_no_claim() {
    use oblivious_naming::job::Job;
    use oblivious_naming::{ZeroRevealProofBackend, ZeroRevealTx};
    use panzk_zkvm::solana_squared::collection::{CollectionKey, Given, NewPiece, STUDIO, Secret};
    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
    let options = KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false, execution, ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    assert!(t.member.claimless);
    let (key, of, profile) = (CollectionKey::new(STUDIO), names::studio_of(&t.member.inst), t.member.of.profile);
    let mint = |k: u8| {
        let to = dsig_realcrypto::mlkem_diversified::Address(payment(k));
        let p = NewPiece::make(&key, &of, k % 3, &Secret { seed: [k.into(), 2, 3, 4], settings: 0x68 }, k % 2 == 0, &to, profile, &[k; 32], [k ^ 0x55; 32]).unwrap();
        MempoolAction::Piece { given_hex: hex::encode(Given::New(Box::new(p)).to_bytes()), word_proof_hex: None }
    };
    let job = Job { secret: [1; 32], random: [2; 32], scope: t.state.names.dir.directory_scope(), guardians: [0; 32], replaces: None, account: [1; 32], solana: [1; 32], payment: payment(1), name: "alice".into() };
    let name = MempoolAction::Name { tx_hex: hex::encode(ZeroRevealTx::of_job(&job, ZeroRevealProofBackend::MicroVoleith(dsig_slab::micro_voleith::MicroVoleithProfile::Qrom128)).unwrap().to_bytes()) };
    let all: Vec<_> = (0..=names::MOST_PIECES as u8).map(mint).chain([name]).collect();
    let a = t.batch(&[], all, &[]);
    // The last mint is one too many for a batch, and goes with the next.
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, true, true, true, false, true], "{:?}", a.results);
    assert!(a.batch.claims().is_empty());
    let told = names_of(&a.data).unwrap();
    assert_eq!((told.pieces.len(), told.entries.len(), t.state.studio.records.len()), (names::MOST_PIECES, 1, names::MOST_PIECES));
    let at = names::account();
    assert_eq!(t.commitment(&at), wide(&names::commitment(&t.state.names, &t.state.studio, &doors::NONE)));
    // A ledger with another studio beside it does not read.
    let mut other = t.state.clone();
    other.studio = Arc::new(names::studio());
    assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
}

fn payment(n: u8) -> [u8; ADDRESS_BYTES] {
    let w = Wallet::from_seed(&[n; 32], &[n; 32]);
    w.address(&w.index(&[0; 8])).0
}

/// The fees are drawn from [`DRAW_FROM`] on, where the vault's room has a draw slot (including custody vaults via `custody_room::ROOM` with `draws: 1`).
#[test]
fn a_vault_that_cannot_take_a_draw_is_sent_none() {
    let mut cases = vec![
        (false, L1ExecutionKind::in_room(format!("{}:{}", mosaic::ROOM, hex::encode([0x77; 32]))), true),
        (false, L1ExecutionKind::in_room(format!("open:{}", hex::encode([0x77; 32]))), true),
        (false, L1ExecutionKind::in_room(format!("small:{}", hex::encode([0x77; 32]))), false),
        (true, L1ExecutionKind::in_room(format!("{}:{}", mosaic::ROOM, hex::encode([0x77; 32]))), true),
        (true, L1ExecutionKind::in_room(format!("open:{}", hex::encode([0x77; 32]))), true),
        (true, L1ExecutionKind::in_room(format!("small:{}", hex::encode([0x77; 32]))), false),
    ];
    #[cfg(feature = "last-proof")]
    cases.push((true, L1ExecutionKind::in_room(format!("custody:{}", hex::encode([0x77; 32]))), true));
    for (custody, execution, takes) in cases {
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions { max_rounds: 1, ticket_bits: 0, tickets: 0, relays: Some(0), pool: false, custody, execution: execution.clone(), ..KeygenOptions::new(dir.path().join("net")) };
        let manifest = generate_cluster_configs(&o).unwrap().manifest;
        let mut env = Env::new(&manifest, None, dir.path()).unwrap();
        let of = |fees, vault| {
            let mut l = Ledger::default();
            (l.fees, l.vault) = (fees, vault);
            env.draws(&l)
        };
        let due = if takes { [0, DRAW_FROM, DRAW_FROM, 1 << 39, LIMIT - 1, 0, 0] } else { [0; 7] };
        assert_eq!(
            [
                (DRAW_FROM - 1, 1 << 40),
                (DRAW_FROM, DRAW_FROM),
                (DRAW_FROM, 1 << 40),
                (1 << 39, 1 << 40),
                (LIMIT - 1, LIMIT - 1),
                (DRAW_FROM, DRAW_FROM - 1),
                (LIMIT, LIMIT),
            ]
            .map(|(f, v)| of(f, v)),
            due,
            "custody: {custody}, {execution:?}",
        );

        // Exercise live `Draft::new` automatic draw, room fit, `opening_fees`, and liveness boundaries.
        let mut state = DeskState::genesis(&env, &manifest).unwrap();
        (state.ledger.fees, state.ledger.vault) = (DRAW_FROM, 1 << 40);
        let draft = Draft::new(&mut env, &state, &[]).unwrap();
        if takes {
            assert_eq!(draft.opening_fees, 0, "custody: {custody}, {execution:?}");
            assert_eq!(draft.w.batch.ledger().fees, 0);
            assert_eq!(draft.w.batch.exits(), &[Crossing::value(settler(), DRAW_FROM)]);
        } else {
            assert_eq!(draft.opening_fees, DRAW_FROM, "custody: {custody}, {execution:?}");
            assert_eq!(draft.w.batch.ledger().fees, DRAW_FROM);
            assert!(draft.w.batch.exits().is_empty());
        }
        for (bad_fees, bad_vault) in [(DRAW_FROM, DRAW_FROM - 1), (LIMIT, LIMIT)] {
            (state.ledger.fees, state.ledger.vault) = (bad_fees, bad_vault);
            let safe = Draft::new(&mut env, &state, &[]).unwrap();
            assert_eq!(safe.opening_fees, bad_fees);
            assert!(safe.w.batch.exits().is_empty());
        }
    }
}

/// What the tape says that a batch paid is what the batch paid, fees that it drew among it.
#[test]
fn a_draw_is_read_off_the_tape() {
    let mut l = Ledger::default();
    (l.fees, l.vault) = (900, 1_000);
    let mut b = Batch::new([1; 4], &l);
    b.tick();
    b.deposit([3; 4], 5).unwrap();
    b.draw(900).unwrap();
    assert!(!b.tokens([1; 4], 8, [2; 4], [9; 4], 6).unwrap());
    let tape = b.proving_tape();
    let (told, rest) = told_items(&tape.tape).unwrap();
    let exits = |l: &[Crossing]| l.iter().map(Exit::of).collect::<Vec<_>>();
    assert_eq!((told.exits, rest.len()), (exits(b.exits()), 0));
    assert_eq!(told_of(&tape.published()).unwrap().exits, exits(&[Crossing::value(settler(), 900), b.exits()[1]]));
}

#[test]
fn account_blocks_are_read_before_the_tape_is_published() {
    let mut b = Batch::new([1; 4], &Ledger::default());
    b.tick();
    let mut tape = b.proving_tape();
    let mut svm = BTreeMap::new();
    assert!(accounts_beside(&tape, &svm, &[]).unwrap().is_empty());
    assert_eq!(tape.published().len(), 224);
    let address = [5; 32];
    let account = Held { owner: [4; 32], data: vec![3, 2, 1], mark: 0 };
    b.arrive(key_of(&address), 55, [6; 4], account.digest()).unwrap();
    tape = b.proving_tape();
    let mut bytes = tape.published();
    let (items, rest) = told_items(&tape.tape).unwrap();
    assert!(rest.is_empty());
    assert_eq!(items.accounts, told_of(&bytes).unwrap().accounts);
    assert_eq!(items.accounts, [(key_of(&address), account.digest())]);
    assert_eq!(bytes.len(), 1440);
    assert!(told_of(&bytes[..8 * tape.tape.len()]).is_none());
    svm.insert(address, account.clone());
    let blocks = accounts_beside(&tape, &svm, &[]).unwrap();
    let gone = [(address, Held { mark: 1, ..account.clone() }), (address, account.clone())];
    assert_eq!(accounts_beside(&tape, &BTreeMap::new(), &gone).unwrap(), blocks);
    bytes.extend(blocks.as_flattened().iter().flat_map(|w| w.to_le_bytes()));
    tape.far.extend(blocks);
    assert_eq!(tape.published(), bytes);
    assert_eq!(accounts_of(&bytes).unwrap(), [(address, account)]);
    assert_eq!(flows_of(&bytes).unwrap(), (tape.deposits, vec![]));
    assert!(names_of(&bytes).unwrap().entries.is_empty());
}

#[test]
fn an_account_comes_down_is_changed_by_messages_and_leaves() {
    use panzk_zkvm::solana_squared::evidence::{BRIDGE_PROGRAM, Instruction, message, release_data};
    let dir = tempfile::tempdir().unwrap();
    let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
    let elf = std::fs::read(built).expect("scripts/emit-all panzk/crossing-counter-sbf");
    let programs = vec![crate::config::ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: hex::encode(elf) }];
    let options = KeygenOptions {
        max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net"))
    };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    // Key generation pins the evidence tree. A bare room still cannot admit
    // this program. Keep the local message transition exercise below.
    let code = crate::config::ledger_code(&m.execution, &m.profile, &programs).unwrap();
    assert_ne!(code, crate::config::ledger_code(&m.execution, &m.profile, &[]).unwrap());
    let bare = L1ExecutionKind::in_room(crate::cli::ROOM);
    assert_eq!(crate::config::ledger_code(&bare, &m.profile, &programs).unwrap_err(),
        "deployed programs require a pinned execution tree");
    let env = |n: u8| {
        let mut e = Env::local_steps(&m, &dir.path().join(n.to_string()));
        let chain = crate::config::deployed_chain(e.of.id, e.of.profile, &programs).unwrap().unwrap();
        e.of.solana = Some(chain.digest());
        e.inst = e.of.instance();
        e.world.chains.insert(chain.digest(), chain.clone());
        e.world.add_step(e.of);
        e.solana = Some(chain);
        e
    };
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let chain = member.solana.clone().unwrap();
    let mut t = Two::new(sequencer, member, state);
    let alice = SigningKey::from_bytes(&[0x61; 32]);
    let hers = alice.verifying_key().to_bytes();
    let counted = |n: u64| [&hers[..], &n.to_le_bytes()].concat();
    // Entry number `index`: an account of the program `owner` at the address `to`, whose shell has it back.
    let account = |index: u64, to: [u8; 32], owner: [u8; 32], data: Vec<u8>| {
        let what = marked(index, &owner, &data);
        let of = Deposit { asset: NATIVE, amount: HELD, to: solana_key(&to), kind: ACCOUNT, back: [0x5e; 32], what };
        Entry { of, brings: [&owner[..], &data].concat() }
    };
    let count = |n: u8| Instruction { program: COUNTERS, accounts: vec![(COUNTER, false, true), (hers, true, false)], data: vec![n] };
    let signed = |m: Vec<u8>, by: &SigningKey| MempoolAction::Message { signatures_hex: vec![hex::encode(by.sign(&m).to_bytes())], message_hex: hex::encode(m) };

    // The counter at 3; and another account at its address, which goes back as it came.
    let purse = Entry { of: Deposit::value(100_000, solana_key(&hers)), brings: vec![] };
    let five = message(&chain, 0, &hers, &[count(5)]);
    let a = t.take(vec![purse, account(1, COUNTER, COUNTERS, counted(3)), account(2, COUNTER, [9; 32], vec![1])], vec![
        signed(five.clone(), &alice),
        signed(five, &alice),
        signed(message(&chain, 1, &hers, &[count(1)]), &SigningKey::from_bytes(&[0x62; 32])),
    ], &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, false], "once, and by its holder: {:?}", a.results);
    assert_eq!(a.exits, [Exit::of(&Crossing::given_back(key_of(&[0x5e; 32]), HELD, 2))]);
    assert_eq!(t.state.svm, BTreeMap::from([(COUNTER, Held { owner: COUNTERS, data: counted(8), mark: 1 })]));
    // Its evidence is what a member reads from the network, and no proof is in it.
    let crossed = |a: &Assembled| -> Vec<Proof> {
        let read = |p: &Proof| {
            let mut w = BinWriter::new();
            crate::wire::write_claim_proof(&mut w, p).unwrap();
            let b = w.finish();
            println!("evidence on the network: {} bytes", b.len());
            let mut r = BinReader::new(&b);
            read_claim_proof(&mut r).filter(|_| r.is_empty()).unwrap()
        };
        a.proofs.iter().map(read).collect()
    };
    assert!(matches!(a.batch.claims(), [Claim::Stuck { kind: ACCOUNT, .. }, Claim::Evidence { .. }]));
    assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &crossed(&a)).unwrap().is_empty());

    // L1's queue orders a message, which its signer signed there; and one that the program refuses.
    let post = |m: Vec<u8>| Entry { of: Deposit { asset: NATIVE, amount: 50_000, to: solana_key(&hers), kind: CALL, back: hers, what: message_salt(&m) }, brings: m };
    let a = t.take(vec![post(message(&chain, 2, &hers, &[count(2)])), post(message(&chain, 3, &hers, &[count(0)]))], vec![], &[]);
    assert_eq!((a.exits.len(), &t.state.svm[&COUNTER].data), (1, &counted(10)), "the counter is made already, so the second goes back");
    assert_eq!(a.exits[0], Exit::of(&Crossing::given_back(key_of(&hers), 50_000, 4)));
    // That the second does not run is shown to a member, and what shows it shows nothing about the first.
    let [ran @ Claim::Evidence { .. }, Claim::Stuck { root, to, what, lamports, kind: CALL }] = a.batch.claims() else { panic!("{:?}", a.batch.claims()) };
    let proofs = crossed(&a);
    assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());
    let lie = Claim::Stuck { root: *root, to: *to, what: message_salt(&message(&chain, 2, &hers, &[count(2)])), lamports: *lamports, kind: CALL };
    assert!(stripped(&t.member.world, &t.member.of, &[ran.clone(), lie], &proofs).is_err());

    // It leaves with what it became, and its bytes are in the data that names it.
    let data = t.state.svm[&COUNTER].data.clone();
    let (signs, bump) = solana_address::Address::find_program_address(&[dsig_solana_wire::crossing::SIGNER_SEED], &solana_address::Address::new_from_array(COUNTERS));
    let none = (SYSTEM_PROGRAM_ID, false, false);
    let accounts = vec![(COUNTER, false, true), (signs.to_bytes(), false, false), (hers, true, true), none, (BRIDGE_PROGRAM, false, false), none, none, none, (BRIDGE_PROGRAM, false, false), (hers, true, true)];
    let leave = Instruction { program: COUNTERS, accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() };
    let home = marked(1, &COUNTERS, &data);
    let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true)], data: release_data(HELD, &home) };
    let a = t.batch(&[], vec![signed(message(&chain, 4, &hers, &[leave, release]), &alice)], &[]);
    assert_eq!(a.exits, [Exit { recipient: COUNTER, amount: HELD, kind: ACCOUNT, data: home }], "{:?}", a.results);
    assert_eq!(accounts_of(&a.data).unwrap(), [(COUNTER, Held { owner: COUNTERS, data, mark: 1 })]);
    assert!(t.state.svm.is_empty());

    // Other bytes than L1's chain has are no entry, and a state with other bytes than its ledger's does not read.
    let mut wrong = account(5, COUNTER, COUNTERS, counted(3));
    *wrong.brings.last_mut().unwrap() ^= 1;
    assert!(Draft::new(&mut t.member, &t.state, &[wrong]).is_err());
    t.take(vec![account(5, COUNTER, COUNTERS, counted(3))], vec![], &[]);

    // A message that makes a large account, at an address that came down for it, and then stops: that it does is shown with as much room.
    let place = [0xC3; 32];
    let large = Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(place, true, true)], data: [&8u32.to_le_bytes()[..], &100_000u64.to_le_bytes()].concat() };
    let more = Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(hers, true, true), (COUNTER, false, true)], data: [&2u32.to_le_bytes()[..], &(1u64 << 40).to_le_bytes()].concat() };
    let a = t.take(vec![account(6, place, SYSTEM_PROGRAM_ID, vec![]), post(message(&chain, 5, &hers, &[large, more]))], vec![], &[]);
    assert_eq!(a.exits, [Exit::of(&Crossing::given_back(key_of(&hers), 50_000, 7))]);
    let [Proof::Stuck(p)] = &a.proofs[..] else { panic!("what shows it") };
    assert!(p.accounts.len() > 100_000);
    assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &crossed(&a)).unwrap().is_empty());
    let mut other = t.state.clone();
    other.svm.get_mut(&COUNTER).unwrap().data[33] ^= 1;
    assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    other.svm.clear();
    assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
}

/// Somebody with shielded notes.
struct Trader {
    sk: [u8; 32],
    wallet: Wallet,
    nonce: u8,
    /// Of its last offer: the note, what the spend makes, the offer's last slot, and the seed of its proof.
    last: Option<(amm::Owned, [DrgPool5Note; 3], u64, [u8; 32])>,
    /// What the spend of its last offer is bound to.
    binding: Hash,
}

impl Trader {
    fn new(i: u8) -> Self {
        let sk = [0x20 + i; 32];
        Trader { sk, wallet: Wallet::from_seed(&[0x60 + i; 32], &pool5_pk_prf(&sk)), nonce: 0, last: None, binding: [0; 32] }
    }

    fn payee(&mut self) -> dsig_realcrypto::mlkem_diversified::Address {
        self.nonce += 1;
        self.wallet.address(&self.wallet.index(&[self.nonce; 8]))
    }

    /// The guardian root of its address with this owner root.
    fn guard_of(&self, owner: &Hash) -> Hash {
        (1..=self.nonce).map(|n| self.wallet.guardian_root(&self.wallet.index(&[n; 8]))).find(|g| amm::owner_of(&self.sk, g) == *owner).expect("an address of its own")
    }

    /// Its unspent notes of `asset`.
    fn notes(&self, t: &Two, asset: u64) -> Vec<amm::Owned> {
        let (usd, notes) = (t.member.pool.as_ref().unwrap().shielded.asset, t.state.notes.as_ref().unwrap());
        let mine = t.records.iter().flat_map(|r| {
            let of = NoteRecord {
                kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()),
                body: decode_hex_exact("", &r.body_hex).unwrap(),
                cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
            };
            match &r.sealed_hex {
                None => of.open(&self.wallet, &self.sk).into_iter().collect(),
                Some(s) => of.open_payout(&self.wallet, &self.sk, &hex::decode(s).unwrap(), [NATIVE, usd]),
            }
        });
        mine.filter(|o: &amm::Owned| o.note.asset_id == amm::note_asset(asset) && t.state.spent.iter().all(|s| Some(s.0) != notes.nullifier(o))).collect()
    }

    /// Confidential Hint-MLWE `FlowCurveOrder` (`0` plaintext `(sell, amount, least, owner, salt)` on the wire!):
    /// returns `(MempoolAction::FlowCurveOrder, Spend)` with default `FlowOrderCrowd::Private` (`K = 3` non-public).
    fn offer(&mut self, t: &Two, sell: bool, amount: u64, limit_tick: u64, until: u64) -> (MempoolAction, Spend) {
        self.offer_with(t, sell, amount, limit_tick, until, FlowOrderCrowd::Private)
    }

    /// Same as [`Self::offer`], binding an explicit owner-signed [`FlowOrderCrowd`] rule into `Spend::binding`.
    fn offer_with(&mut self, t: &Two, sell: bool, amount: u64, limit_tick: u64, until: u64, crowd: FlowOrderCrowd) -> (MempoolAction, Spend) {
        use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide};
        use panzk_zkvm::solana_squared::flow_keeper::FlowPayee;
        let usd = t.member.pool.as_ref().unwrap().shielded.asset;
        let gives = if sell { usd } else { NATIVE };
        let owned = *self.notes(t, gives).iter().find(|o| o.note.amount >= amount).expect("a note that has as much");
        let (to, back, m) = (self.payee(), self.payee(), self.nonce);
        let venue_id = address_of(&t.member.pool.as_ref().unwrap().pool);
        let key = t.member.pool.as_ref().unwrap().flow_key.as_ref().unwrap();
        let limit_tick = limit_tick.min(127) as u8;
        let side = if sell { FlowSide::Sell } else { FlowSide::Buy };
        let ladder = t.member.pool.as_ref().unwrap().ladder;
        let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
        let spec = FlowOrderSpec { side, lot_qty: amount / collateral_per_lot, limit_tick };
        // The record that finds the escrow's owner finds both of its notes: they have the salt of it.
        let (paid, mut payout_rec) = amm::pay_to(&to, gives, amount, &[m; 32]).unwrap();
        let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
        let cap = KeeperFillCap { venue_id, spec, collateral_per_lot, amount, owner: paid.owner_root, salt: [m ^ 0x33; 24], to: payee };
        let escrow = cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(usd));
        payout_rec.cm = escrow.commitment();
        let third = cap.third_output(&escrow, t.member.pool.as_ref().unwrap().shielded.on_l1()).unwrap();
        let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount - third.amount, &[m ^ 0x80; 32]).unwrap();
        let made = [escrow, change, third];
        let (ct, admission) = crate::demo_seed::admitted_order(t.member.pool.as_ref().unwrap(), key, &cap, t.member.profile()).unwrap();
        let notes = t.state.notes.as_ref().unwrap();
        let spend = notes.escrow(&owned, made, until, flow_order_digest(&ct, crowd), t.member.profile(), [m; 32]).unwrap().spend;
        assert_eq!(spend.made[0], escrow.commitment());
        assert_eq!(spend.made[1], change.commitment());
        self.last = Some((owned, made, until, [m; 32]));
        self.binding = flow_order_binding_with(&notes.scope(), &venue_id, until, &ct, crowd);
        let action = MempoolAction::FlowCurveOrder {
            venue_id_hex: hex::encode(venue_id),
            until,
            spend_wire_hex: hex::encode(spend.to_bytes()),
            flow_ciphertext_wire_hex: hex::encode(ct),
            flow_admit_hex: Some(admission),
            payout: wired(&payout_rec),
            change: Some(wired(&kept)),
            keeper_cap_hex: Some(hex::encode(cap.to_bytes())),
            admission_hex: None,
            crowd,
        };
        (action, spend)
    }

    /// Take the note of `x` back: all of it becomes a new note.
    fn renew(&mut self, t: &Two, owned: &amm::Owned) -> MempoolAction {
        let (to, m) = (self.payee(), self.nonce);
        let usd = t.member.pool.as_ref().unwrap().shielded.asset;
        let asset = if owned.note.asset_id == amm::note_asset(NATIVE) { NATIVE } else { usd };
        let (note, kept) = amm::pay_to(&to, asset, owned.note.amount, &[m; 32]).unwrap();
        let notes = t.state.notes.as_ref().unwrap();
        let made = notes.renew(owned, owned.note.amount, (note.owner_root, note.salt), (note.owner_root, [m; 24]), [0; 4], t.state.tip.slot + 1, t.member.profile(), [m; 32]);
        let amm::Op::Renew { spend, .. } = made.unwrap().leg.op else { panic!("a renewal") };
        MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), admission_hex: None }
    }
}

fn wired(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }
}

// These batches have no deposits or user exits. Any vault withdrawal
// pays out previously accrued fees and reduces the fee balance equally.
fn fees_collected(before: &DeskState, after: &DeskState) -> u64 {
    let drawn = before.ledger.vault.checked_sub(after.ledger.vault).unwrap();
    after.ledger.fees - (before.ledger.fees - drawn)
}

/// Every unit of a flow curve's clearing, from the record that everybody is shown ([`FlowFees`]). The escrows of `caps`, what the venue paid and the
/// reserve before are the notes that the rule makes of them at `clear`, what the venue was given and the reserve after, in both assets (Lean
/// `FlowReserve.bought_crossing_conserves`). The pool's account has what the notes' account gave, and gave what that was paid. The fee is what the
/// pool keeps beside its reserves and what the ledger collected, and nothing else was taken. Returns the record.
fn flow_audit(pool: &PoolEnv, before: &DeskState, after: &DeskState, clear: &FlowClear, caps: &[KeeperFillCap]) -> FlowFees {
    use panzk_zkvm::solana_squared::flow_curve::FlowSide;
    let held = |s: &DeskState| {
        let v = s.ledger.get(&pool.notes).unwrap().as_vk().unwrap().clone();
        [net(&v.port, NATIVE), net(&v.port, pool.shielded.asset)]
    };
    let cleared = after.cleared.clone().unwrap();
    let fc = cleared.flow_curve.clone().expect("a flow curve's clearing");
    let x = fc.fees.clone();
    let (money, goods) = (amm::note_asset(NATIVE), amm::note_asset(pool.shielded.asset));
    let (mut got, mut gave) = ([0i128; 2], [0i128; 2]);
    for c in caps {
        let m = c.mint(clear, &money, &goods).unwrap();
        got[0] += i128::from(m.money.amount);
        got[1] += i128::from(m.goods.amount);
        gave[usize::from(c.spec.side == FlowSide::Sell)] += i128::from(c.amount);
    }
    let moved = [0, 1].map(|i| held(after)[i] - held(before)[i]);
    let crossed = match x.crossed {
        [0, 0] => [0, 0],
        [_, 0] => [-i128::from(x.gave), i128::from(x.paid)],
        _ => [i128::from(x.paid), -i128::from(x.gave)],
    };
    let lots: u64 = caps.iter().filter(|c| c.spec.side == FlowSide::Buy).map(|c| c.spec.lot_qty).sum();
    assert_eq!(x.clearing_fee, lots * CLEARING_FEE);
    assert_eq!(fc.view()["clearingFee"], dec(x.clearing_fee));
    assert_eq!(moved, [crossed[0] - i128::from(x.clearing_fee), crossed[1]]);
    gave[0] += i128::from(x.clearing_fee);
    for cap in caps {
        let fee = cap.fee_note(&cap.escrow(&money, &goods)).unwrap();
        assert!(!after.leaves.iter().any(|cm| cm == &fee.commitment()));
    }
    let (pools, reserves) = ([before, after].map(|s| s.pool.unwrap()), [before, after].map(|s| s.notes.as_ref().unwrap().reserve()));
    for i in 0..2 {
        assert_eq!(gave[i] + moved[i] + i128::from(reserves[0][i]), got[i] + i128::from(reserves[1][i]), "asset {i}");
        assert_eq!(i128::from(x.reserve_gain[i]), i128::from(reserves[1][i]) - i128::from(reserves[0][i]), "asset {i}");
        assert_eq!(i128::from(pools[1].holds()[i]) - i128::from(pools[0].holds()[i]), if x.ladder || x.venue.is_some() { 0 } else { -crossed[i] }, "asset {i}");
    }
    assert_eq!((x.reserve, x.unclaimed), (reserves[1], 0));
    let taken = (pools[1].fees - pools[0].fees, pools[1].withheld - pools[0].withheld, fees_collected(before, after));
    assert_eq!((x.pool_fee, x.withheld, x.settler_fee), taken);
    let fee = x.pool_fee + x.settler_fee + x.venue_fee - x.venue_back;
    assert_eq!((fc.fee, cleared.fee), (fee, fee));
    // The record of what crossed is the one the web shows as traded with the pool.
    assert_eq!((cleared.sell, cleared.amount, cleared.paid), (x.crossed[1] != 0, x.gave, x.paid));
    x
}

/// A batch whose orders bought more than they sold crosses with a self-funding venue that sells the pool's asset out of its ladder, where that pays the orders more than
/// the pool (Lean `VenueFlowCrossing`). The fill is one trade of the venue's, in the batch's own transaction: the venue's account takes the lamports of whole lots and gives
/// the tokens, the orders' notes are the grains at the batch's price, the reserve keeps what the venue gave beyond that, the proposer has the lamports that no whole lot
/// took, and the fee is in the venue's books, for its shares and its two pots. A node that starts again and one that follows come to the same. A batch that says the venue
/// paid a token more is none.
#[test]
fn a_batchs_residual_crosses_with_a_self_funding_venue_and_its_fee_is_the_venues() {
    use crate::demo_seed::market_seed::{House, venue};
    use crate::markets::holding;
    use panzk_zkvm::solana_squared::autopoietic_venue::{AutopoieticVenue, Route};
    let dir = tempfile::tempdir().unwrap();
    let made = crate::cli::local_market_steps(&KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    }, false);
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let signer = load_ed25519_signing_key(made.keys_dir.join("house.key")).unwrap();
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let me = t.member.markets.clone().unwrap();
    assert_eq!(me.asset, pool.shielded.asset, "the venue's ladder sells what the flow curve trades");
    let first = m.genesis_markets.as_ref().unwrap().deposits().unwrap();
    t.batch(&[&first[..], &[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)]].concat(), vec![], &[]);
    let mut who: Vec<Trader> = (0..2).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

    // The house founds the venue: 64 shares of a ladder of three bins that begins in the second, and an endowment.
    let start = venue(&me).unwrap();
    let home = short(&start.key.home());
    for _ in 0..2 {
        let account = t.state.ledger.get(&holding(&me.house, 0)).unwrap().as_vk().unwrap().clone();
        let h = House { inst: t.member.inst, signer: &signer, account: &account, slot: t.state.ledger.slot + 1 };
        let opening = t.state.markets.as_ref().unwrap().venues.get(&home).map_or(&start, |l| &**l).clone();
        let a = t.batch(&[], vec![MempoolAction::Market { act: h.liquidity(opening).unwrap().unwrap() }], &[]);
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    }
    let open = |s: &DeskState| s.markets.as_ref().unwrap().venues[&home].before.clone();
    let key = start.key.clone();
    assert_eq!((open(&t.state).vault.depth(), open(&t.state).vault.fee_pot), (64, 0));
    let port = |s: &DeskState, of: &Root| {
        let v = s.ledger.get(of).unwrap().as_vk().unwrap().clone();
        [net(&v.port, NATIVE), net(&v.port, pool.shielded.asset)]
    };

    // The batch of orders a quarter above the pool's price: 80 grains bought of whoever sells them cheapest. The pool would give 412,827 tokens for the 1,840,320
    // lamports. The venue sells whole lots of 100,000 tokens at 120,000 lamports and its fee.
    let until = t.state.tip.slot + 3;
    let orders = [who[0].offer_with(&t, false, 3 * SOL, 80, until, FlowOrderCrowd::TradeNow), who[1].offer_with(&t, true, 300_000_000, 50, until, FlowOrderCrowd::TradeNow)];
    let before = t.state.clone();
    let slot = before.ledger.slot + 1;
    let ask = Ask { sell: false, amount: 1_840_320, least: 327_680 };
    let (at, fill) = markets::venue_for_flow_ask(before.markets.as_ref().unwrap(), &before.ledger, slot, pool.shielded.asset, &ask).unwrap();
    assert_eq!((at, fill.route.clone(), fill.paid), (home, Route::Ladder { delta_lots: 15 }, 1_500_000));
    // Fifteen lots cost 1,800,000 lamports, and the fee is two parts in a hundred of that and one lamport; of it as many lamports come back as slots went by, ten at the most.
    assert!(fill.paid > 412_827 && fill.gave <= ask.amount && fill.fee == 36_001 && fill.back <= 10);
    assert_eq!(fill.gave, 1_800_000 + fill.fee - fill.back);
    let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
    assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true))), "{:?}", a.results);
    a.tape.run().unwrap();
    let clear = FlowPaid::from_bytes(PublicPart::from_bytes(&a.script.public).unwrap().flow_paid_hex.as_ref().unwrap()).unwrap().clear;
    let x = flow_audit(&pool, &before, &t.state, &clear, &caps_of(&orders));
    assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid), ([80, 0], false, ask.amount, ask.least, fill.paid));
    assert_eq!((x.venue.as_deref(), x.venue_fee, x.venue_back, x.pool_fee), (Some(&hex::encode(address_of(&home))[..]), fill.fee, fill.back, 0));
    // The venue's account took what its whole lots cost with the fee, and gave the tokens; what was left of the grains' price is the proposer's.
    let moved = [0, 1].map(|i| port(&t.state, &home)[i] - port(&before, &home)[i]);
    assert_eq!(moved, [i128::from(fill.gave), -i128::from(fill.paid)]);
    assert_eq!(x.settler_fee, ask.amount - fill.gave + x.clearing_fee);
    // The reserve has what the venue gave beyond the batch's price, and the pool had no part in it.
    assert_eq!((x.reserve_gain, t.state.pool), ([0, (fill.paid - ask.least) as i64], before.pool));
    // The venue's books are those of the trade: the fee is its shares' and its two pots', less what came back.
    let (was, is) = (open(&before), open(&t.state));
    assert_eq!(is, fill.after);
    let pots = |v: &AutopoieticVenue| v.vault.fee_pot + v.gauge.kernel.bounty + v.gauge.keeper_pot;
    assert_eq!(pots(&is) - pots(&was) + fill.back, fill.fee);
    assert!(is.vault.fee_pot > was.vault.fee_pot && is.vault.cum_fee > was.vault.cum_fee);
    // And its account holds what its books say, in both assets.
    let says = is.holds(&key);
    assert_eq!(port(&t.state, &home), [net(&says, NATIVE), net(&says, pool.shielded.asset)]);

    // A node that follows the batch from its public part comes to the same venue and the same record. `Two::batch` has had a member make the batch without proving it, a
    // node make its state again from the script, and one start again from the state's bytes.
    let public = PublicPart::from_bytes(&a.script.public).unwrap();
    let mut another = env(3);
    another.pool.as_mut().unwrap().flow_key = t.member.pool.as_ref().unwrap().flow_key.clone();
    let followed = assemble(&mut another, &before, &public, &[], false).unwrap();
    assert_eq!((open(&followed.after), &followed.after.cleared), (fill.after.clone(), &t.state.cleared));
    // Whoever says that the venue gave a token more makes no batch.
    let mut paid = FlowPaid::from_bytes(public.flow_paid_hex.as_ref().unwrap()).unwrap();
    assert_eq!(paid.pool_paid, Some(fill.paid));
    paid.pool_paid = Some(fill.paid + 1);
    let other = PublicPart { flow_paid_hex: Some(paid.to_bytes().into()), ..public.clone() };
    let b = assemble(&mut another, &before, &other, &[], false).unwrap();
    assert!(b.results.iter().all(Result::is_err), "{:?}", b.results);
}

/// The proof that a custody vault settles by reads no private notes. An order of one that got into a batch would stop the vault at that batch, so it is refused before it is in any.
#[test]
fn a_custody_vault_takes_no_private_order() {
    use panzk_zkvm::solana_squared::flow_curve::FlowSide;
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        pool: true, custody: true, max_seqs: 8, max_rounds: 1, ticket_bits: 0, tickets: 0, relays: Some(0),
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (mut sequencer, member) = (env(1), env(2));
    assert!(member.claimless && member.proved);
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    // No note gets there either, so the rule is lifted until there is one to offer.
    let rule = |t: &mut Two, on: bool| (t.sequencer.claimless, t.member.claimless) = (on, on);
    rule(&mut t, false);
    t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
    let mut alice = Trader::new(0);
    let pay = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(alice.payee().0) };
    assert!(t.batch(&[], vec![pay], &[]).results[0].is_ok());
    let until = t.state.tip.slot + 3;
    let order = alice.offer(&t, false, 3 * pool.ladder.collateral(FlowSide::Buy, 63).unwrap(), 63, until).0;

    rule(&mut t, true);
    let notes = |s: &DeskState| (s.notes.as_ref().unwrap().commitment(), s.opened_notes.clone());
    let before = notes(&t.state);
    let mut d = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    assert_eq!(d.offer(&mut t.sequencer, order.clone().into()).err(), Some(NOTES_UNSHOWN.to_string()));
    assert!(d.swaps.is_empty());
    // Also a batch that somebody made with it in it: there it does nothing, for a member as for the sequencer.
    let refused = t.batch(&[], vec![order.clone()], &[]);
    assert_eq!(refused.results, [Err(NOTES_UNSHOWN.to_string())]);
    assert!(refused.proofs.is_empty());
    assert_eq!(notes(&t.state), before);

    // The order was good: without the rule it is taken.
    rule(&mut t, false);
    let mut d = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    d.offer(&mut t.sequencer, order.into()).unwrap();
    assert_eq!(d.swaps.len(), 1);
}

/// At tick 75 one grain on each of 456 buy lots leaves 200 grains beyond the
/// seller's 256. The first ladder bin beats the pool, but only off L1.
#[test]
fn dark_ladder_flow_is_paid_once_and_l1_uses_the_pool() {
    use panzk_zkvm::solana_squared::flow_curve::FlowSide;
    for on_l1 in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let made = crate::cli::local_market_steps(&KeygenOptions {
            execution: L1ExecutionKind::in_room(crate::cli::ROOM), max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
        }, on_l1);
        let m = &made.manifest;
        let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        let pool = t.member.pool.clone().unwrap();
        let me = t.member.markets.clone().unwrap();
        assert_eq!(pool.shielded.on_l1(), on_l1);
        t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
        let mut who = [Trader::new(0), Trader::new(1)];
        let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
        let before = t.state.clone();
        let until = before.tip.slot + 3;
        let orders = [
            who[0].offer_with(&t, false, 456 * pool.ladder.collateral(FlowSide::Buy, 75).unwrap(), 75, until, FlowOrderCrowd::TradeNow),
            who[1].offer_with(&t, true, pool.ladder.collateral(FlowSide::Sell, 50).unwrap(), 50, until, FlowOrderCrowd::TradeNow),
        ];
        let ask = Ask { sell: false, amount: 4_316_800, least: 819_200 };
        let pool_fill = fission::run(&pool.amm, &before.pool.unwrap(), &[ask]).unwrap().0;
        let (after, paid, surplus, _, _) = markets::clear_dark_ladder_for_flow_ask(&me, &before.markets.as_ref().unwrap().dark_ladder, ask).unwrap();
        assert!(paid > pool_fill.paid[0] && pool_fill.paid[0] >= ask.least && surplus > 0);
        // Two::batch also checks the wire proofs together with stripped -> Book::settle.
        let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
        assert_eq!(a.results.len(), 2);
        assert!(
            a.results.iter().all(|r| r.as_ref().is_ok_and(|r| if on_l1 { r["money"].is_string() } else { r["pendingSelfSettle"] == json!(true) })),
            "{:?}",
            a.results,
        );
        a.tape.run().unwrap();
        let x = &t.state.cleared.as_ref().unwrap().flow_curve.as_ref().unwrap().fees;
        assert_eq!((x.crossed, x.gave, x.owed, x.ladder, &x.venue), ([200, 0], ask.amount, ask.least, !on_l1, &None));
        let ladder = a.proofs.iter().position(|p| matches!(p, Proof::DarkLadder(_)));
        if on_l1 {
            assert!(ladder.is_none());
            assert_eq!(t.state.ledger.get(&me.dark_ladder), before.ledger.get(&me.dark_ladder));
            assert_eq!((t.state.pool, x.paid), (Some(pool_fill.after), pool_fill.paid[0]));
            let due = 456 * CLEARING_FEE;
            assert_eq!((x.clearing_fee, x.settler_fee, x.reserve, fees_collected(&before, &t.state)), (due, due, [0; 2], due));
            let public = PublicPart::from_bytes(&a.script.public).unwrap();
            let paid = FlowPaid::from_bytes(public.flow_paid_hex.as_ref().unwrap()).unwrap();
            assert_eq!(paid.runs.iter().map(|r| r.2).sum::<u64>(), due);
            let (money, goods) = (amm::note_asset(NATIVE), amm::note_asset(pool.shielded.asset));
            for cap in caps_of(&orders) {
                let cm = cap.fee_note(&cap.escrow(&money, &goods)).unwrap().commitment();
                assert!(!t.state.leaves.iter().any(|leaf| *leaf == cm));
            }
            let drawn = t.state.ledger.fees;
            assert!(drawn >= due && drawn >= DRAW_FROM);
            let before_draw = t.state.ledger.vault;
            let next = t.batch(&[], vec![], &[]);
            next.tape.run().unwrap();
            assert_eq!(next.batch.exits(), &[dsig_solana_wire::ledger_run::Crossing::value(
                panzk_zkvm::solana_squared::step::settler(), drawn,
            )]);
            assert_eq!((t.state.ledger.fees, t.state.ledger.vault), (0, before_draw - drawn));
            assert!(t.batch(&[], vec![], &[]).batch.exits().is_empty());
            continue;
        }
        let public = PublicPart::from_bytes(&a.script.public).unwrap();
        let clear = FlowPaid::from_bytes(public.flow_paid_hex.as_ref().unwrap()).unwrap().clear;
        let x = flow_audit(&pool, &before, &t.state, &clear, &caps_of(&orders));
        assert_eq!((x.paid, x.reserve_gain, x.pool_fee), (paid, [0, (paid - ask.least) as i64], 0));
        assert_eq!((x.clearing_fee, x.settler_fee), (456 * 5_000, 456 * 5_000 + surplus));
        assert_eq!(t.state.markets.as_ref().unwrap().dark_ladder, after);
        let port = |s: &DeskState| vk_account(&s.ledger, &me.dark_ladder).unwrap().port.clone();
        let moved = [NATIVE, pool.shielded.asset].map(|asset| net(&port(&t.state), asset) - net(&port(&before), asset));
        assert_eq!(moved, [i128::from(ask.amount - surplus), -i128::from(paid)]);
        assert_eq!(a.proofs.iter().filter(|p| matches!(p, Proof::DarkLadder(_))).count(), 1);

        // Real trade, wrong transaction: its evidence cannot pay this residual.
        let mut claims = a.batch.claims().to_vec();
        let Claim::Leg { tx, key, .. } = &mut claims[ladder.unwrap()] else { panic!("a ladder leg") };
        assert_eq!(*key, me.dark_ladder);
        tx[0] ^= 1;
        let err = t.member.with_tables(&public, |env| stripped(&env.world, &env.of, &claims, &a.proofs)).unwrap_err();
        assert!(err.contains("orders of a pool's proof"), "{err}");

        // Bearer proof of the same sweep in the same transaction: bearer_vk adds nothing to Book::traded.
        let mut bearer_claims = a.batch.claims().to_vec();
        let Claim::Leg { key, vk, .. } = &mut bearer_claims[ladder.unwrap()] else { panic!("a ladder leg") };
        *key = short(&me.dark_ladder_key.bearer_home(true));
        *vk = short(&me.dark_ladder_key.bearer_vk());
        let err = t.member.with_tables(&public, |env| stripped(&env.world, &env.of, &bearer_claims, &a.proofs)).unwrap_err();
        assert!(err.contains("orders of a pool's proof"), "{err}");

        // Replay the same payment with a different ladder number or asset.
        // Neither key may quote the real ladder's better fill.
        for wrong_asset in [false, true] {
            let mut other = me.clone();
            if wrong_asset { other.dark_ladder_key.asset += 1 } else { other.dark_ladder_key.number += 1 }
            t.member.markets = Some(other);
            let b = assemble(&mut t.member, &before, &public, &[], false).unwrap();
            assert_eq!(b.results.len(), 2);
            assert!(
                b.results.iter().all(|r| r.as_ref().is_err_and(|e| e.contains("a clearing that is not what the sums and the venue make it"))),
                "{:?}",
                b.results,
            );
            for k in [pool.notes, pool.pool, me.dark_ladder] {
                assert_eq!(b.after.ledger.get(&k), before.ledger.get(&k));
            }
            assert_eq!(fees_collected(&before, &b.after), 0);
            assert_eq!(b.after.notes.as_ref().unwrap().reserve(), before.notes.as_ref().unwrap().reserve());
            assert_eq!(b.after.markets.as_ref().unwrap().dark_ladder, before.markets.as_ref().unwrap().dark_ladder);
        }
        t.member.markets = Some(me);
        let settle = settlements(&t, &orders, &clear);
        assert!(t.batch(&[], settle, &[]).results.iter().all(Result::is_ok));
        assert!(t.state.notes.as_ref().unwrap().pending().is_empty());
    }
}

/// The keepers' openings of orders made by [`Trader::offer`].
fn caps_of(orders: &[(MempoolAction, Spend)]) -> Vec<KeeperFillCap> {
    let cap = |a: &MempoolAction| {
        let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(c), .. } = a else { unreachable!() };
        KeeperFillCap::from_bytes(&hex::decode(c).unwrap()).unwrap()
    };
    orders.iter().map(|o| cap(&o.0)).collect()
}

/// Each owner of `orders`, which cleared at `clear` and wait, settles its own: the actions, in their order.
fn settlements(t: &Two, orders: &[(MempoolAction, Spend)], clear: &FlowClear) -> Vec<MempoolAction> {
    let pool = t.member.pool.as_ref().unwrap();
    let terms = SelfTerms { venue: address_of(&pool.pool), money: amm::note_asset(NATIVE), goods: amm::note_asset(pool.shielded.asset), clear: *clear };
    let bound = flow_self_settle_binding(&t.state.notes.as_ref().unwrap().scope());
    let settle = |((action, spend), cap): (&(MempoolAction, Spend), KeeperFillCap)| {
        let MempoolAction::FlowCurveOrder { payout, .. } = action else { unreachable!() };
        let (made, amounts, proof) = panzk_zkvm::solana_squared::flow_settle::prove_self_settle(&terms, &cap, &bound, t.member.profile(), [0x91; 32]).unwrap();
        assert_eq!(made[0], spend.made[0]);
        let of = |i: usize| ShieldedRecordWire { commitment_hex: hex::encode(made[i + 1]), sealed_hex: Some(hex::encode(amounts[i])), ..payout.clone() };
        MempoolAction::FlowSelfSettle { escrow_cm_hex: hex::encode(made[0]), money_record: of(0), goods_record: of(1), proof_hex: hex::encode(proof.to_bytes()) }
    };
    orders.iter().zip(caps_of(orders)).map(settle).collect()
}

/// A batch at the pool's own price, whose odd grain the pool pays a little under that price because it takes a fee. Nobody is paid while the venue's
/// reserve is empty, as it was before there was one. Once a crossing away from the pool's price has left the reserve something, a batch of the same
/// orders is paid: the reserve gives the nineteen tokens that are missing, the pool has its fee of 55 lamports, and every unit is where the record says.
#[test]
fn a_batch_at_the_pools_own_price_is_paid_from_the_venues_reserve() {
    use panzk_zkvm::solana_squared::flow_curve::FlowSide;
    let dir = tempfile::tempdir().unwrap();
    let made = crate::cli::local_market_steps(&KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    }, false);
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let venue_id = address_of(&pool.pool);
    t.batch(&[(pool.faucet, 1 << 44), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
    let mut who: Vec<Trader> = (0..6).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

    // Tick 63 of the pool's ladder is the pool's own price to a sixth of a hundredth, and the pool's fee is three tenths of one.
    let (lot_money, lot_goods) = (pool.ladder.collateral(FlowSide::Buy, 63).unwrap(), pool.ladder.collateral(FlowSide::Sell, 63).unwrap());
    assert_eq!((pool.ladder.price(63), pool.amm.terms.fee.parts, lot_money, lot_goods), (Some(18_176), 30, 4_653_056, 1_048_576));
    let clear_of = |a: &Assembled| {
        let public = PublicPart::from_bytes(&a.script.public).unwrap();
        FlowPaid::from_bytes(public.flow_paid_hex.as_ref().unwrap()).unwrap().clear
    };
    let paid_all = |a: &Assembled| a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true)));
    let held = |s: &DeskState| s.ledger.get(&pool.notes).unwrap().as_vk().unwrap().port.clone();

    let spot = Pool { lamports: lot_money, tokens: lot_goods, ..t.state.pool.unwrap() };
    let quote = pool.quote_flow(&spot, false, 3 * (lot_money + 5_000)).unwrap();
    assert_eq!((quote["lots"].clone(), quote["fee"].clone(), quote["pays"].clone()), (dec(3), dec(15_000), dec(3 * lot_goods)));
    assert_eq!(pool.quote_flow(&spot, true, 2 * lot_goods).unwrap()["fee"], dec(0));
    assert!(pool.quote_flow(&spot, false, lot_money + 4_999).is_err());
    assert!(pool.quote_flow(&spot, true, lot_goods + 1).is_err());
    let mut l1 = pool.clone();
    l1.shielded.out.as_mut().unwrap().legs = true;
    assert_eq!(l1.quote_flow(&spot, false, lot_money + 5_000).unwrap()["fee"], dec(5_000));

    // 1. Three lots bought and two sold at the tick: 510 or 513 grains for 512, so two grains are sold to the pool or one is bought of it. The pool pays
    // 36,298 lamports where 36,352 are owed, or 4,077 tokens where 4,096 are. Nobody is paid, and nothing has moved.
    let until = t.state.tip.slot + 3;
    let orders = [who[0].offer_with(&t, false, 3 * lot_money, 63, until, FlowOrderCrowd::TradeNow), who[1].offer_with(&t, true, 2 * lot_goods, 63, until, FlowOrderCrowd::TradeNow)];
    let before = t.state.clone();
    let mut unpaid = orders[0].0.clone();
    if let MempoolAction::FlowCurveOrder { spend_wire_hex, .. } = &mut unpaid {
        let mut spend = orders[0].1.clone();
        spend.made[2][0] ^= 1;
        *spend_wire_hex = hex::encode(spend.to_bytes());
    }
    let mut draft = Draft::new(&mut t.sequencer, &before, &[]).unwrap();
    assert!(draft.offer(&mut t.sequencer, unpaid.clone().into()).unwrap_err().contains("fee commitment"));
    let other = PublicPart { items: vec![unpaid.into(), orders[1].0.clone().into()], flow_items: vec![0, 1], ..PublicPart::default() };
    assert!(sum_of(&t.member, &other).unwrap_err().contains("fee commitment"));
    let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
    assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["met"] == json!(false) && r["waits"] == json!(false))), "{:?}", a.results);
    let (_, idle) = Idle::read(&a.script.public).unwrap();
    assert_eq!(idle.orders.values().map(|r| r.at).collect::<Vec<_>>(), [Some(0), Some(1)]);
    let locked = PublicPart::from_bytes(&a.signed_inputs().unwrap()).unwrap();
    let settlement = a.settlement_public().unwrap();
    assert_eq!((settlement.slot, settlement.rotation, settlement.deposits, settlement.open_tickets),
               (locked.slot, locked.rotation, locked.deposits, locked.open_tickets));
    assert_eq!(locked.flow_items, [0, 1]);
    assert!(settlement.flow_items.is_empty());
    assert!(a.script.public.len() * 5 < a.signed_inputs().unwrap().len());
    assert!(t.state.cleared.is_none() && t.state.pool == before.pool && held(&t.state) == held(&before));
    assert_eq!(before.ledger.fees, t.state.ledger.fees, "an unspent order pays nothing");
    assert_eq!(t.state.notes.as_ref().unwrap().reserve(), [0, 0]);
    let plain = t.state.to_bytes();
    assert_eq!(DeskState::from_bytes(&t.member, &plain).unwrap().notes.as_ref().unwrap().reserve(), [0, 0]);
    // The sum was opened, so their notes are in no other, also for a node that starts again.
    let notes: BTreeSet<[Hash; 2]> = orders.iter().map(|o| o.1.nullifiers).collect();
    assert_eq!((&t.state.opened_notes, &DeskState::from_bytes(&t.member, &plain).unwrap().opened_notes), (&notes, &notes));

    // 2. A batch a quarter above the pool's price buys 80 grains of the pool, which pays 412,827 tokens where the orders are owed 327,680.
    let until = t.state.tip.slot + 3;
    let orders = [who[2].offer_with(&t, false, 3 * SOL, 80, until, FlowOrderCrowd::TradeNow), who[3].offer_with(&t, true, 300_000_000, 50, until, FlowOrderCrowd::TradeNow)];
    let before = t.state.clone();
    let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
    assert!(paid_all(&a), "{:?}", a.results);
    let x = flow_audit(&pool, &before, &t.state, &clear_of(&a), &caps_of(&orders));
    assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid, x.pool_fee), ([80, 0], false, 1_840_320, 327_680, 412_827, 5_521));
    assert_eq!((x.reserve_gain, x.reserve), ([0, 85_147], [0, 85_147]));

    // 3. Now the same trader is on both sides. Of the two clearings the reserve can help the one that buys a grain: it has tokens and no lamports.
    let until = t.state.tip.slot + 3;
    let orders = [who[4].offer_with(&t, false, 3 * lot_money, 63, until, FlowOrderCrowd::TradeNow), who[4].offer_with(&t, true, 2 * lot_goods, 63, until, FlowOrderCrowd::TradeNow)];
    let before = t.state.clone();
    let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
    assert!(paid_all(&a), "{:?}", a.results);
    let clear = clear_of(&a);
    assert_eq!((clear.tick, clear.k_buy, clear.k_sell), (63, 171, 256));
    let x = flow_audit(&pool, &before, &t.state, &clear, &caps_of(&orders));
    assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid, x.pool_fee), ([1, 0], false, 18_176, 4_096, 4_077, 55));
    assert_eq!((x.reserve_gain, x.reserve), ([0, -19], [0, 85_128]));
    assert_eq!((x.clearing_fee, x.settler_fee, t.state.cleared.as_ref().unwrap().fee), (15_000, 15_000, 15_055));
    assert!(19 * pool.ladder.price(127).unwrap() < x.clearing_fee * clear.size);
    assert_eq!(quote["fee"], dec(x.clearing_fee));
    assert_eq!(fees_collected(&before, &t.state), 15_000);

    // The reserve is in the account's state: a node that restarts has it, and one that follows the batch from its public part comes to the same account
    // and the same record.
    let again = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!((again.notes.as_ref().unwrap().reserve(), again.notes.as_ref().unwrap().commitment()), ([0, 85_128], t.state.notes.as_ref().unwrap().commitment()));
    let public = PublicPart::from_bytes(&a.script.public).unwrap();
    let mut another = env(3);
    another.pool.as_mut().unwrap().flow_key = t.member.pool.as_ref().unwrap().flow_key.clone();
    let followed = assemble(&mut another, &before, &public, &[], false).unwrap();
    assert_eq!(followed.after.notes.as_ref().unwrap().commitment(), t.state.notes.as_ref().unwrap().commitment());
    assert_eq!(followed.after.cleared, t.state.cleared);
    // Whoever says that the pool paid the batch's price, and so that the reserve gave nothing, makes no batch.
    let mut paid = FlowPaid::from_bytes(public.flow_paid_hex.as_ref().unwrap()).unwrap();
    assert_eq!(paid.pool_paid, Some(4_077));
    paid.pool_paid = Some(4_096);
    let other = PublicPart { flow_paid_hex: Some(paid.to_bytes().into()), ..public.clone() };
    let b = assemble(&mut another, &before, &other, &[], false).unwrap();
    assert!(b.results.iter().all(Result::is_err), "{:?}", b.results);

    // A completely internal trade has no odd grain, but still pays the ledger.
    let until = t.state.tip.slot + 3;
    let orders = [who[5].offer_with(&t, false, lot_money, 63, until, FlowOrderCrowd::TradeNow), who[5].offer_with(&t, true, lot_goods, 63, until, FlowOrderCrowd::TradeNow)];
    let before = t.state.clone();
    let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
    assert!(paid_all(&a), "{:?}", a.results);
    let x = flow_audit(&pool, &before, &t.state, &clear_of(&a), &caps_of(&orders));
    assert_eq!((x.crossed, x.reserve_gain, x.settler_fee, x.pool_fee), ([0, 0], [0, 0], 5_000, 0));
    assert_eq!(before.pool, t.state.pool);
}

/// The proof network pays out in the clearing batch. Exercise deferred collection locally.
fn owner_collection_network(dir: &std::path::Path) -> crate::cli::GeneratedCluster {
    crate::cli::local_market_steps(&KeygenOptions {
        max_seqs: 1, max_rounds: 1, ticket_bits: 0,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.join("net"))
    }, false)
}

/// The last of the public network's members is dropped from a slab by the signed words of members with more than two thirds of the stake that it did not answer them, and by nothing less: not by its own
/// word, nor by words of another ticket, of another seat, of another network, or that somebody else signed. A reduced set still needs a safe opening plan.
#[test]
fn a_seat_is_dropped_by_the_words_of_a_quorum_and_by_nothing_less() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 4, max_rounds: 1, ticket_bits: 0, producers: vec![30, 25, 20, 15, 10], ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let env = Env::new(&made.manifest, None, &dir.path().join("env")).unwrap();
    let s = DeskState::genesis(&env, &made.manifest).unwrap().seats;
    let keys: Vec<SigningKey> = (0..5).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let (word, epoch) = ((tickets::SLAB, 7, 4), env.roster.epoch);
    let says = |by: usize, of: (u32, u32, u32), instance: &[u8; 32]| HexBytes::from(keys[by].sign(&tickets::silent_word(instance, epoch, (of.0, of.1), of.2)).to_bytes().as_slice());
    let of = |who: &[usize], w| who.iter().map(|i| (*i as u32, says(*i, w, &env.instance))).collect::<Vec<_>>();
    let drops = |by: &[(u32, HexBytes)]| s.drops(&env, 0, word, by);
    assert!(drops(&of(&[0, 1, 2], word)) && drops(&of(&[0, 1, 3], word)) && drops(&of(&[0, 1, 2, 3], word)));
    // 65, and 60 of 100.
    assert!(!drops(&of(&[0, 2, 3], word)) && !drops(&of(&[1, 2, 3], word)) && !drops(&[]));
    assert!(!drops(&of(&[0, 1, 4], word)), "a seat's word of itself");
    assert!(!drops(&of(&[0, 1, 2], (tickets::SLAB, 8, 4))) && !drops(&of(&[0, 1, 2], (tickets::SLAB, 7, 3))));
    let two = of(&[0, 1], word);
    let and = |x: (u32, HexBytes)| [two.clone(), vec![x]].concat();
    assert!(!drops(&and((2, says(2, word, &[9; 32])))) && !drops(&and((2, says(3, word, &env.instance)))) && !drops(&and(two[1].clone())));
    // Hex case belongs to the lock. Whitespace must still invalidate a signature.
    let signed = hex::encode_upper(&says(2, word, &env.instance)[..]);
    let read = |s| serde_json::from_value(serde_json::Value::String(s)).unwrap();
    assert!(drops(&and((2, read(signed.clone())))));
    assert!(!drops(&and((2, read(format!(" {signed} "))))));
    // The one with 15: a reduced stake plan (2 of {30, 25, 20}) stays openable by every quorum and shut against any third; a non-quorum cannot drop it.
    let fourth = (tickets::SLAB, 7, 3);
    assert!(s.drops(&env, 0, fourth, &of(&[0, 1, 2, 4], fourth)));
    assert!(!s.drops(&env, 0, fourth, &of(&[0, 1, 4], fourth)));
}

/// **Nobody is read by the difference of two sums.** Alice and Bob trade at the pool's own price, their sum is opened and nobody is paid. Both offer the same note again, unchanged, and Carol comes in.
/// With all three in the next sum everybody has Carol's order from the two public ones: her side, her price and how many lots. It is computed here from the public parts alone, and what the ledger does is
/// that no such batch is made: whoever offers a note of an opened sum again is told to make a new one of it first, and then trades as anybody.
#[test]
fn an_order_offered_again_unchanged_reads_nobody_elses() {
    use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
    use panzk_zkvm::solana_squared::flow_curve::FlowSide;
    let dir = tempfile::tempdir().unwrap();
    let made = owner_collection_network(dir.path());
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
    let mut who: Vec<Trader> = (0..5).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
    let lot = [FlowSide::Buy, FlowSide::Sell].map(|s| pool.ladder.collateral(s, 63).unwrap());
    let until = t.state.tip.slot + 3;
    let first = [who[0].offer_with(&t, false, 3 * lot[0], 63, until, FlowOrderCrowd::TradeNow), who[1].offer_with(&t, true, 2 * lot[1], 63, until, FlowOrderCrowd::TradeNow)];
    let a = t.batch(&[], first.iter().map(|o| o.0.clone()).collect(), &[]);
    assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["met"] == json!(false) && r["again"] == json!(crate::inputs::IN_A_SUM))), "{:?}", a.results);

    // What anybody has of a batch, who has no key and no order in it: its sum at each price, by the orders and the members' shares that its public part has.
    let shows = |t: &Two, seq: u64, orders: &[MempoolAction]| {
        let mut p = PublicPart { items: orders.iter().cloned().map(Into::into).collect(), flow_items: (0..orders.len() as u32).collect(), ..PublicPart::default() };
        let sum = sum_of(&t.member, &p).unwrap().unwrap().0;
        p.flow_shares_hex = t.seats[1..].iter().map(|s| s.partial_decrypt(&sum, seq).unwrap().to_bytes().into()).collect();
        let opened = t.member.opened_flow(&p).expect("a quorum's shares open it");
        let demand = opened.demand_opt().expect("legacy full-curve mode carries demand curve");
        assert_eq!(
            opened.canonical_digest(),
            dsig_field::keccak::digest50_framed(b"solana-squared.opened-sum/v1", &[&demand.to_bytes(), opened.notes().as_flattened()]),
            "legacy v1 canonical_digest must match digest50_framed byte-for-byte"
        );
        demand.clone()
    };
    let before = t.state.clone();
    let until = t.state.tip.slot + 3;
    let again = [who[0].offer(&t, false, 3 * lot[0], 63, until), who[1].offer(&t, true, 2 * lot[1], 63, until)];
    // The second of the two is of no note, where an order spends one, and new each time.
    let nullifiers = |o: &[(MempoolAction, Spend)]| o.iter().map(|o| o.1.nullifiers[0]).collect::<Vec<_>>();
    assert_eq!(nullifiers(&again), nullifiers(&first), "offered again unchanged, the note is the same");
    assert_ne!(intent_of(&again[0].0), intent_of(&first[0].0), "and the order is another");
    let carol = who[2].offer(&t, false, 5 * pool.ladder.collateral(FlowSide::Buy, 70).unwrap(), 70, until);
    let all: Vec<MempoolAction> = [&again[0], &again[1], &carol].iter().map(|o| o.0.clone()).collect();
    let b = t.batch(&[], all.clone(), &[]);
    let public = PublicPart::from_bytes(&b.signed_inputs().unwrap()).unwrap();
    if public.flow_items == [0, 1, 2] {
        let [one, two] = [shows(&t, before.seq - 1, &first.each_ref().map(|o| o.0.clone())), shows(&t, before.seq, &all)];
        let more = |a: &[u64], b: &[u64]| a.iter().zip(b).map(|(a, b)| a - b).collect::<Vec<_>>();
        let (buys, sells) = (more(&two.buy_demand_by_tick, &one.buy_demand_by_tick), more(&two.sell_supply_by_tick, &one.sell_supply_by_tick));
        let tick = buys.iter().rposition(|n| *n != 0).unwrap();
        assert!(sells.iter().all(|n| *n == 0));
        panic!("everybody reads Carol's order in two public sums: she buys {} lots at tick {tick} or below", buys[tick]);
    }
    assert!(public.flow_items.is_empty());
    let told: Vec<_> = b.results.iter().map(|r| r.as_ref().err().map(String::as_str)).collect();
    assert_eq!(told[..2], [Some(crate::inputs::IN_A_SUM); 2], "{:?}", b.results);
    assert_eq!(b.results[2].as_ref().unwrap()["waits"], json!(true), "hers waits for somebody new");
    // A batch that somebody else makes with them has them waiting for nobody either.
    let other = PublicPart { flow_items: vec![0, 1, 2], ..public };
    let run = assemble(&mut t.member, &before, &other, &[], false).unwrap();
    assert!(run.results[..2].iter().all(Result::is_err));

    // They take their notes back, and what they offer then is nobody's of the first sum as far as anybody can see. The old ones are forgotten, for they are spent.
    let shown = json!({ "openedNotes": t.state.opened_notes.iter().flatten().map(hex::encode).collect::<Vec<_>>() });
    let (scope, mut tree) = (t.state.notes.as_ref().unwrap().scope(), SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap());
    t.state.leaves.iter().for_each(|l| drop(tree.insert(*l).unwrap()));
    let back: Vec<MempoolAction> = (0..2).map(|i| {
        let (owned, to) = (who[i].last.unwrap().0, who[i].payee());
        let at = t.state.leaves.iter().position(|l| *l == owned.note.commitment()).unwrap() as u32;
        assert!(crate::flow_claim::was_in_a_sum(&shown, &scope, &owned, at));
        let asset = [NATIVE, pool.shielded.asset][i];
        let (spending, kept) = crate::flow_claim::renewal(&scope, (&owned, at), asset, &tree, &to).unwrap();
        let spend = spending.prove_for(t.member.profile(), [7 + i as u8; 32], pool.shielded.on_l1()).unwrap();
        MempoolAction::ShieldedRenew { spend_wire_hex: hex::encode(spend.to_bytes()), kept: wired(&kept), admission_hex: None }
    }).collect();
    assert!(t.batch(&[], back, &[]).results.iter().all(Result::is_ok));
    assert!(t.state.opened_notes.is_empty());
    let until = t.state.tip.slot + 3;
    let alice_new = who[0].offer(&t, false, 3 * lot[0], 70, until);
    let anew = who[1].offer(&t, true, 2 * lot[1], 50, until);
    assert!(first.iter().all(|o| o.1.nullifiers.iter().all(|n| !anew.1.nullifiers.contains(n))));
    let c = t.batch(&[], vec![alice_new.0, anew.0, carol.0], &[]);
    assert!(c.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true))), "Carol waited, and is met: {:?}", c.results);
}

/// Confidential Hint-MLWE `FlowCurveOrder`s sum homomorphically across buyers and sellers,
/// opening ONLY to [`AggregateExcessDemand`] via `> 2/3` `4 kB` [`FlowBatchShare`]s (`0` individual
/// orders ever decrypted and `0` plaintext `(sell, amount, least)` on the wire!), while unsealed
/// resting orders stay unspent in the window and can be cancelled by owner renewal.
#[test]
fn compact_commitment_uses_recorded_actions_without_reparsing() {
    use dsig_solana_wire::bridge_vault::{Header, HEADER_BYTES};
    let header = Header::from_bytes(&[0; HEADER_BYTES]);
    let mut idle = Idle::default();
    idle.orders.insert(1, IdleOrder { at: None, charge: 0, checks: 0, named: None, intent: None, opened: false });
    let item = |s: &str| MempoolAction::Name { tx_hex: s.into() }.into();
    for summed in [vec![], vec![1]] {
        let p = PublicPart {
            items: vec![item("01"), item("02"), item("03")], flow_items: summed, tickets_without: Some((2, 13, 4)),
            flow_shares_hex: vec![vec![0x04].into()], flow_paid_hex: Some(vec![0x05].into()), opened_ggm_hex: vec![vec![0x06].into()],
            ..Default::default()
        };
        let flow = [7; 50];
        let (public, _) = idle.script(&p, Some(&flow)).unwrap();
        let (receipts, actions) = script_parts(&public);
        assert!(!receipts.is_empty());
        let mut expected = p.clone();
        expected.items.remove(1);
        if !p.flow_items.is_empty() {
            expected.flow_items.clear();
            expected.flow_shares_hex.clear();
            expected.flow_paid_hex = None;
        }
        assert_eq!(actions, expected.to_bytes());
        let (rebuilt, positions) = Idle::read(&public).unwrap();
        let script = Script { public, opened: vec![], checks: vec![], epoch_openings: vec![] };
        let digest = script.follows(&[0; 50], &header, Some(&flow));
        let reads = PUBLIC_READS.get();
        for view in [idle.replay(&p), positions.replay(&rebuilt)] {
            assert_eq!(script.follows_public(&[0; 50], &header, Some(&flow), Some(view)), digest);
        }
        assert_eq!(PUBLIC_READS.get(), reads);
    }
}

#[test]
fn compact_flow_script_keeps_epoch_opening_positions_and_original_seal() {
    let action = MempoolAction::FlowCurveOrder {
        venue_id_hex: String::new(), until: 1, spend_wire_hex: "fa".repeat(1 << 20),
        flow_ciphertext_wire_hex: "01".into(), flow_admit_hex: Some("cd".repeat(1 << 20)),
        payout: ShieldedRecordWire { commitment_hex: String::new(), leaf_index: 0, ciphertext_hex: String::new(), body_hex: String::new(), sealed_hex: None },
        change: None, keeper_cap_hex: None, admission_hex: None, crowd: FlowOrderCrowd::Private,
    };
    let kept = MempoolAction::CreateAccount { vk: [1; 4], commitment: [2; 4], number: 3, signer_pubkey_hex: None };
    let mut part = PublicPart {
        items: vec![action.into(), kept.into()], deposits: vec![vec![1].into()], step_keys: vec![vec![2].into()],
        tickets_without: Some((2, 5, 1)), open_tickets: vec![3], opened_ggm_hex: vec![vec![0x04].into()], ..Default::default()
    };
    let mut idle = Idle::default();
    idle.orders.insert(0, IdleOrder { at: None, charge: 0, checks: 0, named: None, intent: None, opened: false });
    let (public, inputs) = idle.script(&part, None).unwrap();
    assert_eq!(inputs.unwrap(), part.inputs());
    part.items.remove(0);
    assert_eq!(script_parts(&public).1, part.to_bytes());
    let mut script = Script { public, opened: vec![], checks: vec![], epoch_openings: vec![Some(vec![1, 2])] };
    let b = script.to_bytes();
    assert!(b.len() < 1024);
    assert_eq!(Script::from_bytes(&b).unwrap().to_bytes(), b);
    script.epoch_openings.push(None);
    assert!(Script::from_bytes(&script.to_bytes()).is_none());
}

#[test]
fn private_offers_cross_and_only_the_rest_meets_the_pool() {
    let dir = tempfile::tempdir().unwrap();
    let made = owner_collection_network(dir.path());
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let venue_id = address_of(&pool.pool);
    t.batch(&[(pool.faucet, 1 << 44), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
    let mut who: Vec<Trader> = (0..5).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

    // Buyers at 80 and at 70, a buyer at 20 whom no price serves, and sellers at 50 and at 60.
    let gives: [(bool, u64, u64); 5] = [(false, 3 * SOL, 80), (false, 4 * SOL, 70), (false, SOL, 20), (true, 300_000_000, 50), (true, 200_000_000, 60)];
    let until = t.state.tip.slot + 3;
    let mut orders: Vec<(MempoolAction, Spend)> = gives.iter().zip(&mut who).map(|(&(sell, amt, tick), w)| w.offer(&t, sell, amt, tick, until)).collect();
    let caps: Vec<KeeperFillCap> = orders
        .iter()
        .map(|(a, _)| {
            let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(c), .. } = a else { unreachable!() };
            KeeperFillCap::from_bytes(&hex::decode(c).unwrap()).unwrap()
        })
        .collect();
    let actions: Vec<MempoolAction> = orders.iter_mut().map(|o| o.0.clone()).collect();

    assert_eq!((intent_of(&orders[0].0), spends(&orders[0].0)), (Some(orders[0].1.made[0]), Some(orders[0].1.nullifiers)));
    let held = |t: &Two| {
        let v = t.state.ledger.get(&pool.notes).unwrap().as_vk().unwrap().clone();
        [net(&v.port, NATIVE), net(&v.port, pool.shielded.asset)]
    };
    let (before, leaves, pre_flow) = (held(&t), t.state.leaves.len(), t.state.clone());
    let a = t.batch(&[], actions.clone(), &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    let public = PublicPart::from_bytes(&a.script.public).unwrap();
    // Nothing public has an order, or the salt by which an owner knows its notes.
    let text = serde_json::to_string(&public).unwrap();
    assert!(caps.iter().all(|c| !text.contains(&hex::encode(c.to_bytes())) && !text.contains(&hex::encode(c.to.salt))));
    let paid = FlowPaid::from_bytes(public.flow_paid_hex.as_ref().unwrap()).unwrap();
    let fc = t.state.cleared.clone().unwrap().flow_curve.expect("the sums of the batch");
    assert_eq!((fc.order_count, fc.clearing_tick), (5, paid.clear.tick));
    assert!(fc.matched_lots > 0);

    // Each order's escrow waits beside the clearing, by which its owner works out what it has, filled or not; and the block has the change of each spend and no more: the third output is the fee. No proof of a payment is in it, and nobody was
    // sent what opens an order: what a wallet sent of it was dropped where it came in.
    assert_eq!(t.state.leaves.len() - leaves, caps.len());
    assert!(paid.notes.is_empty() && paid.runs.is_empty() && t.sequencer.flow_caps.is_empty());
    let waits: Vec<Hash> = orders.iter().map(|o| o.1.made[0]).collect();
    assert_eq!(t.state.notes.as_ref().unwrap().pending().iter().map(|(cm, c)| (*cm, *c)).collect::<BTreeMap<_, _>>(), waits.iter().map(|cm| (*cm, paid.clear)).collect());
    let (money, goods) = (amm::note_asset(NATIVE), amm::note_asset(pool.shielded.asset));
    let mut got = [0i128; 2];
    for ((c, r), cm) in caps.iter().zip(&a.results).zip(&waits) {
        let m = c.mint(&paid.clear, &money, &goods).unwrap();
        assert_eq!(r.as_ref().unwrap()["escrowCm"], json!(hex::encode(cm)));
        got[0] += i128::from(m.money.amount);
        got[1] += i128::from(m.goods.amount);
    }
    assert_eq!(caps[2].mint(&paid.clear, &money, &goods).unwrap().money.amount, SOL, "who was not filled has its money back");
    let share = |i: usize| paid.clear.share(caps[i].spec.side, caps[i].spec.limit_tick);
    assert!(share(2) == 0 && (0..2).any(|i| share(i) != 0) && (3..5).any(|i| share(i) != 0));
    // The account holds what its notes do: what moved is what crossed to the pool, at the batch's price or better.
    let after = held(&t);
    let gave = [i128::from(8 * SOL + fc.fees.clearing_fee), 500_000_000];
    for i in 0..2 {
        assert!(after[i] - before[i] >= got[i] - gave[i], "asset {i}: {after:?} {before:?} {got:?}");
    }
    // And to the unit: what the pool paid beyond the batch's price is the venue's reserve, the pool has its fee of the lamports that crossed, and the
    // clearing's fee is that fee.
    let x = flow_audit(&pool, &pre_flow, &t.state, &paid.clear, &caps);
    assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid), ([304, 0], false, 6_993_216, 1_245_184, 1_568_725));
    assert_eq!((x.pool_fee, x.settler_fee, x.reserve_gain, x.reserve), (20_980, x.clearing_fee, [0, 323_541], [0, 323_541]));
    assert_eq!((fc.fee, x.pool_fee), (20_980 + x.clearing_fee, (x.gave * pool.amm.terms.fee.parts).div_ceil(fission::PARTS)));
    for i in 0..2 {
        assert_eq!(after[i] - before[i], got[i] - gave[i] + i128::from(x.reserve_gain[i]), "asset {i}");
    }
    // The owners settle, in a later batch and in any order: each has its two notes.
    let (there, mut settle) = (t.state.leaves.len(), settlements(&t, &orders, &paid.clear));
    settle.reverse();
    let b = t.batch(&[], settle, &[]);
    assert!(b.results.iter().all(Result::is_ok), "{:?}", b.results);
    assert_eq!((t.state.leaves.len() - there, t.state.notes.as_ref().unwrap().pending().len(), held(&t)), (2 * caps.len(), 0, after));
    for c in &caps {
        let m = c.mint(&paid.clear, &money, &goods).unwrap();
        assert!([m.money, m.goods].iter().all(|n| t.state.leaves.iter().skip(there).any(|cm| *cm == n.commitment())));
    }
    // An owner spends what it was paid, as any note.
    let usd = pool.shielded.asset;
    let m = caps[0].mint(&paid.clear, &money, &goods).unwrap();
    assert_ne!(m.goods.amount, 0);
    let bought = amm::Owned { note: m.goods, ..who[0].last.unwrap().0 };
    let bought = amm::Owned { guard: who[0].guard_of(&bought.note.owner_root), ..bought };
    let back = who[0].renew(&t, &bought);
    assert!(t.batch(&[], vec![back], &[]).results[0].is_ok(), "{usd}");

    // Another clearing of the same orders is no batch: one that the sums do not make, other grains, the escrows in another order or one left out, and none at all.
    let mut another = env(3);
    another.pool.as_mut().unwrap().flow_key = t.member.pool.as_ref().unwrap().flow_key.clone();
    assert!(assemble(&mut another, &pre_flow, &public, &[], false).unwrap().results.iter().all(|r| r.as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true))), "and the clearing as it was is one");
    let silent = PublicPart { flow_paid_hex: None, ..public.clone() };
    let refused = assemble(&mut another, &pre_flow, &silent, &[], false).unwrap();
    assert!(refused.results.iter().all(Result::is_err), "a sum that is opened is cleared");
    // Whoever follows by the script comes to the same state where the orders were refused.
    assert_eq!(again(&mut another, &pre_flow, &refused.script, &refused.header).unwrap().made, refused.after.made);
    let bends: [fn(&mut FlowPaid); 6] = [
        |p| p.clear.tick ^= 1, |p| p.clear.k_buy ^= 1, |p| p.waiting_crossed[0] += 1, |p| p.waiting_escrows.swap(0, 1), |p| drop(p.waiting_escrows.pop()), |p| p.pool_paid = p.pool_paid.map(|n| n - 1),
    ];
    for bend in bends {
        let mut p = paid.clone();
        bend(&mut p);
        let mut other = public.clone();
        other.flow_paid_hex = Some(p.to_bytes().into());
        let b = assemble(&mut another, &pre_flow, &other, &[], false).unwrap();
        assert!(b.results.iter().all(Result::is_err), "{:?}", b.results);
    }

    // The sum of one order would be that order, so nobody opens it: it waits, and its owner takes the note back.
    let until_rest = t.state.tip.slot + 6;
    let (resting_order, resting_spend) = who[0].offer(&t, false, SOL / 2, 60, until_rest);
    let a_rest = t.batch(&[], vec![resting_order.clone()], &[]);
    assert_eq!(a_rest.results[0].as_ref().unwrap()["waits"], json!(true));
    let (part, idle) = Idle::read(&a_rest.script.public).unwrap();
    assert_eq!((part.items.len(), idle.orders.len()), (1, 1));
    assert!(a_rest.script.public.len() * 5 < a_rest.signed_inputs().unwrap().len());
    assert!(!a_rest.script.public.windows(16).any(|s| s == b"flow_curve_order"));
    eprintln!("resting order: {} input bytes, {} permanent script bytes", a_rest.signed_inputs().unwrap().len(), a_rest.script.to_bytes().len());
    assert_eq!(t.state.window, [Resting { intent: resting_spend.made[0], until: until_rest, crowd: FlowOrderCrowd::Private }]);

    let note = *who[0]
        .notes(&t, NATIVE)
        .iter()
        .find(|o| t.state.notes.as_ref().unwrap().nullifier(o) == Some(resting_spend.nullifiers[0]))
        .unwrap();
    let back = who[0].renew(&t, &note);
    let a_cancel = t.batch(&[], vec![resting_order.clone(), back, resting_order], &[]);
    assert_eq!(a_cancel.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, true, false]);
    assert!(a_cancel.results[0].as_ref().unwrap_err().contains("took the note back"));
    assert!(t.state.window.is_empty());
}

/// Tampered `FlowCurveOrder` payout records or `KeeperFillCap`s are rejected at ingress
/// (`Draft::offer` / `flow_order`) without poisoning `env.flow_caps` or stalling honest orders
/// clearing in the same batch.
#[test]
fn tampered_flow_payout_or_cap_is_rejected_at_ingress_without_harming_honest_orders() {
    let dir = tempfile::tempdir().unwrap();
    let made = owner_collection_network(dir.path());
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let venue_id = address_of(&pool.pool);
    t.batch(&[(pool.faucet, 1 << 44), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
    let mut who: Vec<Trader> = (0..4).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

    let until = t.state.tip.slot + 3;
    let (honest_buy, _) = who[0].offer_with(&t, false, 3 * SOL, 80, until, FlowOrderCrowd::TradeNow);
    let (honest_sell, _) = who[1].offer_with(&t, true, 300_000_000, 50, until, FlowOrderCrowd::TradeNow);
    let (template, template_spend) = who[2].offer_with(&t, false, 2 * SOL, 75, until, FlowOrderCrowd::TradeNow);

    // 1. Payout commitment mismatch against `spend.made[0]`.
    let mut bad_payout_cm = template.clone();
    if let MempoolAction::FlowCurveOrder { payout, .. } = &mut bad_payout_cm {
        let mut cm = template_spend.made[0];
        cm[0] ^= 1;
        payout.commitment_hex = hex::encode(cm);
    }
    // 2. Pre-filled `payout.sealed_hex` at ingress.
    let mut bad_payout_sealed = template.clone();
    if let MempoolAction::FlowCurveOrder { payout, .. } = &mut bad_payout_sealed {
        payout.sealed_hex = Some("00".repeat(16));
    }
    // 3. Truncated / malformed `keeper_cap_hex`.
    let mut bad_cap_bytes = template.clone();
    if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut bad_cap_bytes {
        *keeper_cap_hex = Some("deadbeef".into());
    }
    // 4. Validly encoded `KeeperFillCap` mutated to open a different escrow commitment.
    let mut bad_cap_escrow = template.clone();
    if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut bad_cap_escrow {
        let mut cap = KeeperFillCap::from_bytes(&hex::decode(keeper_cap_hex.as_ref().unwrap()).unwrap()).unwrap();
        cap.salt[0] ^= 0xff;
        *keeper_cap_hex = Some(hex::encode(cap.to_bytes()));
    }
    // 5. Valid `KeeperFillCap` paired with a corrupted `flow_ciphertext_wire_hex` — must fail
    //    atomically without leaving the rejected capability behind in `env.flow_caps`.
    let mut bad_ct_with_good_cap = template.clone();
    if let MempoolAction::FlowCurveOrder { flow_ciphertext_wire_hex, .. } = &mut bad_ct_with_good_cap {
        let mut bytes = hex::decode(&*flow_ciphertext_wire_hex).unwrap();
        bytes[0] ^= 0xff;
        *flow_ciphertext_wire_hex = hex::encode(bytes);
    }

    // A valid keeper capability cannot stand in for a proof. Nor can
    // the proof of another funded order, including at a voting seat.
    let mut missing = template.clone();
    let mut wrong = template.clone();
    if let MempoolAction::FlowCurveOrder { flow_admit_hex, .. } = &mut missing {
        *flow_admit_hex = None;
    }
    if let (MempoolAction::FlowCurveOrder { flow_admit_hex, .. }, MempoolAction::FlowCurveOrder { flow_admit_hex: other, .. }) = (&mut wrong, &honest_buy) {
        *flow_admit_hex = other.clone();
    }
    for bad in [&missing, &wrong] {
        let batch = PublicPart {
            items: vec![bad.clone().into(), honest_sell.clone().into()],
            flow_items: vec![0, 1],
            ..Default::default()
        };
        assert!(crate::inputs::sum_of(&t.member, &batch).is_err());
    }
    let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    for bad in [&missing, &wrong, &bad_payout_cm, &bad_payout_sealed, &bad_ct_with_good_cap] {
        assert!(draft.offer(&mut t.sequencer, bad.clone().into()).is_err(), "tampered order must fail at ingress");
        assert!(!t.sequencer.flow_caps.contains_key(&template_spend.made[0]), "rejected order must not pollute flow_caps");
    }
    assert!(draft.swaps.is_empty());

    // What opens an order is dropped and not read, whatever it is: no order here is paid by whoever has it.
    for sent in [&template, &bad_cap_bytes, &bad_cap_escrow] {
        let mut stripped = sent.clone();
        t.sequencer.keep_cap(&mut stripped, t.state.tip.slot + 1).unwrap();
        assert!(matches!(stripped, MempoolAction::FlowCurveOrder { keeper_cap_hex: None, .. }) && t.sequencer.flow_caps.is_empty());
    }

    // Now run a real batch mixing honest orders with tampered ones: tampered items are rejected
    // by both sequencer and member while the two honest orders clear cleanly via `Op::Flow`.
    let mixed = vec![bad_payout_cm, bad_payout_sealed, bad_ct_with_good_cap, honest_buy, honest_sell];
    let a = t.batch(&[], mixed, &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, false, false, true, true], "{:?}", a.results);
    let fc = t.state.cleared.clone().unwrap().flow_curve.expect("honest orders clear cleanly");
    assert_eq!(fc.order_count, 2);
    assert!(fc.matched_lots > 0);
}

/// Orders of the flow curve on an account with a vault behind it, as every network has. Each comes with its admission proof (`flow_admit_hex`) and is refused without it, at the draft and in the sum. The
/// batch clears them by the sum that the seats opened and records each escrow beside the clearing; the state that has them reads back and is followed; and each owner settles once.
#[test]
fn keeperless_flow_orders_require_admission_proof_and_self_settle_end_to_end() {
    use panzk_zkvm::solana_squared::flow_admit::prove_flow_admission;
    use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
    use panzk_zkvm::solana_squared::flow_keeper::FlowPayee;
    use panzk_zkvm::solana_squared::flow_settle::prove_self_settle;

    let dir = tempfile::tempdir().unwrap();
    let made = owner_collection_network(dir.path());
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    // A pool with a vault behind it, as every one that keygen makes.
    assert!(pool.shielded.out.is_some() && !t.member.keeps_caps());
    let venue_id = address_of(&pool.pool);
    t.batch(&[(pool.faucet, 1 << 44), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
    let mut who: Vec<Trader> = (0..3).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

    let usd = pool.shielded.asset;
    let (money_asset, goods_asset) = (amm::note_asset(NATIVE), amm::note_asset(usd));
    let key = pool.flow_key.as_ref().unwrap();
    let ladder = pool.ladder;
    let admit_st = AdmitStatement { venue: venue_id, money: money_asset, goods: goods_asset, ladder, most: FLOW_ADMIT_MAX_LOTS };
    let until = t.state.tip.slot + 4;

    let make_keeperless = |w: &mut Trader, sell: bool, amount: u64, limit_tick: u8| -> (MempoolAction, KeeperFillCap, ShieldedRecordWire) {
        let gives = if sell { usd } else { NATIVE };
        let owned = *w.notes(&t, gives).iter().find(|o| o.note.amount >= amount).expect("note");
        let (to, back, n) = (w.payee(), w.payee(), w.nonce);
        let side = if sell { FlowSide::Sell } else { FlowSide::Buy };
        let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
        let spec = FlowOrderSpec { side, lot_qty: amount / collateral_per_lot, limit_tick };
        let (paid, mut payout_rec) = amm::pay_to(&to, gives, amount, &[n; 32]).unwrap();
        let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
        let cap = KeeperFillCap { venue_id, spec, collateral_per_lot, amount, owner: paid.owner_root, salt: [n ^ 0x33; 24], to: payee };
        let escrow = cap.escrow(&money_asset, &goods_asset);
        payout_rec.cm = escrow.commitment();
        let third = cap.third_output(&escrow, t.member.pool.as_ref().unwrap().shielded.on_l1()).unwrap();
        let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount - third.amount, &[n ^ 0x80; 32]).unwrap();
        let (ct, wit) = encrypt_flow_limit_order(key, venue_id, spec, collateral_per_lot, escrow, payee, &[n ^ 0x55; 32]).unwrap();
        let admit = prove_flow_admission(&admit_st, &cap, key, &ct, &wit.r_o[..], t.member.profile(), [n ^ 0x66; 32]).unwrap();
        let notes = t.state.notes.as_ref().unwrap();
        let spend = notes.escrow(&owned, [escrow, change, third], until, flow_order_digest(&ct.to_bytes(), FlowOrderCrowd::Private), t.member.profile(), [n; 32]).unwrap().spend;
        let action = MempoolAction::FlowCurveOrder {
            venue_id_hex: hex::encode(venue_id),
            until,
            spend_wire_hex: hex::encode(spend.to_bytes()),
            flow_ciphertext_wire_hex: hex::encode(ct.to_bytes()),
            flow_admit_hex: Some(hex::encode(admit.to_bytes())),
            payout: wired(&payout_rec),
            change: Some(wired(&kept)),
            keeper_cap_hex: None,
            admission_hex: None,
            crowd: FlowOrderCrowd::Private,
        };
        (action, cap, wired(&payout_rec))
    };

    let (buy_kl, buy_cap, buy_rec) = make_keeperless(&mut who[0], false, 3 * SOL, 80);
    let (sell_kl, sell_cap, sell_rec) = make_keeperless(&mut who[1], true, 300_000_000, 50);
    let (buy_keeper, keeper_spend) = who[2].offer(&t, false, 2 * SOL, 75, until);

    // 1. Missing flow_admit_hex MUST be refused on BOTH keeperless and keeper-backed orders, at ingress AND in `inputs::sum_of`.
    let mut bare_no_admit = buy_kl.clone();
    if let MempoolAction::FlowCurveOrder { flow_admit_hex, .. } = &mut bare_no_admit {
        *flow_admit_hex = None;
    }
    let mut keeper_no_admit = buy_keeper.clone();
    if let MempoolAction::FlowCurveOrder { flow_admit_hex, .. } = &mut keeper_no_admit {
        *flow_admit_hex = None;
    }
    let unproved_public = PublicPart {
        slot: 1,
        items: vec![keeper_no_admit.clone().into(), sell_kl.clone().into(), buy_kl.clone().into()],
        flow_items: vec![0, 1, 2],
        ..PublicPart::default()
    };
    assert!(crate::inputs::sum_of(&t.member, &unproved_public).is_err(), "inputs::sum_of must reject missing flow_admit_hex");

    // 2. Poisoned ciphertext with original flow_admit_hex MUST be refused at ingress.
    let mut poisoned = buy_kl.clone();
    if let MempoolAction::FlowCurveOrder { flow_ciphertext_wire_hex, .. } = &mut poisoned {
        let mut raw = hex::decode(&*flow_ciphertext_wire_hex).unwrap();
        let last = raw.len() - 1;
        raw[last] ^= 1;
        *flow_ciphertext_wire_hex = hex::encode(raw);
    }
    let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    assert!(draft.offer(&mut t.sequencer, bare_no_admit.into()).is_err());
    assert!(draft.offer(&mut t.sequencer, keeper_no_admit.into()).is_err());
    assert!(draft.offer(&mut t.sequencer, poisoned.into()).is_err());
    assert!(draft.swaps.is_empty());

    // 3. The batch clears all three: each waits for its owner, and the one whose wallet sent what opens it as well.
    let pre_hybrid = t.state.clone();
    let buy_keeper_order = buy_keeper.clone();
    let cleared = t.batch(&[], vec![buy_kl, sell_kl, buy_keeper], &[]);
    assert!(cleared.results.iter().all(Result::is_ok), "{:?}", cleared.results);
    assert_eq!(cleared.results[0].as_ref().unwrap()["pendingSelfSettle"], json!(true));
    assert_eq!(cleared.results[1].as_ref().unwrap()["pendingSelfSettle"], json!(true));
    assert_eq!(cleared.results[2].as_ref().unwrap()["pendingSelfSettle"], json!(true));

    // Step-proof verification WITHOUT authenticated `World::flow` MUST reject deferred `Op::Flow` legs!
    assert!(stripped(&t.member.world, &t.member.of, cleared.batch.claims(), &cleared.proofs).is_err());

    let buy_escrow = buy_cap.escrow(&money_asset, &goods_asset).commitment();
    let sell_escrow = sell_cap.escrow(&money_asset, &goods_asset).commitment();
    let keeper_escrow = keeper_spend.made[0];
    let notes_after_clear = t.state.notes.as_ref().unwrap();
    assert_eq!(notes_after_clear.pending().len(), 3);
    let clear = *notes_after_clear.pending().get(&buy_escrow).expect("buy escrow pending");
    assert_eq!(notes_after_clear.pending().get(&sell_escrow), Some(&clear));
    assert_eq!(notes_after_clear.pending().get(&keeper_escrow), Some(&clear));

    // Every unit, with no order settled yet: what their owners will be paid by the rule is in the account beside the reserve. Eighty grains were bought of the pool, which has its fee.
    let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(kept), .. } = &buy_keeper_order else { unreachable!() };
    let all_caps = [buy_cap.clone(), sell_cap.clone(), KeeperFillCap::from_bytes(&hex::decode(kept).unwrap()).unwrap()];
    let x = flow_audit(&pool, &pre_hybrid, &t.state, &clear, &all_caps);
    assert_eq!((x.crossed, x.ladder, x.gave, x.owed, x.paid, x.pool_fee), ([80, 0], false, 1_840_320, 327_680, 412_827, 5_521));
    // The buyers of 870 lots paid for them, the one whose order is not settled yet as well.
    assert_eq!((x.reserve, x.clearing_fee, t.state.cleared.as_ref().unwrap().fee), ([0, 85_147], 870 * 5_000, 870 * 5_000 + 5_521));

    // Verify `flow_pending_base` authenticates `View::shown()[..50]`.
    let leaves: Vec<_> = notes_after_clear.pending().iter().map(|(cm, c)| panzk_zkvm::solana_squared::shielded_note::pending_leaf(cm, &c.to_bytes())).collect();
    let expected_growing = panzk_zkvm::solana_squared::shielded_note::pending_growing(&notes_after_clear.flow_pending_base(), &leaves);
    assert_eq!(&notes_after_clear.shown()[..50], &expected_growing[..]);

    // 4. DeskState::to_bytes / from_bytes preserves `pending` and `View::commitment()` across restart,
    //    and an independent follower replays the hybrid PublicPart identically.
    let roundtrip = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!(roundtrip.notes.as_ref().unwrap().commitment(), notes_after_clear.commitment());
    assert_eq!(roundtrip.notes.as_ref().unwrap().pending(), notes_after_clear.pending());
    let public = PublicPart::from_bytes(&cleared.script.public).unwrap();
    let mut follower = env(3);
    follower.pool.as_mut().unwrap().flow_key = t.member.pool.as_ref().unwrap().flow_key.clone();
    let replayed = assemble(&mut follower, &pre_hybrid, &public, &[], false).unwrap();
    assert_eq!(replayed.after.notes.as_ref().unwrap().commitment(), notes_after_clear.commitment());

    // 5. Each keeperless owner self-settles via `MempoolAction::FlowSelfSettle`.
    let scope = notes_after_clear.scope();
    let self_terms = SelfTerms { venue: venue_id, money: money_asset, goods: goods_asset, clear };
    let make_settle = |cap: &KeeperFillCap, base_rec: &ShieldedRecordWire, seed: [u8; 32]| {
        let (settled, amounts, proof) = prove_self_settle(&self_terms, cap, &flow_self_settle_binding(&scope), t.member.profile(), seed).unwrap();
        let money_record = ShieldedRecordWire { commitment_hex: hex::encode(settled[1]), sealed_hex: Some(hex::encode(amounts[0])), ..base_rec.clone() };
        let goods_record = ShieldedRecordWire { commitment_hex: hex::encode(settled[2]), sealed_hex: Some(hex::encode(amounts[1])), ..base_rec.clone() };
        MempoolAction::FlowSelfSettle {
            escrow_cm_hex: hex::encode(settled[0]),
            money_record,
            goods_record,
            proof_hex: hex::encode(proof.to_bytes()),
        }
    };
    let settle_buy = make_settle(&buy_cap, &buy_rec, [0x91; 32]);
    let settle_sell = make_settle(&sell_cap, &sell_rec, [0x92; 32]);

    let s_batch = t.batch(&[], vec![settle_buy.clone(), settle_sell], &[]);
    assert!(s_batch.results.iter().all(Result::is_ok), "{:?}", s_batch.results);
    assert_eq!(t.state.notes.as_ref().unwrap().pending().keys().collect::<Vec<_>>(), [&keeper_escrow]);

    // 6. Double-claim of an already self-settled escrow MUST be refused.
    let replay = t.batch(&[], vec![settle_buy], &[]);
    assert!(replay.results[0].is_err(), "double self-settle must fail");

    // The third settles much later, and nothing waits any more.
    t.batch(&[], vec![], &[]);
    let last = settlements(&t, &[(buy_keeper_order, keeper_spend)], &clear);
    assert!(t.batch(&[], last, &[]).results[0].is_ok());
    assert!(t.state.notes.as_ref().unwrap().pending().is_empty());
    assert_eq!(&t.state.notes.as_ref().unwrap().shown()[..50], &t.state.notes.as_ref().unwrap().flow_pending_base()[..]);

    // 7. An escrow that does not wait is settled by nobody.
    let fake_keeper_settle = MempoolAction::FlowSelfSettle {
        escrow_cm_hex: hex::encode(keeper_escrow),
        money_record: ShieldedRecordWire { sealed_hex: Some("00".repeat(24)), ..buy_rec.clone() },
        goods_record: ShieldedRecordWire { sealed_hex: Some("00".repeat(24)), ..buy_rec },
        proof_hex: "00".into(),
    };
    let bad_keeper_claim = t.batch(&[], vec![fake_keeper_settle], &[]);
    assert!(bad_keeper_claim.results[0].is_err(), "an escrow that does not wait");
}

/// Orders of which none meets another clear as well: each waits with a clearing that gives it nothing and all of its escrow back, no more and no less, and the pool is not asked. And an escrow that waits is not made
/// again: a second order with it is refused where it comes in, and not in the batch that is locked with it.
#[test]
fn orders_that_meet_nobody_have_all_of_it_back_and_an_escrow_waits_once() {
    let dir = tempfile::tempdir().unwrap();
    let made = owner_collection_network(dir.path());
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);
    let mut who: Vec<Trader> = (0..4).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
    // Buyers alone, buyers under the sellers, and sellers alone.
    for (sides, ticks) in [([false, false], [80, 20]), ([false, true], [20, 80]), ([true, true], [10, 90])] {
        let until = t.state.tip.slot + 3;
        let amount = |sell: bool| if sell { 300_000_000 } else { 2 * SOL };
        let orders = [0, 1].map(|i| who[i].offer_with(&t, sides[i], amount(sides[i]), ticks[i], until, FlowOrderCrowd::TradeNow));
        let (before, caps) = (t.state.clone(), caps_of(&orders));
        let a = t.batch(&[], orders.iter().map(|o| o.0.clone()).collect(), &[]);
        assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["pendingSelfSettle"] == json!(true))), "{sides:?} {:?}", a.results);
        let clear = *t.state.notes.as_ref().unwrap().pending().get(&orders[0].1.made[0]).unwrap();
        assert_eq!((clear.k_buy, clear.k_sell), (0, 0));
        let x = flow_audit(&pool, &before, &t.state, &clear, &caps);
        assert_eq!((x.crossed, x.gave, x.paid, x.pool_fee), ([0, 0], 0, 0, 0));
        let back = |c: &KeeperFillCap| { let m = c.mint(&clear, &amm::note_asset(NATIVE), &amm::note_asset(pool.shielded.asset)).unwrap(); (m.money.amount, m.goods.amount) };
        for (c, sell) in caps.iter().zip(sides) {
            assert_eq!(back(c), if sell { (0, c.amount) } else { (c.amount, 0) });
        }
        // The same escrow again, by another note of its owner: it waits already.
        let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
        assert!(draft.offer(&mut t.sequencer, orders[0].0.clone().into()).is_err());
        assert!(draft.swaps.is_empty());
        drop(draft);
        let settle = settlements(&t, &orders, &clear);
        assert!(t.batch(&[], settle, &[]).results.iter().all(Result::is_ok));
        assert!(t.state.notes.as_ref().unwrap().pending().is_empty());
    }
}

#[test]
fn turn_sys_runs_finalized_epoch_envelopes_without_ticket_or_replay_key() {
    use panzk_zkvm::solana_squared::slot_encrypt::{
        GgmEnvelopeError, GgmTicketMaster, GgmTicketVerdict, L1WindowEpoch, L1WindowKeys,
        L1WindowSeatTree, Setup, l1_entry_header, l1_window_slab_ticket, open_l1_window_ticket,
        seal_l1_window_ticket,
    };
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, tickets: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let member = Env::new(&made.manifest, None, &dir.path().join("1")).unwrap();
    let sequencer = Env::new(&made.manifest, None, &dir.path().join("2")).unwrap();
    let genesis = DeskState::genesis(&member, &made.manifest).unwrap();
    let mut t = Two::new(sequencer, member, genesis);
    let signer = SigningKey::from_bytes(&[0x31; 32]);
    let owner = signer.verifying_key().to_bytes();
    let vk = vk_of(&VkDesc::Signer(owner));
    let key = home_of(&vk, None, &PLAIN, 0);
    let create = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(owner)) };
    t.batch(&[(address_of(&key), 20 * SOL)], vec![create], &[]);
    let Two { mut member, state, .. } = t;
    let slot = state.ledger.slot + 1;
    let salt = [7, 8, 9, 10];
    let recipient = [0x77; 32];
    let amount = 2 * SOL;
    let fee = 500u64;
    let exit = Crossing::value(key_of(&recipient), amount);
    let tx = tx_of(&salt, &[exit], [key].into_iter());
    let leg = Claim::Leg {
        tx, key, commitment: PLAIN, moves: Moves::lamports(-((amount + fee) as i64)),
        before: PLAIN, vk, nonce: 0, slot,
    };
    let sig = signer.sign(&wide(&leg.digest(&member.inst).unwrap())).to_bytes();
    // Omit null Option fields so the signed exit is small beside the vault's 3,584 bytes.
    let message = serde_json::to_vec(&json!({
        "kind": "transfer_or_exit",
        "salt": salt,
        "from": key,
        "from_new_commitment": PLAIN,
        "exit_recipient_hex": hex::encode(recipient),
        "lamports": amount,
        "asset": NATIVE,
        "token_amount": 0,
        "fee": fee,
        "auth_hex": hex::encode(sig),
        "signer_pubkey_hex": hex::encode(owner),
    })).unwrap();
    let first = state.ledger.inbox;
    let seed = [9u8; 32];
    let setup = Setup::new_single_use(seed, 4).unwrap();
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 1, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| L1WindowSeatTree::build(&setup, m, 2, 0, 1).unwrap()).collect();
    let wkeys = L1WindowKeys {
        seed, epoch: 1, threshold: 3, tickets_log2: 2, slabs_log2: 1, first_slab: 0,
        roots: trees.iter().map(L1WindowSeatTree::root).collect(),
    };
    let w_epoch = L1WindowEpoch::new(wkeys).unwrap();
    let window = 0u64;
    let cols: Vec<_> = (0..4).map(|i| trees[i].column(&setup, &masters[i], window).unwrap()).collect();
    let seal_ticket = w_epoch.ticket(window, &cols).unwrap();
    let vault = member.instance;
    let header = l1_entry_header(&[0; 32], 0, &[8; 32], &[8; 32], 3, 0);
    let (payload, _) = seal_l1_window_ticket(&seal_ticket, &vault, &header, &message, &[77; 32]).unwrap();
    let entry = |brings: Vec<u8>| {
        let hash = HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]);
        let of = Deposit { asset: NATIVE, amount: 0, to: solana_key(&[8; 32]), kind: KIND_SEAL, back: [8; 32], what: dsig_solana_wire::claim_run::dg(&hash) };
        Entry { of, brings }
    };
    let good = entry(payload);
    // A valid prefix and length with an impossible seat table is already void.
    // Keep the encrypted body intact in the descriptor case: body bytes are not seats.
    use panzk_zkvm::solana_squared::slot_encrypt::{GGM_SHARED_C1_BYTES, L1_WINDOW_PREFIX_BYTES};
    let start = L1_WINDOW_PREFIX_BYTES + GGM_SHARED_C1_BYTES;
    let end = L1_WINDOW_PREFIX_BYTES + SingleUseTicketEnvelope::header_bytes_for(4, 3);
    let desc = crate::l1::clean::EpochKeyDescriptor::from_window_keys(vault, 6, w_epoch.keys()).unwrap();
    let mut empty_table = good.brings.clone();
    empty_table[start..end].fill(0);
    let mut no_wraps = good.brings.clone();
    no_wraps[start..].fill(0);
    let mut impossible_window = good.brings.clone();
    impossible_window[..8].copy_from_slice(&u64::MAX.to_le_bytes());
    // The vault's keys are the manifest's, and this one names none: no bytes are a ticket for it. A stranger's that look like one are void, and what comes after them is taken in.
    let of = |deposits: Vec<Entry>, epoch_key_descriptor| PublicPart {
        slot: state.tip.slot + 1, inbox: first, prices: [1, 1, 1000], epoch_key_descriptor,
        deposits: deposits.iter().map(|e| e.to_bytes().into()).collect(), ..PublicPart::default()
    };
    let after = Entry { of: Deposit { asset: NATIVE, amount: 5, to: wide(&key), kind: VALUE, back: [8; 32], what: [0; 4] }, brings: vec![] };
    let a = assemble(&mut member, &state, &of(vec![good.clone(), after], None), &[], false).expect("a stranger's payload stops nothing");
    assert_eq!((a.after.ledger.inbox, a.script.epoch_openings), (first + 2, vec![None]));

    member.sealed_to = Some((w_epoch.key_hash(), 6));
    // Other keys of the same vault and epoch, which do not cover the window: whoever proposes them voids nothing by it, now or by the state that kept them.
    let others = L1WindowKeys { first_slab: 5, ..w_epoch.keys().clone() };
    let forged = crate::l1::clean::EpochKeyDescriptor::from_window_keys(vault, 6, &others).unwrap();
    let sized = crate::l1::clean::EpochKeyDescriptor::from_window_keys(vault, 7, w_epoch.keys()).unwrap();
    let mut kept = state.clone();
    kept.epoch_keys.insert(1, forged.clone());
    for (pre, bytes, said) in [(&state, &good.brings, Some(forged)), (&kept, &good.brings, None), (&state, &empty_table, Some(sized))] {
        let e = assemble(&mut member, pre, &of(vec![entry(bytes.clone())], said), &[], false).err().expect("no word of a proposer voids a ticket");
        assert!(e.contains("waiting for a finalized inbox opening"), "{e}");
    }
    // The vault's own keys count beside them.
    let a = assemble(&mut member, &kept, &of(vec![entry(empty_table.clone())], Some(desc.clone())), &[], false).unwrap();
    assert_eq!(a.script.epoch_openings, [None]);
    for (bytes, descriptor) in [(empty_table, Some(desc)), (no_wraps, None), (impossible_window, None)] {
        assert_eq!(bytes.len(), good.brings.len());
        assert!(!is_forced(&bytes));
        let void = PublicPart {
            slot: state.tip.slot + 1, inbox: first, prices: [1, 1, 1000],
            deposits: vec![entry(bytes).to_bytes().into()], epoch_key_descriptor: descriptor,
            ..PublicPart::default()
        };
        assert!(possible_window_payload(&good.brings, &member, &state, &void));
        let a = assemble(&mut member, &state, &void, &[], false).expect("definite void before any release");
        assert_eq!(a.after.ledger.inbox, first + 1);
        assert_eq!(a.script.epoch_openings, [None]);
        a.tape.run().unwrap();
        assert_eq!(again(&mut member, &state, &a.script, &a.header).unwrap().made, a.after.made);
    }
    let bad = entry(vec![2; 16]);
    let public = PublicPart { slot: state.tip.slot + 1, inbox: first, prices: [1, 1, 1000],
        deposits: vec![bad.to_bytes().into(), good.to_bytes().into()], ..PublicPart::default() };
    assert!(public.envelopes().unwrap().is_empty());
    let seq = first + 1;
    assert!(assemble(&mut member, &state, &public, &[], false).is_err());
    let (slab_id, ticket_j) = l1_window_slab_ticket(window, 2).unwrap();
    let releases: Vec<_> = masters.iter_mut().map(|m| m.release_and_puncture(&setup, slab_id, ticket_j).unwrap().into_release()).collect();
    let mut open_ticket = w_epoch.ticket(window, &cols).unwrap();
    for r in &releases[..2] { open_ticket.admit_release(r).unwrap(); }
    assert_eq!(open_l1_window_ticket(&open_ticket, &vault, &header, &good.brings), Err(GgmEnvelopeError::TooFewReleases { got: 2, need: 3 }));
    open_ticket.admit_release(&releases[2]).unwrap();
    let wrong_header = l1_entry_header(&[0; 32], 0, &[9; 32], &[8; 32], 3, 0);
    assert_eq!(open_l1_window_ticket(&open_ticket, &vault, &wrong_header, &good.brings).unwrap(), GgmTicketVerdict::Void);
    let opened = match open_l1_window_ticket(&open_ticket, &vault, &header, &good.brings).unwrap() {
        GgmTicketVerdict::Valid { plaintext, .. } => plaintext,
        GgmTicketVerdict::Void => panic!("expected valid window ticket opening"),
    };
    assert_eq!(opened, message);
    member.record_window(seq, &good, Some(opened)).unwrap();
    let a = assemble(&mut member, &state, &public, &[], false).unwrap();
    assert_eq!(a.after.ledger.inbox, first + 2);
    assert_eq!(a.script.epoch_openings, [None, Some(message)]);
    assert_eq!(a.exits, [Exit::pay(recipient, amount)]);
    let after_owner = a.after.ledger.get(&key).unwrap().as_vk().unwrap();
    assert_eq!(after_owner.nonce, 1);
    assert_eq!(net(&after_owner.port, NATIVE), i128::from(20 * SOL - amount - fee));
    assert_eq!(a.after.ledger.fees, state.ledger.fees + fee);
    a.tape.run().unwrap();
    member.forget_settled_openings(first + 2);
    drop(masters);
    let mut script = Script::from_bytes(&a.script.to_bytes()).unwrap();
    assert_eq!(again(&mut member, &state, &script, &a.header).unwrap().made, a.after.made);
    let mut changed = script.clone();
    changed.epoch_openings[1] = None;
    assert_ne!(changed.follows(&state.made, &a.header, None), a.after.made);
    assert!(again(&mut member, &state, &changed, &a.header).is_err());
    script.epoch_openings.pop();
    assert!(again(&mut member, &state, &script, &a.header).is_err());
}

#[test]
fn binary_blind_payload_pays_for_trace_and_only_void_pays_for_keys() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let alice = SigningKey::from_bytes(&[0x31; 32]);
    let alice_pk = alice.verifying_key().to_bytes();
    let (vk, plain) = (vk_of(&VkDesc::Signer(alice_pk)), PLAIN);
    let alice_key = home_of(&vk, None, &plain, 0);
    let create = MempoolAction::CreateAccount {
        vk,
        commitment: plain,
        number: 0,
        signer_pubkey_hex: Some(hex::encode(alice_pk)),
    };
    t.batch(
        &[(address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports), (address_of(&alice_key), 20 * SOL)],
        vec![create],
        &[],
    );

    // The blind fee takes nonce zero, then the order uses nonce one.
    let slot = t.state.ledger.slot + 1;
    t.member.key_set = 101;
    t.sequencer.key_set = 101;
    let raw = SealedPayload::SovereignAgentTurn {
        agent_key: [9; 32], episode_nonce: 0, reply_encrypt_pk: [2; 32], message_bytes: vec![3; 24],
    }.to_bytes();
    let bits = transfer_bits(1, 0);
    let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    let payload = Payload { message: raw, signatures: vec![] };
    assert!(draft.run_blind(&mut t.sequencer, bits - 1, &payload).unwrap_err().contains("trace bits"));
    let prices = Prices { byte: 1, bit: 1, margin: 1_000 };
    let [normal, most] = slot_fees(&prices, 101, 320, bits, 5).unwrap();
    assert!(normal > blind_fee(&prices, 320, 0, 5).unwrap());
    assert_eq!(most, normal + 101);
    let inst = t.member.inst;
    let make = |nonce: u64, void: bool| {
        let ciphertext = vec![nonce as u8; 320];
        let pair = |n| {
            let m = blind_fee_message(&inst, alice_key, &alice_pk, &plain, nonce, slot + nonce, &ciphertext, n);
            let sig = alice.sign(&m).to_bytes();
            (m, sig)
        };
        let (fee, fee_signature) = pair(normal);
        let other = pair(most);
        Unsealed {
            order: SealedOrder { ticket: 1 << 31, payer: alice_pk, ciphertext, bits, tip: 5,
                fee_signature, fee, void: Some(other), signature: [0; 64] },
            holds: (!void).then(|| payload.clone()), void,
        }
    };
    // An opened letter to an absent agent still pays the normal fee only.
    let opened = t.batch(&[], vec![], &[make(0, false)]);
    assert_eq!(opened.meter.usage, Usage { bytes: 576, bits });
    assert_eq!(opened.meter.void_cost, 0);
    assert_eq!(net(&t.state.ledger.get(&alice_key).unwrap().as_vk().unwrap().port, NATIVE), i128::from(20 * SOL - normal));
    let spoiled = t.batch(&[], vec![], &[make(1, true)]);
    assert_eq!(spoiled.meter.void_cost, 101);
    assert_eq!(spoiled.after.ledger.fees - spoiled.meter.opening_fees, most);
    assert_eq!(net(&t.state.ledger.get(&alice_key).unwrap().as_vk().unwrap().port, NATIVE), i128::from(20 * SOL - normal - most));
    let mut second = make(2, true);
    second.order.ticket += 1;
    second.order.payer = [42; 32];
    let mut meter = FeeMeter::default();
    meter.blind(&prices, 101, &[second, make(1, true)], &[true; 2]).unwrap();
    assert_eq!((meter.void_cost, meter.refunds[&alice_pk], meter.refunds[&[42; 32]]), (101, 50, 51));
}

#[test]
fn turn_sys_runs_a_blind_order_after_its_fee_and_before_clearing() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let proved = pool.proved.expect("the public order clears in the proved pool");

    // The blind fee payer has an Ed25519 key; the public order inside the blind payload uses a one-time key.
    let alice = SigningKey::from_bytes(&[0x31; 32]);
    let alice_pk = alice.verifying_key().to_bytes();
    let (vk, plain) = (vk_of(&VkDesc::Signer(alice_pk)), PLAIN);
    let alice_key = home_of(&vk, None, &plain, 0);
    let create = MempoolAction::CreateAccount {
        vk,
        commitment: plain,
        number: 0,
        signer_pubkey_hex: Some(hex::encode(alice_pk)),
    };
    let trader_keys = Keys::new([0x32; 32]);
    let trader_key = home_of(&trader_keys.vk(), None, &plain, 0);
    let create_trader = MempoolAction::CreateAccount {
        vk: trader_keys.vk(),
        commitment: plain,
        number: 0,
        signer_pubkey_hex: None,
    };
    let g = m.genesis_pool.as_ref().unwrap();
    t.batch(
        &[
            (address_of(&pool.pool), g.pool_lamports),
            (address_of(&proved.at), g.proved.as_ref().unwrap().lamports),
            (address_of(&alice_key), 20 * SOL),
            (address_of(&trader_key), 20 * SOL),
        ],
        vec![create, create_trader],
        &[],
    );

    // Phase (3) debits Alice's blind fee at nonce 0, then runs the sealed one-time FissionOrder before Phase (4) clearing.
    let slot = t.state.ledger.slot + 1;
    let order = orders::Order {
        market: proved.at,
        asset: proved.key.asset,
        sell: false,
        amount: 2 * SOL,
        least: 1,
        fee: 500,
        last: slot,
    };
    let ask = Ask { sell: order.sell, amount: order.amount, least: order.least };
    let (expected_pool, paid) = fission::replay(&proved.key, t.state.proved_pool.as_ref().unwrap(), &[ask]).unwrap();
    let sig = trader_keys.sign(0, &order.said(&t.member.inst, &trader_key, 0)).unwrap().to_bytes();
    let sealed_trade = MempoolAction::FissionOrder {
        owner_key: trader_key,
        signer_pubkey_hex: String::new(),
        sell: order.sell,
        amount: order.amount,
        least: order.least,
        fee: order.fee,
        until: order.last,
        signature_hex: hex::encode(sig),
    };
    let payload_bytes = blind_payload(&sealed_trade);
    let ciphertext = vec![0xAB; 320];
    let bits = trace_bits(4, 0);
    let lamports = blind_fee(&Prices { byte: 1, bit: 1, margin: 1_000 }, ciphertext.len(), bits, 5).unwrap();
    let fee_msg = blind_fee_message(&t.member.inst, alice_key, &alice_pk, &plain, 0, slot, &ciphertext, lamports);
    let unsealed = Unsealed {
        order: SealedOrder {
            ticket: 0,
            payer: alice_pk,
            ciphertext,
            bits,
            tip: 5,
            fee_signature: alice.sign(&fee_msg).to_bytes(),
            fee: fee_msg,
            void: None,
            signature: [0; 64],
        },
        holds: Payload::from_bytes(&payload_bytes),
        void: false,
    };
    let proved_before = t.state.proved_pool.unwrap();
    let assembled = t.batch(&[], vec![], &[unsealed]);
    assert_eq!(assembled.ran, [true], "the blind order must enter pool clearing");
    let payer_after = t.state.ledger.get(&alice_key).unwrap().as_vk().unwrap();
    assert_eq!((payer_after.nonce, net(&payer_after.port, NATIVE)), (1, i128::from(20 * SOL - lamports)));
    let trader_after = t.state.ledger.get(&trader_key).unwrap().as_vk().unwrap();
    assert_eq!(trader_after.nonce, 1);
    assert_eq!(net(&trader_after.port, NATIVE), i128::from(18 * SOL - order.fee));
    assert!(paid[0] > 0 && net(&trader_after.port, proved.key.asset) == i128::from(paid[0]));
    assert_eq!(t.state.proved_pool, Some(expected_pool));
    assert!(t.state.proved_pool.unwrap().lamports > proved_before.lamports);
    let frame = assembled.legacy_root_public_frame(&[0x77; 32]).unwrap();
    assert_ne!(frame.inputs_chain, [0; 4]);
    // It has the roots that the seats seal, whatever is opened later.
    let public = PublicPart::from_bytes(&assembled.script.public).unwrap();
    let opened = PublicPart { flow_shares_hex: vec![vec![0x00].into()], opened_ggm_hex: vec![vec![0x01].into()], ..public.clone() };
    assert_eq!(opened.inputs(), public.to_bytes());
    let seal = batch_seal(&t.member.instance, assembled.header.seq, &opened.inputs()).unwrap();
    let mut chain = UnifiedInputsChain::from_cursor(assembled.place.inbox_chain, assembled.inbox);
    chain.append_anchor(&seal.inputs_root, &seal.zoda_da_root);
    assert_eq!(chain.words(), frame.inputs_chain);
}

#[test]
fn a_member_makes_the_sequencers_header_without_its_proofs() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let proved = pool.proved.expect("the public order clears in the proved pool");

    // The sealed fee payer has an Ed25519 key. The public order uses a one-time key.
    let user = SigningKey::from_bytes(&[0x61; 32]);
    let me = user.verifying_key().to_bytes();
    let (vk, plain) = (vk_of(&VkDesc::Signer(me)), PLAIN);
    let key = home_of(&vk, None, &plain, 0);
    let create = MempoolAction::CreateAccount { vk, commitment: plain, number: 0, signer_pubkey_hex: Some(hex::encode(me)) };
    let keys = Keys::new([0x62; 32]);
    let owner = home_of(&keys.vk(), None, &plain, 0);
    let account = MempoolAction::CreateAccount { vk: keys.vk(), commitment: plain, number: 0, signer_pubkey_hex: None };
    let g = m.genesis_pool.as_ref().unwrap();
    let first = t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), g.pool_lamports), (address_of(&proved.at), g.proved.as_ref().unwrap().lamports)], vec![create.clone(), create.clone(), account], &[]);
    assert!(first.results[0].is_ok() && first.results[1].is_err(), "an account is made once");

    // The faucet pays two notes to a confidential trader.
    let mut trader = Trader::new(0x71);
    let mut seller = Trader::new(0x72);
    let pays = [&mut trader, &mut seller].map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) });
    t.batch(&[(address_of(&key), SOL), (address_of(&owner), 100 * SOL)], pays.into(), &[]);
    let owned_notes = trader.notes(&t, NATIVE);
    assert_eq!(owned_notes[0].note.amount, pool.pays[0]);

    // A confidential `FlowCurveOrder`, a public `FissionOrder`, and a sealed order that holds nothing, in one batch.
    let slot = t.state.ledger.slot + 1;
    let (flow_swap, flow_spend) = trader.offer_with(&t, false, SOL, 80, slot + 5, FlowOrderCrowd::TradeNow);
    let sale = seller.offer_with(&t, true, 200_000_000, 50, slot + 5, FlowOrderCrowd::TradeNow).0;
    let record = a_record;
    let order = orders::Order { market: proved.at, asset: proved.key.asset, sell: false, amount: 2 * SOL, least: 1, fee: 500, last: slot + 1 };
    let trade = |signer: &Keys| MempoolAction::FissionOrder {
        owner_key: owner,
        signer_pubkey_hex: String::new(),
        sell: order.sell,
        amount: order.amount,
        least: order.least,
        fee: order.fee,
        until: order.last,
        signature_hex: hex::encode(signer.sign(0, &order.said(&t.member.inst, &owner, 0)).unwrap().to_bytes()),
    };
    let ask = Ask { sell: order.sell, amount: order.amount, least: order.least };
    let (expected, paid) = fission::replay(&proved.key, first.after.proved_pool.as_ref().unwrap(), &[ask]).unwrap();
    let forged = trade(&Keys::new([0x63; 32]));
    let signed = trade(&keys);
    let prices = Prices { byte: 1, bit: 1, margin: 1_000 };
    let sealed = |nonce, slot, inst: &Root| {
        let (ciphertext, bits) = (vec![0xEE; 300], transfer_bits(1, 1));
        let lamports = blind_fee(&prices, 300, bits, 7).unwrap();
        let fee = blind_fee_message(inst, key, &me, &plain, nonce, slot, &ciphertext, lamports);
        (SealedOrder { ticket: 0, payer: me, ciphertext, bits, tip: 7, fee_signature: user.sign(&fee).to_bytes(), fee, void: None, signature: [0; 64] }, lamports)
    };
    let inst = t.member.inst;
    // Whoever sends a longer record would have every node keep it.
    let grown: [fn(&mut ShieldedRecordWire); 3] = [|r| r.ciphertext_hex.push_str("00"), |r| r.body_hex.push_str("00"), |r| r.sealed_hex = Some("00".repeat(17))];
    for grow in grown {
        let mut long = flow_swap.clone();
        let MempoolAction::FlowCurveOrder { change: Some(r), .. } = &mut long else { unreachable!() };
        grow(r);
        assert!(Draft::new(&mut t.sequencer, &t.state, &[]).unwrap().offer(&mut t.sequencer, long.into()).unwrap_err().contains("record"));
    }
    // One more swap of the same note, and an order with another's signature, are refused and change nothing.
    // A sealed order pays for its place unless the payer is already held for a trade.
    let garbage = |order| Unsealed { order, holds: None, void: false };
    let (first_one, fee) = sealed(0, slot, &inst);
    let mut reserved = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    reserved.hold(key).unwrap();
    assert!(reserved.pay_blind(&mut t.sequencer, &prices, &first_one, false).unwrap_err().contains("already trades"));
    // Without the reservation the very same fee is paid, and replaying it beside the order costs nothing.
    let replay = sealed(0, slot, &inst).0;
    assert_eq!(t.batch(&[], vec![], &[garbage(first_one)]).ran, [false]);
    assert_eq!(t.state.ledger.get(&key).unwrap().as_vk().unwrap().nonce, 1);
    let a = t.batch(&[], vec![flow_swap.clone(), flow_swap.clone(), forged, signed, sale], &[garbage(replay)]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, false, true, true]);
    assert_eq!(a.ran, [false]);
    let payer = t.state.ledger.get(&key).unwrap().as_vk().unwrap().clone();
    assert_eq!((payer.nonce, net(&payer.port, NATIVE)), (1, i128::from(SOL - fee)));
    let v = t.state.ledger.get(&owner).unwrap().as_vk().unwrap().clone();
    assert_eq!((v.nonce, v.commitment), (1, wide(&plain)));
    assert_eq!(net(&v.port, NATIVE), i128::from(98 * SOL - order.fee));
    assert!(paid[0] > 0);
    assert_eq!(net(&v.port, proved.key.asset), i128::from(paid[0]));
    assert_eq!(t.state.proved_pool, Some(expected));
    assert_eq!(t.commitment(&proved.at), wide(&expected.commitment()));
    assert_eq!(t.commitment(&pool.notes), wide(&t.state.notes.as_ref().unwrap().commitment()));

    // Out of the shielded account: the change note of the flow-curve spend pays an L1 exit.
    let (_, last_made, _, _) = trader.last.unwrap();
    let change = amm::Owned { note: last_made[1], guard: trader.guard_of(&last_made[1].owner_root), ..owned_notes[0] };
    assert_eq!(change.note.commitment(), flow_spend.made[1]);
    let notes = t.state.notes.clone().unwrap();
    let to = [0x77; 32];
    let exits = |to: [u8; 32]| {
        let spend = notes.exit(&change, key_of(&to), SOL, 9, [0; 4], [5; 24], slot + 2, t.member.profile(), [6; 32]).unwrap();
        let amm::Op::Exit { spend, .. } = spend.leg.op else { panic!("an exit") };
        (MempoolAction::ShieldedExit { to_hex: hex::encode(to), lamports: SOL, fee: 9, spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(record(&spend.made[0])), admission_hex: None }, spend)
    };
    let ((exit, spend), lost) = (exits(to), exits(t.member.instance).0);
    let bare = |with: Option<ShieldedRecordWire>| {
        let mut e = exit.clone();
        let MempoolAction::ShieldedExit { change, .. } = &mut e else { unreachable!() };
        *change = with;
        e
    };
    let a = t.batch(&[], vec![bare(None), bare(Some(record(&spend.made[1]))), lost, exit.clone(), exit, flow_swap], &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, false, false, true, false, false]);
    assert!(a.results[0].as_ref().unwrap_err().contains("without its record"));
    assert!(a.results[2].as_ref().unwrap_err().contains("the vault's own address"));
    assert_eq!(a.exits, [Exit::pay(to, SOL)]);

    // A state that says something else than its ledger does not read.
    let mut other = t.state.clone();
    other.spent = Arc::new(other.spent.iter().take(other.spent.len() - 1).copied().collect::<Vec<_>>().into());
    assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());
    let mut other = t.state.clone();
    other.pool.as_mut().unwrap().fees += 1;
    assert!(DeskState::from_bytes(&t.member, &other.to_bytes()).is_err());

    // Locally a single Ed25519 account can pay the sealed fee and then
    // place the public order. The second signature must use nonce one.
    let local = owner_collection_network(&dir.path().join("local"));
    let m = &local.manifest;
    let env = |who: &str| Env::local_steps(m, &dir.path().join(who));
    let member = env("local-member");
    let state = DeskState::genesis(&member, m).unwrap();
    let mut local = Two::new(env("local-sequencer"), member, state);
    let pool = local.member.pool.clone().unwrap();
    let funds = m.genesis_pool.as_ref().unwrap().pool_lamports;
    let first = local.batch(&[(address_of(&pool.pool), funds)], vec![create], &[]);
    assert!(first.results[0].is_ok());
    local.batch(&[(address_of(&key), 100 * SOL)], vec![], &[]);
    let slot = local.state.ledger.slot + 1;
    let (blind, fee) = sealed(0, slot, &local.member.inst);
    assert_eq!(local.batch(&[], vec![], &[garbage(blind)]).ran, [false]);
    assert_eq!(local.state.ledger.get(&key).unwrap().as_vk().unwrap().nonce, 1);
    let order = Order { pool: wide(&pool.pool), asset: pool.shielded.asset, ask, fee: 500, until: slot + 1 };
    let trade = |nonce| MempoolAction::FissionOrder {
        owner_key: key,
        signer_pubkey_hex: hex::encode(me),
        sell: order.ask.sell,
        amount: order.ask.amount,
        least: order.ask.least,
        fee: order.fee,
        until: order.until,
        signature_hex: hex::encode(user.sign(&order.signed_digest(&local.member.inst, &key, nonce)).to_bytes()),
    };
    let a = local.batch(&[], vec![trade(0), trade(1)], &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, true], "{:?}", a.results);
    let v = local.state.ledger.get(&key).unwrap().as_vk().unwrap().clone();
    assert_eq!((v.nonce, v.commitment), (2, wide(&plain)));
    assert_eq!(net(&v.port, NATIVE), i128::from(98 * SOL - order.fee - fee));
    assert!(net(&v.port, pool.shielded.asset) > 0);
    assert_ne!(local.state.pool, first.after.pool);
}

/// A sealed `ZoleanSupercompilerBounty` envelope opened in a native ledger batch
/// creates & funds a `(SLBC, SLRN)` `KernelContract` (`c*a + c*b`), supercompiles it to `c*(a+b)`,
/// seals with `bounty_hunter::seal` into a `SingleUseTicketEnvelope`, opens via GGM ticket releases
/// into Phase 3 (`run_opened_ggm_bytes`), upgrades the live contract, verifies `Proof::KernelBounty`
/// across wire round-trip and `stripped()`, and pays `prize` to `finder` via L1 exit.
#[test]
fn sealed_kernel_bounty_upgrades_circuit_and_credits_finder_in_node_batch() {
    use panzk_zkvm::solana_squared::bounty::{KernelMove, KernelTerms};
    use panzk_zkvm::solana_squared::bounty_hunter::{Ticket, Weights, seal, supercompile_slbc_slrn};
    use panzk_zkvm::solana_squared::slot_encrypt::{GgmTicketMaster, Release, Setup, open_single_use_ticket, verify_all_ticket_columns};

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);

    // `x = c * a + c * b` on words `c, a, b, lo, hi, lo, hi, x`.
    let u = |xs: &[u32]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
    let form = |ts: &[(u32, bool)]| {
        let terms = ts.iter().flat_map(|(w, d)| [&w.to_le_bytes()[..], if *d { &[1, 1] } else { &[0, 0] }].concat());
        [vec![0; 8], u(&[ts.len() as u32]), terms.collect()].concat()
    };
    let bare = |w: u32| form(&[(w, false)]);
    let sum = [form(&[(5, true), (7, true)]), form(&[(3, true), (7, true)]), form(&[(3, true), (5, true), (3, false), (5, false), (7, true), (7, false)])].concat();
    let muls: Vec<u8> = [0, 1, 3, 4, 0, 2, 5, 6].into_iter().flat_map(bare).collect();
    let old_slbc = [b"SLBC".to_vec(), u(&[1, 8, 4, 1, 2, 0, 0]), u(&[0, 1, 2, 7]), sum, muls].concat();
    let old_slrn = [b"SLRN".to_vec(), u(&[1, 3, 0, 0, 1, 1, 2, 2, 3, 5, 3, 4, 0, 5, 5, 6, 1, 12, 7, 0])].concat();

    let sponsor = SigningKey::from_bytes(&[0x41; 32]);
    let owner = SigningKey::from_bytes(&[0x42; 32]);
    let sponsor_pk = sponsor.verifying_key().to_bytes();
    let owner_pk = owner.verifying_key().to_bytes();
    let sponsor_vk = vk_of(&VkDesc::Signer(sponsor_pk));
    let sponsor_acc = home_of(&sponsor_vk, None, &PLAIN, 0);

    let terms = KernelTerms {
        owner: owner_pk,
        sponsor: sponsor_pk,
        given: 3,
        weights: Weights::default(),
        reward: 10,
        max_steps: 256,
        max_nodes: 256,
        number: 0,
    };
    let mut tw = BinWriter::new();
    crate::wire::write_kernel_bounty_terms(&mut tw, &terms);
    let terms_hex = hex::encode(tw.finish());

    // Batch 1: create sponsor account + create `(SLBC, SLRN)` kernel bounty contract.
    let create_sponsor = MempoolAction::CreateAccount { vk: sponsor_vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(sponsor_pk)) };
    let create_bounty = MempoolAction::KernelBountyCreate { terms_hex, slbc_hex: hex::encode(&old_slbc), slrn_hex: hex::encode(&old_slrn) };
    let b1 = t.batch(&[(address_of(&sponsor_acc), 500_000)], vec![create_sponsor, create_bounty], &[]);
    assert!(b1.results[0].is_ok() && b1.results[1].is_ok(), "{:?}", b1.results);
    let addr_hex = b1.results[1].as_ref().unwrap()["address_hex"].as_str().unwrap().to_string();
    let bounty_addr: [u8; 32] = decode_hex_exact("address_hex", &addr_hex).unwrap();
    let bounty_key = key_of(&bounty_addr);

    // Batch 2: fund the kernel bounty with principal = 5_000 and bounty = 200_000.
    let fund_salt = [1, 2, 3, 4];
    let fund_slot = t.state.ledger.slot + 1;
    let fund_tx = tx_of(&fund_salt, &[], [sponsor_acc, bounty_key].into_iter());
    let fund_leg = Claim::Leg {
        tx: fund_tx,
        key: sponsor_acc,
        commitment: PLAIN,
        moves: Moves::lamports(-205_000),
        before: PLAIN,
        vk: sponsor_vk,
        nonce: 0,
        slot: fund_slot,
    };
    let fund_sig = sponsor.sign(&wide(&fund_leg.digest(&t.member.inst).unwrap())).to_bytes();
    let fund = MempoolAction::KernelBountyFund {
        address_hex: addr_hex.clone(),
        salt: fund_salt,
        principal: 5_000,
        bounty: 200_000,
        fee: 0,
        from: sponsor_acc,
        from_new_commitment: PLAIN,
        auth_hex: hex::encode(fund_sig),
        signer_pubkey_hex: Some(hex::encode(sponsor_pk)),
    };
    let b2 = t.batch(&[], vec![fund], &[]);
    assert!(b2.results[0].is_ok(), "{:?}", b2.results);
    assert_eq!(t.state.kernel_contracts[&bounty_key].1.bounty, 200_000);

    // Supercompile `c*a + c*b -> c*(a+b)` and seal as a real `SingleUseTicketEnvelope` (`ZoleanSupercompilerBounty`).
    let finder = [0x99; 32];
    let up = supercompile_slbc_slrn(&old_slbc, &old_slrn, &terms.weights).unwrap().expect("factors two products");
    let setup = Setup::new_single_use([0x55; 32], 4).unwrap();
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 1, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, 0, 8).unwrap()).collect();
    let roots: Vec<_> = trees.iter().map(|tr| tr.root()).collect();
    let cols: Vec<_> = trees.iter().map(|tr| tr.open_column(0).unwrap()).collect();
    let ticket_keys = verify_all_ticket_columns(&setup, 1, 0, 0, 8, &roots, &cols).unwrap();
    let envelope = seal(
        &up,
        (&old_slbc, &old_slrn),
        bounty_addr,
        finder,
        &terms.weights,
        Ticket { setup: &setup, epoch: 1, slab: 0, index: 0, threshold: 3, keys: &ticket_keys, token: None },
        &[0x77; 32],
    )
    .unwrap();
    let releases: Vec<Release> = masters.iter_mut().take(3).map(|m| m.release_and_puncture(&setup, 0, 0).unwrap().into_release()).collect();
    let (_, opened_bytes) = open_single_use_ticket(&setup, 3, &ticket_keys, &envelope, &releases).unwrap();

    // Batch 3: open the sealed GGM envelope in Phase 3 (`open_tickets` + `opened_ggm_hex`).
    let expected_prize = (up.before.weigh(&terms.weights) - up.after.weigh(&terms.weights))
        .saturating_mul(u128::from(terms.reward))
        .min(200_000) as u64;
    assert!(expected_prize > 0);
    let public = PublicPart {
        slot: t.state.tip.slot + 1,
        inbox: t.state.ledger.inbox,
        prices: [1, 1, 1_000],
        items: vec![MempoolAction::SealedGgEnvelope {
            envelope_wire_hex: hex::encode(envelope.to_bytes()),
            payer_pubkey_hex: None,
            fee: 0,
            fee_signature_hex: None,
        }.into()],
        open_tickets: vec![0],
        opened_ggm_hex: vec![opened_bytes.as_slice().into()],
        ..PublicPart::default()
    };
    let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    let at = (envelope.slab_id, envelope.ticket_j);
    let mut malformed = public.items[0].clone();
    let MempoolAction::SealedGgEnvelope { envelope_wire_hex, .. } = &mut malformed.action else { unreachable!() };
    envelope_wire_hex.clear();
    assert!(draft.offer(&mut t.sequencer, malformed).is_err());
    assert!(!draft.has_offered_ticket(at));
    draft.offer(&mut t.sequencer, public.items[0].clone()).unwrap();
    assert!(draft.has_offered_ticket(at));
    assert!(!Draft::new(&mut t.sequencer, &t.state, &[]).unwrap().has_offered_ticket(at));
    let a = assemble(&mut t.sequencer, &t.state, &public, &[], true).unwrap();
    let b = assemble(&mut t.member, &t.state, &PublicPart::from_bytes(&public.to_bytes()).unwrap(), &[], false).unwrap();
    assert_eq!(a.header, b.header);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert_eq!(a.exits, vec![Exit::pay(finder, expected_prize)], "finder must be paid via L1 exit");
    let after_contract = &a.after.kernel_contracts[&bounty_key].1;
    assert_eq!(after_contract.slbc, up.slbc);
    assert_eq!(after_contract.slrn, up.slrn);
    assert_eq!(after_contract.bounty, 200_000 - expected_prize);
    // Round-trip `DeskState`, `Script`, and `Proof::KernelBounty` through wire & `stripped()`.
    let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
    assert_eq!(again(&mut t.member, &t.state, &told, &a.header).unwrap().to_bytes(), a.after.to_bytes());
    assert_eq!(DeskState::from_bytes(&t.member, &a.after.to_bytes()).unwrap().to_bytes(), a.after.to_bytes());
    let proofs: Vec<Proof> = a.proofs.iter().map(|p| crate::wire::decode_claim_proof(&crate::wire::encode_claim_proof(p).unwrap()).unwrap()).collect();
    assert!(proofs.iter().any(|p| matches!(p, Proof::KernelBounty(_))));
    assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());

    // Tampering with the persisted kernel contract fails `DeskState::from_bytes`.
    let mut tampered = a.after.clone();
    tampered.kernel_contracts.get_mut(&bounty_key).unwrap().1.bounty += 1;
    assert!(DeskState::from_bytes(&t.member, &tampered.to_bytes()).is_err());

    // Batch 4: owner-signed `KernelBountyPay` pays principal out; wrong signer is refused.
    t.state = a.after;
    let nonce = t.state.ledger.get(&bounty_key).unwrap().as_vk().unwrap().nonce;
    let pay_salt = [nonce, 0, 0, 0];
    let pay_to = [0xAA; 32];
    let pay_tx = tx_of(&pay_salt, &[Crossing::value(key_of(&pay_to), 3_000)], std::iter::once(bounty_key));
    let before_pay = t.state.kernel_contracts[&bounty_key].1.clone();
    let (after_pay, _, _) = before_pay.after(&terms, &KernelMove::Pay { lamports: 3_000 }).unwrap();
    let pay_digest = Claim::Leg {
        tx: pay_tx,
        key: bounty_key,
        commitment: short(&after_pay.commitment(&terms).unwrap()),
        moves: Moves::lamports(-3_000),
        before: short(&before_pay.commitment(&terms).unwrap()),
        vk: vk_of(&VkDesc::KernelBounty(terms)),
        nonce,
        slot: t.state.ledger.slot + 1,
    }
    .digest(&t.member.inst)
    .unwrap();
    let pay_digest = wide(&pay_digest);
    let bad_pay = MempoolAction::KernelBountyPay {
        address_hex: addr_hex.clone(),
        to_hex: hex::encode(pay_to),
        lamports: 3_000,
        signature_hex: hex::encode(sponsor.sign(&pay_digest).to_bytes()),
    };
    let good_pay = MempoolAction::KernelBountyPay {
        address_hex: addr_hex,
        to_hex: hex::encode(pay_to),
        lamports: 3_000,
        signature_hex: hex::encode(owner.sign(&pay_digest).to_bytes()),
    };
    let b4 = t.batch(&[], vec![bad_pay, good_pay], &[]);
    assert!(b4.results[0].is_err() && b4.results[1].is_ok(), "{:?}", b4.results);
    assert_eq!(b4.exits, vec![Exit::pay(pay_to, 3_000)]);
    assert_eq!(t.state.kernel_contracts[&bounty_key].1.principal, 2_000);
}

/// In a native ledger batch, the agent takes the brain and creates a treasury exit for the finder.
/// Nobody signs for it. An offer naming a finder other than the one certified does nothing.
#[test]
fn a_sealed_offer_puts_a_cheaper_brain_in_an_agent_and_pays_its_finder() {
    use panzk_zkvm::solana_squared::agent::{BrainAsks, Terms as AgentTerms};
    use panzk_zkvm::solana_squared::bounty_hunter::{Ticket, Weights, seal, supercompile_slbc_slrn};
    use panzk_zkvm::solana_squared::slot_encrypt::{GgmTicketMaster, Release, Setup, open_single_use_ticket, verify_all_ticket_columns};

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);

    let read = |name: &str| std::fs::read(format!("{}/../panzk-zkvm/artifacts/agent_mind/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let old = Brain::load(read("quote.slbc"), read("quote.slrn")).unwrap();
    let (slbc, slrn) = old.parts();
    let asks = BrainAsks { reward: 1_000, weights: Weights::default() };
    let terms = AgentTerms {
        least: 5_000, reserve: 100_000, epoch_cap: 50_000, epoch_slots: 1_000, bounty: 5_000, room: 8, words: 16, lapse: 100, delay: 100, asset_caps: vec![], soon_vks: vec![], asks: Some(asks),
        beacon: panzk_zkvm::solana_squared::agent::Beacon { depth: 6, roots: vec![[1, 2, 3, 4]] },
    };
    let mind = Mind::Vk(old.digest());
    let me = crate::agent::home(&terms, &mind, 0, None);
    let brain = BrainWire { slbc_hex: hex::encode(slbc), slrn_hex: hex::encode(slrn) };
    let patron = SigningKey::from_bytes(&[0x41; 32]);
    let (patron_pk, patron_vk) = (patron.verifying_key().to_bytes(), vk_of(&VkDesc::Signer(patron.verifying_key().to_bytes())));
    let account = home_of(&patron_vk, None, &PLAIN, 0);
    let b1 = t.batch(&[(address_of(&account), 500_000)], vec![
        MempoolAction::CreateAccount { vk: patron_vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(patron_pk)) },
        MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number: 0, brain: Some(brain) },
    ], &[]);
    assert!(b1.results.iter().all(Result::is_ok), "{:?}", b1.results);

    let lamports = 140_000;
    let (fund, slot) = (Move::Fund { from: wide(&account), lamports }, t.state.ledger.slot + 1);
    let word = crate::agent::word(&t.member.inst, &me, &t.state.agents[&me].agent, &fund, 1, &account, -(lamports as i64), (PLAIN, 0, slot), patron_vk).unwrap();
    let with = AgentParty { account, new_commitment: PLAIN, auth_hex: hex::encode(patron.sign(&wide(&word)).to_bytes()), signer_pubkey_hex: Some(hex::encode(patron_pk)) };
    let b2 = t.batch(&[], vec![MempoolAction::AgentMove { address_hex: hex::encode(address_of(&me)), what: AgentAct::Fund { lamports }, number: 1, with: Some(with) }], &[]);
    assert!(b2.results[0].is_ok(), "{:?}", b2.results);
    // What `hunt-bounties` reads: the brain, and what the agent can pay over its reserve.
    let told = crate::agent::brain_offered(&me, &t.state.agents[&me], &t.state.brains, t.state.ledger.slot + 1).unwrap();
    assert_eq!((told["bounty"].as_str(), told["given"].as_str(), told["slbc"].as_str()), (Some("40000"), Some("224"), Some(&hex::encode(slbc)[..])));

    let (finder, thief) = ([0x99; 32], [0x98; 32]);
    let up = supercompile_slbc_slrn(slbc, slrn, &asks.weights).unwrap().expect("one product for two");
    let setup = Setup::new_single_use([0x55; 32], 4).unwrap();
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 1, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, 0, 8).unwrap()).collect();
    let roots: Vec<_> = trees.iter().map(|tr| tr.root()).collect();
    let mut sealed = |index: u32, named: [u8; 32]| {
        let cols: Vec<_> = trees.iter().map(|tr| tr.open_column(index).unwrap()).collect();
        let keys = verify_all_ticket_columns(&setup, 1, 0, index, 8, &roots, &cols).unwrap();
        let ticket = Ticket { setup: &setup, epoch: 1, slab: 0, index, threshold: 3, keys: &keys, token: None };
        let envelope = seal(&up, (slbc, slrn), address_of(&me), finder, &asks.weights, ticket, &[0x77 + index as u8; 32]).unwrap();
        let releases: Vec<Release> = masters.iter_mut().take(3).map(|m| m.release_and_puncture(&setup, 0, index).unwrap().into_release()).collect();
        let (_, open) = open_single_use_ticket(&setup, 3, &keys, &envelope, &releases).unwrap();
        let SealedPayload::ZoleanSupercompilerBounty { bounty_account, claimed_wcet_cycles, slbc_bytes, slrn_bytes, ratchet_cert_bytes, .. } = SealedPayload::from_bytes(&open).unwrap() else { unreachable!() };
        let payload = SealedPayload::ZoleanSupercompilerBounty { bounty_account, submitter_owner: named, claimed_wcet_cycles, slbc_bytes, slrn_bytes, ratchet_cert_bytes };
        (envelope, payload.to_bytes())
    };
    let mut offer = |t: &mut Two, index: u32, named: [u8; 32]| {
        let (envelope, open) = sealed(index, named);
        let public = PublicPart {
            slot: t.state.tip.slot + 1, inbox: t.state.ledger.inbox, prices: [1, 1, 1_000],
            items: vec![MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(envelope.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None }.into()],
            open_tickets: vec![index.into()], opened_ggm_hex: vec![open.into()], ..PublicPart::default()
        };
        let a = assemble(&mut t.sequencer, &t.state, &public, &[], true).unwrap();
        let b = assemble(&mut t.member, &t.state, &PublicPart::from_bytes(&public.to_bytes()).unwrap(), &[], false).unwrap();
        assert_eq!(a.header, b.header);
        a
    };
    let stolen = offer(&mut t, 0, thief);
    assert!(stolen.exits.is_empty());
    assert_eq!(stolen.after.agents[&me].agent, t.state.agents[&me].agent, "an offer under another name does nothing");

    let a = offer(&mut t, 1, finder);
    assert_eq!(a.exits, vec![Exit::pay(finder, 40_000)], "all that is over the reserve, and to the finder");
    let new = Brain::load(up.slbc.clone(), up.slrn.clone()).unwrap();
    let after = &a.after.agents[&me].agent;
    assert_eq!((&after.mind, after.treasury, after.spent), (&Mind::Vk(new.digest()), terms.reserve, 40_000));
    // Everybody who checks the batch has the new brain from it, and the state is the same after a restart.
    let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
    assert_eq!(again(&mut t.member, &t.state, &told, &a.header).unwrap().to_bytes(), a.after.to_bytes());
    assert_eq!(DeskState::from_bytes(&t.member, &a.after.to_bytes()).unwrap().brains[&new.digest()].parts(), new.parts());
    let proofs: Vec<Proof> = a.proofs.iter().map(|p| crate::wire::decode_claim_proof(&crate::wire::encode_claim_proof(p).unwrap()).unwrap()).collect();
    assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());
}

/// On a proof-settled network (`L1ExecutionKind::in_room`), `SovereignBook` proves `Mind::Reflex`
/// moves only: creating a `Mind::Vk` agent with `BrainAsks` and submitting a sealed
/// `ZoleanSupercompilerBounty` / `AgentAct::Improve` offer to an agent are refused by name at
/// admission before certification, and `venue_modes` never reports `L1Proof` for a `Mind::Vk` agent.
#[test]
fn mind_vk_brain_asks_and_sealed_offer_are_refused_by_name_on_proof_network() {
    use panzk_zkvm::solana_squared::agent::{BrainAsks, Terms as AgentTerms};
    use panzk_zkvm::solana_squared::bounty_hunter::{Ticket, Weights, seal, supercompile_slbc_slrn};
    use panzk_zkvm::solana_squared::slot_encrypt::{GgmTicketMaster, Release, Setup, open_single_use_ticket, verify_all_ticket_columns};

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 4, max_rounds: 1, ticket_bits: 0, pool: false,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), m).unwrap());
    let beacon = m.agent_beacon.as_ref().unwrap().beacon().unwrap();
    let shape = m.agent_shape().unwrap().expect("proved agent shape");

    let read = |name: &str| std::fs::read(format!("{}/../panzk-zkvm/artifacts/agent_mind/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let old = Brain::load(read("quote.slbc"), read("quote.slrn")).unwrap();
    let (slbc, slrn) = old.parts();
    let asks = BrainAsks { reward: 1_000, weights: Weights::default() };
    let terms_vk = AgentTerms {
        least: 5_000, reserve: 100_000, epoch_cap: 50_000, epoch_slots: 1_000, bounty: 5_000, room: 8, words: 16, lapse: 100, delay: 100,
        asset_caps: vec![], soon_vks: vec![], asks: Some(asks), beacon: beacon.clone(),
    };
    let mind_vk = Mind::Vk(old.digest());
    let brain = BrainWire { slbc_hex: hex::encode(slbc), slrn_hex: hex::encode(slrn) };
    let bad_create = MempoolAction::AgentCreate {
        terms_hex: hex::encode(terms_vk.to_bytes()), mind_hex: hex::encode(mind_vk.to_bytes()), number: 0, brain: Some(brain.clone()),
    };
    let r1 = t.batch(&[], vec![bad_create], &[]);
    let err1 = r1.results[0].as_ref().unwrap_err();
    assert!(err1.contains("no price for a brain"), "expected named BrainAsks refusal on L1ZkProof, got: {err1}");
    assert!(t.state.agents.is_empty());

    // Without BrainAsks, Mind::Vk itself is still refused by name on L1ZkProof.
    let terms_vk_no_asks = AgentTerms { asks: None, ..terms_vk.clone() };
    let bad_vk = MempoolAction::AgentCreate {
        terms_hex: hex::encode(terms_vk_no_asks.to_bytes()), mind_hex: hex::encode(mind_vk.to_bytes()), number: 1, brain: Some(brain),
    };
    let r2 = t.batch(&[], vec![bad_vk], &[]);
    let err2 = r2.results[0].as_ref().unwrap_err();
    assert!(err2.contains("has a reflex"), "expected named Mind::Vk refusal on L1ZkProof, got: {err2}");

    // A valid Mind::Reflex agent IS admitted under SovereignBook, reports L1Proof in venue_modes,
    // and refuses a sealed ZoleanSupercompilerBounty / AgentAct::Improve offer by name on L1ZkProof.
    let terms_reflex = AgentTerms { asks: None, ..terms_vk.clone() };
    let mind_reflex = crate::agent::answers(128, 100);
    let agent_key = crate::agent::home(&terms_reflex, &mind_reflex, 2, Some(shape));
    let good_create = MempoolAction::AgentCreate {
        terms_hex: hex::encode(terms_reflex.to_bytes()), mind_hex: hex::encode(mind_reflex.to_bytes()), number: 2, brain: None,
    };
    let r3 = t.batch(&[], vec![good_create], &[]);
    assert!(r3.results[0].is_ok(), "{:?}", r3.results);

    // Sealed ZoleanSupercompilerBounty targeting this agent is refused by name on L1ZkProof.
    let finder = [0x99; 32];
    let up = supercompile_slbc_slrn(slbc, slrn, &asks.weights).unwrap().expect("one product for two");
    let setup = Setup::new_single_use([0x55; 32], 4).unwrap();
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 1, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, 0, 8).unwrap()).collect();
    let roots: Vec<_> = trees.iter().map(|tr| tr.root()).collect();
    let cols: Vec<_> = trees.iter().map(|tr| tr.open_column(0).unwrap()).collect();
    let keys = verify_all_ticket_columns(&setup, 1, 0, 0, 8, &roots, &cols).unwrap();
    let ticket = Ticket { setup: &setup, epoch: 1, slab: 0, index: 0, threshold: 3, keys: &keys, token: None };
    let envelope = seal(&up, (slbc, slrn), address_of(&agent_key), finder, &asks.weights, ticket, &[0x77; 32]).unwrap();
    let releases: Vec<Release> = masters.iter_mut().take(3).map(|m| m.release_and_puncture(&setup, 0, 0).unwrap().into_release()).collect();
    let (_, open) = open_single_use_ticket(&setup, 3, &keys, &envelope, &releases).unwrap();
    let public = PublicPart {
        slot: t.state.tip.slot + 1, inbox: t.state.ledger.inbox, prices: [1, 1, 1_000],
        items: vec![MempoolAction::SealedGgEnvelope { envelope_wire_hex: hex::encode(envelope.to_bytes()), payer_pubkey_hex: None, fee: 0, fee_signature_hex: None }.into()],
        open_tickets: vec![0], opened_ggm_hex: vec![open.into()], ..PublicPart::default()
    };
    let a = assemble(&mut t.sequencer, &t.state, &public, &[], true).unwrap();
    assert!(a.exits.is_empty(), "refused brain bounty offer must produce no exit");
    assert_eq!(a.after.agents[&agent_key].agent, t.state.agents[&agent_key].agent);

    // Direct AgentAct::Improve also returns the explicit named refusal on L1ZkProof.
    let improve_act = MempoolAction::AgentMove {
        address_hex: hex::encode(address_of(&agent_key)),
        what: AgentAct::Improve {
            brain: BrainWire { slbc_hex: hex::encode(&up.slbc), slrn_hex: hex::encode(&up.slrn) },
            certificate_hex: hex::encode(up.certificate(slbc, slrn, &finder)),
            finder_hex: hex::encode(finder),
            least: 0,
        },
        number: 9,
        with: None,
    };
    let r4 = t.batch(&[], vec![improve_act], &[]);
    let err4 = r4.results[0].as_ref().unwrap_err();
    assert!(err4.contains("refuses Mind::Vk BrainAsks improvement offers"), "unexpected improve refusal: {err4}");

    // venue_modes reports L1Proof for the provable reflex agent, and Unproved if an agent's mind/terms are Mind::Vk/BrainAsks.
    let vps = crate::core::venue_modes::venue_proofs(&t.member, &t.state);
    assert!(vps.iter().any(|r| r["venue"] == "agent" && r["address"] == hex::encode(address_of(&agent_key)) && r["proofMode"] == "l1_proof"), "{vps:?}");
    let mut synthetic = t.state.clone();
    synthetic.agents.insert([9; 4], AgentKept { terms: terms_vk, agent: Agent::new(mind_vk), last: None });
    let vps_vk = crate::core::venue_modes::venue_proofs(&t.member, &synthetic);
    assert!(vps_vk.iter().any(|r| r["venue"] == "agent" && r["address"] == hex::encode(address_of(&[9; 4])) && r["proofMode"] == "unproved"), "{vps_vk:?}");
}

fn weth9_node_words(bytes: &[u8]) -> Vec<u64> {
    assert_eq!(bytes.len() % 8, 0, "partial WETH9 fixture word");
    bytes.chunks_exact(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect()
}

/// The proof book refuses a registered EVM account without a recursive program proof.
/// In a native batch the WETH9 circuit, ledger and shielded pool commit together.
/// A one-unit imbalance, bad signature or different token semantics undo the transaction.
#[test]
fn atomic_zksvm_zkevm_drgpool5_transaction_settles_and_refuses_imbalance_or_spoofed_token() {
    use panzk_zkvm::solana_squared::evm_vk_account::{
        EvmProof, Terms as EvmTerms, Transfer as EvmTransfer, Vault as EvmVault, BatchZkProof, posted as evm_posted,
    };
    use panzk_zkvm::solana_squared::shielded_note::{Owned as OwnedNote, note_asset, owner_of};

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let payer = SigningKey::from_bytes(&[0x31; 32]);
    let payer_pk = payer.verifying_key().to_bytes();
    let payer_vk = vk_of(&VkDesc::Signer(payer_pk));
    let payer_acc = home_of(&payer_vk, None, &PLAIN, 0);

    // scripts/emit-all dregg/weth9-node runs Weth9BlockCircuit.receive on the key,
    // then serializes the circuit from the returned plan and lanes. Pin both files here
    // before using the resulting circuit digest in the account terms.
    use sha2::{Digest as _, Sha256};
    let key = include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.key");
    let slcl = include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.slcl");
    assert_eq!(hex::encode(Sha256::digest(key)), "8cd10e4e27289b4b07f65b8b87238f205dbd4744088c16032ff2689d61733744");
    assert_eq!(hex::encode(Sha256::digest(slcl)), "9f81ca4ff419dc34aa3f845f682448cfeed370a3b7d16e054de4a1403c50fea4");
    let circuit = load_evm_circuit(slcl).unwrap();
    let pub_io: [u64; 17] = weth9_node_words(include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.pub")).try_into().unwrap();
    let witness = weth9_node_words(include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.wit"));
    let posted = weth9_node_words(include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.posted"));
    circuit.check_witness(&pub_io, &witness).expect("emitted witness satisfies the batch and its calls");

    let token = decode_hex_exact("WETH9", "c02aaa39b223fe8d0a0e5c4f27ead9083c756cc2").unwrap();
    let reserve = [0x10u8; 20];
    let alice = [0xA1u8; 20];
    let gwei = 1_000_000_000u64;
    let mut evm_terms = EvmTerms::weth9(1, token, reserve, NATIVE, gwei);
    let mut supply = [0u8; 32];
    supply[16..].copy_from_slice(&(1_000_000u128 * u128::from(gwei)).to_be_bytes());

    // The Lean receiver supplies the circuit pin, the full account digests and their step names.
    let names: &[u8; 350] = include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.names");
    let [pin, vk, named_vk, before, named_before, after, named_after]: [Digest; 7] = names.as_chunks::<50>().0.try_into().unwrap();
    assert_eq!(*circuit.digest50(), pin);
    evm_terms.circuit = Some(pin);
    assert_eq!(evm_terms.vk(), vk);
    assert_eq!(wide(&short(&vk)), named_vk);

    // Batch 1 funds the payer and admits the emitted WETH9 circuit for the EVM account.
    let create_payer = MempoolAction::CreateAccount {
        vk: payer_vk,
        commitment: PLAIN,
        number: 0,
        signer_pubkey_hex: Some(hex::encode(payer_pk)),
    };
    let create_evm = MempoolAction::EvmAccountCreate {
        terms_hex: hex::encode(evm_terms.to_bytes()),
        initial_supply_hex: Some(hex::encode(supply)),
        initial_root_hex: None,
        circuit_slcl_hex: Some(hex::encode(slcl)),
        number: 0,
    };
    // Pinning the native circuit alone cannot admit the account in a proof batch.
    let mut proof = Two::proof(m, dir.path());
    let denied = proof.batch(&[], vec![create_evm.clone()], &[]);
    assert_eq!(denied.results[0].as_ref().unwrap_err(), "a registered EVM account requires a circuit and a recursive program proof");
    assert!(proof.state.evm_circuits.is_empty());

    let mut unpinned = create_evm.clone();
    let MempoolAction::EvmAccountCreate { terms_hex, .. } = &mut unpinned else { unreachable!() };
    *terms_hex = hex::encode(EvmTerms { circuit: None, ..evm_terms }.to_bytes());
    let refused = t.batch(&[], vec![unpinned], &[]);
    assert!(refused.results[0].as_ref().is_err_and(|e| e.contains("pin")), "{:?}", refused.results);
    assert!(t.state.evm_circuits.is_empty());
    let b1 = t.batch(&[(address_of(&payer_acc), 20_000)], vec![create_payer, create_evm], &[]);
    assert!(b1.results[0].is_ok() && b1.results[1].is_ok(), "{:?}", b1.results);
    let evm_key: Root = serde_json::from_value(b1.results[1].as_ref().unwrap()["account"].clone()).unwrap();
    assert_eq!(t.state.evm_circuits[&pin].source_bytes(), slcl.as_slice());
    assert_eq!(t.state.ledger.get(&evm_key).unwrap().as_vk().unwrap().vk, named_vk);
    let pool_notes_key = t.member.pool.as_ref().unwrap().notes;

    // Batch 2: shield a 1_000-lamport DRGPOOL5 note from payer.
    let (sk, guard) = ([0x51; 32], [0x62; 32]);
    let note_salt = [0x09; 24];
    let note = DrgPool5Note::standard(note_asset(NATIVE), 1_000, owner_of(&sk, &guard), note_salt);
    let owned = OwnedNote { note, key: sk, guard };
    let shield_salt = amm::shield_salt(&[note], 0);
    let shield_tx = tx_of(&shield_salt, &[], [payer_acc, pool_notes_key].into_iter());
    let shield_leg = Claim::Leg {
        tx: shield_tx,
        key: payer_acc,
        commitment: PLAIN,
        moves: Moves::lamports(-1_000),
        before: PLAIN,
        vk: payer_vk,
        nonce: 0,
        slot: t.state.tip.slot + 1,
    };
    let shield_sig = payer.sign(&wide(&shield_leg.digest(&t.member.inst).unwrap())).to_bytes();
    let shield_act = MempoolAction::Shield {
        from: payer_acc,
        from_new_commitment: PLAIN,
        notes: vec![PaidNote { asset: NATIVE, amount: 1_000, owner_hex: hex::encode(owner_of(&sk, &guard)), salt_hex: hex::encode(note_salt) }],
        records: vec![a_record(&note.commitment())],
        fee: 0,
        auth_hex: hex::encode(shield_sig),
        signer_pubkey_hex: Some(hex::encode(payer_pk)),
    };
    let b2 = t.batch(&[], vec![shield_act], &[]);
    assert!(b2.results[0].is_ok(), "{:?}", b2.results);

    // Batch 3: ONE atomic 3-leg zkSVM (70 + 5 fee) + DRGPOOL5 (530) -> zkEVM Weth9 (+600) transaction!
    let mut amt = [0u8; 32];
    amt[16..].copy_from_slice(&(600u128 * u128::from(gwei)).to_be_bytes());
    let xfers = vec![EvmTransfer { from: reserve, to: alice, amount: amt }];
    let v0 = EvmVault::new(evm_terms, supply).unwrap();
    let v1 = v0.follow(&xfers).unwrap();
    let step = v0.step(xfers.clone());
    let ran = step.run(&evm_terms).unwrap();
    assert_eq!((ran.root, ran.moved), (v1.root(), 600));
    // Independently replay the transfer through the direct MPT branch. All 17 public
    // words (including both roots) and all posted words must match the Lean fixture.
    assert_eq!(posted, evm_posted(&xfers).unwrap());
    assert_eq!(pub_io.as_slice(), step.public_words(&evm_terms, &ran));
    assert_eq!(v0.commitment(), before);
    assert_eq!(wide(&short(&before)), named_before);
    assert_eq!(t.commitment(&evm_key), named_before);
    let zk = BatchZkProof::prove(&circuit, pub_io, &witness, posted, 0, t.member.profile(), [0x44; 32]).unwrap();
    let evm_proof = EvmProof::from_zk(zk.clone(), vec![], vec![]);

    let atomic_salt = [0xAA, 0xBB, 0xCC, 0xDD];
    let atomic_slot = t.state.tip.slot + 1;
    let atomic_tx = tx_of(&atomic_salt, &[], [payer_acc, evm_key, pool_notes_key].into_iter());
    let payer_leg = Claim::Leg {
        tx: atomic_tx,
        key: payer_acc,
        commitment: PLAIN,
        moves: Moves::lamports(-75),
        before: PLAIN,
        vk: payer_vk,
        nonce: 1,
        slot: atomic_slot,
    };
    let payer_sig = payer.sign(&wide(&payer_leg.digest(&t.member.inst).unwrap())).to_bytes();
    let spend = t.state.notes.as_ref().unwrap().pay_out(&owned, 530, &atomic_tx, [0x33; 24], t.member.profile(), [0x88; 32]).unwrap();
    let change_rec = a_record(&spend.made[0]);
    let good_step = MempoolAction::EvmAccountStep {
        account: evm_key,
        salt: atomic_salt,
        fee: 5,
        moved: 600,
        after_root_hex: hex::encode(v1.root()),
        evm_proof_hex: hex::encode(evm_proof.to_bytes()),
        payer: Some(EvmPayerWire {
            account: payer_acc,
            new_commitment: PLAIN,
            amount_delta: -70,
            lamports_delta: 0,
            signer_pubkey_hex: hex::encode(payer_pk),
            signature_hex: hex::encode(payer_sig),
        }),
        pool_spend: Some(EvmPoolSpendWire {
            spend_wire_hex: hex::encode(spend.to_bytes()),
            out: 530,
            change: Some(change_rec),
            admission_hex: None,
        }),
    };

    // Refusal checks BEFORE settlement: 1-unit imbalance and wrong signature must atomically revert all 3 accounts.
    let mut imbalanced = good_step.clone();
    if let MempoolAction::EvmAccountStep { payer: Some(ref mut p), .. } = imbalanced {
        p.amount_delta = -69;
    }
    let mut bad_sig = good_step.clone();
    if let MempoolAction::EvmAccountStep { payer: Some(ref mut p), .. } = bad_sig {
        let mut raw = hex::decode(&p.signature_hex).unwrap();
        raw[0] ^= 1;
        p.signature_hex = hex::encode(raw);
    }
    let public_bad = PublicPart {
        slot: t.state.tip.slot + 1,
        inbox: t.state.ledger.inbox,
        prices: [1, 1, 1_000],
        items: vec![imbalanced.into(), bad_sig.into()],
        ..PublicPart::default()
    };
    let bad_a = assemble(&mut t.sequencer, &t.state, &public_bad, &[], true).unwrap();
    assert!(bad_a.results[0].is_err() && bad_a.results[1].is_err());
    assert_eq!(bad_a.after.evm_accounts[&evm_key].seq, 0);
    assert_eq!(net(&bad_a.after.ledger.get(&payer_acc).unwrap().holds(), NATIVE), 19_000);

    // Now settle the valid atomic 3-leg zkSVM × zkEVM × DRGPOOL5 transaction on sequencer + committee member!
    let public_ok = PublicPart {
        slot: t.state.tip.slot + 1,
        inbox: t.state.ledger.inbox,
        prices: [1, 1, 1_000],
        items: vec![good_step.into()],
        ..PublicPart::default()
    };
    let a = assemble(&mut t.sequencer, &t.state, &public_ok, &[], true).unwrap();
    let b = assemble(&mut t.member, &t.state, &PublicPart::from_bytes(&public_ok.to_bytes()).unwrap(), &[], false).unwrap();
    assert_eq!(a.header, b.header);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert_eq!(a.results[0].as_ref().unwrap()["zk"], json!(true));
    assert_eq!(net(&a.after.ledger.get(&payer_acc).unwrap().holds(), NATIVE), 18_925);
    assert_eq!(net(&a.after.ledger.get(&evm_key).unwrap().holds(), NATIVE), 600);
    assert_eq!(net(&a.after.ledger.get(&pool_notes_key).unwrap().holds(), NATIVE), 470);
    assert_eq!(a.after.evm_accounts[&evm_key].seq, 1);
    assert_eq!(a.after.evm_accounts[&evm_key].root, v1.root());
    assert_eq!(v1.commitment(), after);
    assert_eq!(wide(&short(&after)), named_after);
    assert_eq!(a.after.ledger.get(&evm_key).unwrap().as_vk().unwrap().commitment, named_after);
    assert_eq!(a.after.evm_accounts[&evm_key].vault.as_ref().unwrap().balance(&alice), Ok(amt));

    // Wire roundtrips: Script + again(), DeskState, Proof::EvmAccount (tag 25), and stripped() verification.
    let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
    assert_eq!(again(&mut t.member, &t.state, &told, &a.header).unwrap().to_bytes(), a.after.to_bytes());
    assert_eq!(DeskState::from_bytes(&t.member, &a.after.to_bytes()).unwrap().to_bytes(), a.after.to_bytes());
    let proofs: Vec<Proof> = a.proofs.iter().map(|p| crate::wire::decode_claim_proof(&crate::wire::encode_claim_proof(p).unwrap()).unwrap()).collect();
    assert!(proofs.iter().any(|p| matches!(p, Proof::EvmAccount(_))));
    assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());

    // No account is of a code that nothing is proved of, and an account of USDC does not move by a proof of WETH9's.
    t.state = a.after;
    let spoof_terms = EvmTerms { code: [0xEE; 32], ..evm_terms };
    let spoof_create = MempoolAction::EvmAccountCreate {
        terms_hex: hex::encode(spoof_terms.to_bytes()),
        initial_supply_hex: None,
        initial_root_hex: Some(hex::encode(v0.root())),
        circuit_slcl_hex: None,
        number: 1,
    };
    let usdc_create = MempoolAction::EvmAccountCreate {
        terms_hex: hex::encode(EvmTerms { circuit: Some(pin), ..EvmTerms::usdc_on_base(reserve, NATIVE, [0xAD; 20]) }.to_bytes()),
        initial_supply_hex: None,
        initial_root_hex: Some(hex::encode(v0.root())),
        circuit_slcl_hex: None,
        number: 1,
    };
    let b4 = t.batch(&[], vec![spoof_create, usdc_create], &[]);
    assert!(b4.results[0].as_ref().is_err_and(|e| e.contains("nothing is proved")), "{:?}", b4.results);
    assert!(b4.results[1].is_ok(), "{:?}", b4.results);
    let spoof_key: Root = serde_json::from_value(b4.results[1].as_ref().unwrap()["account"].clone()).unwrap();
    let spoof_step = MempoolAction::EvmAccountStep {
        account: spoof_key,
        salt: [1, 1, 1, 1],
        fee: 0,
        moved: 600,
        after_root_hex: hex::encode(v1.root()),
        evm_proof_hex: hex::encode(EvmProof::from_zk(zk, vec![], vec![]).to_bytes()),
        payer: None,
        pool_spend: None,
    };
    let b5 = t.batch(&[], vec![spoof_step], &[]);
    assert!(
        b5.results[0].as_ref().is_err_and(|e| e.contains("evm account proof refused")),
        "{:?}",
        b5.results[0]
    );
}

/// USDC on Base, from the state that Base's settlement contract had confirmed: an account here pays the network's dollars, a shielded note pays lamports to
/// that account, and the reserve's USDC moves on Base's state by the proof of a circuit that Lean made of the token's deployed bytes. The three are one
/// transaction: with any part of it off, no account, note or root of any of them changes.
#[test]
fn dollars_a_shielded_note_and_usdc_on_base_move_in_one_transaction() {
    use panzk_zkvm::solana_squared::evm_vk_account::{BatchZkProof, Terms as EvmTerms};
    use panzk_zkvm::solana_squared::shielded_note::{Owned as OwnedNote, note_asset, owner_of};

    let artifact = |ext: &str| {
        let path = format!("{}/../../../dreggference/crates/dreggference-sdk/artifacts/evm/usdc_base.{ext}", env!("CARGO_MANIFEST_DIR"));
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all dregg/usdc-base)"))
    };
    let slcl = artifact("slcl");
    let circuit = load_evm_circuit(&slcl).unwrap();
    let public: [u64; 17] = weth9_node_words(&artifact("pub")).try_into().unwrap();
    let (witness, posted) = (weth9_node_words(&artifact("wit")), weth9_node_words(&artifact("posted")));
    circuit.check_witness(&public, &witness).unwrap();
    let fixture: Value = serde_json::from_str(include_str!("../../../../../dreggference/fixtures/evm/base-usdc-transfer.json")).unwrap();
    let bytes = |v: &Value| hex::decode(format!("{:0>40}", v.as_str().unwrap().trim_start_matches("0x"))).unwrap();
    let address = |v: &Value| -> [u8; 20] { bytes(v).try_into().unwrap() };
    let root: [u8; 32] = bytes(&fixture["stateRoot"]).try_into().unwrap();
    let after_root: [u8; 32] = public[4..8].iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>().try_into().unwrap();
    assert_eq!(public[..4].iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>(), root);
    let admin = address(&fixture["accounts"][0]["storageProof"][0]["value"]);

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let dollars = pool.shielded.asset;
    let terms = EvmTerms { circuit: Some(*circuit.digest50()), ..EvmTerms::usdc_on_base(address(&fixture["sender"]), dollars, admin) };

    // The payer has lamports, changes some for dollars and shields a note.
    let payer = SigningKey::from_bytes(&[0x31; 32]);
    let pk = payer.verifying_key().to_bytes();
    let vk = vk_of(&VkDesc::Signer(pk));
    let me = home_of(&vk, None, &PLAIN, 0);
    let create = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(pk)) };
    let create_evm = MempoolAction::EvmAccountCreate {
        terms_hex: hex::encode(terms.to_bytes()),
        initial_supply_hex: None,
        initial_root_hex: Some(hex::encode(root)),
        circuit_slcl_hex: Some(hex::encode(&slcl)),
        number: 0,
    };
    let lamports = m.genesis_pool.as_ref().unwrap().pool_lamports;
    let b = t.batch(&[(address_of(&pool.pool), lamports), (address_of(&me), 20 * SOL)], vec![create, create_evm], &[]);
    assert!(b.results.iter().all(Result::is_ok), "{:?}", b.results);
    let base: Root = serde_json::from_value(b.results[1].as_ref().unwrap()["account"].clone()).unwrap();
    assert_eq!(t.commitment(&base), wide(&short(&terms.commit(&root, 0))));

    let until = t.state.ledger.slot + 1;
    let order = Order { pool: wide(&pool.pool), asset: dollars, ask: Ask { sell: false, amount: 2 * SOL, least: 1_250_000 }, fee: 500, until };
    let trade = MempoolAction::FissionOrder {
        owner_key: me, signer_pubkey_hex: hex::encode(pk), sell: false, amount: 2 * SOL, least: 1_250_000, fee: 500, until,
        signature_hex: hex::encode(payer.sign(&order.signed_digest(&t.member.inst, &me, 0)).to_bytes()),
    };
    let b = t.batch(&[], vec![trade], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);

    let sign = |t: &Two, tx: Root, moves: Moves| {
        let nonce = t.state.ledger.get(&me).unwrap().as_vk().unwrap().nonce;
        let leg = Claim::Leg { tx, key: me, commitment: PLAIN, moves, before: PLAIN, vk, nonce, slot: t.state.tip.slot + 1 };
        hex::encode(payer.sign(&wide(&leg.digest(&t.member.inst).unwrap())).to_bytes())
    };
    let (sk, guard) = ([0x51; 32], [0x62; 32]);
    let note = DrgPool5Note::standard(note_asset(NATIVE), 1_000, owner_of(&sk, &guard), [0x09; 24]);
    let shield = MempoolAction::Shield {
        from: me,
        from_new_commitment: PLAIN,
        notes: vec![PaidNote { asset: NATIVE, amount: 1_000, owner_hex: hex::encode(owner_of(&sk, &guard)), salt_hex: hex::encode([0x09; 24]) }],
        records: vec![a_record(&note.commitment())],
        fee: 0,
        auth_hex: sign(&t, tx_of(&amm::shield_salt(&[note], 1), &[], [me, pool.notes].into_iter()), Moves::lamports(-1_000)),
        signer_pubkey_hex: Some(hex::encode(pk)),
    };
    let b = t.batch(&[], vec![shield], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);

    // 1.25 dollars to the reserve's holder on Base, 530 lamports out of the note to the payer, and 5 for the ledger.
    let (salt, slot) = ([0xAA, 0xBB, 0xCC, 0xDD], t.state.tip.slot + 1);
    let tx = tx_of(&salt, &[], [me, base, pool.notes].into_iter());
    let owned = OwnedNote { note, key: sk, guard };
    let spend = t.state.notes.as_ref().unwrap().pay_out(&owned, 530, &tx, [0x33; 24], t.member.profile(), [0x88; 32]).unwrap();
    let zk = BatchZkProof::prove(&circuit, public, &witness, posted, 0, t.member.profile(), [0x44; 32]).unwrap();
    // The parts that a transaction may get wrong.
    #[derive(Clone)]
    struct Parts { zk: BatchZkProof, spend: amm::Spend, paid: i64, lamports: i64, out: u64, moved: i64, after: [u8; 32], signature: String }
    let good = Parts {
        signature: sign(&t, tx, Moves { lamports: 525, asset: dollars, amount: -1_250_000 }),
        zk, spend, paid: -1_250_000, lamports: 530, out: 530, moved: 1_250_000, after: after_root,
    };
    let action = |p: &Parts| MempoolAction::EvmAccountStep {
        account: base,
        salt,
        fee: 5,
        moved: p.moved,
        after_root_hex: hex::encode(p.after),
        evm_proof_hex: hex::encode(EvmProof::from_zk(p.zk.clone(), vec![], vec![]).to_bytes()),
        payer: Some(EvmPayerWire {
            account: me, new_commitment: PLAIN, amount_delta: p.paid, lamports_delta: p.lamports, signer_pubkey_hex: hex::encode(pk), signature_hex: p.signature.clone(),
        }),
        pool_spend: Some(EvmPoolSpendWire { spend_wire_hex: hex::encode(p.spend.to_bytes()), out: p.out, change: Some(a_record(&p.spend.made[0])), admission_hex: None }),
    };

    // One part wrong at a time, each signed for what it says where the payer's part is.
    let signed = |mut p: Parts| {
        p.signature = sign(&t, tx, Moves { lamports: p.lamports - 5, asset: dollars, amount: p.paid });
        p
    };
    let mut wrong = vec![
        signed(Parts { paid: -1_249_999, ..good.clone() }),
        signed(Parts { lamports: 531, ..good.clone() }),
        Parts { signature: sign(&t, tx, Moves::lamports(525)), ..good.clone() },
        Parts { out: 531, ..good.clone() },
        Parts { moved: 1_250_001, ..good.clone() },
        Parts { after: root, ..good.clone() },
    ];
    let mut p = good.clone();
    p.spend.nullifiers.swap(0, 1);
    wrong.push(p);
    let mut p = good.clone();
    p.zk.pub_io[4] ^= 1;
    p.after[0] ^= 1;
    wrong.push(p);
    let mut p = good.clone();
    *p.zk.posted.last_mut().unwrap() ^= 1;
    wrong.push(p);
    let public = |items: Vec<MempoolAction>| PublicPart {
        slot, inbox: t.state.ledger.inbox, prices: [1, 1, 1_000], items: items.into_iter().map(Into::into).collect(), ..PublicPart::default()
    };
    let nothing = assemble(&mut t.sequencer, &t.state, &public(vec![]), &[], true).unwrap();
    let bad = assemble(&mut t.sequencer, &t.state, &public(wrong.iter().map(action).collect()), &[], true).unwrap();
    for (i, r) in bad.results.iter().enumerate() {
        println!("part {i}: {}", r.as_ref().expect_err("a transaction with a part that is wrong"));
    }
    assert_eq!(bad.results.len(), wrong.len());
    // The state is that of a batch that nobody asked anything of, so no leg of any was done.
    for k in [me, base, pool.notes] {
        assert_eq!(bad.after.ledger.get(&k), t.state.ledger.get(&k));
    }
    assert_eq!((bad.after.evm_accounts[&base].root, bad.after.evm_accounts[&base].seq), (root, 0));
    assert_eq!(bad.after.ledger.commitment(), nothing.after.ledger.commitment());
    assert_eq!(bad.after.notes.as_ref().unwrap().commitment(), t.state.notes.as_ref().unwrap().commitment());

    // The whole of it is done, by whoever makes the batch again and whoever reads its proofs too.
    let held = |s: &DeskState, k: &Root, a| net(&s.ledger.get(k).unwrap().holds(), a);
    let before = t.state.clone();
    let b = t.batch(&[], vec![action(&good)], &[]);
    assert_eq!(b.results[0].as_ref().unwrap()["zk"], json!(true));
    let change = |k: &Root, a| held(&t.state, k, a) - held(&before, k, a);
    assert_eq!((change(&me, dollars), change(&me, NATIVE)), (-1_250_000, 525));
    assert_eq!((change(&base, dollars), change(&base, NATIVE)), (1_250_000, 0));
    assert_eq!((change(&pool.notes, dollars), change(&pool.notes, NATIVE)), (0, -530));
    assert_eq!((t.state.evm_accounts[&base].root, t.state.evm_accounts[&base].seq), (after_root, 1));
    assert_eq!(t.commitment(&base), wide(&short(&terms.commit(&after_root, 1))));
    assert_eq!(t.state.evm_view()["accounts"][0]["law"], json!("usdc"));
    // And once.
    let b = t.batch(&[], vec![action(&good)], &[]);
    assert!(b.results[0].is_err());
    assert_eq!(held(&t.state, &base, dollars), 1_250_000);
}

/// A Lean-emitted `--mosaic-port-leg` fixed-transition port-program fixture bundle
/// (`call.{slbc,slrn,mosvk,semstate}` + `verifier.desc`), settling through `Proof::Proven`
/// (ClosingBook lane 18, `ProvenKey::bound_vk`). These fixtures fix `(before, after, seq 0->1, gains)`
/// as constants to test L1 port-program transport and do NOT execute EVM bytecode in-circuit.
pub(super) struct PortFixtureProgram {
    pub(super) slbc: &'static [u8],
    pub(super) slrn: &'static [u8],
    pub(super) mosvk: &'static [u8],
    pub(super) circuit_digest: Digest,
    pub(super) reg: panzk_zkvm::solana_squared::step::span::recursive::mosaic::Registration,
    pub(super) asset: u64,
}

impl PortFixtureProgram {
    pub(super) fn load(name: &str, asset: u64) -> Self {
        use std::sync::OnceLock;
        use dsig_slab::LoadedSlabCircuit;
        use panzk_zkvm::sem_vm::SemVmProgram;
        use panzk_zkvm::solana_squared::step::span::recursive::mosaic::Program;
        use panzk_zkvm::verifier_machine::Descriptor;

        static NATIVE_BOOK: OnceLock<SemVmProgram> = OnceLock::new();
        static TOKEN_BOOK: OnceLock<SemVmProgram> = OnceLock::new();
        static TWO_STEP_BOOK: OnceLock<SemVmProgram> = OnceLock::new();

        let (slbc, slrn, mosvk, book, desc_bytes): (&'static [u8], &'static [u8], &'static [u8], &'static SemVmProgram, &'static [u8]) = match name {
            "fixed_step_native" => (
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_native/call.slbc"),
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_native/call.slrn"),
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_native/call.mosvk"),
                NATIVE_BOOK.get_or_init(|| SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_native/call.semstate")).expect("fixed_step_native book")),
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_native/verifier.desc"),
            ),
            "fixed_step_token" => (
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_token/call.slbc"),
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_token/call.slrn"),
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_token/call.mosvk"),
                TOKEN_BOOK.get_or_init(|| SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_token/call.semstate")).expect("fixed_step_token book")),
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/fixed_step_token/verifier.desc"),
            ),
            "two_step_native" => (
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/two_step_native/call.slbc"),
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/two_step_native/call.slrn"),
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/two_step_native/call.mosvk"),
                TWO_STEP_BOOK.get_or_init(|| SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/two_step_native/call.semstate")).expect("two_step_native book")),
                include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/port_fixtures/two_step_native/verifier.desc"),
            ),
            other => panic!("unknown port fixture bundle: {other}"),
        };
        let circuit_digest = *LoadedSlabCircuit::from_slbc_bytes(slbc).expect("port fixture SLBC").digest50();
        let desc = Descriptor::from_bytes(desc_bytes).expect("emitted port fixture verifier.desc");
        let reg = Program::with_ports(slbc, mosvk, 9, asset, book).expect("port fixture program").register(desc);
        PortFixtureProgram { slbc, slrn, mosvk, circuit_digest, reg, asset }
    }

    pub(super) fn vk(&self) -> Root {
        self.reg.vk()
    }

    pub(super) fn deploy(
        &self,
        vault: [u8; 32],
        author: &SigningKey,
        terms: &evm_vk_account::Terms,
        root: [u8; 32],
        number: u64,
    ) -> (Root, Vec<u64>, crate::programs::EvmState, MempoolAction) {
        use panzk_zkvm::solana_squared::step::span::recursive::mosaic::commitment;
        use crate::programs::{Deploy, EvmState, Signed, show};

        let evm = EvmState { terms_hex: hex::encode(terms.to_bytes()), seq: 0, root_hex: hex::encode(root) };
        let state = evm.state(self.asset, &self.circuit_digest).unwrap();
        let vk = self.vk();
        let initial = commitment(&state);
        let account = home_of(&vk, None, &initial, number);
        let d = Deploy {
            account_hex: show(&account),
            vk_hex: show(&vk),
            commitment_hex: show(&initial),
            ports: true,
            descriptor_hex: show(&self.reg.key().shapes[0]),
            mosvk_hex: hex::encode(self.mosvk),
            slbc_hex: hex::encode(self.slbc),
            asset: self.asset,
            number,
            state: state.clone(),
            evm: Some(evm.clone()),
        };
        let action = Signed::new(vault, "/evm/create", serde_json::to_string(&d).unwrap(), author)
            .action(vault, "/evm/create")
            .unwrap();
        (account, state, evm, action)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn prove_step(
        &self,
        inst: Root,
        slot: u64,
        account: Root,
        nonce: u64,
        tx: Root,
        moves: Moves,
        pre: &[u64],
        post: &[u64],
        seed: [u8; 32],
    ) -> Vec<u8> {
        let mut public = Vec::with_capacity(34);
        public.extend_from_slice(&tx);
        public.extend_from_slice(&[nonce, slot]);
        public.extend_from_slice(&account);
        public.extend_from_slice(&inst);
        public.extend_from_slice(&[moves.lamports as u64, moves.amount as u64]);
        public.extend_from_slice(pre);
        public.extend_from_slice(post);
        let leg = self.reg.leg(self.vk(), self.slrn, &public, seed).unwrap();
        leg.node_bytes().unwrap()
    }
}

/// On the default `L1ZkProof` vault, legacy committee-checked `EvmAccountCreate` (both unpinned
/// and pinned 17-word `.slcl` for WETH9 and Base USDC) and `EvmAccountStep` are explicitly refused
/// while the emitted 17-word WETH9 and Base USDC `BatchZkProof` fixtures still verify offline and
/// reject 1-bit `pub_io`, 1-bit `posted`, and cross-token mutations.
#[test]
fn legacy_evm_account_weth9_and_usdc_are_refused_under_l1_proof() {
    use panzk_zkvm::solana_squared::evm_vk_account::{
        BatchZkProof, EvmProof, Terms as EvmTerms, Transfer as EvmTransfer, Vault as EvmVault, posted as evm_posted,
    };
    use sha2::{Digest as _, Sha256};

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    assert!(t.member.proved && t.member.claimless, "default network settles by L1 proof");
    let dollars = t.member.pool.as_ref().unwrap().shielded.asset;

    // 1. Offline verification of the Lean-emitted 17-word WETH9 MPT circuit fixture.
    let key = include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.key");
    let slcl = include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.slcl");
    assert_eq!(hex::encode(Sha256::digest(key)), "8cd10e4e27289b4b07f65b8b87238f205dbd4744088c16032ff2689d61733744");
    assert_eq!(hex::encode(Sha256::digest(slcl)), "9f81ca4ff419dc34aa3f845f682448cfeed370a3b7d16e054de4a1403c50fea4");
    let circuit = load_evm_circuit(slcl).unwrap();
    let pub_io: [u64; 17] = weth9_node_words(include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.pub")).try_into().unwrap();
    let witness = weth9_node_words(include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.wit"));
    let posted = weth9_node_words(include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.posted"));
    circuit.check_witness(&pub_io, &witness).expect("emitted WETH9 witness satisfies the batch");

    let token = decode_hex_exact("WETH9", "c02aaa39b223fe8d0a0e5c4f27ead9083c756cc2").unwrap();
    let reserve = [0x10u8; 20];
    let alice = [0xA1u8; 20];
    let gwei = 1_000_000_000u64;
    let mut weth_terms = EvmTerms::weth9(1, token, reserve, NATIVE, gwei);
    let mut supply = [0u8; 32];
    supply[16..].copy_from_slice(&(1_000_000u128 * u128::from(gwei)).to_be_bytes());
    let names: &[u8; 350] = include_bytes!("../../../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_node.names");
    let [pin, vk, named_vk, before, named_before, after, named_after]: [Digest; 7] = names.as_chunks::<50>().0.try_into().unwrap();
    assert_eq!(*circuit.digest50(), pin);
    weth_terms.circuit = Some(pin);
    assert_eq!((weth_terms.vk(), wide(&short(&vk))), (vk, named_vk));

    let mut amt = [0u8; 32];
    amt[16..].copy_from_slice(&(600u128 * u128::from(gwei)).to_be_bytes());
    let xfers = vec![EvmTransfer { from: reserve, to: alice, amount: amt }];
    let v0 = EvmVault::new(weth_terms, supply).unwrap();
    let v1 = v0.follow(&xfers).unwrap();
    let step = v0.step(xfers.clone());
    let ran = step.run(&weth_terms).unwrap();
    assert_eq!((ran.root, ran.moved), (v1.root(), 600));
    assert_eq!(posted, evm_posted(&xfers).unwrap());
    assert_eq!(pub_io.as_slice(), step.public_words(&weth_terms, &ran));
    assert_eq!((v0.commitment(), wide(&short(&before)), v1.commitment(), wide(&short(&after))), (before, named_before, after, named_after));

    let zk = BatchZkProof::prove(&circuit, pub_io, &witness, posted, 0, t.member.profile(), [0x44; 32]).unwrap();
    let evm_proof = EvmProof::from_zk(zk.clone(), vec![], vec![]);
    let circuits_map = std::collections::BTreeMap::from([(pin, std::sync::Arc::new(circuit))]);
    let (zk_before, zk_ran, _) = zk.verify_run(&weth_terms, &circuits_map).unwrap();
    assert_eq!((zk_before, zk_ran.root, zk_ran.moved), (v0.root(), v1.root(), 600));
    let mut bad_pub = zk.clone();
    bad_pub.pub_io[4] ^= 1;
    assert!(bad_pub.verify_run(&weth_terms, &circuits_map).is_err(), "1-bit pub_io mutation must be refused");
    let mut bad_posted = zk.clone();
    *bad_posted.posted.last_mut().unwrap() ^= 1;
    assert!(bad_posted.verify_run(&weth_terms, &circuits_map).is_err(), "1-bit posted mutation must be refused");
    let wrong_usdc_terms = EvmTerms { circuit: Some(pin), ..EvmTerms::usdc_on_base(reserve, NATIVE, [0xAD; 20]) };
    assert!(zk.verify_run(&wrong_usdc_terms, &circuits_map).is_err(), "WETH9 BatchZkProof must not verify under USDC terms");

    // 2. Offline verification of the Lean-emitted 17-word Base USDC MPT circuit fixture.
    let artifact = |ext: &str| {
        let path = format!("{}/../../../dreggference/crates/dreggference-sdk/artifacts/evm/usdc_base.{ext}", env!("CARGO_MANIFEST_DIR"));
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all dregg/usdc-base)"))
    };
    let usdc_slcl = artifact("slcl");
    let usdc_circuit = load_evm_circuit(&usdc_slcl).unwrap();
    let usdc_pub: [u64; 17] = weth9_node_words(&artifact("pub")).try_into().unwrap();
    let (usdc_wit, usdc_posted) = (weth9_node_words(&artifact("wit")), weth9_node_words(&artifact("posted")));
    usdc_circuit.check_witness(&usdc_pub, &usdc_wit).unwrap();
    let fixture: Value = serde_json::from_str(include_str!("../../../../../dreggference/fixtures/evm/base-usdc-transfer.json")).unwrap();
    let bytes = |v: &Value| hex::decode(format!("{:0>40}", v.as_str().unwrap().trim_start_matches("0x"))).unwrap();
    let address = |v: &Value| -> [u8; 20] { bytes(v).try_into().unwrap() };
    let usdc_root: [u8; 32] = bytes(&fixture["stateRoot"]).try_into().unwrap();
    let usdc_after: [u8; 32] = usdc_pub[4..8].iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>().try_into().unwrap();
    let admin = address(&fixture["accounts"][0]["storageProof"][0]["value"]);
    let usdc_terms = EvmTerms { circuit: Some(*usdc_circuit.digest50()), ..EvmTerms::usdc_on_base(address(&fixture["sender"]), dollars, admin) };
    let usdc_zk = BatchZkProof::prove(&usdc_circuit, usdc_pub, &usdc_wit, usdc_posted, 0, t.member.profile(), [0x44; 32]).unwrap();
    let usdc_map = std::collections::BTreeMap::from([(*usdc_circuit.digest50(), std::sync::Arc::new(usdc_circuit))]);
    let (u_before, u_ran, _) = usdc_zk.verify_run(&usdc_terms, &usdc_map).unwrap();
    assert_eq!((u_before, u_ran.root, u_ran.moved), (usdc_root, usdc_after, 1_250_000));
    let mut bad_u_pub = usdc_zk.clone();
    bad_u_pub.pub_io[4] ^= 1;
    assert!(bad_u_pub.verify_run(&usdc_terms, &usdc_map).is_err());
    let mut bad_u_posted = usdc_zk.clone();
    *bad_u_posted.posted.last_mut().unwrap() ^= 1;
    assert!(bad_u_posted.verify_run(&usdc_terms, &usdc_map).is_err());

    // 3. Legacy committee-only EvmAccountCreate (unpinned/pinned WETH9 & USDC) and EvmAccountStep are refused on L1ZkProof.
    let legacy = vec![
        MempoolAction::EvmAccountCreate {
            terms_hex: hex::encode(EvmTerms { circuit: None, ..weth_terms }.to_bytes()),
            initial_supply_hex: Some(hex::encode(supply)), initial_root_hex: None, circuit_slcl_hex: None, number: 0,
        },
        MempoolAction::EvmAccountCreate {
            terms_hex: hex::encode(weth_terms.to_bytes()),
            initial_supply_hex: Some(hex::encode(supply)), initial_root_hex: None, circuit_slcl_hex: Some(hex::encode(slcl)), number: 0,
        },
        MempoolAction::EvmAccountCreate {
            terms_hex: hex::encode(usdc_terms.to_bytes()),
            initial_supply_hex: None, initial_root_hex: Some(hex::encode(usdc_root)), circuit_slcl_hex: Some(hex::encode(&usdc_slcl)), number: 0,
        },
        MempoolAction::EvmAccountStep {
            account: [9; 4], salt: [1; 4], fee: 0, moved: 600,
            after_root_hex: hex::encode(v1.root()), evm_proof_hex: hex::encode(evm_proof.to_bytes()),
            payer: None, pool_spend: None,
        },
    ];
    let refused = t.batch(&[], legacy, &[]);
    for r in &refused.results {
        assert!(
            r.as_ref().is_err_and(|e| e.contains("a registered EVM account requires a circuit and a recursive program proof")),
            "{r:?}"
        );
    }
    assert!(t.state.evm_circuits.is_empty() && t.state.evm_accounts.is_empty());
}

/// Transport test on the default `L1ZkProof` vault: `fixed_step_native` fixes the roots as
/// constants and does NOT open MPT tries or execute WETH9 bytecode in-circuit. Exercises atomic
/// 3-leg `zkSVM (-75) × DRGPOOL5 L1 Op::Pay (-530) × Proof::Proven bound port fixture (+600)`
/// settlement through ClosingBook lane 18 + `Shown::of(..).whole(..)`, plus imbalance, signature,
/// proof, wrong-slot, cross-bundle, previous-root, and spoofed-law refusals.
#[test]
fn atomic_zksvm_port_fixture_drgpool5_transport_settles_on_l1_proof() {
    use panzk_zkvm::solana_squared::evm_vk_account::{Terms as EvmTerms, Transfer as EvmTransfer, Vault as EvmVault};
    use panzk_zkvm::solana_squared::shielded_note::{Owned as OwnedNote, note_asset, owner_of};
    use panzk_zkvm::solana_squared::step::span::recursive::mosaic::commitment;
    use crate::programs::{Call, EvmState, Signed, show};

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    assert!(t.member.proved && t.member.claimless, "default network settles by L1 proof");
    let vault = m.vault_address().unwrap();
    let author = SigningKey::from_bytes(&[0x39; 32]);
    let payer = SigningKey::from_bytes(&[0x31; 32]);
    let payer_pk = payer.verifying_key().to_bytes();
    let payer_vk = vk_of(&VkDesc::Signer(payer_pk));
    let payer_acc = home_of(&payer_vk, None, &PLAIN, 0);

    let token = decode_hex_exact("WETH9", "c02aaa39b223fe8d0a0e5c4f27ead9083c756cc2").unwrap();
    let reserve = [0x10u8; 20];
    let alice = [0xA1u8; 20];
    let gwei = 1_000_000_000u64;
    let evm_terms = EvmTerms::weth9(1, token, reserve, NATIVE, gwei);
    let mut supply = [0u8; 32];
    supply[16..].copy_from_slice(&(1_000_000u128 * u128::from(gwei)).to_be_bytes());
    let mut amt = [0u8; 32];
    amt[16..].copy_from_slice(&(600u128 * u128::from(gwei)).to_be_bytes());
    let xfers = vec![EvmTransfer { from: reserve, to: alice, amount: amt }];
    let v0 = EvmVault::new(evm_terms, supply).unwrap();
    let v1 = v0.follow(&xfers).unwrap();

    // Batch 1: fund the payer and deploy the fixed_step_native port-fixture program via /evm/create (Proof::Proven / ClosingBook lane 18).
    let prog = PortFixtureProgram::load("fixed_step_native", NATIVE);
    let prog_terms = EvmTerms { circuit: Some(prog.circuit_digest), ..evm_terms };
    let (evm_key, pre_state, start_evm, deploy_evm) = prog.deploy(vault, &author, &prog_terms, v0.root(), 0);
    let pre_com = commitment(&pre_state);
    let create_payer = MempoolAction::CreateAccount {
        vk: payer_vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(payer_pk)),
    };
    let b1 = t.batch(&[(address_of(&payer_acc), 20_000)], vec![create_payer, deploy_evm], &[]);
    assert!(b1.results[0].is_ok() && b1.results[1].is_ok(), "{:?}", b1.results);
    assert_eq!(t.state.ledger.get(&evm_key).unwrap().as_vk().unwrap().vk, wide(&prog.vk()));
    assert_eq!(t.commitment(&evm_key), wide(&pre_com));
    let pool_notes_key = t.member.pool.as_ref().unwrap().notes;

    // Batch 2: shield a 1_000-lamport DRGPOOL5 note from payer.
    let (sk, guard) = ([0x51; 32], [0x62; 32]);
    let note_salt = [0x09; 24];
    let note = DrgPool5Note::standard(note_asset(NATIVE), 1_000, owner_of(&sk, &guard), note_salt);
    let owned = OwnedNote { note, key: sk, guard };
    let shield_salt = amm::shield_salt(&[note], 0);
    let shield_tx = tx_of(&shield_salt, &[], [payer_acc, pool_notes_key].into_iter());
    let shield_leg = Claim::Leg {
        tx: shield_tx, key: payer_acc, commitment: PLAIN, moves: Moves::lamports(-1_000),
        before: PLAIN, vk: payer_vk, nonce: 0, slot: t.state.tip.slot + 1,
    };
    let shield_sig = payer.sign(&wide(&shield_leg.digest(&t.member.inst).unwrap())).to_bytes();
    let shield_act = MempoolAction::Shield {
        from: payer_acc, from_new_commitment: PLAIN,
        notes: vec![PaidNote { asset: NATIVE, amount: 1_000, owner_hex: hex::encode(owner_of(&sk, &guard)), salt_hex: hex::encode(note_salt) }],
        records: vec![a_record(&note.commitment())],
        fee: 0, auth_hex: hex::encode(shield_sig), signer_pubkey_hex: Some(hex::encode(payer_pk)),
    };
    let b2 = t.batch(&[], vec![shield_act], &[]);
    assert!(b2.results[0].is_ok(), "{:?}", b2.results);

    // Batch 3: ONE atomic 3-leg zkSVM (-75 = -70 - 5 fee) + DRGPOOL5 L1 Op::Pay (-530) -> fixed_step_native port fixture (Proof::Proven, +600).
    let end_evm = EvmState { terms_hex: start_evm.terms_hex.clone(), seq: 1, root_hex: hex::encode(v1.root()) };
    let post_state = end_evm.state(NATIVE, &prog.circuit_digest).unwrap();
    let post_com = commitment(&post_state);
    let evm_moves = Moves::lamports(600);
    let atomic_salt = crate::below::program_salt(evm_key, prog.vk(), pre_com, post_com, 0, evm_moves);
    let atomic_slot = t.state.tip.slot + 1;
    let atomic_tx = tx_of(&atomic_salt, &[], [evm_key, payer_acc, pool_notes_key].into_iter());
    let proof_bytes = prog.prove_step(t.member.inst, atomic_slot, evm_key, 0, atomic_tx, evm_moves, &pre_state, &post_state, [0x45; 32]);
    let payer_leg = Claim::Leg {
        tx: atomic_tx, key: payer_acc, commitment: PLAIN, moves: Moves::lamports(-75),
        before: PLAIN, vk: payer_vk, nonce: 1, slot: atomic_slot,
    };
    let payer_sig = payer.sign(&wide(&payer_leg.digest(&t.member.inst).unwrap())).to_bytes();
    let spend = t.state.notes.as_ref().unwrap().pay_out(&owned, 530, &atomic_tx, [0x33; 24], t.member.profile(), [0x88; 32]).unwrap();
    let change_rec = a_record(&spend.made[0]);
    let payer_across = AcrossLeg {
        account: payer_acc, commitment: PLAIN, lamports: -75, asset: NATIVE, amount: 0,
        shown: AcrossProof::Signed { signer_pubkey_hex: hex::encode(payer_pk), signature_hex: hex::encode(payer_sig) },
    };
    let pool_across = AcrossLeg {
        account: pool_notes_key, commitment: [0; 4], lamports: -530, asset: NATIVE, amount: 0,
        shown: AcrossProof::ShieldedPay(crate::markets::NotePays {
            spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(change_rec), admission_hex: None,
        }),
    };
    let call_req = Call {
        account_hex: show(&evm_key), vk_hex: show(&prog.vk()), before_hex: show(&pre_com), commitment_hex: show(&post_com),
        nonce: 0, fee: 5, salt_hex: show(&atomic_salt), tx_hex: show(&atomic_tx), proof_hex: hex::encode(&proof_bytes),
        asset: NATIVE, lamports: 600, amount: 0,
        payer: Some(payer_across), pool_spend: Some(pool_across),
        previous_root_hex: Some(start_evm.root_hex.clone()), evm: Some(end_evm),
    };
    let good_step = Signed::new(vault, "/evm/step", serde_json::to_string(&call_req).unwrap(), &author)
        .action(vault, "/evm/step")
        .unwrap();

    // Refusal checks BEFORE settlement: 1-unit imbalance, bad signature, tampered ProgramCall proof, and wrong previous root.
    let mut bad_root_call = call_req;
    bad_root_call.previous_root_hex = Some(hex::encode(v1.root()));
    assert!(Signed::new(vault, "/evm/step", serde_json::to_string(&bad_root_call).unwrap(), &author).action(vault, "/evm/step").is_err());

    let mut imbalanced = good_step.clone();
    if let MempoolAction::AcrossInstances { legs, .. } = &mut imbalanced {
        legs[1].lamports = -74;
    }
    let mut bad_sig = good_step.clone();
    if let MempoolAction::AcrossInstances { legs, .. } = &mut bad_sig
        && let AcrossProof::Signed { signature_hex, .. } = &mut legs[1].shown
    {
        let mut raw = hex::decode(&*signature_hex).unwrap();
        raw[0] ^= 1;
        *signature_hex = hex::encode(raw);
    }
    let mut bad_prog = good_step.clone();
    if let MempoolAction::AcrossInstances { legs, .. } = &mut bad_prog
        && let AcrossProof::Proven(p) = &mut legs[0].shown
    {
        let mut raw = hex::decode(&*p).unwrap();
        // Flip 1 bit of the first absorbed transcript word without changing descriptor or statement.
        let at = u64::from_le_bytes(raw[40..48].try_into().unwrap()) as usize;
        raw[8 + 8 * at] ^= 1;
        *p = hex::encode(raw);
    }
    // Lane-18 place and key binding: a valid proof of the same bundle for another slot, and a valid proof of another bundle, must both be refused.
    let wrong_slot_proof = prog.prove_step(t.member.inst, atomic_slot + 1, evm_key, 0, atomic_tx, evm_moves, &pre_state, &post_state, [0x47; 32]);
    let mut bad_slot_prog = good_step.clone();
    if let MempoolAction::AcrossInstances { legs, .. } = &mut bad_slot_prog
        && let AcrossProof::Proven(p) = &mut legs[0].shown
    {
        *p = hex::encode(wrong_slot_proof);
    }
    let other_bundle = PortFixtureProgram::load("two_step_native", NATIVE);
    let other_v0 = EvmVault::new(EvmTerms::equity([0x32; 20], [0x10; 20], NATIVE, gwei, [0; 50]), supply).unwrap();
    let other_v1 = other_v0.follow(&[EvmTransfer { from: [0x10; 20], to: [0xA1; 20], amount: amt }]).unwrap();
    let other_pre = [1, 2, 3, 4, 0].into_iter().chain(dsig_solana_wire::claim_run::dg(&other_v0.root())).collect::<Vec<_>>();
    let other_post = [1, 2, 3, 4, 1].into_iter().chain(dsig_solana_wire::claim_run::dg(&other_v1.root())).collect::<Vec<_>>();
    let other_proof = other_bundle.prove_step(t.member.inst, atomic_slot, evm_key, 0, atomic_tx, evm_moves, &other_pre, &other_post, [0x48; 32]);
    let mut bad_bundle_prog = good_step.clone();
    if let MempoolAction::AcrossInstances { legs, .. } = &mut bad_bundle_prog
        && let AcrossProof::Proven(p) = &mut legs[0].shown
    {
        *p = hex::encode(other_proof);
    }
    let public_bad = PublicPart {
        slot: atomic_slot, inbox: t.state.ledger.inbox, prices: [1, 1, 1_000],
        items: vec![imbalanced.into(), bad_sig.into(), bad_prog.into(), bad_slot_prog.into(), bad_bundle_prog.into()], ..PublicPart::default()
    };
    let bad_a = assemble(&mut t.sequencer, &t.state, &public_bad, &[], true).unwrap();
    assert!(bad_a.results.iter().all(Result::is_err), "{:?}", bad_a.results);
    assert!(bad_a.results[2].as_ref().unwrap_err().contains("program proof refused"), "{:?}", bad_a.results[2]);
    assert!(bad_a.results[3].as_ref().unwrap_err().contains("place mismatch"), "{:?}", bad_a.results[3]);
    assert!(bad_a.results[4].as_ref().unwrap_err().contains("unregistered bound program"), "{:?}", bad_a.results[4]);
    assert_eq!(bad_a.after.ledger.get(&evm_key).unwrap().as_vk().unwrap().nonce, 0);
    assert_eq!(net(&bad_a.after.ledger.get(&payer_acc).unwrap().holds(), NATIVE), 19_000);

    // Settle the valid atomic 3-leg zkSVM × fixed_step_native (Proof::Proven) × DRGPOOL5 (L1 Op::Pay) transaction.
    let public_ok = PublicPart {
        slot: atomic_slot, inbox: t.state.ledger.inbox, prices: [1, 1, 1_000],
        items: vec![good_step.into()], ..PublicPart::default()
    };
    let a = assemble(&mut t.sequencer, &t.state, &public_ok, &[], true).unwrap();
    let b = assemble(&mut t.member, &t.state, &PublicPart::from_bytes(&public_ok.to_bytes()).unwrap(), &[], false).unwrap();
    assert_eq!(a.header, b.header);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert_eq!(net(&a.after.ledger.get(&payer_acc).unwrap().holds(), NATIVE), 18_925);
    assert_eq!(net(&a.after.ledger.get(&evm_key).unwrap().holds(), NATIVE), 600);
    assert_eq!(net(&a.after.ledger.get(&pool_notes_key).unwrap().holds(), NATIVE), 470);
    assert_eq!(a.after.ledger.get(&evm_key).unwrap().as_vk().unwrap().nonce, 1);
    assert_eq!(a.after.ledger.get(&evm_key).unwrap().as_vk().unwrap().commitment, wide(&post_com));
    assert!(a.after.leaves.iter().any(|l| l == &spend.made[0]), "change note must land in tree");

    // Wire roundtrips, L1 Shown::of(..).whole(..) verification (CLAIMS_LEG + claim_run::shielded::PAY + ProgramCall::check_node).
    let told = Script::from_bytes(&a.script.to_bytes()).unwrap();
    assert_eq!(again(&mut t.member, &t.state, &told, &a.header).unwrap().to_bytes(), a.after.to_bytes());
    assert_eq!(DeskState::from_bytes(&t.member, &a.after.to_bytes()).unwrap().to_bytes(), a.after.to_bytes());
    let proofs: Vec<Proof> = a.proofs.iter().map(|p| crate::wire::decode_claim_proof(&crate::wire::encode_claim_proof(p).unwrap()).unwrap()).collect();
    assert!(proofs.iter().any(|p| matches!(p, Proof::Proven(_))));
    assert!(proofs.iter().any(|p| matches!(p, Proof::Shielded(_))));
    assert!(stripped(&t.member.world, &t.member.of, a.batch.claims(), &proofs).unwrap().is_empty());
    let shown = crate::l1_shown::Shown::of(&t.member, a.batch.claims(), &proofs).unwrap().expect("L1 claims script");
    shown.whole(&t.member.instance).unwrap();

    // Spoofed non-WETH9 token code is refused by EvmState::state (and Terms::law).
    let spoof_terms = EvmTerms { code: [0xEE; 32], ..prog_terms };
    assert!(spoof_terms.law().is_none());
    let spoof_state = EvmState { terms_hex: hex::encode(spoof_terms.to_bytes()), seq: 0, root_hex: hex::encode(v0.root()) };
    assert!(spoof_state.state(NATIVE, &prog.circuit_digest).unwrap_err().contains("supported token"));
}

/// Transport test on the default `L1ZkProof` vault: `fixed_step_token` fixes the roots as
/// constants and does NOT open MPT tries or execute USDC bytecode in-circuit. Exercises atomic
/// 3-leg one-time-key dollars payer + `DRGPOOL5` L1 `Op::Pay` lamports note + `Proof::Proven`
/// bound port fixture settlement through ClosingBook lane 18 + `Shown::of(..).whole(..)`, plus
/// single-part mutation, cross-asset note forgery, wrong-slot proof, and replay refusals.
#[test]
fn dollars_shielded_note_and_port_fixture_token_transport_settle_on_l1_proof() {
    use panzk_zkvm::solana_squared::evm_vk_account::Terms as EvmTerms;
    use panzk_zkvm::solana_squared::shielded_note::{Owned as OwnedNote, note_asset, owner_of};
    use panzk_zkvm::solana_squared::step::span::recursive::mosaic::commitment;
    use crate::programs::{Call, EvmState, Signed, show};

    let pub_path = format!("{}/../../../dreggference/crates/dreggference-sdk/artifacts/evm/usdc_base.pub", env!("CARGO_MANIFEST_DIR"));
    let public: [u64; 17] = weth9_node_words(&std::fs::read(&pub_path).unwrap_or_else(|e| panic!("{pub_path}: {e}"))).try_into().unwrap();
    let fixture: Value = serde_json::from_str(include_str!("../../../../../dreggference/fixtures/evm/base-usdc-transfer.json")).unwrap();
    let bytes = |v: &Value| hex::decode(format!("{:0>40}", v.as_str().unwrap().trim_start_matches("0x"))).unwrap();
    let address = |v: &Value| -> [u8; 20] { bytes(v).try_into().unwrap() };
    let root: [u8; 32] = bytes(&fixture["stateRoot"]).try_into().unwrap();
    let after_root: [u8; 32] = public[4..8].iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>().try_into().unwrap();
    assert_eq!(public[..4].iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>(), root);
    let admin = address(&fixture["accounts"][0]["storageProof"][0]["value"]);

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    assert!(t.member.proved && t.member.claimless, "default network settles by L1 proof");
    let vault = m.vault_address().unwrap();
    let author = SigningKey::from_bytes(&[0x3A; 32]);
    let pool = t.member.pool.clone().unwrap();
    let dollars = pool.shielded.asset;
    assert_eq!(dollars, 7_777);

    // Deploy the fixed_step_token port-fixture program via /evm/create and a one-time-key trader account `me`.
    let prog = PortFixtureProgram::load("fixed_step_token", dollars);
    let terms = EvmTerms { circuit: Some(prog.circuit_digest), ..EvmTerms::usdc_on_base(address(&fixture["sender"]), dollars, admin) };
    let (base, pre_state, start_evm, deploy_base) = prog.deploy(vault, &author, &terms, root, 0);
    let pre_com = commitment(&pre_state);
    let keys = Keys::new([0x31; 32]);
    let me = home_of(&keys.vk(), None, &PLAIN, 0);
    let create = MempoolAction::CreateAccount { vk: keys.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None };
    let begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    let b = t.batch(&[begins.as_slice(), &[(address_of(&me), 20 * SOL)]].concat(), vec![create, deploy_base], &[]);
    assert!(b.results.iter().all(Result::is_ok), "{:?}", b.results);
    assert_eq!(t.commitment(&base), wide(&pre_com));

    // Trade SOL for dollars on the proved pool using a one-time-key FissionOrder (no Ed25519 committee orders).
    let proved_pool = pool.proved.unwrap();
    let until = t.state.ledger.slot + 3;
    let order = orders::Order { market: proved_pool.at, asset: dollars, sell: false, amount: 2 * SOL, least: 1_250_000, fee: 500, last: until };
    let trade = MempoolAction::FissionOrder {
        owner_key: me, signer_pubkey_hex: String::new(), sell: false, amount: 2 * SOL, least: 1_250_000, fee: 500, until,
        signature_hex: hex::encode(keys.sign(0, &order.said(&t.member.inst, &me, 0)).unwrap().to_bytes()),
    };
    let b = t.batch(&[], vec![trade], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);

    let sign_ot = |t: &Two, tx: Root, moves: Moves| {
        let nonce = t.state.ledger.get(&me).unwrap().as_vk().unwrap().nonce;
        let leg = Claim::Leg { tx, key: me, commitment: PLAIN, moves, before: PLAIN, vk: keys.vk(), nonce, slot: t.state.tip.slot + 1 };
        hex::encode(keys.sign(nonce, &leg.digest(&t.member.inst).unwrap()).unwrap().to_bytes())
    };
    let (sk, guard) = ([0x51; 32], [0x62; 32]);
    let note = DrgPool5Note::standard(note_asset(NATIVE), 1_000, owner_of(&sk, &guard), [0x09; 24]);
    let shield = MempoolAction::Shield {
        from: me, from_new_commitment: PLAIN,
        notes: vec![PaidNote { asset: NATIVE, amount: 1_000, owner_hex: hex::encode(owner_of(&sk, &guard)), salt_hex: hex::encode([0x09; 24]) }],
        records: vec![a_record(&note.commitment())],
        fee: 0,
        auth_hex: sign_ot(&t, tx_of(&amm::shield_salt(&[note], 1), &[], [me, pool.notes].into_iter()), Moves::lamports(-1_000)),
        signer_pubkey_hex: None,
    };
    let b = t.batch(&[], vec![shield], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);

    // 1.25 dollars to fixed_step_token port fixture (Proof::Proven), 530 lamports out of the shielded note (L1 Op::Pay) to `me`, and 5 fee.
    let end_evm = EvmState { terms_hex: start_evm.terms_hex.clone(), seq: 1, root_hex: hex::encode(after_root) };
    let post_state = end_evm.state(dollars, &prog.circuit_digest).unwrap();
    let post_com = commitment(&post_state);
    let base_moves = Moves { lamports: 0, asset: dollars, amount: 1_250_000 };
    let salt = crate::below::program_salt(base, prog.vk(), pre_com, post_com, 0, base_moves);
    let slot = t.state.tip.slot + 1;
    let tx = tx_of(&salt, &[], [base, me, pool.notes].into_iter());
    let owned = OwnedNote { note, key: sk, guard };
    let spend = t.state.notes.as_ref().unwrap().pay_out(&owned, 530, &tx, [0x33; 24], t.member.profile(), [0x88; 32]).unwrap();
    let proof_bytes = prog.prove_step(t.member.inst, slot, base, 0, tx, base_moves, &pre_state, &post_state, [0x46; 32]);

    // Check the signed /evm/step Call envelope validates cleanly.
    let call_envelope = Call {
        account_hex: show(&base), vk_hex: show(&prog.vk()), before_hex: show(&pre_com), commitment_hex: show(&post_com),
        nonce: 0, fee: 5, salt_hex: show(&salt), tx_hex: show(&tx), proof_hex: hex::encode(&proof_bytes),
        asset: dollars, lamports: 0, amount: 1_250_000,
        payer: Some(AcrossLeg {
            account: me, commitment: PLAIN, lamports: 525, asset: dollars, amount: -1_250_000,
            shown: AcrossProof::OneTime(sign_ot(&t, tx, Moves { lamports: 525, asset: dollars, amount: -1_250_000 })),
        }),
        pool_spend: Some(AcrossLeg {
            account: pool.notes, commitment: [0; 4], lamports: -530, asset: NATIVE, amount: 0,
            shown: AcrossProof::ShieldedPay(crate::markets::NotePays {
                spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(a_record(&spend.made[0])), admission_hex: None,
            }),
        }),
        previous_root_hex: Some(start_evm.root_hex.clone()), evm: Some(end_evm),
    };
    let good_via_call = Signed::new(vault, "/evm/step", serde_json::to_string(&call_envelope).unwrap(), &author)
        .action(vault, "/evm/step")
        .unwrap();

    // The parts that a transaction may get wrong — every single one must fail atomically with zero state change.
    #[derive(Clone)]
    struct Parts { proof: Vec<u8>, spend: amm::Spend, paid: i64, lamports: i64, out: u64, moved: i64, post: Root, note_asset: u64, signature: String }
    let good = Parts {
        signature: sign_ot(&t, tx, Moves { lamports: 525, asset: dollars, amount: -1_250_000 }),
        proof: proof_bytes, spend, paid: -1_250_000, lamports: 530, out: 530, moved: 1_250_000, post: post_com, note_asset: NATIVE,
    };
    let action = |p: &Parts| MempoolAction::AcrossInstances {
        salt, fee: 5,
        legs: vec![
            AcrossLeg { account: base, commitment: p.post, lamports: 0, asset: dollars, amount: p.moved, shown: AcrossProof::Proven(hex::encode(&p.proof)) },
            AcrossLeg { account: me, commitment: PLAIN, lamports: p.lamports - 5, asset: dollars, amount: p.paid, shown: AcrossProof::OneTime(p.signature.clone()) },
            AcrossLeg {
                account: pool.notes, commitment: [0; 4], lamports: -(p.out as i64), asset: p.note_asset, amount: 0,
                shown: AcrossProof::ShieldedPay(crate::markets::NotePays {
                    spend_wire_hex: hex::encode(p.spend.to_bytes()), change: Some(a_record(&p.spend.made[0])), admission_hex: None,
                }),
            },
        ],
    };
    assert_eq!(action(&good), good_via_call);

    let signed = |mut p: Parts| {
        p.signature = sign_ot(&t, tx, Moves { lamports: p.lamports - 5, asset: dollars, amount: p.paid });
        p
    };
    let mut wrong = vec![
        signed(Parts { paid: -1_249_999, ..good.clone() }),
        signed(Parts { lamports: 531, ..good.clone() }),
        Parts { signature: sign_ot(&t, tx, Moves::lamports(525)), ..good.clone() },
        Parts { out: 531, ..good.clone() },
        Parts { moved: 1_250_001, ..good.clone() },
        Parts { post: pre_com, ..good.clone() },
        Parts { note_asset: dollars, ..good.clone() },
    ];
    let mut p = good.clone();
    p.spend.nullifiers.swap(0, 1);
    wrong.push(p);
    let mut p = good.clone();
    let at = u64::from_le_bytes(p.proof[40..48].try_into().unwrap()) as usize;
    p.proof[8 + 8 * at] ^= 1;
    wrong.push(p);
    let mut p = good.clone();
    p.proof = prog.prove_step(t.member.inst, slot + 1, base, 0, tx, base_moves, &pre_state, &post_state, [0x49; 32]);
    wrong.push(p);

    let public_part = |items: Vec<MempoolAction>| PublicPart {
        slot, inbox: t.state.ledger.inbox, prices: [1, 1, 1_000], items: items.into_iter().map(Into::into).collect(), ..PublicPart::default()
    };
    let nothing = assemble(&mut t.sequencer, &t.state, &public_part(vec![]), &[], true).unwrap();
    let bad = assemble(&mut t.sequencer, &t.state, &public_part(wrong.iter().map(action).collect()), &[], true).unwrap();
    for (i, r) in bad.results.iter().enumerate() {
        println!("part {i}: {}", r.as_ref().expect_err("a transaction with a part that is wrong"));
    }
    assert_eq!(bad.results.len(), wrong.len());
    for k in [me, base, pool.notes] {
        assert_eq!(bad.after.ledger.get(&k), t.state.ledger.get(&k));
    }
    assert_eq!(bad.after.ledger.commitment(), nothing.after.ledger.commitment());
    assert_eq!(bad.after.notes.as_ref().unwrap().commitment(), t.state.notes.as_ref().unwrap().commitment());

    // Settle the whole atomic 3-leg transaction under real L1 proof (ClosingBook lane 18 + L1 Op::Pay).
    let held = |s: &DeskState, k: &Root, a| net(&s.ledger.get(k).unwrap().holds(), a);
    let before_st = t.state.clone();
    let b = t.batch(&[], vec![good_via_call.clone()], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);
    let change = |k: &Root, a| held(&t.state, k, a) - held(&before_st, k, a);
    assert_eq!((change(&me, dollars), change(&me, NATIVE)), (-1_250_000, 525));
    assert_eq!((change(&base, dollars), change(&base, NATIVE)), (1_250_000, 0));
    assert_eq!((change(&pool.notes, dollars), change(&pool.notes, NATIVE)), (0, -530));
    assert_eq!(t.commitment(&base), wide(&post_com));
    assert_eq!(t.state.ledger.get(&base).unwrap().as_vk().unwrap().nonce, 1);
    let shown = crate::l1_shown::Shown::of(&t.member, b.batch.claims(), &b.proofs).unwrap().expect("L1 claims script for Op::Pay");
    shown.whole(&t.member.instance).unwrap();
    // And once.
    let b2 = t.batch(&[], vec![good_via_call], &[]);
    assert!(b2.results[0].is_err(), "{:?}", b2.results);
    assert_eq!(held(&t.state, &base, dollars), 1_250_000);
}

/// `MempoolAction::ShieldedConsolidate` merges fragmented diversified notes across `sequencer` +
/// `member`, round-trips `ShieldedOp::Consolidate` (wire tag 8), credits the single merged note,
/// and rejects replay of any burned nullifier.
#[test]
#[ignore = "red until 8-to-1 consolidation settles on L1: neon-q1-pool5-consolidate-8to1-and-notes-out-reds-finisher takes this line out"]
fn shielded_consolidate_merges_fragmented_notes_in_a_batch() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);

    // Fund one trader twice at two distinct diversified addresses -> 2 fragmented SOL notes.
    let mut w = Trader::new(9);
    let p1 = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) };
    let p2 = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) };
    assert!(t.batch(&[], vec![p1, p2], &[]).results.iter().all(Result::is_ok));
    let sol_notes = w.notes(&t, NATIVE);
    assert_eq!(sol_notes.len(), 2);
    let total = sol_notes[0].note.amount + sol_notes[1].note.amount;

    // Consolidate both SOL notes into a third fresh diversified address!
    let out_addr = w.payee();
    let out_guard = w.guard_of(&out_addr.owner_root());
    let (out_note, kept) = amm::pay_to(&out_addr, NATIVE, total, &[0x77; 32]).unwrap();
    let notes_acc = t.state.notes.as_ref().unwrap();
    let made = notes_acc
        .consolidate(&[&sol_notes[0], &sol_notes[1]], out_guard, out_note.salt, [0; 4], t.state.tip.slot + 1, t.member.profile(), [0x88; 32])
        .unwrap();
    let amm::Op::Consolidate { consolidation, .. } = made.leg.op else { panic!("expected Op::Consolidate") };
    let action = MempoolAction::ShieldedConsolidate {
        consolidation_wire_hex: hex::encode(consolidation.to_bytes()),
        kept: wired(&kept),
        admission_hex: None,
    };
    let b = t.batch(&[], vec![action.clone()], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);
    assert_eq!(b.results[0].as_ref().unwrap()["commitment"], json!(hex::encode(out_note.commitment())));

    // Wire roundtrip of Proof::Shielded(Op::Consolidate) (tag 8)!
    let proofs: Vec<Proof> = b.proofs.iter().map(|p| {
        let mut bw = BinWriter::new();
        crate::wire::write_claim_proof(&mut bw, p).unwrap();
        let bytes = bw.finish();
        let mut br = BinReader::new(&bytes);
        let out = read_claim_proof(&mut br).unwrap();
        assert!(br.is_empty());
        out
    }).collect();
    assert!(proofs.iter().any(|p| matches!(p, Proof::Shielded(l) if matches!(l.op, amm::Op::Consolidate { .. }))));

    // Trader now holds 1 unspent SOL note with the exact merged amount; replay is refused.
    let after_notes = w.notes(&t, NATIVE);
    assert_eq!(after_notes.len(), 1);
    assert_eq!(after_notes[0].note.amount, total);
    let replay = t.batch(&[], vec![action], &[]);
    assert!(replay.results[0].as_ref().is_err_and(|e| e.contains("spent before")), "{:?}", replay.results[0]);
}

/// Cascading two-input `Op::Renew` (`Shielded::merge_two`) merges three fragmented notes down to one
/// on an L1 proof-settled network, verifies `Shown::whole`, roundtrips `Proof::Shielded(Op::Renew)`
/// with two non-zero nullifiers on the wire, and refuses replay of any burned nullifier.
#[test]
fn two_input_renew_merges_fragmented_notes_in_a_batch() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    assert!(pool.shielded.on_l1(), "default network must settle shielded legs on L1");
    t.batch(&[(pool.faucet, 1 << 44), (address_of(&pool.pool), m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);

    // Fund one trader three times at distinct diversified addresses -> 3 fragmented SOL notes.
    let mut w = Trader::new(9);
    let pays: Vec<_> = (0..3).map(|_| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
    let sol_notes = w.notes(&t, NATIVE);
    assert_eq!(sol_notes.len(), 3);
    let total: u64 = sol_notes.iter().map(|o| o.note.amount).sum();

    // Merge a pair into a fresh diversified address via L1-proved 2-in Op::Renew.
    let merge_pair = |t: &mut Two, w: &mut Trader, a: &amm::Owned, b: &amm::Owned, seed: u8| {
        let to = w.payee();
        let (out_note, kept) = amm::pay_to(&to, NATIVE, a.note.amount + b.note.amount, &[seed; 32]).unwrap();
        let notes_acc = t.state.notes.as_ref().unwrap();
        let made = notes_acc
            .merge_two(
                a,
                b,
                (out_note.owner_root, out_note.salt),
                (out_note.owner_root, [seed.wrapping_add(1); 24]),
                [0; 4],
                t.state.tip.slot + 1,
                t.member.profile(),
                [seed; 32],
            )
            .unwrap();
        let amm::Op::Renew { spend, .. } = made.leg.op else { panic!("expected Op::Renew") };
        assert_ne!(spend.nullifiers[0], [0; 32]);
        assert_ne!(spend.nullifiers[1], [0; 32]);
        let action = MempoolAction::ShieldedRenew {
            spend_wire_hex: hex::encode(spend.to_bytes()),
            kept: wired(&kept),
            admission_hex: None,
        };
        let batch = t.batch(&[], vec![action.clone()], &[]);
        assert!(batch.results[0].is_ok(), "{:?}", batch.results);
        assert_eq!(batch.results[0].as_ref().unwrap()["commitment"], json!(hex::encode(out_note.commitment())));
        let shown = crate::l1_shown::Shown::of(&t.member, &batch.tape.claims, &batch.proofs).unwrap().unwrap();
        shown.whole(&t.member.instance).unwrap();
        (action, batch)
    };

    let (action1, b1) = merge_pair(&mut t, &mut w, &sol_notes[0], &sol_notes[1], 0x77);

    // Wire roundtrip of Proof::Shielded(Op::Renew) with two non-zero nullifiers.
    let proofs: Vec<Proof> = b1.proofs.iter().map(|p| {
        let mut bw = BinWriter::new();
        crate::wire::write_claim_proof(&mut bw, p).unwrap();
        let bytes = bw.finish();
        let mut br = BinReader::new(&bytes);
        let out = read_claim_proof(&mut br).unwrap();
        assert!(br.is_empty());
        out
    }).collect();
    assert!(proofs.iter().any(|p| matches!(p, Proof::Shielded(l) if matches!(&l.op, amm::Op::Renew { spend, .. } if spend.nullifiers[0] != [0; 32] && spend.nullifiers[1] != [0; 32]))));

    // Replay of the 2-in Op::Renew is refused.
    let replay = t.batch(&[], vec![action1], &[]);
    assert!(replay.results[0].as_ref().is_err_and(|e| e.contains("spent before")), "{:?}", replay.results[0]);

    // Cascade second 2-in Op::Renew merge with the third note -> 1 unspent SOL note with exact total.
    let mid_notes = w.notes(&t, NATIVE);
    assert_eq!(mid_notes.len(), 2);
    let _ = merge_pair(&mut t, &mut w, &mid_notes[0], &mid_notes[1], 0x79);

    let after_notes = w.notes(&t, NATIVE);
    assert_eq!(after_notes.len(), 1);
    assert_eq!(after_notes[0].note.amount, total);
}

/// End-to-end multi-seat zero-depth-leak clamped price-only dark clearing + `FlowSelfSettle`:
/// 1. Two whales place massive resting depth away from `p*` (`BuyWhale` strictly below `p*`,
///    `SellWhale` strictly above `p*`) alongside two crossing flow traders (`Buyer` & `Seller`);
/// 2. All 4 submit keeperless `FlowCurveOrder`s (`keeper_cap_hex: None`, verified `FlowOrderAdmission`);
/// 3. The `(3, 4)` committee runs `flow_zero_leak` MPC: `PublicPart::flow_shares_hex` is EMPTY,
///    `FlowClearedSummary::{buy_demand_by_tick, sell_supply_by_tick}` are EMPTY (zero off-tick
///    demand numbers published!), and bi-directional mode isolation is enforced (zero-leak network
///    refuses `flow_shares_hex` AND legacy network refuses `flow_clearing_hex`!);
/// 4. All 4 owners self-settle exact `DRGPOOL5` `(money, goods)` payouts via `FlowSelfSettle`
///    (crossing traders receive exact fills at `p*`, both massive resting whales receive 100% refunds);
/// 5. A formal distinguisher / bijection check on two zero-fee proof-mode batches with identical
///    `(p*, fill)` and wildly different off-tick whale walls confirms bit-for-bit identical MPC transcripts.
#[test]
fn zero_leak_clamped_dark_clearing_whales_and_owner_self_settle_end_to_end() {
    use panzk_zkvm::solana_squared::flow_admit::prove_flow_admission;
    use panzk_zkvm::solana_squared::flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order};
    use panzk_zkvm::solana_squared::flow_keeper::FlowPayee;
    use panzk_zkvm::solana_squared::flow_settle::prove_self_settle;
    use panzk_zkvm::solana_squared::flow_zero_leak::{
        ZeroLeakClearingCert, retarget_deal_for_transcript, run_zero_leak_clearing,
        run_zero_leak_clearing_with_tape,
    };

    let dir = tempfile::tempdir().unwrap();
    let mut made = owner_collection_network(dir.path());
    made.manifest.genesis_pool.as_mut().unwrap().zero_leak_clearing = true;
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    assert!(pool.zero_leak_clearing && !t.member.keeps_caps());
    let venue_id = address_of(&pool.pool);
    t.batch(&[(pool.faucet, 1 << 46), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);

    // Fund 4 traders: crossing buyer, crossing seller, massive resting buy whale, massive resting sell whale.
    let mut traders: Vec<Trader> = (0..4).map(Trader::new).collect();
    for _ in 0..3 {
        let pays: Vec<_> = traders.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
        assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));
    }

    let usd = pool.shielded.asset;
    let (money_asset, goods_asset) = (amm::note_asset(NATIVE), amm::note_asset(usd));
    let key = pool.flow_key.as_ref().unwrap();
    let ladder = pool.ladder;
    let admit_st = AdmitStatement { venue: venue_id, money: money_asset, goods: goods_asset, ladder, most: FLOW_ADMIT_MAX_LOTS };
    let until = t.state.tip.slot + 6;

    let make_order = |t: &Two, w: &mut Trader, side: FlowSide, lots: u64, limit_tick: u8| -> (MempoolAction, KeeperFillCap, ShieldedRecordWire) {
        let sell = side == FlowSide::Sell;
        let gives = if sell { usd } else { NATIVE };
        let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
        let amount = lots * collateral_per_lot;
        let fee_amt = if sell { 0 } else { lots * panzk_zkvm::solana_squared::flow_keeper::CLEARING_FEE };
        let owned = *w
            .notes(t, gives)
            .iter()
            .find(|o| o.note.amount >= amount + fee_amt)
            .expect("trader holds funded note");
        let (to, back, n) = (w.payee(), w.payee(), w.nonce);
        let spec = FlowOrderSpec { side, lot_qty: lots, limit_tick };
        let (paid, mut payout_rec) = amm::pay_to(&to, gives, amount, &[n; 32]).unwrap();
        let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
        let cap = KeeperFillCap { venue_id, spec, collateral_per_lot, amount, owner: paid.owner_root, salt: [n ^ 0x33; 24], to: payee };
        let escrow = cap.escrow(&money_asset, &goods_asset);
        payout_rec.cm = escrow.commitment();
        let third = cap.third_output(&escrow, false).unwrap();
        let (change, kept) = amm::pay_to(&back, gives, owned.note.amount - amount - third.amount, &[n ^ 0x80; 32]).unwrap();
        let (ct, wit) = encrypt_flow_limit_order(key, venue_id, spec, collateral_per_lot, escrow, payee, &[n ^ 0x55; 32]).unwrap();
        let admit = prove_flow_admission(&admit_st, &cap, key, &ct, &wit.r_o[..], t.member.profile(), [n ^ 0x66; 32]).unwrap();
        let notes = t.state.notes.as_ref().unwrap();
        let spend = notes.escrow(&owned, [escrow, change, third], until, flow_order_digest(&ct.to_bytes(), FlowOrderCrowd::Private), t.member.profile(), [n; 32]).unwrap().spend;
        let action = MempoolAction::FlowCurveOrder {
            venue_id_hex: hex::encode(venue_id),
            until,
            spend_wire_hex: hex::encode(spend.to_bytes()),
            flow_ciphertext_wire_hex: hex::encode(ct.to_bytes()),
            flow_admit_hex: Some(hex::encode(admit.to_bytes())),
            payout: wired(&payout_rec),
            change: Some(wired(&kept)),
            keeper_cap_hex: None,
            admission_hex: None,
            crowd: FlowOrderCrowd::Private,
        };
        (action, cap, wired(&payout_rec))
    };

    // Crossing flow around tick 60 (10 lots buy at tick 80 vs 10 lots sell at tick 50),
    // PLUS two massive resting off-tick whale walls:
    // - BuyWhale: 60 lots resting way below p* at tick 12 (unfilled!)
    // - SellWhale: 80 lots resting way above p* at tick 118 (unfilled!)
    let (a0, cap0, rec0) = make_order(&t, &mut traders[0], FlowSide::Buy, 10, 80);
    let (a1, cap1, rec1) = make_order(&t, &mut traders[1], FlowSide::Sell, 10, 50);
    let (a2, cap2, rec2) = make_order(&t, &mut traders[2], FlowSide::Buy, 60, 12);
    let (a3, cap3, rec3) = make_order(&t, &mut traders[3], FlowSide::Sell, 80, 118);

    let cleared_batch = t.batch(&[], vec![a0, a1, a2, a3], &[]);
    assert!(cleared_batch.results.iter().all(Result::is_ok), "{:?}", cleared_batch.results);

    // Verify ZERO off-tick demand numbers in BOTH PublicPart and FlowClearedSummary!
    let pub_part = PublicPart::from_bytes(&cleared_batch.script.public).unwrap();
    assert!(pub_part.flow_shares_hex.is_empty(), "zero-leak mode must NEVER emit 256-tick flow_shares_hex");
    let cert_hex = pub_part.flow_clearing_hex.as_ref().expect("zero-leak cert present");
    let cert = ZeroLeakClearingCert::from_bytes(cert_hex.strict().unwrap()).unwrap();
    assert_eq!(cert.outcome.matched_lots, 10);
    assert!(cert.outcome.tick >= 50 && cert.outcome.tick <= 80, "clearing tick {}", cert.outcome.tick);

    // Bi-directional mode-isolation checks:
    // 1. Zero-leak network MUST refuse legacy 256-tick `flow_shares_hex`.
    let (sum, _) = sum_of(&t.member, &pub_part).unwrap().unwrap();
    let legacy_deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
    let legacy_shares: Vec<HexBytes> = legacy_deal.seat_secrets[1..]
        .iter()
        .map(|s| s.partial_decrypt(&sum, cleared_batch.header.seq).unwrap().to_bytes().into())
        .collect();
    let downgrade = PublicPart { flow_clearing_hex: None, flow_shares_hex: legacy_shares.clone(), ..pub_part.clone() };
    assert!(t.member.opened_flow(&downgrade).is_none(), "zero-leak network must refuse legacy 256-tick flow_shares_hex");
    // 2. Simultaneous `flow_shares_hex` + `flow_clearing_hex` MUST be refused.
    let both = PublicPart { flow_shares_hex: legacy_shares.clone(), ..pub_part.clone() };
    assert!(t.member.opened_flow(&both).is_none(), "batch carrying both opening modes must be refused");
    // 3. Legacy network (`zero_leak_clearing == false`) MUST refuse `flow_clearing_hex` and accept v1 shares with exact `digest50_framed`.
    let mut legacy_manifest = made.manifest.clone();
    legacy_manifest.genesis_pool.as_mut().unwrap().zero_leak_clearing = false;
    let mut legacy_env = Env::local_steps(&legacy_manifest, &dir.path().join("legacy-check"));
    legacy_env.pool.as_mut().unwrap().flow_key = Some(legacy_deal.epoch_key.clone());
    assert!(legacy_env.opened_flow(&pub_part).is_none(), "legacy network must refuse flow_clearing_hex");
    let legacy_opened = legacy_env.opened_flow(&downgrade).expect("legacy network accepts legacy v1 shares");
    let legacy_demand = legacy_opened.demand_opt().expect("legacy mode carries curve");
    assert_eq!(
        legacy_opened.canonical_digest(),
        dsig_field::keccak::digest50_framed(b"solana-squared.opened-sum/v1", &[&legacy_demand.to_bytes(), legacy_opened.notes().as_flattened()]),
        "legacy v1 canonical_digest must match digest50_framed byte-for-byte"
    );

    let cleared = t.state.cleared.clone().expect("batch cleared");
    let summary = cleared.flow_curve.expect("flow summary");
    assert!(summary.buy_demand_by_tick.is_empty(), "summary must contain ZERO off-tick buy depth");
    assert!(summary.sell_supply_by_tick.is_empty(), "summary must contain ZERO off-tick sell depth");
    assert_eq!(summary.clearing_tick, cert.outcome.tick);
    assert_eq!(summary.matched_lots, 10);

    // Every owner (both crossing traders AND both massive resting whales) self-settles exact DRGPOOL5 notes!
    let clear = cert.outcome.candidates[0].clear;
    let scope = panzk_zkvm::solana_squared::shielded_note::scope(&t.member.inst, &pool.notes);
    let settle_terms = panzk_zkvm::solana_squared::flow_settle::SelfTerms {
        venue: venue_id,
        money: money_asset,
        goods: goods_asset,
        clear,
    };
    let binding = panzk_zkvm::solana_squared::shielded_note::flow_self_settle_binding(&scope);
    for (idx, (cap, rec)) in [(cap0, rec0), (cap1, rec1), (cap2, rec2), (cap3, rec3)].into_iter().enumerate() {
        let escrow_cm = cap.escrow(&money_asset, &goods_asset).commitment();
        let expected = cap.mint(&clear, &money_asset, &goods_asset).unwrap();
        if idx == 2 {
            assert_eq!((expected.money.amount, expected.goods.amount), (cap.amount, 0));
        } else if idx == 3 {
            assert_eq!((expected.money.amount, expected.goods.amount), (0, cap.amount));
        } else {
            assert!(expected.goods.amount > 0 || expected.money.amount > 0);
        }
        let (made_pair, amounts, proof) = prove_self_settle(&settle_terms, &cap, &binding, t.member.profile(), [idx as u8 + 1; 32]).unwrap();
        assert_eq!(made_pair[0], escrow_cm);
        assert_eq!(made_pair[1], expected.money.commitment());
        assert_eq!(made_pair[2], expected.goods.commitment());
        let mut money_record = rec.clone();
        money_record.commitment_hex = hex::encode(made_pair[1]);
        money_record.sealed_hex = Some(hex::encode(amounts[0]));
        let mut goods_record = rec;
        goods_record.commitment_hex = hex::encode(made_pair[2]);
        goods_record.sealed_hex = Some(hex::encode(amounts[1]));
        let settle_act = MempoolAction::FlowSelfSettle {
            escrow_cm_hex: hex::encode(escrow_cm),
            money_record,
            goods_record,
            proof_hex: hex::encode(proof.to_bytes()),
        };
        let settled = t.batch(&[], vec![settle_act], &[]);
        assert!(settled.results[0].is_ok(), "owner {idx} self-settle failed: {:?}", settled.results);
    }

    // Formal distinguisher / bijection check: in zero-fee mode (`reserve = false`), two batches
    // with identical `(p*, fill)` and wildly different off-tick whale walls (`100_000` / `250_000`
    // lots vs `1` / `2` lots at shifted ticks) produce BIT-FOR-BIT IDENTICAL MPC transcripts!
    let deal_1 = FlowKeyDeal::deal_seeded([0x51; 32], 4, 3, 0, 0).unwrap();
    let deal_2 = FlowKeyDeal::deal_seeded([0x51; 32], 4, 3, 0, 0).unwrap();
    let encrypt_agg = |specs: &[FlowOrderSpec]| {
        let mut acc = panzk_zkvm::solana_squared::flow_curve::FlowBatchAccumulator::new();
        for (i, &spec) in specs.iter().enumerate() {
            let col = ladder.collateral(spec.side, spec.limit_tick).unwrap();
            let payee = FlowPayee { money_owner: [i as u8; 32], goods_owner: [i as u8; 32], salt: [i as u8; 24] };
            let cap = KeeperFillCap { venue_id, spec, collateral_per_lot: col, amount: spec.lot_qty * col, owner: [i as u8; 32], salt: [i as u8; 24], to: payee };
            let (ct, _) = encrypt_flow_limit_order(&deal_1.epoch_key, venue_id, spec, col, cap.escrow(&money_asset, &goods_asset), payee, &[i as u8 + 9; 32]).unwrap();
            acc.push(&ct).unwrap();
        }
        acc.finish(specs.len() as u32).unwrap()
    };
    let agg_whales = encrypt_agg(&[
        FlowOrderSpec { side: FlowSide::Buy, limit_tick: 12, lot_qty: 100_000 },
        FlowOrderSpec { side: FlowSide::Sell, limit_tick: 118, lot_qty: 250_000 },
        FlowOrderSpec { side: FlowSide::Buy, limit_tick: 80, lot_qty: 10 },
        FlowOrderSpec { side: FlowSide::Sell, limit_tick: 50, lot_qty: 10 },
    ]);
    let agg_decoys = encrypt_agg(&[
        FlowOrderSpec { side: FlowSide::Buy, limit_tick: 30, lot_qty: 1 },
        FlowOrderSpec { side: FlowSide::Sell, limit_tick: 95, lot_qty: 2 },
        FlowOrderSpec { side: FlowSide::Buy, limit_tick: 120, lot_qty: 10 },
        FlowOrderSpec { side: FlowSide::Sell, limit_tick: 50, lot_qty: 10 },
    ]);
    let roster = [0u16, 1, 2];
    let (c1, t1, tape1) = run_zero_leak_clearing(&deal_1, &roster, &agg_whales, 99, &ladder, false, &[0xE1; 32]).unwrap();
    let (c2, _, _) = run_zero_leak_clearing(&FlowKeyDeal::deal_seeded([0x51; 32], 4, 3, 0, 0).unwrap(), &roster, &agg_decoys, 99, &ladder, false, &[0xE2; 32]).unwrap();
    assert_eq!(c1.outcome, c2.outcome);
    assert_eq!(c1.search_bits, c2.search_bits);
    assert_eq!(c1.outcome.fee_lots, None);
    let deal_retarget = FlowKeyDeal::deal_seeded([0x51; 32], 4, 3, 0, 0).unwrap();
    let tape_bijected = retarget_deal_for_transcript(
        &deal_retarget,
        &roster,
        &agg_decoys,
        99,
        &ladder,
        false,
        &t1,
        tape1.delta_mac,
        tape1.alpha_q1,
    )
    .unwrap();
    let (c2_same, t2_same) =
        run_zero_leak_clearing_with_tape(&deal_2, &roster, &agg_decoys, 99, &ladder, false, &[0xE3; 32], &tape_bijected).unwrap();
    assert_eq!(c2_same.outcome, c1.outcome);
    assert_eq!(t2_same, t1);
}

/// Dynamic committee sizing in `Seats` (`4 -> 7 -> 16 -> 28` crossing the 27-seat QAx boundary,
/// and shrinking `7 -> 5`), preserving the 2-epoch lead (`the_next_roster_stands`), round-tripping
/// through `DeskState::to_bytes`/`from_bytes`, giving passive keyless stake `0` active voting weight,
/// and strictly refusing `Seats::rotation` whenever `<= 2/3` of total stake is key-ready.
#[test]
fn dynamic_seats_grow_4_to_28_qax_shrink_7_to_5_and_refuse_sub_two_thirds_ready() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        max_seqs: 4,
        first_epoch: Some(2),
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 8,
        relays: Some(0),
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    let env = Env::new(m, None, &made.keys_dir).unwrap();
    let mut state = DeskState::genesis(&env, m).unwrap();

    let mk_holders = |from: u8, n: usize| -> (Vec<SigningKey>, Vec<crate::seats::Holder>) {
        let ks: Vec<_> = (0..n).map(|i| SigningKey::from_bytes(&[from.wrapping_add(i as u8); 32])).collect();
        let hs = ks.iter().enumerate().map(|(i, k)| crate::seats::Holder {
            key: k.verifying_key().to_bytes(),
            endpoint: format!("https://seat-{from}-{i}.example"),
        }).collect();
        (ks, hs)
    };

    // 1) Schedule epoch 2 (now=0 -> target=2): grow 4 -> 7 with unequal stakes + passive keyless stake.
    //    First verify a schedule whose active stake is <= 2/3 of total stake is refused immediately.
    let (ks7, hs7) = mk_holders(10, 7);
    let stakes7 = vec![20, 15, 15, 10, 10, 5, 5]; // sum = 80
    assert!(state.seats.schedule_roster(&env, 0, hs7.clone(), 2, stakes7.clone(), 40).is_err(), "80/120 = 2/3 must refuse");
    let r_e2 = state.seats.schedule_roster(&env, 0, hs7.clone(), 2, stakes7.clone(), 20).unwrap(); // 80/100 = 80% > 2/3
    assert_eq!((r_e2.epoch, r_e2.committee_size, r_e2.fault_bound, r_e2.quorum), (2, 7, 2, 5));
    // 2-epoch lead (`the_next_roster_stands`): epochs 0 and 1 stay 4 seats!
    assert_eq!((state.seats.roster(&env, 0).committee_size, state.seats.roster(&env, 1).committee_size), (4, 4));
    assert_eq!(state.seats.roster(&env, 2), r_e2);

    // 2) Schedule epoch 3 (now=1 -> target=3): grow 7 -> 16; epoch 4 (now=2 -> target=4): grow 16 -> 28 (> 27 QAx!).
    let (_ks16, hs16) = mk_holders(30, 16);
    let r_e3 = state.seats.schedule_roster(&env, 1, hs16, 5, vec![], 0).unwrap();
    assert_eq!((r_e3.epoch, r_e3.committee_size, r_e3.fault_bound, r_e3.quorum), (3, 16, 5, 11));
    assert!(r_e3.committee_size as usize <= dsig_solana_wire::bridge_vault::MAX_L1_ANCHOR_SEATS);

    let (_ks28, hs28) = mk_holders(60, 28);
    let r_e4 = state.seats.schedule_roster(&env, 2, hs28, 9, vec![], 0).unwrap();
    assert_eq!((r_e4.epoch, r_e4.committee_size, r_e4.fault_bound, r_e4.quorum), (4, 28, 9, 19));
    assert!(r_e4.committee_size as usize > dsig_solana_wire::bridge_vault::MAX_L1_ANCHOR_SEATS);

    // 3) Schedule epoch 5 (now=3 -> target=5): shrink 28 -> 7 -> 5!
    let (_ks5, hs5) = mk_holders(120, 5);
    let r_e5 = state.seats.schedule_roster(&env, 3, hs5, 1, vec![], 0).unwrap();
    assert_eq!((r_e5.epoch, r_e5.committee_size, r_e5.fault_bound, r_e5.quorum), (5, 5, 1, 4));

    // DeskState binary serialization preserves resized rosters, fault_bounds, and stakes verbatim!
    let restored = DeskState::from_bytes(&env, &state.to_bytes()).unwrap();
    assert_eq!(restored.seats, state.seats);
    assert_eq!(restored.seats.roster(&env, 4), r_e4);
    assert_eq!(restored.seats.roster(&env, 5), r_e5);

    // 4) Key-ready rotation gate at epoch 1 -> epoch 2 (closing batch seq = 5):
    //    Epoch 2 has active stakes [20, 15, 15, 10, 10, 5, 5] (sum 80) + passive keyless stake 20 (total 100).
    //    - Seats 0,1,2,3 register step keys -> ready = 20+15+15+10 = 60 <= 66.67 -> REFUSE rotation!
    let step_words = |indices: &[usize]| -> Vec<HexBytes> {
        indices.iter().map(|&i| {
            let k = [i as u64 + 100, 0, 0, 0];
            NextKey::sign(&ks7[i], &env.instance, 2, i as u32, &k).to_bytes().into()
        }).collect()
    };
    // Batch seq=2 is in epoch 1 (first=2, each=4 -> epoch 1 is 2..6, closing batch is seq=5).
    state.seats.take_steps(&env, 2, &step_words(&[0, 1, 2, 3]));
    assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (false, 60, 100));
    assert!(state.seats.rotation(&env, 5).unwrap_err().contains("at most two thirds"));
    assert!(state.seats.quorum(&env, 2).is_none());

    //    - Seat 5 (stake 5) registers -> ready = 65 <= 66.67 -> STILL REFUSE!
    state.seats.take_steps(&env, 3, &step_words(&[5]));
    assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (false, 65, 100));
    assert!(state.seats.rotation(&env, 5).is_err());

    //    - Seat 4 (stake 10) registers -> ready = 75 > 66.67 -> ROTATION SUCCEEDS!
    //      Passive keyless stake (20) + unready seat 6 (5) have 0 active voting weight!
    state.seats.take_steps(&env, 4, &step_words(&[4]));
    assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (true, 75, 100));
    let q2 = state.seats.quorum(&env, 2).expect("valid active quorum for epoch 2");
    assert_eq!(q2.members.len(), 6, "unready seat 6 and passive stake get 0 active weight");
    let rot = state.seats.rotation(&env, 5).unwrap().expect("rotation at closing batch");
    assert_eq!(rot.committee, q2.root());
}

/// Independent review Finding #1: changing `f/q` without changing `N` (e.g. `(7,0,4) -> (7,2,5)`)
/// must NOT take the `s.first` shortcut and install the old threshold `4`.
#[test]
fn same_size_fault_bound_change_preserves_the_new_quorum() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        committee_size: 7,
        fault_bound: 0,
        pool: false,
        custody: true,
        max_seqs: 4,
        first_epoch: Some(2),
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 8,
        relays: Some(0),
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    let env = Env::new(m, None, &made.keys_dir).unwrap();
    let mut state = DeskState::genesis(&env, m).unwrap();
    assert_eq!((env.roster.committee_size, env.roster.fault_bound, env.roster.quorum), (7, 0, 4));
    assert_eq!(env.seated.as_ref().unwrap().first.threshold, 4);
    let ks7: Vec<_> = (0..7).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let hs7 = state.seats.holders(&env, 0);

    // Same 7 holders, raise fault bound 0 -> 2 so two_thirds_rule(7, 2) = 5 > s.first.threshold (4).
    let r2 = state.seats.schedule_roster(&env, 0, hs7, 2, vec![], 0).unwrap();
    assert_eq!((r2.committee_size, r2.fault_bound, r2.quorum), (7, 2, 5));
    assert_eq!(state.seats.roster(&env, 2).quorum, 5);

    // Only 4 of 7 keys ready (== s.first.threshold): must refuse rotation!
    let step_words = |indices: &[usize]| -> Vec<HexBytes> {
        indices.iter().map(|&i| {
            let k = [i as u64 + 200, 0, 0, 0];
            NextKey::sign(&ks7[i], &env.instance, 2, i as u32, &k).to_bytes().into()
        }).collect()
    };
    state.seats.take_steps(&env, 2, &step_words(&[0, 1, 2, 3]));
    assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (false, 4, 7));
    assert!(state.seats.quorum(&env, 2).is_none());
    assert!(state.seats.rotation(&env, 5).is_err());

    // 5 of 7 ready: quorum threshold MUST be 5 (not 4 from s.first)!
    state.seats.take_steps(&env, 3, &step_words(&[4]));
    assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (true, 5, 7));
    let q = state.seats.quorum(&env, 2).unwrap();
    assert_eq!((q.members.len(), q.threshold), (5, 5));
    assert_eq!(state.seats.rotation(&env, 5).unwrap().unwrap().committee, q.root());
}

/// Independent review Finding #2: a resized, partially key-ready equal-weight committee
/// honors `max(roster.quorum, 2*N/3 + 1)` and never lowers the threshold below `roster.quorum`
/// or installs a `<= 2/3` threshold.
#[test]
fn resized_equal_weight_committee_does_not_lower_the_roster_quorum() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        max_seqs: 4,
        first_epoch: Some(2),
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 8,
        relays: Some(0),
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    let env = Env::new(m, None, &made.keys_dir).unwrap();
    let mut state = DeskState::genesis(&env, m).unwrap();

    // 1) Grow 4 -> 8 with f=2 (two_thirds_rule(8, 2) = 6):
    let ks8: Vec<_> = (0..8).map(|i| SigningKey::from_bytes(&[40 + i as u8; 32])).collect();
    let hs8: Vec<_> = ks8.iter().enumerate().map(|(i, k)| crate::seats::Holder {
        key: k.verifying_key().to_bytes(),
        endpoint: format!("https://seat8-{i}.example"),
    }).collect();
    let r2 = state.seats.schedule_roster(&env, 0, hs8, 2, vec![], 0).unwrap();
    assert_eq!((r2.committee_size, r2.fault_bound, r2.quorum), (8, 2, 6));

    let step_words = |epoch: u64, ks: &[SigningKey], base: u64, indices: &[usize]| -> Vec<HexBytes> {
        indices.iter().map(|&i| {
            let k = [i as u64 + base, 0, 0, 0];
            NextKey::sign(&ks[i], &env.instance, epoch, i as u32, &k).to_bytes().into()
        }).collect()
    };
    // 5 of 8 ready (< 6): must refuse!
    state.seats.take_steps(&env, 2, &step_words(2, &ks8, 300, &[0, 1, 2, 3, 4]));
    assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (false, 5, 8));
    assert!(state.seats.quorum(&env, 2).is_none());
    assert!(state.seats.rotation(&env, 5).is_err());

    // 6 of 8 ready (partial: seats 6 & 7 unready -> 0 active weight): installs 6 active seats with threshold 6 == r2.quorum!
    state.seats.take_steps(&env, 3, &step_words(2, &ks8, 300, &[5]));
    assert_eq!(state.seats.key_ready_ok(&env, 2, |_| false), (true, 6, 8));
    let q2 = state.seats.quorum(&env, 2).unwrap();
    assert_eq!((q2.members.len(), q2.threshold), (6, 6));
    assert_eq!(state.seats.rotation(&env, 5).unwrap().unwrap().committee, q2.root());

    // 2) Also verify (7, 0, 4) where two_thirds_rule(7,0)=4 < 2*7/3+1=5:
    //    4 ready is <= 2/3 so refused; 5 ready installs threshold 5 = max(roster.quorum, 2*7/3+1)!
    let ks7: Vec<_> = (0..7).map(|i| SigningKey::from_bytes(&[70 + i as u8; 32])).collect();
    let hs7: Vec<_> = ks7.iter().enumerate().map(|(i, k)| crate::seats::Holder {
        key: k.verifying_key().to_bytes(),
        endpoint: format!("https://seat7-{i}.example"),
    }).collect();
    let r3 = state.seats.schedule_roster(&env, 1, hs7, 0, vec![], 0).unwrap();
    assert_eq!((r3.committee_size, r3.fault_bound, r3.quorum), (7, 0, 4));
    state.seats.take_steps(&env, 6, &step_words(3, &ks7, 400, &[0, 1, 2, 3]));
    assert_eq!(state.seats.key_ready_ok(&env, 3, |_| false), (false, 4, 7));
    assert!(state.seats.quorum(&env, 3).is_none());
    state.seats.take_steps(&env, 7, &step_words(3, &ks7, 400, &[4]));
    assert_eq!(state.seats.key_ready_ok(&env, 3, |_| false), (true, 5, 7));
    let q3 = state.seats.quorum(&env, 3).unwrap();
    assert_eq!((q3.members.len(), q3.threshold), (5, 5));
    assert_eq!(state.seats.rotation(&env, 9).unwrap().unwrap().committee, q3.root());
}

/// End-to-end enforcement of the `K = 3` non-public private-order rule:
/// 1. A standing maker bound as `public_maker` is NOT counted toward `K = 3`:
///    - 1 `PublicMaker` + 1 `Private` waits (`clears() == false`, `flow_items == []`, `sum_of` refuses);
///    - 1 `PublicMaker` + 2 `Private` still waits (`sum_of` refuses).
/// 2. Cryptographic anti-tampering (`Inputs::from_parsed` / `admitted_flow` + `Draft::flow_order`):
///    - A node stripping `PublicMaker` -> `Private` is refused (invalid spend binding);
///    - A node forging `Private` -> `TradeNow` is refused at ingress AND in `Inputs::from_parsed`.
/// 3. Selective fallback without leaking waiting orders:
///    - With `{PublicMaker, Private (Alice), TradeNow (Bob)}`, ONLY `{PublicMaker, Bob}` clears while Alice stays safely in `state.window`.
/// 4. Owner-signed replacement:
///    - Alice signs a `TradeNow` replacement on her SAME note (`until + 1`), replacing her `Private` order and clearing against `PublicMaker`.
/// 5. Full crowd (`K = 3` non-public + `PublicMaker`):
///    - 3 `Private` orders + 1 `PublicMaker` clear all 4 together.
#[test]
fn private_flow_waits_for_three_non_public_and_owner_signed_trade_now_replaces_it() {
    let dir = tempfile::tempdir().unwrap();
    let made = owner_collection_network(dir.path());
    let m = &made.manifest;
    let env = |n: u8| Env::local_steps(m, &dir.path().join(n.to_string()));
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let venue_id = address_of(&pool.pool);
    t.batch(&[(pool.faucet, 1 << 44), (venue_id, m.genesis_pool.as_ref().unwrap().pool_lamports)], vec![], &[]);

    let mut who: Vec<Trader> = (0..6).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

    let until = t.state.tip.slot + 20;
    let (maker_order, maker_spend) = who[0].offer_with(&t, true, 300_000_000, 50, until, FlowOrderCrowd::PublicMaker);
    let (alice_priv, alice_spend) = who[1].offer(&t, false, 2 * SOL, 80, until);
    let (bob_priv, _) = who[2].offer(&t, false, 2 * SOL, 75, until);

    // 1a. PublicMaker + 1 Private -> waits, does not clear, sum_of refuses.
    let small_pub = PublicPart {
        slot: t.state.tip.slot + 1,
        items: vec![maker_order.clone().into(), alice_priv.clone().into()],
        flow_items: vec![0, 1],
        ..PublicPart::default()
    };
    assert!(sum_of(&t.member, &small_pub).unwrap_err().contains("3 non-public orders"));

    // 1b. PublicMaker + 2 Private -> STILL only 2 non-public, sum_of refuses.
    let two_priv_pub = PublicPart {
        slot: t.state.tip.slot + 1,
        items: vec![maker_order.clone().into(), alice_priv.clone().into(), bob_priv.clone().into()],
        flow_items: vec![0, 1, 2],
        ..PublicPart::default()
    };
    assert!(sum_of(&t.member, &two_priv_pub).unwrap_err().contains("3 non-public orders"));

    // 2a. Node tries to strip `PublicMaker` -> `Private` to spoof K=3: refused by spend binding check!
    let mut stripped_maker = maker_order.clone();
    if let MempoolAction::FlowCurveOrder { crowd, .. } = &mut stripped_maker {
        *crowd = FlowOrderCrowd::Private;
    }
    let spoofed_k3 = PublicPart {
        slot: t.state.tip.slot + 1,
        items: vec![stripped_maker.into(), alice_priv.clone().into(), bob_priv.clone().into()],
        flow_items: vec![0, 1, 2],
        ..PublicPart::default()
    };
    assert!(sum_of(&t.member, &spoofed_k3).is_err(), "stripping PublicMaker must fail Spend binding check");

    // 2b. Node tries to forge `TradeNow` onto Alice's `Private` order: refused at ingress AND in `sum_of`!
    let mut forged_tn = alice_priv.clone();
    if let MempoolAction::FlowCurveOrder { crowd, .. } = &mut forged_tn {
        *crowd = FlowOrderCrowd::TradeNow;
    }
    let mut draft = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    assert!(draft.offer(&mut t.sequencer, forged_tn.clone().into()).is_err(), "forged TradeNow must fail ingress");
    let forged_pub = PublicPart {
        slot: t.state.tip.slot + 1,
        items: vec![maker_order.clone().into(), forged_tn.into()],
        flow_items: vec![0, 1],
        ..PublicPart::default()
    };
    assert!(sum_of(&t.member, &forged_pub).is_err(), "forged TradeNow must fail committee Spend binding check");

    // 3. Submit PublicMaker + Alice (Private): both rest in window with exact crowd tags; nothing clears.
    let a = t.batch(&[], vec![maker_order.clone(), alice_priv.clone()], &[]);
    assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|v| v["waits"] == json!(true))), "{:?}", a.results);
    assert!(t.state.cleared.is_none());
    assert_eq!(t.state.window, [
        Resting { intent: maker_spend.made[0], until, crowd: FlowOrderCrowd::PublicMaker },
        Resting { intent: alice_spend.made[0], until, crowd: FlowOrderCrowd::Private },
    ]);

    // 4. Bob submits explicit `TradeNow` alongside resting PublicMaker + Alice (Private):
    //    ONLY {PublicMaker, Bob} clears (`filled == 2`); Alice's `Private` order stays untouched in window!
    let (bob_tn, _) = who[2].offer_with(&t, false, 2 * SOL, 80, until, FlowOrderCrowd::TradeNow);
    let b = t.batch(&[], vec![maker_order, alice_priv.clone(), bob_tn], &[]);
    assert_eq!(b.results[0].as_ref().unwrap()["pendingSelfSettle"], json!(true));
    assert_eq!(b.results[1].as_ref().unwrap()["waits"], json!(true), "Alice's Private order must keep waiting");
    assert_eq!(b.results[2].as_ref().unwrap()["pendingSelfSettle"], json!(true));
    assert_eq!(t.state.cleared.as_ref().unwrap().filled, 2);
    assert_eq!(t.state.window, [Resting { intent: alice_spend.made[0], until, crowd: FlowOrderCrowd::Private }]);

    // 5. Alice replaces her resting Private order on the SAME note with owner-signed `TradeNow` (`until + 1`)
    //    against a fresh standing maker: replacement clears cleanly (`filled == 2`)!
    let (maker2, _) = who[3].offer_with(&t, true, 300_000_000, 50, until + 5, FlowOrderCrowd::PublicMaker);
    let (alice_tn, _) = who[1].offer_with(&t, false, 2 * SOL, 80, until + 1, FlowOrderCrowd::TradeNow);
    let c = t.batch(&[], vec![alice_priv, alice_tn, maker2], &[]);
    assert!(c.results[0].is_err(), "earlier Private order replaced by later TradeNow on same note");
    assert_eq!(c.results[1].as_ref().unwrap()["pendingSelfSettle"], json!(true));
    assert_eq!(c.results[2].as_ref().unwrap()["pendingSelfSettle"], json!(true));
    assert_eq!(t.state.cleared.as_ref().unwrap().filled, 2);
    assert!(t.state.window.is_empty());

    // 6. Full K = 3 non-public crowd + PublicMaker clears all 4 orders together!
    let until2 = t.state.tip.slot + 20;
    let full = vec![
        who[0].offer_with(&t, true, 300_000_000, 50, until2, FlowOrderCrowd::PublicMaker).0,
        who[3].offer(&t, false, 2 * SOL, 80, until2).0,
        who[4].offer(&t, false, 2 * SOL, 75, until2).0,
        who[5].offer(&t, true, 200_000_000, 55, until2).0,
    ];
    let d = t.batch(&[], full, &[]);
    assert!(d.results.iter().all(|r| r.as_ref().is_ok_and(|v| v["pendingSelfSettle"] == json!(true))), "{:?}", d.results);
    assert_eq!(t.state.cleared.as_ref().unwrap().filled, 4);
}

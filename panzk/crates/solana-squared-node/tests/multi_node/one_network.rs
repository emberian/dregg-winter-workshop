// SPDX-License-Identifier: AGPL-3.0-or-later
//! One network with everything on it, whose vault takes nobody's word: L1 checks the proof of each batch, and carries out itself what the proof leaves, the private notes'
//! account and its pool among it. The same transfers, sealed order and private trades as on a network that its committee vouches for, and a public account that pays into
//! private notes.

use super::*;
use dreggference_wire::pool5::DrgPool5Note;
use solana_squared_node::wire::{PaidNote, ShieldedRecordWire};

#[test]
fn accounts_sealed_orders_and_private_notes_settle_by_proofs() {
    let n = Net::up(L1ExecutionKind::L1ZkProof { room: "open".into() });
    assert_eq!(n.status()["settled_by"], "proof");
    let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
    assert_eq!((&network["oneTime"], &network["notes"]), (&json!(true), &json!(true)));
    let events = Events::of(&n.sequencer);
    let (alice, bob) = (user(60), user(61));
    timed("deposits, transfers and a sealed order", || a_sealed_order_is_opened_and_paid(&n, &events, &alice, &bob));
    timed("a public account pays into a note", || {
        let sk = [0x51; 32];
        pays_into_notes(&n, &alice, &Notes { sk, wallet: Wallet::from_seed(&[0x52; 32], &pool5_pk_prf(&sk)) });
    });
    timed("trades of notes", || notes_trade_and_leave(&n));
    let s = n.see();
    assert!(!s.frozen && s.seq > 8, "{} batches, each by its proof", s.seq);
}

/// 9,000,000 lamports of `alice` go into a note of `w`.
pub(super) fn pays_into_notes(n: &Net, alice: &SigningKey, w: &Notes) {
    let env = PoolEnv::of(n.m()).unwrap().expect("a pool");
    let a = account_of(alice);
    let (had, held) = (n.shown(&a), n.shown(&env.notes));
    let (note, r): (DrgPool5Note, _) = amm::pay_to(&w.payee(1), NATIVE, 9_000_000, &[0x53; 32]).unwrap();
    let make = |slot: u64, amount: u64| {
        let tx = tx_of(&amm::shield_salt(&[note], had.nonce), &[], [a, env.notes].into_iter());
        let m = n.leg(&tx, &a, &had, &vk_of(&VkDesc::Signer(addr(alice))), &COMMITMENT, Moves::lamports(-9_005_000), had.nonce, slot);
        MempoolAction::Shield {
            from: a,
            from_new_commitment: COMMITMENT,
            notes: vec![PaidNote { asset: 0, amount, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) }],
            records: vec![ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }],
            fee: 5_000,
            auth_hex: hex::encode(alice.sign(&wide(&m)).to_bytes()),
            signer_pubkey_hex: Some(hex::encode(addr(alice))),
        }
    };
    n.refused("a payment into another note than was signed", |slot| make(slot, 9_000_001));
    n.act(|slot| make(slot, 9_000_000));
    assert_eq!(n.shown(&a).lamports, had.lamports - 9_005_000);
    assert_eq!(n.shown(&env.notes).lamports, held.lamports + 9_000_000);
    let (mine, _) = w.find(&ask("GET", &format!("{}/state", n.gateway), None).unwrap());
    assert_eq!(mine.iter().map(|m| m.1.note.amount).collect::<Vec<_>>(), [9_000_000], "its owner finds it by its record");
}

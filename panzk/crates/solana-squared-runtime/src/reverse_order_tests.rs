// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders for payments on an EVM chain through a node: a shielded note funds each, the receipt of one pays whoever made the payment, and the other goes back into a
//! note that its owner finds. A member that proves nothing makes the same batches ([`Net::batch`]). The chain is made up, and the network's checkpoint is its last block.

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::canonical_markets::fixtures::{Ethereum, keccak};
use panzk_zkvm::solana_squared::reverse_order::{Move, ReverseLeg, Terms};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord};
use panzk_zkvm::solana_squared::shielded_note::exit_notes;
use panzk_zkvm::solana_squared::step::{Root, tx_of};

use crate::book::Draft;
use crate::chains::{Anchor, ChainsConfig, EthereumConfig, Pins};
use crate::claims::Act;
use crate::config::decode_hex_exact;
use crate::markets::tests::Net;
use crate::markets::{MarketAct, NotePays};
use crate::wire::{MempoolAction, PaidNote, ShieldedRecordWire};

const CHAIN: u64 = 8_453;
/// A block `n` of the made-up chain is at `12 n` seconds. The payments are in time through this one.
const LAST: u64 = 100;
const LAMPORTS: u64 = 40_000_000;
const FEE: u64 = 5_000;
const CLAIMANT: [u8; 32] = [0x77; 32];
const DELIVERY: [u8; 20] = [0xd1; 20];

/// The notes of the shielded account's records of the last batch that `who` finds.
fn finds(n: &Net, who: &Wallet, sk: &[u8; 32]) -> Vec<amm::Owned> {
    let one = |r: &ShieldedRecordWire| NoteRecord {
        cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
        kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()),
        body: decode_hex_exact("", &r.body_hex).unwrap(),
    };
    let all: Vec<_> = n.state.records.pool.iter().map(one).collect();
    amm::receive(who, sk, &all).into_iter().map(|x| x.1).collect()
}

struct Order {
    terms: Terms,
    note: PaidNote,
    record: ShieldedRecordWire,
}

fn wired(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None }
}

fn order(notes: Root, owner: &Wallet, i: u8) -> Order {
    let (n, r) = amm::pay_to(&owner.address(&owner.index(&[7; 8])), NATIVE, LAMPORTS - FEE, &[i; 32]).unwrap();
    let terms = Terms {
        chain_id: CHAIN, delivery: DELIVERY, recipient: [0x22; 20], asset: [0; 20], amount: 1_000_000, expiry: 12 * LAST, lamports: LAMPORTS, fee: FEE, notes,
        refund: n.commitment(), memo: panzk_zkvm::solana_squared::evm_onboarding::memo_digest(&r.kem[..], &r.body), nonce: [i; 32],
    };
    let note = PaidNote { asset: NATIVE, amount: n.amount, owner_hex: hex::encode(n.owner_root), salt_hex: hex::encode(n.salt) };
    Order { terms, note, record: wired(&r) }
}

fn settle(leg: &ReverseLeg, back: Option<&Order>) -> MempoolAction {
    MempoolAction::ReverseOrderSettle { leg_hex: hex::encode(leg.to_bytes()), refund: back.map(|o| o.note.clone()), record: back.map(|o| o.record.clone()) }
}

fn refused(n: &mut Net, action: MempoolAction) -> String {
    let mut d = Draft::new(&mut n.sequencer, &n.state, &[]).unwrap();
    d.item(&n.sequencer, action, None).and_then(|i| d.offer(&mut n.sequencer, i)).unwrap_err()
}

#[test]
fn a_reverse_order_pays_by_its_receipt_or_goes_back() {
    let mut n = Net::new();
    let (pool, inst) = (n.member.pool.clone().unwrap(), n.member.inst);
    let sk = [0x91; 32];
    let who = Wallet::from_seed(&[0x92; 32], &pool5_pk_prf(&sk));
    n.batch(&[(pool.faucet, 1 << 44)], vec![]);
    n.batch(&[], vec![MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(who.address(&who.index(&[0; 8])).0) }]);
    let owned = finds(&n, &who, &sk);
    let orders = [order(pool.notes, &who, 1), order(pool.notes, &who, 2)];

    // The chain: the first order's payment is in its state from the block `LAST` on, and the second was never made.
    let slot = orders[0].terms.slot(&inst);
    let mut e = Ethereum::default();
    e.block(LAST - 1, &[(DELIVERY, [1; 32], [1; 32])]);
    (LAST..LAST + 2).for_each(|b| e.block(b, &[(DELIVERY, slot, CLAIMANT)]));
    let head = keccak(&e.headers[0]);

    let fund = |n: &Net, o: &Order, owned: &amm::Owned| {
        let (salt, out) = ([o.terms.nonce[0].into(), 0, 0, 0], LAMPORTS + 9);
        let tx = tx_of(&salt, &[], [pool.notes, o.terms.address()].into_iter());
        let x = n.state.notes.as_ref().unwrap().pay_out(owned, out, &tx, [6; 24], n.member.profile(), [7; 32]).unwrap();
        let pays = NotePays { spend_wire_hex: hex::encode(x.to_bytes()), change: Some(crate::book::a_record(&x.made[0])), admission_hex: None };
        MempoolAction::ReverseOrderFund { terms_hex: hex::encode(o.terms.to_bytes()), salt, pays, fee: 9 }
    };
    // A network that does not follow the chain takes no lamports for it.
    let first = fund(&n, &orders[0], &owned[0]);
    assert!(refused(&mut n, first.clone()).contains("does not follow"));
    let pins = Pins::of(&ChainsConfig {
        ethereum: vec![EthereumConfig { chain_id: CHAIN, final_blocks_hex: vec![hex::encode(head)], light: None }],
        ..ChainsConfig::default()
    }).unwrap();
    for env in [&mut n.sequencer, &mut n.member] {
        env.markets.as_mut().unwrap().chains = pins.clone();
    }
    n.batch(&[], vec![first.clone()]);
    assert!(refused(&mut n, first).contains("funded before"));
    // The change of the first pays for the second.
    let spent = &owned[0];
    let change = exit_notes(spent, LAMPORTS + 9, (spent.note.owner_root, [6; 24])).unwrap()[0];
    let second = fund(&n, &orders[1], &amm::Owned { note: change, ..*spent });
    n.batch(&[], vec![second]);
    let at = orders.each_ref().map(|o| o.terms.address());
    assert_eq!(at.map(|k| n.has(&k, NATIVE)[0]), [i128::from(LAMPORTS); 2]);

    // --- By what the chain shows ---

    let nodes = |o: &Order, b: u64| e.tries.opening(&e.states[&b], &DELIVERY, &o.terms.slot(&inst)).unwrap();
    let paid = |o: &Order, claimant: [u8; 32], b: u64| {
        let [account, storage] = nodes(o, b);
        ReverseLeg { terms: o.terms, action: Move::Paid { block: b, claimant, account, storage, salt: [1; 4] } }
    };
    let unpaid = |o: &Order, b: u64| {
        let [account, storage] = nodes(o, b);
        ReverseLeg { terms: o.terms, action: Move::Unpaid { header: e.headers[(LAST + 1 - b) as usize].clone(), account, storage } }
    };
    assert!(refused(&mut n, settle(&paid(&orders[0], CLAIMANT, LAST), None)).contains("does not follow"));
    let headers_hex = e.headers.iter().map(hex::encode).collect();
    n.act(vec![MarketAct::Claims { of: Act::Follow { of: Anchor::Ethereum { chain_id: CHAIN, under_hex: hex::encode(head), headers_hex } } }]);

    for (leg, back, why) in [
        (paid(&orders[0], [0x78; 32], LAST), None, "no receipt"),
        (paid(&orders[0], CLAIMANT, LAST - 1), None, "no receipt"),
        (paid(&orders[1], CLAIMANT, LAST + 1), None, "no receipt"),
        (unpaid(&orders[0], LAST + 1), Some(&orders[0]), "was made"),
        (unpaid(&orders[1], LAST), Some(&orders[1]), "still in time"),
        (unpaid(&orders[1], LAST + 1), Some(&orders[0]), "not the note"),
        (unpaid(&orders[1], LAST + 1), None, "without its note"),
    ] {
        let e = refused(&mut n, settle(&leg, back));
        assert!(e.contains(why), "{e}, where it had to say: {why}");
    }
    let mut silent = settle(&unpaid(&orders[1], LAST + 1), Some(&orders[1]));
    let MempoolAction::ReverseOrderSettle { record, .. } = &mut silent else { unreachable!() };
    *record = None;
    assert!(refused(&mut n, silent).contains("without its record"));

    // --- Both ways out, in one batch ---

    let (out, home) = (settle(&paid(&orders[0], CLAIMANT, LAST), None), settle(&unpaid(&orders[1], LAST + 1), Some(&orders[1])));
    let made = n.batch(&[], vec![out.clone(), home.clone()]);
    let told: Vec<_> = made.results.into_iter().map(Result::unwrap).collect();
    assert_eq!((&told[0]["to_hex"], &told[0]["lamports"]), (&hex::encode(CLAIMANT).into(), &(LAMPORTS - FEE).to_string().into()));
    assert_eq!(at.map(|k| n.has(&k, NATIVE)[0]), [0; 2]);
    let back = finds(&n, &who, &sk);
    assert!(back.iter().any(|o| o.note.commitment() == orders[1].terms.refund && o.note.amount == LAMPORTS - FEE), "its owner finds the refund");
    for again in [out, home] {
        assert!(refused(&mut n, again).contains("settled before"));
    }
}

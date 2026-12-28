// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deterministic test orders shared by the ledger and the runtime.

use super::*;
use crate::solana_squared::{
    flow_admit::prove_flow_admission,
    flow_curve::{FlowOrderSpec, encrypt_flow_limit_order},
    flow_keeper::FlowPayee,
};

/// Fund one actual escrow from an existing note in this account. Different
/// orders in a fixture must use different seeds.
#[allow(clippy::too_many_arguments)]
pub fn order(
    notes: &Shielded,
    owned: &Owned,
    key: &FlowEpochKey,
    terms: AdmitStatement,
    spec: FlowOrderSpec,
    crowd: FlowOrderCrowd,
    until: u64,
    seed: u8,
) -> (FlowSpend, Admission, KeeperFillCap) {
    let owner = owned.note.owner_root;
    let to = FlowPayee { money_owner: owner, goods_owner: owner, salt: [seed ^ 0x40; 24] };
    order_with_payout(notes, owned, key, terms, spec, crowd, until, seed, to)
}

/// Specify the wallet's actual payout recipients to test recovery.
#[allow(clippy::too_many_arguments)]
pub fn order_with_payout(
    notes: &Shielded,
    owned: &Owned,
    key: &FlowEpochKey,
    terms: AdmitStatement,
    spec: FlowOrderSpec,
    crowd: FlowOrderCrowd,
    until: u64,
    seed: u8,
    to: FlowPayee,
) -> (FlowSpend, Admission, KeeperFillCap) {
    let amount = terms.ladder.collateral(spec.side, spec.limit_tick).unwrap() * spec.lot_qty;
    let fee = clearing_fee(if spec.side == FlowSide::Buy { spec.lot_qty } else { 0 }, false).unwrap();
    let change = DrgPool5Note::standard(owned.note.asset_id, owned.note.amount - amount - fee,
        owned.note.owner_root, [seed ^ 0x80; 24]);
    order_with_records(notes, owned, key, terms, spec, crowd, until, seed, to, change)
}

/// Use both the owner's change record and their chosen payout records.
#[allow(clippy::too_many_arguments)]
pub fn order_with_records(
    notes: &Shielded,
    owned: &Owned,
    key: &FlowEpochKey,
    terms: AdmitStatement,
    spec: FlowOrderSpec,
    crowd: FlowOrderCrowd,
    until: u64,
    seed: u8,
    to: FlowPayee,
    change: DrgPool5Note,
) -> (FlowSpend, Admission, KeeperFillCap) {
    let owner = owned.note.owner_root;
    let collateral_per_lot = terms.ladder.collateral(spec.side, spec.limit_tick).unwrap();
    let cap = KeeperFillCap {
        venue_id: terms.venue, spec, collateral_per_lot, amount: collateral_per_lot * spec.lot_qty,
        owner, salt: [seed; 24], to,
    };
    let escrow = cap.escrow(&terms.money, &terms.goods);
    let fee = cap.fee_note(&escrow).unwrap();
    let (ct, secret) = encrypt_flow_limit_order(key, terms.venue, spec, collateral_per_lot, escrow, cap.to, &[seed ^ 0x55; 32]).unwrap();
    let admission = prove_flow_admission(&terms, &cap, key, &ct, &secret.r_o[..], BinZkProfile::Everyday80, [seed ^ 0xaa; 32]).unwrap();
    let ciphertext = flow_order_digest(&ct.to_bytes(), crowd);
    let binding = flow_order_binding_of(&notes.scope(), &terms.venue, until, &ciphertext);
    let at = notes.find(&owned.note.commitment()).unwrap();
    let tree = &notes.archival.as_ref().unwrap().tree;
    let spend = Spending::new(notes.scope(), binding, owned, at, tree, [escrow, change, fee], 0)
        .unwrap().prove_machine([seed; 32]).unwrap();
    (FlowSpend { spend, until, ciphertext }, (ct, crowd, admission), cap)
}

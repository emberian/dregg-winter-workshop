// SPDX-License-Identifier: AGPL-3.0-or-later
//! Handoff exercise only. No live constructor for the authorization exists.
//! First let retry_flow answer requests in a previous sum. This queue holds
//! fresh, still unadmitted offers for a single pending transition. Nothing in
//! it reserves an input, triggers a block, records a spend, or signs again.

use super::{Authorized, Common, DeskState, Pending, SuccessorStatus};
use crate::book::intent_of;
use crate::inputs::MOST_ORDERS;
use crate::wire::MempoolAction;
use panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd;

pub(super) struct Held {
    transition: Authorized,
    commitment: super::Hash,
    orders: Vec<MempoolAction>,
}

impl Held {
    pub(super) fn new(pending: &Pending, c: &Common, head: &DeskState) -> Result<Self, String> {
        if !pending.waits_at(c, head) {
            return Err("no checked Flow transition at this boundary".into());
        }
        Ok(Self { transition: pending.grant.clone(), commitment: pending.commitment, orders: Vec::new() })
    }

    /// False for a byte-identical retry. A different request with the same
    /// escrow cannot replace the approved one, even if it expires later.
    pub(super) fn offer(
        &mut self, pending: &Pending, c: &Common, head: &DeskState, action: MempoolAction,
    ) -> Result<bool, String> {
        if self.transition != pending.grant || self.commitment != pending.commitment || !pending.waits_at(c, head) {
            return Err("Flow transition changed while waiting".into());
        }
        insert(&mut self.orders, action)
    }

    /// This is a handoff to normal admission. Every input must still pass
    /// Draft::offer (expiry, spend, key, venue, admission, fees and payout).
    /// In particular an expired order reaches the refusal path unmodified.
    pub(super) fn release(
        &mut self, pending: &Pending, c: &Common, head: &DeskState,
    ) -> Result<Vec<MempoolAction>, String> {
        if self.transition != pending.grant || self.commitment != pending.commitment || pending.status(c, head) != SuccessorStatus::Active {
            return Err("Flow transition is not installed at this boundary".into());
        }
        c.flow_at(head.seq, false)?;
        Ok(std::mem::take(&mut self.orders))
    }
}

fn insert(orders: &mut Vec<MempoolAction>, action: MempoolAction) -> Result<bool, String> {
    let escrow = intent_of(&action).ok_or("not a private order with an escrow")?;
    if let Some(old) = orders.iter().find(|old| intent_of(old) == Some(escrow)) {
        return if old == &action { Ok(false) } else { Err("another request for the same Flow escrow".into()) };
    }
    if orders.len() >= MOST_ORDERS {
        return Err("the pending Flow window is full".into());
    }
    orders.push(action);
    Ok(true)
}

pub(super) fn order(i: u64) -> MempoolAction {
    use crate::wire::ShieldedRecordWire;
    // This is only an identity fixture. Real signatures and proofs are
    // checked by the admission path after the window opens.
    MempoolAction::FlowCurveOrder {
        venue_id_hex: String::new(),
        until: 13,
        spend_wire_hex: "00".repeat(96) + &format!("{i:064x}"),
        flow_ciphertext_wire_hex: "ab".into(),
        flow_admit_hex: Some("cd".into()),
        payout: ShieldedRecordWire {
            commitment_hex: String::new(), leaf_index: 0, ciphertext_hex: String::new(),
            body_hex: String::new(), sealed_hex: None,
        },
        change: None,
        keeper_cap_hex: None,
        crowd: FlowOrderCrowd::Private,
    }
}

#[test]
fn flow_successor_queue_keeps_the_original_order_and_has_a_bound() {
    let mut q = Vec::new();
    for n in 1..=MOST_ORDERS as u64 {
        assert!(insert(&mut q, order(n)).unwrap());
    }
    assert!(!insert(&mut q, order(1)).unwrap());
    assert!(insert(&mut q, order(MOST_ORDERS as u64 + 1)).is_err());
    for i in 0..5 {
        let mut changed = order(1);
        let MempoolAction::FlowCurveOrder { until, crowd, keeper_cap_hex, payout, flow_admit_hex, .. } = &mut changed else { unreachable!() };
        match i {
            0 => *until += 1,
            1 => *crowd = FlowOrderCrowd::TradeNow,
            2 => *keeper_cap_hex = Some("ee".into()),
            3 => payout.body_hex = "ff".into(),
            _ => *flow_admit_hex = None,
        }
        assert!(insert(&mut q, changed).unwrap_err().contains("same Flow escrow"));
    }
    assert_eq!(q, (1..=MOST_ORDERS as u64).map(order).collect::<Vec<_>>());
}

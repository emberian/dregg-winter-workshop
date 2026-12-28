// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reattach to an outstanding sum or repeat the earlier RPC reply. Nothing
//! here can add an order, sign a lock, authorize a deal or prove settlement.
use super::*;

type Hash = [u8; 32];

// One clearing, including at most MOST_ORDERS small JSON replies. Never
// journal a capability or a second copy of a ciphertext or admission proof.
const MAX_REPLIES: usize = 64 << 10;
const TAG: &[u8; 8] = b"FLOWRPC1";

#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct Answer {
    escrow: Hash,
    request: Hash,
    item: usize,
    result: Result<Value, String>,
}

#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
pub(super) struct Replies {
    seq: u64,
    answers: Vec<Answer>,
    // Only assembly can mark these. Older records carry no such evidence.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    rolled_back: BTreeSet<usize>,
}

/// The keeper capability is local to a producer. Match all public fields.
fn public_request(action: &MempoolAction) -> std::borrow::Cow<'_, MempoolAction> {
    use std::borrow::Cow;
    if let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(_), .. } = action {
        let mut public = action.clone();
        if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut public {
            *keeper_cap_hex = None;
        }
        Cow::Owned(public)
    } else {
        Cow::Borrowed(action)
    }
}

/// Another producer locked a batch. Most waiting orders are absent.
/// Reject those by the escrow commitment before copying or encoding
/// any proofs. A possible match still needs the entire public request.
/// Keep the last matching position, including for non-order actions.
pub(super) fn locked_items(items: &[PublicItem]) -> impl Fn(&MempoolAction) -> Option<usize> {
    index_items(items, |a| serde_json::to_vec(public_request(a).as_ref()).ok())
}

fn index_items(
    items: &[PublicItem],
    bytes: impl Fn(&MempoolAction) -> Option<Vec<u8>>,
) -> impl Fn(&MempoolAction) -> Option<usize> {
    let mut escrows = BTreeSet::new();
    let mut positions = BTreeMap::new();
    for (i, item) in items.iter().enumerate() {
        if let Some(escrow) = intent_of(&item.action) {
            escrows.insert(escrow);
        }
        if let Some(key) = bytes(&item.action) {
            positions.insert(key, i);
        }
    }
    move |a| {
        if intent_of(a).is_some_and(|escrow| !escrows.contains(&escrow)) {
            return None;
        }
        positions.get(&bytes(a)?).copied()
    }
}

fn request(vault: &Hash, action: &MempoolAction) -> Option<Hash> {
    let mut h = blake3::Hasher::new_derive_key("solana-squared.flow-rpc/v1");
    h.update(vault);
    serde_json::to_writer(&mut h, public_request(action).as_ref()).ok()?;
    Some(*h.finalize().as_bytes())
}

impl Replies {
    pub(super) fn assembled(vault: &Hash, pre: &DeskState, p: &PublicPart, a: &Assembled) -> Self {
        let mut replies = Self::of(vault, a.header.seq, p, &a.results);
        replies.rolled_back = a.rolled_back_orders(pre, p);
        replies
    }

    fn of(
        vault: &Hash,
        seq: u64,
        p: &PublicPart,
        results: &[Result<Value, String>],
    ) -> Self {
        let answers = p
            .flow_items
            .iter()
            .filter_map(|&item| {
                let item = item as usize;
                let a = &p.items.get(item)?.action;
                Some(Answer {
                    escrow: intent_of(a)?,
                    request: request(vault, a)?,
                    item,
                    result: results.get(item)?.clone(),
                })
            })
            .collect();
        Self { seq, answers, ..Self::default() }
    }

    // Resting and withdrawn orders have no sum. Keep their updates
    // separate so they never displace the last opened sum in the log.
    pub(super) fn updates(vault: &Hash, seq: u64, p: &PublicPart, results: &[Result<Value, String>], withdrawn: &BTreeSet<usize>) -> Self {
        let answers = p.items.iter().enumerate().filter_map(|(item, it)| {
            let escrow = intent_of(&it.action)?;
            let result = match results.get(item)? {
                Ok(v) if v["waits"] == true => v.clone(),
                Err(_) if withdrawn.contains(&item) => json!({"waits":false, "met":false, "withdrawn":true}),
                _ => return None,
            };
            Some(Answer { escrow, request: request(vault, &it.action)?, item, result: Ok(result) })
        }).collect();
        Self { seq, answers, ..Self::default() }
    }

    // Another producer may repeat the same public order after the
    // renewal. A waiter can be attached to that later refused position.
    pub(super) fn covers(&self, vault: &Hash, action: &MempoolAction) -> bool {
        let Some(escrow) = intent_of(action) else { return false };
        self.answers.iter().any(|r| r.escrow == escrow)
            && request(vault, action).is_some_and(|key| self.matching(escrow, key).is_some())
    }

    /// Keep this request with the other desk waiters until the certificate
    /// or settlement publishes its result. A single producer has no gossip
    /// guard against an early error being interpreted as a fresh refusal.
    pub(super) fn early_refusal(&self, item: usize, result: &Result<Value, String>) -> Option<String> {
        result.as_ref().err().filter(|_| !self.rolled_back.contains(&item)).cloned()
    }

    pub(super) fn publish(&self, desk: &crate::net::swap::Desk) {
        for a in &self.answers {
            if let Ok(result) = &a.result {
                desk.included(a.request, self.seq, result);
            } else if self.rolled_back.contains(&a.item) {
                // This is a certified no-trade result. Preserve the original
                // RPC error and leave all spending decisions to wallet checks.
                desk.included(a.request, self.seq, &json!({"waits": false, "met": false, "rolledBack": true}));
            }
        }
    }

    pub(super) fn any(&self) -> bool {
        !self.answers.is_empty()
    }

    // This is an optional suffix of LedgerStep / LedgerBase.beside. Old
    // logs have no suffix. A reply must never crowd out the actual step.
    pub(super) fn append_to(&self, record: &mut WalRecord) -> usize {
        let room = if self.any() {
            crate::durable::MAX_PAYLOAD.saturating_sub(record.to_bytes().len())
        } else {
            0
        };
        let (WalRecord::LedgerBase { beside, .. } | WalRecord::LedgerStep { beside, .. }) = record
        else {
            unreachable!()
        };
        let prefix = beside.len();
        self.append(beside, room);
        prefix
    }

    fn append(&self, bytes: &mut Vec<u8>, room: usize) {
        if !self.any() {
            return;
        }
        let Ok(encoded) = serde_json::to_vec(self) else {
            return;
        };
        if encoded.len() <= MAX_REPLIES && TAG.len() + 4 + encoded.len() <= room {
            bytes.extend_from_slice(TAG);
            bytes.extend_from_slice(&(encoded.len() as u32).to_le_bytes());
            bytes.extend(encoded);
        }
    }

    pub(super) fn read(r: &mut BinReader<'_>) -> Option<Self> {
        if r.is_empty() {
            return Some(Self::default());
        }
        if r.fixed::<8>()? != *TAG {
            return None;
        }
        let replies: Self = serde_json::from_slice(r.slice(MAX_REPLIES)?).ok()?;
        (replies.any() && replies.answers.len() <= MOST_ORDERS && r.is_empty()).then_some(replies)
    }

    fn matching(&self, escrow: Hash, digest: Hash) -> Option<&Answer> {
        self.answers
            .iter()
            .find(|r| r.escrow == escrow && r.request == digest)
    }
}

impl crate::core::NodeCore {
    pub(crate) fn attach_swap_receipts(&mut self, desk: crate::net::swap::Desk) {
        if let crate::core::Role::Sequencer(s) = &mut self.of {
            if s.previous_sum.seq < s.head.seq {
                s.previous_sum.publish(&desk);
            }
            s.swap_receipts = desk;
        }
    }

    pub(crate) fn swap_fingerprint(vault: &Hash, action: &MempoolAction) -> Option<Hash> {
        request(vault, action)
    }
}

impl Sequencer {
    // Invoked both on ingress and after a queued request crossed a lock.
    // A lock may still be in flight or under reconstruction from the WAL.
    // In that case leave the client queued until we have the actual result.
    pub(super) fn retry_flow(
        &mut self,
        vault: &Hash,
        req_id: u64,
        action: &MempoolAction,
    ) -> Option<Effects> {
        let escrow = intent_of(action).filter(|n| self.summed.contains(n))?;
        let digest = request(vault, action)?;
        if let Some(q) = self
            .behind
            .values_mut()
            .find(|q| q.summed.contains(&escrow))
        {
            let Some(answer) = q.replies.matching(escrow, digest) else {
                return Some(vec![reply(req_id, Err(SHUT.into()))]);
            };
            if q.cert.is_none() {
                if q.retries.len() >= MOST_WAITING {
                    return Some(vec![reply(
                        req_id,
                        Err("the desk is full: try again".into()),
                    )]);
                }
                q.retries.push((req_id, answer.item));
                return Some(vec![]);
            }
            return Some(vec![reply(req_id, answer.result.clone())]);
        }
        if self.previous_sum.seq < self.head.seq {
            let answer = self.previous_sum.matching(escrow, digest)?;
            return Some(vec![reply(req_id, answer.result.clone())]);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::ShieldedRecordWire;

    fn order(escrow: Hash) -> MempoolAction {
        MempoolAction::FlowCurveOrder {
            venue_id_hex: String::new(),
            until: 12,
            spend_wire_hex: "00".repeat(96) + &hex::encode(escrow),
            flow_ciphertext_wire_hex: "dead".into(),
            flow_admit_hex: Some("beef".into()),
            payout: ShieldedRecordWire {
                commitment_hex: String::new(),
                leaf_index: 0,
                ciphertext_hex: String::new(),
                body_hex: String::new(),
                sealed_hex: None,
            },
            change: None,
            keeper_cap_hex: None,
            crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::TradeNow,
        }
    }

    #[test]
    fn resting_answer_is_not_a_sum_and_becomes_visible_only_on_publication() {
        let vault = [4; 32];
        let a = order([3; 32]);
        let p = PublicPart { items: vec![a.clone().into()], ..PublicPart::default() };
        let v = json!({"waits":true, "until":"12", "met":false});
        let results = [Ok(v.clone())];
        assert!(!Replies::of(&vault, 5, &p, &results).any());
        let resting = Replies::updates(&vault, 5, &p, &results, &BTreeSet::new());
        assert_eq!(resting.answers.len(), 1);
        assert_eq!(resting.answers[0].request, request(&vault, &a).unwrap());
        let desk = crate::net::swap::Desk::default();
        let key = request(&vault, &a).unwrap();
        assert_eq!(desk.reported(key), None);
        resting.publish(&desk);
        assert_eq!(desk.reported(key), Some((5, v)));
        let mut other = a;
        if let MempoolAction::FlowCurveOrder { until, .. } = &mut other { *until += 1; }
        assert_eq!(desk.reported(request(&vault, &other).unwrap()), None);
    }

    #[test]
    fn absent_escrows_skip_the_proof_encoder() {
        let items: [PublicItem; 1] = [order([1; 32]).into()];
        let calls = std::cell::Cell::new(0usize);
        let find = index_items(&items, |a| {
            calls.set(calls.get() + 1);
            serde_json::to_vec(public_request(a).as_ref()).ok()
        });
        assert_eq!(calls.replace(0), 1);
        assert_eq!(find(&order([2; 32])), None);
        assert_eq!(calls.get(), 0);
        let mut changed = order([1; 32]);
        if let MempoolAction::FlowCurveOrder { until, .. } = &mut changed {
            *until += 1;
        }
        assert_eq!(find(&changed), None);
        assert_eq!(calls.replace(0), 1);
        if let MempoolAction::FlowCurveOrder { spend_wire_hex, .. } = &mut changed {
            spend_wire_hex.clear();
        }
        assert_eq!(find(&changed), None);
        assert_eq!(calls.get(), 1);
    }

    #[test]
    fn locked_items_match_only_complete_public_requests() {
        let a = order([0x43; 32]);
        let other = MempoolAction::ReserveBlindTicket {
            payer_hex: "00".into(), signature_hex: "aa".into(),
        };
        let mut same_escrow = a.clone();
        if let MempoolAction::FlowCurveOrder { until, .. } = &mut same_escrow {
            *until += 1;
        }
        let items: Vec<PublicItem> = [a.clone(), other.clone(), a.clone(), same_escrow.clone()]
            .into_iter().map(Into::into).collect();
        let taken = locked_items(&items);
        assert_eq!(taken(&a), Some(2));
        assert_eq!(taken(&same_escrow), Some(3));
        assert_eq!(taken(&other), Some(1));
        assert_eq!(taken(&order([0x44; 32])), None);
        for change in 0..10 {
            let mut candidate = a.clone();
            let MempoolAction::FlowCurveOrder {
                venue_id_hex, until, spend_wire_hex, flow_ciphertext_wire_hex,
                flow_admit_hex, payout, change: back, keeper_cap_hex, crowd,
            } = &mut candidate else { unreachable!() };
            match change {
                0 => *keeper_cap_hex = Some("local".into()),
                1 => *until += 2,
                2 => *crowd = panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::Private,
                3 => payout.body_hex.push('a'),
                4 => *back = Some(payout.clone()),
                5 => *flow_admit_hex = None,
                6 => flow_ciphertext_wire_hex.push('a'),
                7 => venue_id_hex.push('a'),
                8 => spend_wire_hex.push('a'),
                _ => spend_wire_hex.truncate(10),
            }
            assert_eq!(taken(&candidate), (change == 0).then_some(2));
        }
    }

    #[test]
    fn a_certified_withdrawal_replaces_only_the_exact_resting_order() {
        let vault = [5; 32];
        let a = order([1; 32]);
        let mut other = a.clone();
        if let MempoolAction::FlowCurveOrder { until, .. } = &mut other { *until += 1; }
        let p = PublicPart { items: vec![a.clone().into(), other.clone().into(), a.clone().into()], ..PublicPart::default() };
        let err = Err("removed".to_owned());
        let results = [err.clone(), err.clone(), err];
        let updates = Replies::updates(&vault, 8, &p, &results, &BTreeSet::from([0]));
        assert!(updates.covers(&vault, &p.items[2].action));
        assert!(!updates.covers(&vault, &other));
        assert!(!updates.covers(&[6; 32], &a));
        assert!(!Replies::of(&vault, 8, &p, &results).any());
        let key = request(&vault, &a).unwrap();
        let desk = crate::net::swap::Desk::default();
        let waits = json!({"waits":true,"met":false});
        desk.included(key, 7, &waits);
        assert_eq!(desk.reported(key), Some((7, waits.clone())));
        updates.publish(&desk);
        desk.included(key, 7, &waits);
        assert_eq!(desk.reported(key), Some((8, json!({"waits":false,"met":false,"withdrawn":true}))));
        assert_eq!(desk.reported(request(&vault, &other).unwrap()), None);
    }

    #[test]
    fn rolled_back_sum_reports_only_the_bound_item_after_publication_and_restart() {
        let vault = [5; 32];
        let actions = [order([1; 32]), order([2; 32])];
        let p = PublicPart {
            items: actions.iter().cloned().map(Into::into).collect(),
            flow_items: vec![0, 1],
            ..PublicPart::default()
        };
        let failed = Err("the pool did not trade".to_owned());
        let mut replies = Replies::of(&vault, 7, &p, &[failed.clone(), failed.clone()]);
        let desk = crate::net::swap::Desk::default();
        let keys = actions.each_ref().map(|a| request(&vault, a).unwrap());
        let restart = |r: &Replies| {
            let mut b = beside(&None, None).unwrap();
            r.append(&mut b, MAX_REPLIES);
            read_beside(&b).unwrap().1
        };
        // An old record with the identical error has no rollback evidence.
        restart(&replies).publish(&desk);
        assert!(keys.iter().all(|k| desk.reported(*k).is_none()));
        replies.rolled_back.insert(1);
        assert_eq!(replies.early_refusal(0, &failed), failed.clone().err());
        assert_eq!(replies.early_refusal(1, &failed), None);
        let saved = restart(&replies);
        assert_eq!(saved.matching([2; 32], keys[1]).unwrap().result, failed);
        assert!(keys.iter().all(|k| desk.reported(*k).is_none()));
        for r in [&replies, &saved] {
            let desk = crate::net::swap::Desk::default();
            r.publish(&desk);
            assert_eq!(desk.reported(keys[0]), None);
            assert_eq!(desk.reported(keys[1]), Some((7, json!({"waits":false,"met":false,"rolledBack":true}))));
            let mut changed = actions[1].clone();
            if let MempoolAction::FlowCurveOrder { until, .. } = &mut changed { *until += 1; }
            assert_eq!(desk.reported(request(&vault, &changed).unwrap()), None);
        }
    }

    #[test]
    fn flow_recovery_only_repeats_the_original_public_request() {
        let vault = [5; 32];
        let escrow = [0x43; 32];
        let mut a = order(escrow);
        let p = PublicPart {
            items: vec![a.clone().into()],
            flow_items: vec![0],
            ..PublicPart::default()
        };
        let result = Ok(json!({"pendingSelfSettle": true, "clearing_tick": 42}));
        let replies = Replies::of(&vault, 7, &p, std::slice::from_ref(&result));
        let mut by = beside(&None, None).unwrap();
        assert!(!read_beside(&by).unwrap().1.any());
        replies.append(&mut by, 5);
        assert!(!read_beside(&by).unwrap().1.any());
        replies.append(&mut by, MAX_REPLIES);
        assert!(read_beside(&by[..by.len() - 1]).is_none());
        let (_, saved) = read_beside(&by).unwrap();
        if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut a {
            *keeper_cap_hex = Some("local only".into());
        }
        assert_eq!(
            saved
                .matching(escrow, request(&vault, &a).unwrap())
                .unwrap()
                .result,
            result
        );
        assert!(
            saved
                .matching(escrow, request(&[4; 32], &a).unwrap())
                .is_none()
        );
        if let MempoolAction::FlowCurveOrder { until, .. } = &mut a {
            *until += 1;
        }
        assert!(
            saved
                .matching(escrow, request(&vault, &a).unwrap())
                .is_none()
        );
    }
}

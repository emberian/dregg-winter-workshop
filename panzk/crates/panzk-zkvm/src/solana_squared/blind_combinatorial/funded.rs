// SPDX-License-Identifier: AGPL-3.0-or-later
//! Account settlement of a root book. A step transaction can carry one
//! non-native asset. Its individual signature would be usable without
//! the other goods. Instead each owner signs the same ordered block of
//! claims, including every transaction, amount, account, nonce and slot.

use std::collections::{BTreeMap, BTreeSet};

use super::super::evidence::{Proof, VkDesc};
use super::super::operator::signed_by;
use super::super::step::{Root, claims::{Claim, vk_of}, wide};
use super::super::{Digest, NATIVE};
use dsig_field::keccak::digest50_framed;

pub const MAX_ORDERS: usize = 64;
const MAX_LEGS: usize = MAX_ORDERS * (super::MAX_ROOT_GOODS + 1);

/// Each leg carries its signer's authorization of the whole block.
/// There is deliberately no single-leg verifier for this proof.
#[derive(Clone, Debug)]
pub struct RootFill {
    pub count: u16,
    pub signer: [u8; 32],
    pub signature: [u8; 64],
}

/// One cash account per participant and a separate account for each
/// good that changes hands. The transaction salts commit to the book,
/// orders and clearing. No fees or other transfers share these legs.
pub fn fill_message(inst: &Root, claims: &[Claim]) -> Result<Digest, String> {
    if !(2..=MAX_LEGS).contains(&claims.len()) {
        return Err("root fill length".into());
    }
    let mut accounts = BTreeSet::new();
    let mut sums = BTreeMap::new();
    let mut at = None;
    let mut body = Vec::with_capacity(32 * claims.len());
    for c in claims {
        let Claim::Leg { key, before, commitment, slot, moves, .. } = c else {
            return Err("expected a root fill leg".into());
        };
        if before != commitment || !accounts.insert(key) || at.replace(slot).is_some_and(|old| old != slot) {
            return Err("root fill account or slot".into());
        }
        if (moves.asset == NATIVE && moves.amount != 0)
            || (moves.asset != NATIVE && (moves.amount == 0 || moves.lamports != 0)) {
            return Err("root fill asset".into());
        }
        let delta = if moves.asset == NATIVE { moves.lamports } else { moves.amount };
        *sums.entry(moves.asset).or_insert(0i128) += i128::from(delta);
        body.extend_from_slice(&wide(&c.digest(inst).ok_or("root fill claim")?)[..32]);
    }
    if sums.values().any(|&n| n != 0) {
        return Err("unbalanced root fill".into());
    }
    Ok(digest50_framed(b"solana-squared.root-fill/v1", &[&body]))
}

/// The receiver calls this once at the start of each contiguous group.
/// A different count, a missing leg or a reordered block cannot be used
/// as an authorization of a prefix.
pub(crate) fn verify_group(inst: &Root, claims: &[Claim], proofs: &[Proof]) -> Result<(), String> {
    let message = fill_message(inst, claims)?;
    let mut checked = BTreeMap::new();
    for (claim, proof) in claims.iter().zip(proofs) {
        let (Claim::Leg { vk, .. }, Proof::RootFill(p)) = (claim, proof) else {
            return Err("missing root fill authorization".into());
        };
        if usize::from(p.count) != claims.len() || *vk != vk_of(&VkDesc::Signer(p.signer)) {
            return Err("root fill count or signer".into());
        }
        let ok = match checked.insert(p.signer, p.signature) {
            Some(first) => first == p.signature,
            None => signed_by(&p.signer, &message, &p.signature),
        };
        if !ok { return Err("root fill signature".into()); }
    }
    Ok(())
}

/// Directed root channels admit a smaller clearing problem than arbitrary
/// baskets. Start at zero flow, augment positive-surplus residual cycles,
/// then find supporting prices in at most MAX_ROOT_GOODS coordinates.
/// The desk still runs verify_clearing on the opened aggregate.
impl super::RootSystemFlowBook {
    pub fn clear_funded(
        &self,
        key: &super::FlowEpochKey,
        batch: &super::RootBatch,
        seq: u64,
        shares: &[super::FlowBatchShare],
        scale: u64,
        mut budget: usize,
    ) -> Result<(super::RatPrice, Vec<u64>), String> {
        let slots = self.quantities(key, batch, seq, shares).map_err(|e| format!("root batch: {e:?}"))?;
        let capacity = &slots[..self.channels.len() * self.tiers];
        if let Some(result) = self.circulation(capacity, scale, &mut budget) {
            return Ok(result);
        }
        // Rational supporting prices can exist without integral ones.
        self.clear(key, batch, seq, shares, scale, budget)
    }

    fn circulation(&self, capacity: &[u64], scale: u64, budget: &mut usize) -> Option<(super::RatPrice, Vec<u64>)> {
        let cash = self.goods();
        let nodes = cash + 1;
        let mut fills = vec![0; capacity.len()];
        let mut arcs = Vec::new();
        for (i, &lots) in capacity.iter().enumerate() {
            if lots == 0 { continue; }
            let c = &self.channels[i / self.tiers];
            let (a, b) = (c.source.unwrap_or(cash), c.target.unwrap_or(cash));
            let value = i128::from(c.marginal[i % self.tiers]);
            arcs.push((a, b, value, i, true));
            arcs.push((b, a, -value, i, false));
        }
        if arcs.is_empty() { return None; }
        loop {
            *budget = budget.checked_sub(1)?;
            let room = |i: usize, forward| if forward { capacity[i] - fills[i] } else { fills[i] };
            // Bellman-Ford with every node reachable. An improvement on
            // pass V has a positive cycle among its V predecessors.
            let mut best = vec![0i128; nodes];
            let mut prev = vec![None; nodes];
            let mut last = None;
            for _ in 0..nodes {
                last = None;
                for &(a, b, value, i, forward) in &arcs {
                    let n = room(i, forward);
                    if n > 0 && best[a] + value > best[b] {
                        best[b] = best[a] + value;
                        prev[b] = Some((a, i, forward, n));
                        last = Some(b);
                    }
                }
                if last.is_none() { break; }
            }
            let Some(mut v) = last else { break };
            for _ in 0..nodes { v = prev[v]?.0; }
            let start = v;
            let mut amount = u64::MAX;
            loop {
                let (a, _, _, n) = prev[v]?;
                amount = amount.min(n);
                v = a;
                if v == start { break; }
            }
            loop {
                let (a, i, forward, _) = prev[v]?;
                if forward { fills[i] += amount; } else { fills[i] -= amount; }
                v = a;
                if v == start { break; }
            }
        }
        // Every residual arc a -> b requires p[b] - p[a] >= value.
        // Collapse all tiers on a directed edge to their strongest bound.
        let mut limits = BTreeMap::new();
        for (a, b, value, i, forward) in arcs {
            if (forward && fills[i] < capacity[i]) || (!forward && fills[i] > 0) {
                let bound = limits.entry((a, b)).or_insert(value);
                *bound = (*bound).max(value);
            }
        }
        let mut rows: Vec<_> = (0..cash).map(|j| super::upper(cash, j, -1, 0)).collect();
        super::equation(&mut rows, vec![1; cash], i128::from(scale)).ok()?;
        for ((a, b), value) in limits {
            let mut coeff = vec![0; cash];
            if a != cash { coeff[a] = 1; }
            if b != cash { coeff[b] = -1; }
            rows.push(super::Inequality { coeff, bound: -value });
        }
        let p = super::integral_point(rows, 0..cash, budget).ok()??;
        Some((super::common_price(&p).ok()?, fills))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{BasisChannel, RatPrice, RootOrderSettlementOpening, RootSystemFlowBook};
    use crate::solana_squared::flow_curve::{FlowError, FlowKeyDeal};
    use dreggference_wire::pool5::DrgPool5Note;

    #[test]
    fn funded_root_spread_clears_the_bottleneck_and_prices_partial_tiers_at_the_limit() {
        let book = RootSystemFlowBook::new([1; 32], [2; 32], vec![[3; 32], [4; 32]], vec![
            BasisChannel { source: None, target: Some(0), marginal: vec![80] },
            BasisChannel { source: Some(0), target: Some(1), marginal: vec![10] },
            BasisChannel { source: Some(1), target: None, marginal: vec![-20] },
        ], 1).unwrap();
        let slots = [4, 2, 3];
        let (price, fills) = book.circulation(&slots, 100, &mut 32).unwrap();
        assert_eq!(fills, [2, 2, 2]);
        assert_eq!(price.denom, 1);
        assert_eq!(price.num, [80, 20]);
        assert!(book.circulation(&slots, 100, &mut 1).is_none());
        assert!(book.circulation(&slots, 101, &mut 32).is_none());
    }

    #[test]
    fn funded_root_requires_the_same_owner_and_conservation_at_settlement() {
        std::thread::Builder::new().stack_size(32 << 20).spawn(|| {
            let book = RootSystemFlowBook::new([5; 32], [6; 32], vec![[7; 32]], vec![
                BasisChannel { source: None, target: Some(0), marginal: vec![3, 1] },
                BasisChannel { source: Some(0), target: None, marginal: vec![-1, -3] },
            ], 1).unwrap();
            let lots = vec![2, 1, 3, 0];
            let terms = book.escrow_terms(&lots).unwrap();
            assert_eq!((terms.cash, &terms.goods[..]), (7, &[3][..]));
            let note = |n, amount| DrgPool5Note {
                asset_id: [n; 32], amount, owner_root: [8; 32], salt: [n; 24], app_tag: terms.app_tag,
            };
            let (cash, good) = (note(6, 7), note(7, 3));
            let deal = FlowKeyDeal::deal_seeded([8; 32], 3, 2, 3, 0).unwrap();
            let key = &deal.epoch_key;
            let mut other = good;
            other.owner_root = [0; 32];
            assert_eq!(book.encrypt(key, &lots, cash, vec![other], &[1; 32]).err(), Some(FlowError::EscrowCommitmentMismatch));
            let (ct, w) = book.encrypt(key, &lots, cash, vec![good], &[1; 32]).unwrap();
            let order = book.admit(key, ct, &w).unwrap();
            let live = [cash.commitment(), good.commitment()].into_iter().collect();
            let batch = book.batch(key, vec![order], &live).unwrap();
            let price = RatPrice { denom: 1, num: vec![1] };
            let settle = |owner, fills: &[u64]| book.verify_settlement_escrows(&batch, &price, fills, &[
                RootOrderSettlementOpening {
                    lots: lots.clone(), owner, cash_escrow: cash, good_escrows: vec![good], output_salts: vec![[1; 24], [2; 24]],
                }
            ]);
            let fills = [2, 1, 3, 0];
            let out = settle([8; 32], &fills).unwrap();
            assert_eq!((out[0][0].amount, out[0][1].amount), (7, 3));
            assert_eq!(settle([9; 32], &fills).err(), Some(FlowError::EscrowCommitmentMismatch));
            for wrong in [[2, 1, 2, 0], [3, 0, 3, 0]] {
                assert_eq!(settle([8; 32], &wrong).err(), Some(FlowError::InvalidParameters));
            }
        }).unwrap().join().unwrap();
    }
}

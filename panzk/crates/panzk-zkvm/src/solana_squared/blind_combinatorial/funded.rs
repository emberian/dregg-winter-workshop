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
    if claims.len() != proofs.len() {
        return Err("one authorization is required per root fill leg".into());
    }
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

/// The aggregate statement of the account clearing. Each channel-tier is
/// an order in Lean's BlindCombinatorialClearing.Shape. A single user can
/// contribute to several of these orders. This certificate is separate
/// from the owners' authorization of every payment in the batch.
pub struct ClearingReport {
    public: Vec<u64>,
    states: usize,
}

impl super::RootSystemFlowBook {
    /// Derive the primary words from the actual batch's recovered volumes.
    /// Neither the directed basis nor the capacities come from the solver.
    pub fn clearing_report(
        &self, key: &super::FlowEpochKey, batch: &super::RootBatch, seq: u64,
        shares: &[super::FlowBatchShare], scale: u64, price: &super::RatPrice, fills: &[u64],
    ) -> Result<ClearingReport, String> {
        let slots = self.quantities(key, batch, seq, shares).map_err(|e| format!("root quantities: {e:?}"))?;
        self.report_slots(&slots[..self.channels.len() * self.tiers], scale, price, fills)
    }

    fn report_slots(
        &self, slots: &[u64], scale: u64, price: &super::RatPrice, fills: &[u64],
    ) -> Result<ClearingReport, String> {
        let (k, n) = (self.goods(), self.channels.len() * self.tiers);
        if (k, n) != (3, 48) {
            return Err("the registered account root clearing requires three goods and 48 channel tiers".into());
        }
        if slots.len() != n || fills.len() != n || price.num.len() != k || scale == 0 || price.denom == 0 {
            return Err("root clearing dimensions or scale".into());
        }
        // Shape.pubCount, Shape.stride. Unused note and salt fields stay zero.
        let offset = 12 + 5 * k + 8 * n * (k + 1);
        let stride = 13 + 4 * k + 10 * (k + 1);
        let mut w = vec![0; offset + n * stride];
        let hash = |d: &super::Hash| -> [u64; 4] {
            std::array::from_fn(|j| u64::from_le_bytes(d[8*j..8*j+8].try_into().unwrap()))
        };
        w[..4].copy_from_slice(&[1, 0, price.denom, scale]);
        w[4..8].copy_from_slice(&hash(&self.venue));
        w[8..12].copy_from_slice(&hash(&self.cash));
        let mut fixed = w[3..12].to_vec();
        for (j, a) in self.assets.iter().enumerate() {
            let at = 12 + 5*j;
            w[at..at+4].copy_from_slice(&hash(a));
            w[at+4] = price.num[j];
            fixed.extend_from_slice(&w[at..at+4]);
        }
        for (i, (&capacity, &fill)) in slots.iter().zip(fills).enumerate() {
            let channel = &self.channels[i / self.tiers];
            let limit = channel.marginal[i % self.tiers];
            let upper = (i128::from(price.denom) * i128::from(limit)).checked_sub(channel.spread(price))
                .and_then(|v| u64::try_from(v.max(0)).ok()).ok_or("root clearing slack overflow")?;
            let pos = limit.max(0) as u64;
            let neg = limit.min(0).unsigned_abs();
            let row = offset + i*stride;
            w[row..row+5].copy_from_slice(&[capacity, fill, upper, pos, neg]);
            fixed.extend([capacity, pos, neg]);
            for j in 0..k {
                let cell = row + 13 + 4*k + 10*(j+1);
                let flow = [u64::from(channel.target == Some(j)), u64::from(channel.source == Some(j))];
                w[cell+8..cell+10].copy_from_slice(&flow);
                fixed.extend(flow);
            }
        }
        // Shape.report is args ++ pending ++ cleared. These projections are
        // re-read from the checked rows in the SemVM, including the phase bit.
        let states = fixed.len() + 2 + k + n;
        w.extend_from_slice(&fixed);
        w.resize(w.len() + 2 + k + n, 0);
        w.extend(fixed);
        w.extend([1, price.denom]);
        w.extend_from_slice(&price.num);
        w.extend_from_slice(fills);
        Ok(ClearingReport { public: w, states })
    }
}

impl ClearingReport {
    /// Check the registered 48-tier certificate against the primary words
    /// reconstructed by the account receiver. Recompute and check every row.
    /// This is an aggregate check and cannot authorize a transfer.
    pub fn check_registered(&self) -> Result<(), String> {
        static CIRCUIT: std::sync::OnceLock<Result<super::LoadedSlabCircuit, String>> = std::sync::OnceLock::new();
        if self.states != STATES {
            return Err("unregistered root clearing shape".into());
        }
        let circuit = CIRCUIT.get_or_init(|| {
            super::LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../../../artifacts/private_defi/root_clearing_48x3.slbc"))
                .map_err(|e| format!("root clearing circuit: {e:?}"))
        }).as_ref().map_err(Clone::clone)?;
        let order = include_bytes!("../../../artifacts/private_defi/root_clearing_48x3.slrn");
        let witness = circuit.run(order, &self.public).map_err(|e| format!("root clearing witness: {e:?}"))?;
        circuit.check_witness(&self.public, &witness).map_err(|e| format!("root clearing certificate: {e:?}"))
    }

    pub fn before(&self) -> Root {
        super::super::step::span::recursive::mosaic::commitment(
            &self.public[self.public.len() - 2*self.states..self.public.len() - self.states])
    }

    pub fn after(&self) -> Root {
        super::super::step::span::recursive::mosaic::commitment(&self.public[self.public.len() - self.states..])
    }
}

const STATES: usize = 506;

#[cfg(test)]
/// The standard market. A buyer hits the first sell tier in good zero.
fn recording() -> Result<ClearingReport, String> {
    use super::BasisChannel;
    let mut channels = Vec::new();
    for g in 0..3 {
        channels.push(BasisChannel { source: None, target: Some(g), marginal: vec![80, 40, 20, 10] });
        channels.push(BasisChannel { source: Some(g), target: None, marginal: vec![-10, -20, -40, -80] });
    }
    for i in 0..3 {
        for j in 0..3 {
            if i != j {
                channels.push(BasisChannel { source: Some(i), target: Some(j), marginal: vec![40, 20, 0, -20] });
            }
        }
    }
    let book = super::RootSystemFlowBook::new([1; 32], [2; 32], vec![[3; 32], [4; 32], [5; 32]], channels, 1)
        .map_err(|e| format!("standard market: {e:?}"))?;
    let mut slots = [0; 48];
    slots[0] = 11;
    slots[4] = 9;
    let (price, fills) = book.circulation(&slots, 100, &mut 4_096).ok_or("no clearing for the descriptor")?;
    if fills[0] != 9 || fills[4] != 9 {
        return Err("the recorded trades did not clear".into());
    }
    book.report_slots(&slots, 100, &price, &fills)
}

#[cfg(test)]
mod tests {
    use super::super::{BasisChannel, RatPrice, RootOrderSettlementOpening, RootSystemFlowBook};
    use crate::solana_squared::flow_curve::{FlowError, FlowKeyDeal};
    use dreggference_wire::pool5::DrgPool5Note;

    #[test]
    fn account_report_checks_the_price_fills_and_both_projections() {
        use super::super::super::step::claims::Claim;
        let empty = Claim::Leg { tx: [0; 4], key: [1; 4], commitment: [0; 4], before: [0; 4],
            moves: Default::default(), vk: [0; 4], nonce: 0, slot: 0 };
        let mut other = empty.clone();
        if let Claim::Leg { key, .. } = &mut other { key[0] += 1; }
        let claims = [empty, other];
        super::fill_message(&[7; 4], &claims).unwrap();
        assert!(super::verify_group(&[7; 4], &claims, &[]).is_err());

        let mut report = super::recording().unwrap();
        report.check_registered().unwrap();
        assert_ne!(report.before(), report.after());
        let end = report.public.len();
        let cleared = end - report.states;
        let pending = cleared - report.states;
        // Even a consistent re-projection of an unbalanced fill fails.
        for bad in [vec![pending], vec![cleared], vec![end - 48], vec![2], vec![16], vec![1564, end - 48]] {
            for &i in &bad { report.public[i] ^= 1; }
            assert!(report.check_registered().is_err(), "modified positions {bad:?}");
            for &i in &bad { report.public[i] ^= 1; }
        }
    }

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

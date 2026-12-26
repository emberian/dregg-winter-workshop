// SPDX-License-Identifier: AGPL-3.0-or-later
//! Directed basis channels in one FlowCurve ciphertext, and attested release for sparse books.

use std::collections::BTreeSet;

use dreggference_wire::pool5::DrgPool5Note;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::{TurboShake256, digest50_framed};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use libcrux_ml_kem::mlkem768 as kem;
use tee_verify_core::{Evidence, TeeVendor, TrustAnchors, VerifyTime, verify_evidence};
use zeroize::Zeroizing;

use super::flow_curve::{
    FLOW_DEGREE, FLOW_MAX_AGGREGATE_LOTS, FLOW_TICKS, FlowBatchAggregate, FlowBatchShare,
    FlowEpochKey, FlowError, FlowOrderCiphertext, FlowOrderWitness, FlowStepSchedule,
    encrypt_flow_order, flow_escrow_app_tag, reconstruct_excess_demand, try_sum_flow_batch,
    verify_flow_order_ntt_relation,
};

mod admission;
pub mod funded;
pub use admission::RootAdmissionKey;

pub type Hash = [u8; 32];

/// Maximum distinct goods supported in one universal 256-slot `RootFlowAdmission` circuit.
pub const MAX_ROOT_GOODS: usize = 8;

/// A unit of target in exchange for a unit of source, at descending marginal cash limits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BasisChannel {
    pub source: Option<usize>,
    pub target: Option<usize>,
    pub marginal: Vec<i64>,
}

impl BasisChannel {
    /// A missing endpoint denotes the zero vector. One endpoint gives a basis leg, two a spread.
    fn spread(&self, p: &RatPrice) -> i128 {
        let value = |endpoint: Option<usize>| endpoint.map_or(0, |i| i128::from(p.num[i]));
        value(self.target) - value(self.source)
    }

    fn add_flow(&self, net: &mut [i128], fill: u64) {
        if let Some(i) = self.source {
            net[i] -= i128::from(fill);
        }
        if let Some(i) = self.target {
            net[i] += i128::from(fill);
        }
    }
}

/// Authenticated escrow requirements for a packed root-system order: cash covers all positive
/// marginal outlays, and `goods[g]` covers the total offered lots across every sell/spread channel
/// whose `source == Some(g)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EscrowTerms {
    pub app_tag: Hash,
    pub cash: u64,
    pub goods: Vec<u64>,
}

/// Complete private opening for a packed root-system order (cash note + one escrow note per good).
pub struct RootOrderWitness {
    pub flow: FlowOrderWitness,
    pub good_escrows: Vec<DrgPool5Note>,
}

/// Per-order opening supplied to `RootSystemFlowBook::settle_clear` to verify all cash and
/// source-good escrow notes against the batch and construct a `PreparedSettlement`.
pub struct RootOrderSettlementOpening {
    pub owner: Hash,
    pub lots: Vec<u64>,
    pub cash_escrow: DrgPool5Note,
    pub good_escrows: Vec<DrgPool5Note>,
    pub output_salts: Vec<[u8; 24]>,
}

#[derive(Clone, Debug)]
pub struct RootSystemFlowBook {
    venue: Hash,
    cash: Hash,
    assets: Vec<Hash>,
    channels: Vec<BasisChannel>,
    tiers: usize,
    min_batch_orders: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RatPrice {
    pub num: Vec<u64>,
    pub denom: u64,
}

#[derive(Clone, Debug)]
pub struct RootOrder {
    ciphertext: FlowOrderCiphertext,
    good_escrow_cms: Vec<Hash>,
    volume: u64,
    key: Hash,
}

impl RootOrder {
    pub fn ciphertext(&self) -> &FlowOrderCiphertext {
        &self.ciphertext
    }

    pub fn good_escrow_cms(&self) -> &[Hash] {
        &self.good_escrow_cms
    }

    pub fn volume(&self) -> u64 {
        self.volume
    }
}

fn key_id(key: &FlowEpochKey) -> Hash {
    digest50_framed(b"ssq/root-book/key/v1", &[&key.to_bytes()])[..32]
        .try_into()
        .unwrap()
}

impl RootSystemFlowBook {
    pub fn new(
        instance: Hash,
        cash: Hash,
        assets: Vec<Hash>,
        channels: Vec<BasisChannel>,
        min_batch_orders: usize,
    ) -> Result<Self, FlowError> {
        let goods = assets.len();
        let unique: BTreeSet<&Hash> = assets.iter().collect();
        let tiers = channels.first().map_or(0, |c| c.marginal.len());
        if goods == 0
            || goods > MAX_ROOT_GOODS
            || unique.len() != goods
            || unique.contains(&cash)
            || min_batch_orders == 0
            || tiers == 0
            || channels.len() > FLOW_DEGREE / tiers
            || channels.iter().any(|c| {
                c.source.is_some_and(|i| i >= goods)
                    || c.target.is_some_and(|i| i >= goods)
                    || c.target == c.source
                    || c.marginal.len() != tiers
                    || c.marginal.windows(2).any(|w| w[0] < w[1])
            })
        {
            return Err(FlowError::InvalidParameters);
        }
        let mut hash = TurboShake256::new(0x1f);
        hash.absorb(b"ssq/root-book/v2");
        hash.absorb(&instance);
        hash.absorb(&cash);
        for n in [goods, channels.len(), tiers, min_batch_orders] {
            hash.absorb(&(n as u64).to_le_bytes());
        }
        for asset in &assets {
            hash.absorb(asset);
        }
        for c in &channels {
            hash.absorb(&c.source.map_or(u64::MAX, |i| i as u64).to_le_bytes());
            hash.absorb(&c.target.map_or(u64::MAX, |i| i as u64).to_le_bytes());
            for limit in &c.marginal {
                hash.absorb(&limit.to_le_bytes());
            }
        }
        let mut venue = [0; 32];
        hash.squeeze(&mut venue);
        Ok(Self {
            venue,
            cash,
            assets,
            channels,
            tiers,
            min_batch_orders,
        })
    }

    pub fn venue(&self) -> Hash {
        self.venue
    }

    pub fn cash(&self) -> Hash {
        self.cash
    }

    pub fn assets(&self) -> &[Hash] {
        &self.assets
    }

    pub fn goods(&self) -> usize {
        self.assets.len()
    }

    pub fn channels(&self) -> &[BasisChannel] {
        &self.channels
    }

    pub fn tiers(&self) -> usize {
        self.tiers
    }

    fn pack(&self, lots: &[u64]) -> Result<(FlowStepSchedule, u64, u64, Vec<u64>), FlowError> {
        if lots.len() != self.channels.len() * self.tiers {
            return Err(FlowError::InvalidParameters);
        }
        let mut packed = [0; FLOW_DEGREE];
        packed[..lots.len()].copy_from_slice(lots);
        let schedule = FlowStepSchedule {
            buy_steps: packed[..FLOW_TICKS].try_into().unwrap(),
            sell_steps: packed[FLOW_TICKS..].try_into().unwrap(),
        };
        let sum = lots
            .iter()
            .try_fold(0u64, |a, &b| a.checked_add(b))
            .filter(|&s| s <= FLOW_MAX_AGGREGATE_LOTS)
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        if sum == 0 {
            return Err(FlowError::ZeroQuantity);
        }
        let required_cash = self
            .channels
            .iter()
            .flat_map(|c| &c.marginal)
            .zip(lots)
            .try_fold(0u64, |a, (p, q)| {
                a.checked_add(((*p).max(0) as u64).checked_mul(*q)?)
            })
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        let mut required_goods = vec![0u64; self.assets.len()];
        for (c, channel_lots) in self.channels.iter().zip(lots.chunks_exact(self.tiers)) {
            if let Some(g) = c.source {
                for &q in channel_lots {
                    required_goods[g] = required_goods[g]
                        .checked_add(q)
                        .ok_or(FlowError::AggregateVolumeOverflow)?;
                }
            }
        }
        Ok((schedule, sum, required_cash, required_goods))
    }

    /// The tag and required cash + per-good escrows are determined before the wallet funds its notes.
    pub fn escrow_terms(&self, lots: &[u64]) -> Result<EscrowTerms, FlowError> {
        let (schedule, _, cash, goods) = self.pack(lots)?;
        Ok(EscrowTerms {
            app_tag: flow_escrow_app_tag(&self.venue, &schedule.digest(), 0),
            cash,
            goods,
        })
    }

    pub fn encrypt(
        &self,
        key: &FlowEpochKey,
        lots: &[u64],
        cash_escrow: DrgPool5Note,
        good_escrows: Vec<DrgPool5Note>,
        coins: &Hash,
    ) -> Result<(FlowOrderCiphertext, RootOrderWitness), FlowError> {
        key.check_shape()?;
        let (s, _, need_cash, need_goods) = self.pack(lots)?;
        let tag = flow_escrow_app_tag(&self.venue, &s.digest(), 0);
        self.check_escrows(&tag, &cash_escrow, &good_escrows, need_cash, &need_goods)?;
        let (ct, flow) = encrypt_flow_order(key, self.venue, s, 0, cash_escrow, None, coins)?;
        Ok((ct, RootOrderWitness { flow, good_escrows }))
    }

    fn check_escrows(
        &self,
        expected_tag: &Hash,
        cash_escrow: &DrgPool5Note,
        good_escrows: &[DrgPool5Note],
        need_cash: u64,
        need_goods: &[u64],
    ) -> Result<(), FlowError> {
        if cash_escrow.asset_id != self.cash || cash_escrow.app_tag != *expected_tag {
            return Err(FlowError::EscrowCommitmentMismatch);
        }
        if cash_escrow.amount < need_cash {
            return Err(FlowError::InsufficientEscrowCollateral {
                have: cash_escrow.amount,
                need: need_cash,
            });
        }
        if good_escrows.len() != self.assets.len() || need_goods.len() != self.assets.len() {
            return Err(FlowError::EscrowCommitmentMismatch);
        }
        for ((asset, note), &need) in self
            .assets
            .iter()
            .zip(good_escrows)
            .zip(need_goods)
        {
            if note.asset_id != *asset || note.app_tag != *expected_tag || note.owner_root != cash_escrow.owner_root {
                return Err(FlowError::EscrowCommitmentMismatch);
            }
            if note.amount < need {
                return Err(FlowError::InsufficientEscrowCollateral {
                    have: note.amount,
                    need,
                });
            }
        }
        Ok(())
    }

    /// Private admission relation, evaluated by the order owner with its opening.
    pub fn admit(
        &self,
        key: &FlowEpochKey,
        ciphertext: FlowOrderCiphertext,
        witness: &RootOrderWitness,
    ) -> Result<RootOrder, FlowError> {
        key.check_shape()?;
        if ciphertext.venue_id != self.venue
            || witness.flow.payee.is_some()
            || witness.flow.collateral_per_lot != 0
        {
            return Err(FlowError::VenueMismatch);
        }
        let slots: Vec<_> = witness
            .flow
            .schedule
            .buy_steps
            .iter()
            .chain(&witness.flow.schedule.sell_steps)
            .copied()
            .collect();
        let (schedule, volume, required_cash, required_goods) =
            self.pack(&slots[..self.channels.len() * self.tiers])?;
        if schedule != witness.flow.schedule {
            return Err(FlowError::MalformedCiphertext);
        }
        let tag = flow_escrow_app_tag(&self.venue, &schedule.digest(), 0);
        self.check_escrows(
            &tag,
            &witness.flow.escrow_note,
            &witness.good_escrows,
            required_cash,
            &required_goods,
        )?;
        verify_flow_order_ntt_relation(key, &ciphertext, &witness.flow)?;
        let good_escrow_cms = witness
            .good_escrows
            .iter()
            .map(DrgPool5Note::commitment)
            .collect();
        Ok(RootOrder {
            ciphertext,
            good_escrow_cms,
            volume,
            key: key_id(key),
        })
    }

    pub fn batch(
        &self,
        key: &FlowEpochKey,
        orders: Vec<RootOrder>,
        live_escrows: &BTreeSet<Hash>,
    ) -> Result<RootBatch, FlowError> {
        if orders.len() < self.min_batch_orders || u32::try_from(orders.len()).is_err() {
            return Err(FlowError::InvalidParameters);
        }
        let key = key_id(key);
        let mut notes = BTreeSet::new();
        let mut volume = 0u64;
        let mut ciphertexts = Vec::with_capacity(orders.len());
        let mut escrow_cms = Vec::with_capacity(orders.len());
        for o in orders {
            if o.good_escrow_cms.len() != self.assets.len() {
                return Err(FlowError::EscrowCommitmentMismatch);
            }
            if !live_escrows.contains(&o.ciphertext.escrow_note_cm) {
                return Err(FlowError::EscrowCommitmentMismatch);
            }
            if o.key != key || !notes.insert(o.ciphertext.escrow_note_cm) {
                return Err(FlowError::InvalidParameters);
            }
            for &cm in &o.good_escrow_cms {
                if !live_escrows.contains(&cm) {
                    return Err(FlowError::EscrowCommitmentMismatch);
                }
                if !notes.insert(cm) {
                    return Err(FlowError::InvalidParameters);
                }
            }
            volume = volume
                .checked_add(o.volume)
                .filter(|&v| v <= FLOW_MAX_AGGREGATE_LOTS)
                .ok_or(FlowError::AggregateVolumeOverflow)?;
            escrow_cms.push((o.ciphertext.escrow_note_cm, o.good_escrow_cms));
            ciphertexts.push(o.ciphertext);
        }
        Ok(RootBatch {
            aggregate: try_sum_flow_batch(self.venue, &ciphertexts)?,
            key,
            escrow_cms,
        })
    }

    /// Each tier at or above its rational spread contributes its demand for target and supply of source.
    pub fn excess_demand(
        &self,
        key: &FlowEpochKey,
        batch: &RootBatch,
        seq: u64,
        shares: &[FlowBatchShare],
        price: &RatPrice,
    ) -> Result<Vec<i128>, FlowError> {
        if price.denom == 0 || price.num.len() != self.assets.len() {
            return Err(FlowError::InvalidParameters);
        }
        let slots = self.quantities(key, batch, seq, shares)?;
        let mut net = vec![0i128; self.assets.len()];
        for (c, lots) in self.channels.iter().zip(slots.chunks(self.tiers)) {
            let spread = c.spread(price);
            for (&limit, &quantity) in c.marginal.iter().zip(lots) {
                if spread <= i128::from(price.denom) * i128::from(limit) {
                    c.add_flow(&mut net, quantity);
                }
            }
        }
        Ok(net)
    }

    fn quantities(
        &self,
        key: &FlowEpochKey,
        batch: &RootBatch,
        seq: u64,
        shares: &[FlowBatchShare],
    ) -> Result<[u64; FLOW_DEGREE], FlowError> {
        if batch.aggregate.venue_id != self.venue
            || batch.key != key_id(key)
            || batch.escrow_cms.len() != batch.aggregate.order_count as usize
            || batch
                .escrow_cms
                .iter()
                .any(|(_, gs)| gs.len() != self.assets.len())
        {
            return Err(FlowError::InvalidParameters);
        }
        let curve = reconstruct_excess_demand(key, &batch.aggregate, seq, shares)?;
        let mut slots = [0; FLOW_DEGREE];
        for i in 0..FLOW_TICKS {
            slots[i] = curve.buy_demand_by_tick[i]
                - curve.buy_demand_by_tick.get(i + 1).copied().unwrap_or(0);
            slots[FLOW_TICKS + i] = curve.sell_supply_by_tick[i]
                - if i == 0 {
                    0
                } else {
                    curve.sell_supply_by_tick[i - 1]
                };
        }
        Ok(slots)
    }

    /// Find prices and fills using only the opened aggregate. Empty tiers do not enter the LP.
    pub fn clear(
        &self,
        key: &FlowEpochKey,
        batch: &RootBatch,
        seq: u64,
        shares: &[FlowBatchShare],
        scale: u64,
        search_budget: usize,
    ) -> Result<(RatPrice, Vec<u64>), String> {
        let slots = self
            .quantities(key, batch, seq, shares)
            .map_err(|e| format!("root batch: {e:?}"))?;
        let mut bids = Vec::new();
        let mut positions = Vec::new();
        let mut fills = vec![0; self.channels.len() * self.tiers];
        for (i, &capacity) in slots[..fills.len()].iter().enumerate() {
            if capacity == 0 {
                continue;
            }
            let c = &self.channels[i / self.tiers];
            let legs = c
                .source
                .map(|g| (g, -1))
                .into_iter()
                .chain(c.target.map(|g| (g, 1)))
                .collect();
            bids.push(Bundle {
                capacity,
                limit: c.marginal[i % self.tiers],
                owner: [0; 32],
                legs,
            });
            positions.push(i);
        }
        let (price, lots) = solve_book(self.assets.len(), scale, &bids, search_budget)?;
        for (i, fill) in positions.into_iter().zip(lots) {
            fills[i] = fill;
        }
        Ok((price, fills))
    }

    /// Verify every order's cash and source-good `DrgPool5Note` escrows against `batch.escrow_cms`
    /// and check that all delivered good lots and cash payments are fully backed at `(price, fills)`.
    pub fn verify_settlement_escrows(
        &self,
        batch: &RootBatch,
        price: &RatPrice,
        fills: &[u64],
        openings: &[RootOrderSettlementOpening],
    ) -> Result<Vec<Vec<DrgPool5Note>>, FlowError> {
        let n_slots = self.channels.len() * self.tiers;
        if price.denom == 0
            || price.num.len() != self.assets.len()
            || fills.len() != n_slots
            || openings.len() != batch.escrow_cms.len()
        {
            return Err(FlowError::InvalidParameters);
        }
        let mut slot_totals = vec![0u64; n_slots];
        for (opening, (cash_cm, good_cms)) in openings.iter().zip(&batch.escrow_cms) {
            if opening.output_salts.len() != self.assets.len() + 1 {
                return Err(FlowError::InvalidParameters);
            }
            let (schedule, _, need_cash, need_goods) = self.pack(&opening.lots)?;
            let tag = flow_escrow_app_tag(&self.venue, &schedule.digest(), 0);
            self.check_escrows(
                &tag,
                &opening.cash_escrow,
                &opening.good_escrows,
                need_cash,
                &need_goods,
            )?;
            if opening.owner != opening.cash_escrow.owner_root
                || opening.cash_escrow.commitment() != *cash_cm
                || opening
                    .good_escrows
                    .iter()
                    .zip(good_cms)
                    .any(|(n, cm)| n.commitment() != *cm)
            {
                return Err(FlowError::EscrowCommitmentMismatch);
            }
            for (tot, &q) in slot_totals.iter_mut().zip(&opening.lots) {
                *tot = tot
                    .checked_add(q)
                    .ok_or(FlowError::AggregateVolumeOverflow)?;
            }
        }
        if fills.iter().zip(slot_totals).any(|(&fill, offered)| fill > offered) {
            return Err(FlowError::InvalidParameters);
        }
        let mut net = vec![0i128; self.goods()];
        for (i, &fill) in fills.iter().enumerate() {
            self.channels[i / self.tiers].add_flow(&mut net, fill);
        }
        if net.iter().any(|&n| n != 0) {
            return Err(FlowError::InvalidParameters);
        }
        let mut outputs = Vec::with_capacity(openings.len());
        let mut remaining_fills = fills.to_vec();
        for opening in openings {
            let mut cash_delta: i128 = 0;
            let mut good_deltas = vec![0i128; self.assets.len()];
            for (slot_idx, &offered) in opening.lots.iter().enumerate() {
                if offered == 0 || remaining_fills[slot_idx] == 0 {
                    continue;
                }
                let take = offered.min(remaining_fills[slot_idx]);
                remaining_fills[slot_idx] -= take;
                let c = &self.channels[slot_idx / self.tiers];
                c.add_flow(&mut good_deltas, take);
                let scaled = c
                    .spread(price)
                    .checked_mul(i128::from(take))
                    .ok_or(FlowError::AggregateVolumeOverflow)?;
                cash_delta = cash_delta
                    .checked_sub(scaled)
                    .ok_or(FlowError::AggregateVolumeOverflow)?;
            }

            let denominator = i128::from(price.denom);
            if cash_delta % denominator != 0 {
                return Err(FlowError::InvalidParameters);
            }
            let cash_delta = cash_delta / denominator;
            let next_cash = i128::from(opening.cash_escrow.amount)
                .checked_add(cash_delta)
                .and_then(|v| u64::try_from(v).ok())
                .ok_or(FlowError::InsufficientEscrowCollateral {
                    have: opening.cash_escrow.amount,
                    need: cash_delta.unsigned_abs() as u64,
                })?;
            let mut order_out = Vec::with_capacity(self.assets.len() + 1);
            order_out.push(DrgPool5Note::standard(
                self.cash,
                next_cash,
                opening.owner,
                opening.output_salts[0],
            ));
            for (g, ((note, &delta), &asset)) in opening
                .good_escrows
                .iter()
                .zip(&good_deltas)
                .zip(&self.assets)
                .enumerate()
            {
                let next_amt = i128::from(note.amount)
                    .checked_add(delta)
                    .and_then(|v| u64::try_from(v).ok())
                    .ok_or(FlowError::InsufficientEscrowCollateral {
                        have: note.amount,
                        need: delta.unsigned_abs() as u64,
                    })?;
                order_out.push(DrgPool5Note::standard(
                    asset,
                    next_amt,
                    opening.owner,
                    opening.output_salts[g + 1],
                ));
            }
            outputs.push(order_out);
        }
        if remaining_fills.iter().any(|&r| r != 0) {
            return Err(FlowError::InvalidParameters);
        }
        Ok(outputs)
    }

    /// Clear all strictly profitable lots, ration ties, and conserve each good.
    pub fn verify_clearing(
        &self,
        key: &FlowEpochKey,
        batch: &RootBatch,
        seq: u64,
        shares: &[FlowBatchShare],
        scale: u64,
        price: &RatPrice,
        fills: &[u64],
    ) -> Result<(), FlowError> {
        if price.denom == 0
            || price.num.len() != self.assets.len()
            || price.num.iter().map(|&p| u128::from(p)).sum::<u128>()
                != u128::from(scale) * u128::from(price.denom)
        {
            return Err(FlowError::InvalidParameters);
        }
        let slots = self.quantities(key, batch, seq, shares)?;
        if fills.len() != self.channels.len() * self.tiers {
            return Err(FlowError::InvalidParameters);
        }
        let mut balances = vec![0i128; self.assets.len()];
        let mut surplus = 0i128;
        let mut dual = 0i128;
        for (i, &fill) in fills.iter().enumerate() {
            let c = &self.channels[i / self.tiers];
            let spread = c.spread(price);
            let limit = i128::from(price.denom) * i128::from(c.marginal[i % self.tiers]);
            let comparison = limit.cmp(&spread);
            if fill > slots[i]
                || (comparison.is_gt() && fill != slots[i])
                || (comparison.is_lt() && fill != 0)
            {
                return Err(FlowError::InvalidParameters);
            }
            surplus = surplus
                .checked_add(i128::from(fill) * i128::from(c.marginal[i % self.tiers]))
                .ok_or(FlowError::AggregateVolumeOverflow)?;
            let margin = limit
                .checked_sub(spread)
                .ok_or(FlowError::AggregateVolumeOverflow)?
                .max(0);
            dual = margin
                .checked_mul(i128::from(slots[i]))
                .and_then(|d| dual.checked_add(d))
                .ok_or(FlowError::AggregateVolumeOverflow)?;
            c.add_flow(&mut balances, fill);
        }
        if balances.iter().any(|&v| v != 0)
            || surplus.checked_mul(i128::from(price.denom)) != Some(dual)
        {
            return Err(FlowError::InvalidParameters);
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct RootBatch {
    aggregate: FlowBatchAggregate,
    key: Hash,
    escrow_cms: Vec<(Hash, Vec<Hash>)>,
}
impl RootBatch {
    pub fn aggregate(&self) -> &FlowBatchAggregate {
        &self.aggregate
    }

    pub fn escrow_cms(&self) -> &[(Hash, Vec<Hash>)] {
        &self.escrow_cms
    }
}

/// One entry per distinct Shamir evaluation, in seat order, from the venue's authenticated roster.
pub struct Seat {
    pub operator: Hash,
    pub vendor: TeeVendor,
    pub measurement: [u8; 48],
}

pub struct AttestedBlindSolver {
    context: Hash,
    seats: Vec<Seat>,
    solver_images: BTreeSet<(TeeVendor, [u8; 48])>,
    threshold: usize,
}

#[derive(Debug)]
pub enum ReleaseError {
    Policy,
    Evidence(tee_verify_core::VerifyError),
    Binding,
    Key,
    Randomness,
    Encryption,
}

impl AttestedBlindSolver {
    pub fn new(
        epoch: Hash,
        seats: Vec<Seat>,
        threshold: usize,
        vendor_cap: usize,
        operator_cap: usize,
        bad_other: usize,
        solver_images: BTreeSet<(TeeVendor, [u8; 48])>,
    ) -> Result<Self, ReleaseError> {
        use std::collections::BTreeMap;
        if seats.len() > u16::MAX as usize
            || threshold > seats.len()
            || solver_images.is_empty()
            || vendor_cap
                .max(operator_cap)
                .checked_add(bad_other)
                .is_none_or(|n| n >= threshold)
        {
            return Err(ReleaseError::Policy);
        }
        let mut vendors = BTreeMap::new();
        let mut operators = BTreeMap::new();
        let mut h = TurboShake256::new(0x1f);
        h.absorb(b"ssq/sparse-clearing/committee/v1");
        h.absorb(&epoch);
        for v in [
            seats.len(),
            threshold,
            vendor_cap,
            operator_cap,
            bad_other,
            solver_images.len(),
        ] {
            h.absorb(&(v as u64).to_le_bytes());
        }
        for (vendor, image) in &solver_images {
            h.absorb(&[*vendor as u8]);
            h.absorb(image);
        }
        for s in &seats {
            let nv = vendors.entry(s.vendor).or_insert(0usize);
            *nv += 1;
            let no = operators.entry(s.operator).or_insert(0usize);
            *no += 1;
            if *nv > vendor_cap || *no > operator_cap {
                return Err(ReleaseError::Policy);
            }
            h.absorb(&[s.vendor as u8]);
            h.absorb(&s.operator);
            h.absorb(&s.measurement);
        }
        let mut context = [0; 32];
        h.squeeze(&mut context);
        Ok(Self {
            context,
            seats,
            solver_images,
            threshold,
        })
    }

    pub fn threshold(&self) -> usize {
        self.threshold
    }

    /// Hardware report data binds the fresh batch challenge, role, recipient key and roster.
    pub fn report_data(
        &self,
        seat: Option<u16>,
        challenge: &Hash,
        solver_key: &[u8; 1184],
    ) -> [u8; 64] {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(b"ssq/sparse-clearing/quote/v1");
        h.absorb(&self.context);
        h.absorb(challenge);
        h.absorb(solver_key);
        h.absorb(&u32::from(seat.unwrap_or(u16::MAX)).to_le_bytes());
        let mut rd = [0; 64];
        h.squeeze(&mut rd);
        rd
    }

    /// Run inside the measured release seat. Only an encapsulation and AEAD ciphertext leave it.
    pub fn release(
        &self,
        seat: u16,
        challenge: &Hash,
        solver_key: &[u8; 1184],
        share: &[u8; 32],
        seat_evidence: &Evidence,
        solver_evidence: &Evidence,
        anchors: &TrustAnchors,
        time: VerifyTime,
    ) -> Result<ReleasedShare, ReleaseError> {
        use chacha20poly1305::{
            ChaCha20Poly1305, KeyInit,
            aead::{Aead, Payload},
        };
        let entry = self
            .seats
            .get(usize::from(seat))
            .ok_or(ReleaseError::Policy)?;
        let holder =
            verify_evidence(seat_evidence, anchors, time).map_err(ReleaseError::Evidence)?;
        let solver =
            verify_evidence(solver_evidence, anchors, time).map_err(ReleaseError::Evidence)?;
        let aad = self.report_data(Some(seat), challenge, solver_key);
        if holder.vendor != entry.vendor
            || holder.measurement != entry.measurement
            || holder.report_data.as_slice() != aad
            || !self
                .solver_images
                .contains(&(solver.vendor, solver.measurement))
            || solver.report_data.as_slice() != self.report_data(None, challenge, solver_key)
        {
            return Err(ReleaseError::Binding);
        }
        let pk = kem::MlKem768PublicKey::from(*solver_key);
        if !kem::validate_public_key(&pk) {
            return Err(ReleaseError::Key);
        }
        let mut coins = Zeroizing::new([0; 32]);
        XofRng::from_os()
            .map_err(|_| ReleaseError::Randomness)?
            .fill(&mut *coins);
        let (ct, ss) = kem::encapsulate(&pk, *coins);
        let key = Zeroizing::new(ss);
        let cipher = ChaCha20Poly1305::new((&*key).into());
        let body = cipher
            .encrypt(
                (&[0; 12]).into(),
                Payload {
                    msg: share,
                    aad: &aad,
                },
            )
            .map_err(|_| ReleaseError::Encryption)?;
        Ok(ReleasedShare {
            seat,
            encapsulation: ct.as_ref().to_vec(),
            body,
        })
    }
}

pub struct ReleasedShare {
    pub seat: u16,
    pub encapsulation: Vec<u8>,
    pub body: Vec<u8>,
}

pub struct DealtKey {
    pub key: Zeroizing<Hash>,
    pub confirmation: Hash,
    pub shares: Zeroizing<Vec<Hash>>,
}

impl AttestedBlindSolver {
    fn derive_key(&self, challenge: &Hash, limbs: &[u64; 4]) -> Zeroizing<Hash> {
        let mut sponge = TurboShake256::new(0x1f);
        sponge.absorb(b"ssq/sparse-clearing/key/v1");
        sponge.absorb(&self.context);
        sponge.absorb(challenge);
        for x in limbs {
            sponge.absorb(&x.to_le_bytes());
        }
        let mut key = Zeroizing::new([0; 32]);
        sponge.squeeze(&mut *key);
        key
    }

    fn confirmation(&self, challenge: &Hash, key: &Hash) -> Hash {
        digest50_framed(
            b"ssq/sparse-clearing/confirmation/v1",
            &[&self.context, challenge, key],
        )[..32]
            .try_into()
            .unwrap()
    }

    /// Create a fresh order key at the owner. Each enrolled seat receives only its evaluation.
    pub fn deal_key(&self, challenge: &Hash, rng: &mut XofRng) -> DealtKey {
        use super::flow_curve::{add_mod, mul_mod};
        let mut constants = Zeroizing::new([0; 4]);
        let mut shares = Zeroizing::new(vec![[0; 32]; self.seats.len()]);
        for (limb, secret) in constants.iter_mut().enumerate() {
            let mut coeff = Zeroizing::new(Vec::with_capacity(self.threshold));
            while coeff.len() < self.threshold {
                let n = rng.next_u64() >> 3;
                if n < Q0 {
                    coeff.push(n);
                }
            }
            *secret = coeff[0];
            for (i, share) in shares.iter_mut().enumerate() {
                let value = coeff
                    .iter()
                    .rev()
                    .fold(0, |v, &c| add_mod(mul_mod(v, i as u64 + 1, Q0), c, Q0));
                share[limb * 8..limb * 8 + 8].copy_from_slice(&value.to_le_bytes());
            }
        }
        let key = self.derive_key(challenge, &constants);
        DealtKey {
            confirmation: self.confirmation(challenge, &key),
            key,
            shares,
        }
    }

    /// Reconstruct inside the attested recipient from a selected quorum of distinct seats.
    pub fn open_key(
        &self,
        challenge: &Hash,
        confirmation: &Hash,
        solver: &kem::MlKem768KeyPair,
        releases: &[ReleasedShare],
    ) -> Result<Zeroizing<Hash>, ReleaseError> {
        use super::flow_curve::{add_mod, lagrange_at_zero_crt, mul_mod};
        use chacha20poly1305::{
            ChaCha20Poly1305, KeyInit,
            aead::{Aead, Payload},
        };
        if releases.len() != self.threshold {
            return Err(ReleaseError::Policy);
        }
        let ids: Vec<_> = releases.iter().map(|s| s.seat).collect();
        if ids.iter().any(|&s| usize::from(s) >= self.seats.len())
            || ids.iter().collect::<BTreeSet<_>>().len() != ids.len()
        {
            return Err(ReleaseError::Policy);
        }
        let mut limbs = Zeroizing::new([0; 4]);
        for (r, weight) in releases.iter().zip(lagrange_at_zero_crt(&ids)) {
            let ct = kem::MlKem768Ciphertext::try_from(r.encapsulation.as_slice())
                .map_err(|_| ReleaseError::Key)?;
            if r.body.len() != 48 {
                return Err(ReleaseError::Binding);
            }
            let ss = Zeroizing::new(kem::decapsulate(solver.private_key(), &ct));
            let cipher = ChaCha20Poly1305::new((&*ss).into());
            let aad = self.report_data(Some(r.seat), challenge, solver.pk());
            let plain = Zeroizing::new(
                cipher
                    .decrypt(
                        (&[0; 12]).into(),
                        Payload {
                            msg: &r.body,
                            aad: &aad,
                        },
                    )
                    .map_err(|_| ReleaseError::Binding)?,
            );
            for (sum, bytes) in limbs.iter_mut().zip(plain.chunks_exact(8)) {
                let n = u64::from_le_bytes(bytes.try_into().unwrap());
                if n >= Q0 {
                    return Err(ReleaseError::Binding);
                }
                *sum = add_mod(*sum, mul_mod(n, weight[0], Q0), Q0);
            }
        }
        let key = self.derive_key(challenge, &limbs);
        if self.confirmation(challenge, &key) != *confirmation {
            return Err(ReleaseError::Binding);
        }
        Ok(key)
    }
}

/// Settlement against the ledger's ordered escrow commitments. The caller consumes those
/// escrows and installs the outputs atomically when verification succeeds.
pub struct Settlement {
    pub venue: Hash,
    pub cash: Hash,
    pub assets: Vec<Hash>,
    pub scale: u64,
    pub price: RatPrice,
    /// Per order, cash first, then one pair (input, output) for each good in order.
    pub notes: Vec<Vec<(Hash, Hash)>>,
}

impl Settlement {
    fn words(&self) -> Result<Vec<u64>, String> {
        let unique: BTreeSet<_> = self.assets.iter().collect();
        if self.assets.is_empty()
            || self.notes.is_empty()
            || unique.contains(&self.cash)
            || unique.len() != self.assets.len()
            || self.price.num.len() != self.assets.len()
            || self.price.denom == 0
        {
            return Err("invalid clearing assets or prices".into());
        }
        let words = |h: &Hash| -> [u64; 4] {
            std::array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().unwrap()))
        };
        let mut io = vec![1, 0, self.price.denom, self.scale];
        io.extend(words(&self.venue));
        io.extend(words(&self.cash));
        for (asset, &price) in self.assets.iter().zip(&self.price.num) {
            io.extend(words(asset));
            io.push(price);
        }
        let mut seen = BTreeSet::new();
        for order in &self.notes {
            if order.len() != self.assets.len() + 1 {
                return Err("wrong clearing note count".into());
            }
            for (input, output) in order {
                for cm in [input, output] {
                    if *cm == [0; 32] || !seen.insert(cm) {
                        return Err("empty or repeated clearing commitment".into());
                    }
                    io.extend(words(cm));
                }
            }
        }
        Ok(io)
    }
}

/// Verification keys are provisioned by the venue from the Lean emitter for its fixed book shape.
/// Both descriptors are framed in the pin. A proof never selects its verifier.
pub struct ClearingKey {
    circuit: LoadedSlabCircuit,
    order: Vec<u8>,
    pin: [u8; 50],
    goods: usize,
    orders: usize,
}

impl ClearingKey {
    pub fn load(
        goods: usize,
        orders: usize,
        slbc: &[u8],
        slrn: &[u8],
        venue_pin: &[u8; 50],
    ) -> Result<Self, String> {
        let pin = Self::venue_pin(goods, orders, slbc, slrn);
        if &pin != venue_pin {
            return Err("clearing circuit or run order differs from the venue key".into());
        }
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc)
            .map_err(|e| format!("clearing circuit: {e:?}"))?;
        Ok(Self {
            circuit,
            order: slrn.to_vec(),
            pin,
            goods,
            orders,
        })
    }

    pub fn venue_pin(goods: usize, orders: usize, slbc: &[u8], slrn: &[u8]) -> [u8; 50] {
        digest50_framed(
            b"ssq/sparse-clearing/circuit/v1",
            &[
                &(goods as u64).to_le_bytes(),
                &(orders as u64).to_le_bytes(),
                slbc,
                slrn,
            ],
        )
    }

    fn public(&self, settlement: &Settlement) -> Result<Vec<u64>, String> {
        if settlement.assets.len() != self.goods || settlement.notes.len() != self.orders {
            return Err("clearing key has a different shape".into());
        }
        settlement.words()
    }

    fn context(&self, batch: &Hash) -> [u8; 50] {
        digest50_framed(b"ssq/sparse-clearing/batch/v1", &[&self.pin, batch])
    }

    pub fn prove(
        &self,
        batch: &Hash,
        settlement: &Settlement,
        private: &[u64],
        profile: BinZkProfile,
        rng: &mut XofRng,
    ) -> Result<SlabCircuitProof, String> {
        let public = self.public(settlement)?;
        let mut inputs = Zeroizing::new(public.clone());
        inputs.extend_from_slice(private);
        let w = Zeroizing::new(
            self.circuit
                .run(&self.order, &inputs)
                .map_err(|e| format!("clearing run: {e:?}"))?,
        );
        self.circuit
            .check_witness(&public, &w)
            .map_err(|e| format!("clearing constraints: {e:?}"))?;
        prove_slab_circuit(
            &self.circuit,
            &public,
            &w,
            &self.context(batch),
            profile,
            Destination::Offchain,
            rng,
        )
        .map_err(|e| format!("clearing proof: {e:?}"))
    }

    pub fn verify(
        &self,
        batch: &Hash,
        settlement: &Settlement,
        profile: BinZkProfile,
        proof: &SlabCircuitProof,
    ) -> Result<(), String> {
        verify_slab_circuit(
            &self.circuit,
            &self.public(settlement)?,
            &self.context(batch),
            profile,
            Destination::Offchain,
            proof,
        )
        .map_err(|e| format!("clearing proof: {e:?}"))
    }

    /// Apply the proof to the ledger's live commitment set under one exclusive borrow.
    /// Every fallible check precedes the first state change.
    pub fn settle(
        &self,
        live: &mut BTreeSet<Hash>,
        batch: &Hash,
        settlement: &Settlement,
        profile: BinZkProfile,
        proof: &SlabCircuitProof,
    ) -> Result<(), String> {
        if settlement
            .notes
            .iter()
            .flatten()
            .any(|(input, output)| !live.contains(input) || live.contains(output))
        {
            return Err("spent input or existing settlement output".into());
        }
        self.verify(batch, settlement, profile, proof)?;
        for (input, output) in settlement.notes.iter().flatten() {
            live.remove(input);
            live.insert(*output);
        }
        Ok(())
    }
}

/// A signed sparse basket. Positive quantities are received by the bidder.
pub struct Bundle {
    pub capacity: u64,
    pub limit: i64,
    pub owner: Hash,
    pub legs: Vec<(usize, i64)>,
}

fn halves(x: i64) -> [u64; 2] {
    if x < 0 {
        [0, x.unsigned_abs()]
    } else {
        [x as u64, 0]
    }
}

fn append_words(out: &mut Vec<u64>, bytes: &[u8]) {
    out.extend(
        bytes
            .chunks_exact(8)
            .map(|x| u64::from_le_bytes(x.try_into().unwrap())),
    );
}

impl Bundle {
    fn dense(&self, goods: usize) -> Result<Vec<i64>, String> {
        let mut flow = vec![0; goods];
        for &(j, delta) in &self.legs {
            let cell = flow.get_mut(j).ok_or("unknown asset in bundle")?;
            if *cell != 0 || delta == 0 {
                return Err("duplicate or empty bundle leg".into());
            }
            *cell = delta;
        }
        Ok(flow)
    }

    fn tags(&self, venue: &Hash, cash: &Hash, assets: &[Hash], flow: &[i64]) -> Vec<Hash> {
        fn hash(parts: &[&[u8]]) -> Hash {
            let mut sponge = TurboShake256::new(0x1f);
            for part in parts {
                sponge.absorb(part);
            }
            let mut h = [0; 32];
            sponge.squeeze(&mut h);
            h
        }
        let limit = halves(self.limit).map(u64::to_le_bytes);
        let mut current = hash(&[
            b"SSQBID01",
            venue,
            cash,
            &self.owner,
            &self.capacity.to_le_bytes(),
            limit.as_flattened(),
        ]);
        let mut tags = vec![current];
        for (id, &f) in assets.iter().zip(flow) {
            let parts = halves(f).map(u64::to_le_bytes);
            current = hash(&[b"SSQLEG01", &current, id, parts.as_flattened()]);
            tags.push(current);
        }
        tags
    }

    /// Tag every input escrow note with the same funded order, including its marginal limit.
    pub fn escrow_tag(&self, venue: &Hash, cash: &Hash, assets: &[Hash]) -> Result<Hash, String> {
        let flow = self.dense(assets.len())?;
        Ok(*self.tags(venue, cash, assets, &flow).last().unwrap())
    }
}

pub struct AllocationOpening {
    pub bundle: Bundle,
    pub fill: u64,
    pub escrows: Vec<DrgPool5Note>,
    pub output_salts: Vec<[u8; 24]>,
}

pub struct PreparedSettlement {
    pub settlement: Settlement,
    pub outputs: Vec<Vec<DrgPool5Note>>,
    private: Zeroizing<Vec<u64>>,
}

impl PreparedSettlement {
    pub fn new(
        venue: Hash,
        cash: Hash,
        assets: Vec<Hash>,
        scale: u64,
        price: RatPrice,
        allocations: &[AllocationOpening],
    ) -> Result<Self, String> {
        if price.denom == 0 || price.num.len() != assets.len() {
            return Err("invalid price width or denominator".into());
        }
        if price.num.iter().map(|&p| u128::from(p)).sum::<u128>()
            != u128::from(price.denom) * u128::from(scale)
        {
            return Err("price numerators do not sum to the scaled denominator".into());
        }
        let mut balances = vec![0i128; assets.len() + 1];
        let mut notes = Vec::new();
        let mut outputs = Vec::new();
        let mut private = Zeroizing::new(Vec::new());
        for a in allocations {
            let b = &a.bundle;
            if a.fill > b.capacity
                || a.escrows.len() != assets.len() + 1
                || a.output_salts.len() != a.escrows.len()
            {
                return Err("invalid allocation width or fill".into());
            }
            let flow = b.dense(assets.len())?;
            let tags = b.tags(&venue, &cash, &assets, &flow);
            let quote = price
                .num
                .iter()
                .zip(&flow)
                .try_fold(0i128, |acc, (&p, &f)| {
                    acc.checked_add(i128::from(p) * i128::from(f))
                })
                .ok_or("quote overflow")?;
            let margin = (i128::from(price.denom) * i128::from(b.limit))
                .checked_sub(quote)
                .ok_or("margin overflow")?;
            if (margin > 0 && a.fill != b.capacity) || (margin < 0 && a.fill != 0) {
                return Err("allocation does not attain its rational dual bound".into());
            }
            let slack = u64::try_from(margin.max(0)).map_err(|_| "dual slack overflow")?;
            private.extend([b.capacity, a.fill, slack]);
            private.extend(halves(b.limit));
            append_words(&mut private, &b.owner);
            for h in &tags {
                append_words(&mut private, h);
            }
            let mut out = Vec::new();
            let mut commitments = Vec::new();
            let scaled = quote
                .checked_mul(i128::from(a.fill))
                .ok_or("payment overflow")?;
            if scaled % i128::from(price.denom) != 0 {
                return Err("fractional cash note".into());
            }
            let cash_delta = (scaled / i128::from(price.denom))
                .checked_neg()
                .ok_or("payment overflow")?;
            for (j, note) in a.escrows.iter().enumerate() {
                let (asset, f, delta) = if j == 0 {
                    (cash, 0, cash_delta)
                } else {
                    let f = flow[j - 1];
                    (assets[j - 1], f, i128::from(f) * i128::from(a.fill))
                };
                if note.asset_id != asset
                    || note.owner_root != b.owner
                    || note.app_tag != *tags.last().unwrap()
                {
                    return Err("escrow opening differs from the order".into());
                }
                balances[j] = balances[j]
                    .checked_add(delta)
                    .ok_or("aggregate balance overflow")?;
                let amount = i128::from(note.amount)
                    .checked_add(delta)
                    .and_then(|n| u64::try_from(n).ok())
                    .ok_or("unfunded or overflowing output")?;
                let next = DrgPool5Note::standard(asset, amount, b.owner, a.output_salts[j]);
                commitments.push((note.commitment(), next.commitment()));
                private.extend([note.amount, amount]);
                append_words(&mut private, &note.salt);
                append_words(&mut private, &next.salt);
                if j == 0 {
                    private.extend([
                        note.amount.saturating_sub(amount),
                        amount.saturating_sub(note.amount),
                    ]);
                } else {
                    private.extend(halves(f));
                }
                out.push(next);
            }
            outputs.push(out);
            notes.push(commitments);
        }
        if balances.iter().any(|&b| b != 0) {
            return Err("unbalanced clearing".into());
        }
        let settlement = Settlement {
            venue,
            cash,
            assets,
            scale,
            price,
            notes,
        };
        settlement.words()?;
        Ok(Self {
            settlement,
            outputs,
            private,
        })
    }

    pub fn prove(
        &self,
        key: &ClearingKey,
        batch: &Hash,
        profile: BinZkProfile,
        rng: &mut XofRng,
    ) -> Result<SlabCircuitProof, String> {
        key.prove(batch, &self.settlement, &self.private, profile, rng)
    }
}

/// Venue-pinned verification key emitted by `private-defi-emit flow-dealer`.
pub struct DealerKey(LoadedSlabCircuit);

use super::flow_curve::{
    CrtPoly, FLOW_RANK, FlowSeatSecret, FlowV3sShortnessCert, PSI0, PSI1, Q0, Q1,
    crt_ntt_pointwise_mul_acc, crt_ntt256, crt_poly_add, expand_flow_matrix_ntt, pow_mod,
};
use super::tape::Tape;
use zeroize::Zeroize;

const DEALER_LIMB_POLYS: usize = FLOW_RANK * (FLOW_RANK + 1);
const MATRIX_WORDS: usize = 2 * DEALER_LIMB_POLYS * FLOW_DEGREE;
const DEALER_COORDS: usize = 2 * FLOW_RANK * FLOW_DEGREE;
const PROJ_ROW_WORDS: usize = DEALER_COORDS / 32;
const PROJ_PACKED_WORDS: usize = 64 * PROJ_ROW_WORDS;
// Each 16-bit SIMD lane accumulates one shifted product (at most 16) per group.
const _: () = assert!(DEALER_COORDS % 32 == 0 && DEALER_COORDS / 4 * 16 <= u16::MAX as usize);
const PROJ_TARGET_WORDS: usize = 64;
const DEALER_STMT_WORDS: usize = MATRIX_WORDS + PROJ_PACKED_WORDS + PROJ_TARGET_WORDS;
const DEALER_PUB_WORDS: usize = 4;
const PROJECTION_OFFSET: u64 = 131_072;
const LANE_ONES: u64 = 0x0001_0001_0001_0001;
const MASK_16: u64 = 0xFFFF;
/// `"ssq/flow-dealer/stmt/v2\0"` as 3 little-endian 64-bit words (matching Lean `dealerStmtPrefix`).
const DEALER_STMT_PREFIX: [u64; 3] = [
    0x776f_6c66_2f71_7373,
    0x2f72_656c_6165_642d,
    0x0032_762f_746d_7473,
];

struct PrivateTape(Tape);
impl Drop for PrivateTape {
    fn drop(&mut self) {
        self.0.0.zeroize();
    }
}

pub(super) fn turbo_shake_words_digest(pfx: &[u64], words: &[u64]) -> [u64; 4] {
    let mut h = TurboShake256::new(0x1f);
    for &w in pfx {
        h.absorb(&w.to_le_bytes());
    }
    for &w in words {
        h.absorb(&w.to_le_bytes());
    }
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    std::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

struct DealerStatement {
    stmt_hash: [u64; 4],
    words: Vec<u64>,
}

fn dealer_statement(
    cert: &FlowV3sShortnessCert,
    seed: &Hash,
    b: &[CrtPoly; FLOW_RANK],
) -> Option<DealerStatement> {
    if !cert.valid_public(b) {
        return None;
    }
    let matrix = expand_flow_matrix_ntt(seed);
    let four = crt_ntt256(&[[4, 4]; FLOW_DEGREE]);
    let mut adjusted = *b;
    for col in 0..FLOW_RANK {
        adjusted[col] = crt_poly_add(&adjusted[col], &four);
        for row in matrix.iter() {
            crt_ntt_pointwise_mul_acc(&mut adjusted[col], &row[col], &four);
        }
    }
    let mut words = Vec::with_capacity(DEALER_STMT_WORDS);
    for limb in 0..2 {
        for poly in matrix.iter().flat_map(|r| r.iter()).chain(&adjusted) {
            words.extend(poly.iter().map(|v| v[limb]));
        }
    }
    let bytes = cert.projection_matrix(seed);
    let mut targets = Vec::with_capacity(PROJ_TARGET_WORDS);
    for (row, &v) in bytes
        .chunks_exact(DEALER_COORDS / 4)
        .zip(&cert.projection_v0)
    {
        let mut sum_r = 0i64;
        for idx in 0..PROJ_ROW_WORDS {
            let mut pw = 0u64;
            for g in 0..8 {
                let t = idx * 8 + g;
                for m in 0..4 {
                    let j = t * 4 + m;
                    let r = match (row[j / 4] >> (2 * (j % 4))) & 3 {
                        1 => 1i64,
                        2 => -1,
                        _ => 0,
                    };
                    let code = (r + 1) as u64;
                    pw |= code << (16 * m + 2 * g);
                    sum_r += r;
                }
            }
            words.push(pw);
        }
        // dot((R+1),(z+4)) + offset + (y+128) = target + sum(z+4).
        targets.push(u64::try_from(v + 4 * sum_r + 128 + PROJECTION_OFFSET as i64).ok()?);
    }
    words.extend(targets);
    debug_assert_eq!(words.len(), DEALER_STMT_WORDS);
    let stmt_hash = turbo_shake_words_digest(&DEALER_STMT_PREFIX, &words);
    Some(DealerStatement { stmt_hash, words })
}

fn residue_tape(t: &mut Tape, x: u64, y: u64, q: u64) -> Option<u64> {
    let (_, rem) = t.div_mod_wide(x, y, q)?;
    Some(rem)
}

// Match Dealer.addTerm. The incoming residue and seven more terms fit in a word.
fn add_term(t: &mut Tape, i: usize, acc: u64, term: u64, q: u64) -> Option<u64> {
    let sum = t.add(acc, term)?;
    if i % 7 == 6 { residue_tape(t, sum, 1, q) } else { Some(sum) }
}

fn transform_tape(
    t: &mut Tape,
    q: u64,
    roots: &[u64],
    coeff: &[u64],
    normalize_halfway: bool,
) -> Option<Zeroizing<Vec<u64>>> {
    let mut a = Zeroizing::new(coeff.to_vec());
    let mut k = 1usize;
    for level in 0..8 {
        let width = 128 >> level;
        for block in a.chunks_exact_mut(2 * width) {
            let z = roots[k];
            k += 1;
            for j in 0..width {
                let base = block[j];
                let u = residue_tape(t, z, block[j + width], q)?;
                let minus = t.sub_no_underflow(q, u)?;
                block[j] = t.add(base, u)?;
                block[j + width] = t.add(base, minus)?;
            }
        }
        if normalize_halfway && level == 3 {
            for x in a.iter_mut() {
                *x = residue_tape(t, *x, 1, q)?;
            }
        }
    }
    for x in a.iter_mut() {
        *x = residue_tape(t, *x, 1, q)?;
    }
    Some(a)
}

fn dealer_tape(
    stmt: &DealerStatement,
    opening: &[[i64; FLOW_DEGREE]; 2 * FLOW_RANK],
) -> Option<PrivateTape> {
    let mut secret = PrivateTape(Tape(Vec::new()));
    let t = &mut secret.0;
    t.words(stmt.stmt_hash);
    t.0.extend_from_slice(&stmt.words);
    let coeff = Zeroizing::new(
        opening
            .iter()
            .flatten()
            .map(|&z| (z + 4) as u64)
            .collect::<Vec<_>>(),
    );
    t.0.extend_from_slice(&coeff);
    let dig = t.sponge_words_bank(&DEALER_STMT_PREFIX, &stmt.words);
    if dig != stmt.stmt_hash {
        return None;
    }
    t.words([1, 8]);
    for &x in coeff.iter() {
        t.at_most(x, 8);
    }
    let data = &stmt.words[..MATRIX_WORDS];
    let proj_packed = &stmt.words[MATRIX_WORDS..MATRIX_WORDS + PROJ_PACKED_WORDS];
    let proj_targets = &stmt.words[MATRIX_WORDS + PROJ_PACKED_WORDS..];
    for (limb, (q, psi)) in [(Q0, PSI0), (Q1, PSI1)].into_iter().enumerate() {
        t.word(q);
        let mut roots = vec![1u64];
        for i in 1..=255u8 {
            roots.push(t.word(pow_mod(psi, u64::from(i.reverse_bits()), q)));
        }
        let mut hats = Vec::new();
        for poly in coeff.chunks_exact(FLOW_DEGREE) {
            hats.push(transform_tape(t, q, &roots, poly, false)?);
        }
        for col in 0..FLOW_RANK {
            for k in 0..FLOW_DEGREE {
                let mut acc = hats[FLOW_RANK + col][k];
                for (row, hat) in hats.iter().take(FLOW_RANK).enumerate() {
                    let mat = data[(limb * DEALER_LIMB_POLYS + row * FLOW_RANK + col) * FLOW_DEGREE + k];
                    let term = residue_tape(t, mat, hat[k], q)?;
                    acc = add_term(t, row, acc, term, q)?;
                }
                if residue_tape(t, acc, 1, q)? != data[(limb * DEALER_LIMB_POLYS + FLOW_RANK * FLOW_RANK + col) * FLOW_DEGREE + k] {
                    return None;
                }
            }
        }
    }
    t.words([0, PROJECTION_OFFSET, 255]);
    let mut sum = 0;
    for &x in coeff.iter() {
        sum = t.add(sum, x)?;
    }
    let mut small4 = Zeroizing::new(Vec::with_capacity(DEALER_COORDS / 4));
    for chunk in coeff.chunks_exact(4) {
        let s4 = chunk[0] ^ (chunk[1] << 16) ^ (chunk[2] << 32) ^ (chunk[3] << 48);
        small4.push(t.word(s4));
    }
    for row in 0..64 {
        let mut acc = 0u64;
        for step in 0..DEALER_COORDS / 4 {
            let pw = proj_packed[row * PROJ_ROW_WORDS + step / 8];
            let g = step % 8;
            let b0 = t.word((pw >> (2 * g)) & LANE_ONES);
            let b1 = t.word((pw >> (2 * g + 1)) & LANE_ONES);
            if b0 & b1 != 0 {
                return None;
            }
            let m0 = b0 ^ (b0 << 1) ^ (b0 << 2) ^ (b0 << 3);
            let m1 = b1 ^ (b1 << 1) ^ (b1 << 2) ^ (b1 << 3);
            let p0 = t.word(small4[step] & m0);
            let p1 = t.word(small4[step] & m1);
            let term = t.word(p0 ^ (p1 << 1));
            acc = t.add(acc, term)?;
        }
        let l0 = t.word(acc & MASK_16);
        let l1 = t.word((acc >> 16) & MASK_16);
        let l2 = t.word((acc >> 32) & MASK_16);
        let l3 = t.word((acc >> 48) & MASK_16);
        let s01 = t.add(l0, l1)?;
        let s23 = t.add(l2, l3)?;
        let dot = t.add(s01, s23)?;
        let lhs = t.add(dot, PROJECTION_OFFSET)?;
        let rhs = t.add(proj_targets[row], sum)?;
        let blind = t.sub_no_underflow(rhs, lhs)?;
        if blind > 255 {
            return None;
        }
        t.at_most(blind, 255);
    }
    Some(secret)
}

impl DealerKey {
    pub fn load(slbc: &[u8], pinned_digest: &[u8; 50]) -> Result<Self, String> {
        let c = LoadedSlabCircuit::from_slbc_bytes(slbc)
            .map_err(|e| format!("dealer circuit: {e:?}"))?;
        if c.digest50() != pinned_digest || c.pub_io_len() != DEALER_PUB_WORDS {
            return Err("dealer circuit differs from the pinned key".into());
        }
        Ok(Self(c))
    }

    fn context(cert: &FlowV3sShortnessCert, seed: &Hash) -> [u8; 50] {
        digest50_framed(
            b"ssq/flow-curve/dealer-opening/v2",
            &[seed, &cert.dealer_seat.to_le_bytes()],
        )
    }

    pub fn prove(
        &self,
        cert: &FlowV3sShortnessCert,
        seed: &Hash,
        b: &[CrtPoly; FLOW_RANK],
        dealer: &FlowSeatSecret,
        rng: &mut XofRng,
    ) -> Result<SlabCircuitProof, String> {
        let stmt = dealer_statement(cert, seed, b).ok_or("invalid public dealer contribution")?;
        let opening = cert
            .opening(seed, b, dealer)
            .ok_or("invalid dealer opening")?;
        let w =
            dealer_tape(&stmt, &opening).ok_or("dealer matrix or projection relation failed")?;
        self.0
            .check_witness(&stmt.stmt_hash, &w.0.0)
            .map_err(|e| format!("dealer witness: {e:?}"))?;
        prove_slab_circuit(
            &self.0,
            &stmt.stmt_hash,
            &w.0.0,
            &Self::context(cert, seed),
            BinZkProfile::Standard128,
            Destination::Offchain,
            rng,
        )
        .map_err(|e| format!("dealer proof: {e:?}"))
    }

    /// Verify a dealer contribution against this pinned circuit without the opening.
    pub fn check(
        &self,
        cert: &FlowV3sShortnessCert,
        seed: &Hash,
        b: &[CrtPoly; FLOW_RANK],
        proof: &SlabCircuitProof,
    ) -> bool {
        let Some(stmt) = dealer_statement(cert, seed, b) else {
            return false;
        };
        verify_slab_circuit(
            &self.0,
            &stmt.stmt_hash,
            &Self::context(cert, seed),
            BinZkProfile::Standard128,
            Destination::Offchain,
            proof,
        )
        .is_ok()
    }
}

use dsig_certs::lrat_farkas::{FarkasOutcome, Inequality, Rational, solve_farkas};

fn upper(width: usize, var: usize, coefficient: i128, bound: i128) -> Inequality {
    let mut coeff = vec![0; width];
    coeff[var] = coefficient;
    Inequality { coeff, bound }
}

fn equation(rows: &mut Vec<Inequality>, coeff: Vec<i128>, bound: i128) -> Result<(), String> {
    let neg = coeff
        .iter()
        .map(|v| v.checked_neg())
        .collect::<Option<Vec<_>>>()
        .ok_or("coefficient overflow")?;
    rows.push(Inequality {
        coeff: neg,
        bound: bound.checked_neg().ok_or("bound overflow")?,
    });
    rows.push(Inequality { coeff, bound });
    Ok(())
}

/// Exact bounded search for integral coordinates in a rational polytope.
fn integral_point(
    rows: Vec<Inequality>,
    vars: std::ops::Range<usize>,
    fuel: &mut usize,
) -> Result<Option<Vec<Rational>>, String> {
    let width = rows.first().ok_or("empty price system")?.coeff.len();
    let mut constraints = rows;
    let mut pending: Vec<(usize, usize, i128)> = Vec::new();

    loop {
        *fuel = fuel.checked_sub(1)
            .ok_or("clearing search budget exhausted")?;

        match solve_farkas(&constraints) {
            FarkasOutcome::Exhausted => {
                return Err("exact rational elimination exhausted".into());
            }
            FarkasOutcome::Infeasible(_) => {
                let Some((depth, j, bound)) = pending.pop() else {
                    return Ok(None);
                };
                constraints.truncate(depth);
                constraints.push(upper(width, j, -1, bound));
            }
            FarkasOutcome::Feasible(p) => {
                let Some(j) = vars.clone().find(|&j| p[j].den() != 1)
                else {
                    return Ok(Some(p));
                };

                let floor = p[j].num().div_euclid(p[j].den());
                let right = floor.checked_add(1)
                    .and_then(i128::checked_neg)
                    .ok_or("branch bound overflow")?;

                pending.push((constraints.len(), j, right));
                constraints.push(upper(width, j, 1, floor));
            }
        }
    }
}

fn common_price(p: &[Rational]) -> Result<RatPrice, String> {
    let mut denom = 1u64;
    for q in p {
        let d = u64::try_from(q.den()).map_err(|_| "price denominator overflow")?;
        let (mut a, mut b) = (denom, d);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        denom = (denom / a)
            .checked_mul(d)
            .ok_or("common denominator overflow")?;
    }
    let num = p
        .iter()
        .map(|q| {
            u64::try_from(q.num())
                .ok()?
                .checked_mul(denom / u64::try_from(q.den()).ok()?)
        })
        .collect::<Option<Vec<_>>>()
        .ok_or("price numerator overflow")?;
    Ok(RatPrice { num, denom })
}

impl AttestedBlindSolver {
    /// Find integral balanced fills with a tight rational dual certificate, then supporting
    /// prices with integral cash transfers. The search and its work limit are private to the solver.
    /// A book with an integrality gap may have no supporting price.
    pub fn solve(
        &self,
        goods: usize,
        scale: u64,
        bids: &[Bundle],
        search_budget: usize,
    ) -> Result<(RatPrice, Vec<u64>), String> {
        solve_book(goods, scale, bids, search_budget)
    }
}

fn solve_book(
    goods: usize,
    scale: u64,
    bids: &[Bundle],
    mut search_budget: usize,
) -> Result<(RatPrice, Vec<u64>), String> {
    let n = bids.len();
    if n == 0 || goods == 0 {
        return Err("empty sparse clearing".into());
    }
    let width = n
        .checked_mul(2)
        .and_then(|v| v.checked_add(goods))
        .ok_or("book too large")?;
    let flow = bids
        .iter()
        .map(|b| b.dense(goods))
        .collect::<Result<Vec<_>, _>>()?;
    // Variables are fills, prices, and nonnegative dual slacks.
    let mut rows: Vec<_> = (0..width).map(|j| upper(width, j, -1, 0)).collect();
    let mut simplex = vec![0; width];
    simplex[n..n + goods].fill(1);
    equation(&mut rows, simplex, i128::from(scale))?;
    let mut gap = vec![0; width];
    for (i, b) in bids.iter().enumerate() {
        rows.push(upper(width, i, 1, i128::from(b.capacity)));
        let mut margin = upper(width, n + goods + i, -1, -i128::from(b.limit));
        for (j, &f) in flow[i].iter().enumerate() {
            margin.coeff[n + j] = -i128::from(f);
        }
        rows.push(margin);
        gap[i] = -i128::from(b.limit);
        gap[n + goods + i] = i128::from(b.capacity);
    }
    rows.push(Inequality {
        coeff: gap,
        bound: 0,
    });
    for j in 0..goods {
        let mut balance = vec![0; width];
        for i in 0..n {
            balance[i] = i128::from(flow[i][j]);
        }
        equation(&mut rows, balance, 0)?;
    }
    let point = integral_point(rows, 0..n, &mut search_budget)?
        .ok_or("no tight rational clearing with integral fills")?;
    let fills = point[..n]
        .iter()
        .map(|q| u64::try_from(q.num()))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| "fill overflow")?;
    // Fixing the fills makes each cash transfer linear in the prices.
    let width = goods + n;
    let mut rows: Vec<_> = (0..goods).map(|j| upper(width, j, -1, 0)).collect();
    let mut simplex = vec![0; width];
    simplex[..goods].fill(1);
    equation(&mut rows, simplex, i128::from(scale))?;
    for (i, b) in bids.iter().enumerate() {
        let mut quote = vec![0; width];
        for (j, &f) in flow[i].iter().enumerate() {
            quote[j] = i128::from(f);
        }
        if fills[i] > 0 {
            rows.push(Inequality {
                coeff: quote.clone(),
                bound: i128::from(b.limit),
            });
        }
        if fills[i] < b.capacity {
            rows.push(Inequality {
                coeff: quote.iter().map(|v| -*v).collect(),
                bound: -i128::from(b.limit),
            });
        }
        for v in &mut quote[..goods] {
            *v *= i128::from(fills[i]);
        }
        quote[goods + i] = -1;
        equation(&mut rows, quote, 0)?;
    }
    // Eliminate the private payment coordinates before shared prices.
    for row in &mut rows {
        row.coeff.rotate_left(goods);
    }

    let p = integral_point(rows, 0..n, &mut search_budget)?
        .ok_or("candidate fills have no integral cash settlement")?;

    Ok((common_price(&p[n..])?, fills))
}

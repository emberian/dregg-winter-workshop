// SPDX-License-Identifier: AGPL-3.0-or-later
//! Post-lock reference settlement for a keyless launch. Inputs and Settlement are
//! private prover witnesses. Only commitments leave the note boundary. The outer
//! ledger authenticates the clock, unique home, funded escrows, passive policy
//! and global nullifiers. Never broadcast the witness or the aggregate book.
//!
//! Compact's peer-only FlowClear::clearings refunds a one-sided book. Here the
//! curve quotes a *maximum residual* in grains at each price. Project one
//! geometric tick to a constant FlowLadder only after checking actual limit
//! funding. The two payout notes are the ordinary compact commitments.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use dreggference_wire::pool5::DrgPool5Note;

use super::autopoietic_venue::{
    AutopoieticMove, AutopoieticVenue, Curve, DepthCurve, Route, VenueKey, demo_kernel, kernel_digest,
    lp_sub_asset,
};
use super::bounty::KernelTerms;
use super::compact_dark_order as compact;
use super::compact_dark_order::{
    BatchBorder, CompactDarkBatchEntry, CompactMarket, Hash, MAX_ORDER_LOTS, OrderStatus, OrderTerms,
};
use super::flow_curve::{FLOW_TICKS, FlowSide};
use super::flow_keeper::{FlowClear, FlowLadder, GRAINS};
use super::market_evidence::Seen;
use super::scoring_dealer::derive_drg_right_sub_asset;
use super::shielded_note::{hash32, note_asset};
use super::stealth_ceiling_session::{
    BookRow, HorizonPins, HorizonShare, MAX_PRICE, PriceLadder, SharedOffer, StealthCeilingTerms, replay_prefix,
    run_stealth_ceiling, settle_shared, tape_commitment, verify_book_horizon,
};
use super::{Asset, Balances, Key, NATIVE, net};

pub const SPOT_TICK: usize = 64;
const OVERFLOW: &str = "launch amount out of range";

fn word(n: u128) -> Result<u64, String> {
    n.try_into().map_err(|_| OVERFLOW.into())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConfidentialCurveParams {
    pub virtual_sol: u64,
    pub virtual_tokens: u64,
    pub total_supply: u64,
    pub max_creator_bps: u64,
    pub min_cliff_epochs: u64,
    pub graduation_sol_target: u64,
    /// Minimum distinct active escrows before any passive fills.
    pub min_stealth_crowd: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CurveReserveState {
    pub sol_reserve: u64,
    pub token_reserve: u64,
}

impl CurveReserveState {
    fn effective(self, p: ConfidentialCurveParams) -> (u128, u128) {
        (
            u128::from(p.virtual_sol) + u128::from(self.sol_reserve),
            u128::from(p.virtual_tokens) + u128::from(self.token_reserve),
        )
    }

    pub fn product(self, p: ConfidentialCurveParams) -> Result<u128, String> {
        let (x, y) = self.effective(p);
        x.checked_mul(y).ok_or_else(|| OVERFLOW.into())
    }

    fn settle(self, p: ConfidentialCurveParams, quote: CurveBorder, d: BatchBorder) -> Result<Self, String> {
        if d.into > quote.capacity.into || d.out > quote.capacity.out || (d.into != 0 && d.out != 0) {
            return Err("residual outside the quoted border".into());
        }
        let pay = |grains| u128::from(grains) * u128::from(quote.price);
        let sol = (u128::from(self.sol_reserve) + pay(d.into))
            .checked_sub(pay(d.out))
            .ok_or(OVERFLOW)?;
        let tok = self
            .token_reserve
            .checked_sub(d.into)
            .and_then(|t| t.checked_add(d.out))
            .ok_or(OVERFLOW)?;
        let next = Self {
            sol_reserve: word(sol)?,
            token_reserve: tok,
        };
        if tok == 0 || tok > p.total_supply || next.product(p)? < self.product(p)? {
            return Err("unbacked curve move".into());
        }
        Ok(next)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CurveBorder {
    /// Lamports per grain. Each grain is one launch token atom.
    pub price: u64,
    /// Into = money into the curve, out = money out. Both counts are grains.
    pub capacity: BatchBorder,
}

impl CurveBorder {
    pub fn ladder(self) -> FlowLadder {
        FlowLadder {
            base: self.price,
            step: 0,
            size: 1,
        }
    }
}

/// Given effective reserves X,Y and price P, a purchase q requires
/// P(Y-q) >= X. A sale requires P(Y+q) <= X. Round against the trader,
/// and never sell the last atom needed to open a two-sided pool.
fn schedule(p: ConfidentialCurveParams, r: CurveReserveState) -> Result<[CurveBorder; FLOW_TICKS], String> {
    let (x, y) = r.effective(p);
    let mut ticks = [CurveBorder::default(); FLOW_TICKS];
    ticks[SPOT_TICK].price = word(x.div_ceil(y))?;
    for i in SPOT_TICK + 1..FLOW_TICKS {
        let prev = ticks[i - 1].price;
        ticks[i].price = prev.checked_add(prev.div_ceil(64)).ok_or(OVERFLOW)?;
    }
    for i in (0..SPOT_TICK).rev() {
        let next = ticks[i + 1].price;
        ticks[i].price = (next - next.div_ceil(65)).max(1);
    }
    for (i, t) in ticks.iter_mut().enumerate() {
        let price = u128::from(t.price);
        if i >= SPOT_TICK {
            let stock = u128::from(r.token_reserve.saturating_sub(1));
            t.capacity.into = word(stock.min(y.saturating_sub(x.div_ceil(price))))?;
        } else {
            let cash = u128::from(r.sol_reserve) / price;
            t.capacity.out = word(cash.min((x / price).saturating_sub(y)))?;
        }
    }
    Ok(ticks)
}

pub struct CreatorAllocation {
    pub amount: u64,
    pub unlock_epoch: u64,
    pub owner_root: Hash,
    pub salt: [u8; 24],
}

struct LockedCreator {
    note: DrgPool5Note,
    unlock_epoch: u64,
}

/// An admitted compact opening. The passive bit comes from the locked
/// order policy, never from a keeper's choice of settlement.
#[derive(Clone)]
pub struct LaunchOrder {
    pub terms: OrderTerms,
    pub escrow_cm: Hash,
    pub passive_cow_only: bool,
}

/// The consensus lock freezes membership before openings are released.
#[derive(Clone, PartialEq, Eq)]
pub struct LaunchAuctionWindow {
    batch_id: Hash,
    escrows: BTreeSet<(Hash, bool)>,
}

impl LaunchAuctionWindow {
    pub fn lock(batch_id: Hash, orders: &[(Hash, bool)]) -> Result<Self, String> {
        let escrows: BTreeSet<_> = orders.iter().copied().collect();
        if escrows.len() != orders.len()
            || orders
                .iter()
                .any(|(cm, passive)| *passive && escrows.contains(&(*cm, false)))
        {
            return Err("duplicate escrow in window".into());
        }
        Ok(Self { batch_id, escrows })
    }
}

/// Prepare the separate fee note before committing a buy. Its tag cannot
/// be the escrow commitment: compact escrow already commits fee_cm.
pub fn launch_fee_note(market: &CompactMarket, terms: &OrderTerms) -> Result<DrgPool5Note, String> {
    super::stealth_ceiling_session::session_fee_note(market, &terms.witness, &terms.cap)
        .map_err(|_| OVERFLOW.into())
}

impl LaunchAuctionWindow {
    /// Verify an opening using the existing compact threshold combiner and
    /// canonical share vector. Bind the post-lock policy and the separate fee
    /// before allowing the opening into the auction. A rejected opening
    /// changes no state. Malformed-order refunds belong to the outer book.
    pub fn open_sealed(
        &self,
        market: &CompactMarket,
        pk: &compact::CompactThresholdPubKey,
        order: &compact::SubmittedCompactOrder,
        partials: &[compact::PartialDecryption],
    ) -> Result<LaunchOrder, String> {
        let passive_cow_only = self.escrows.contains(&(order.escrow_cm, true));
        if !passive_cow_only && !self.escrows.contains(&(order.escrow_cm, false)) {
            return Err("order outside the locked window".into());
        }
        let payload =
            compact::combine_and_open_envelope(pk, &self.batch_id, &order.intent_cm, &order.envelope, partials)
                .map_err(|e| format!("compact opening: {e:?}"))?;
        let n = usize::from(pk.num_seats);
        if order.shamir_shares.len() != n
            || compact::compute_share_root(&self.batch_id, &order.shamir_shares) != payload.share_root
        {
            return Err("wrong shares for launch opening".into());
        }
        let (packed, blind) = compact::reconstruct_shamir_q1(usize::from(pk.threshold), n, &order.shamir_shares)
            .map_err(|e| format!("share opening: {e:?}"))?;
        let w = &payload.witness;
        if compact::pack_order_q1(w.side, w.limit_tick, w.lots) != Ok(packed)
            || blind != compact::blinding_to_q1(&w.blinding)
        {
            return Err("inconsistent order opening".into());
        }
        let terms = OrderTerms {
            witness: payload.witness,
            cap: payload.keeper_cap.unwrap_or_else(|| order.fallback_terms.cap.clone()),
        };
        if terms.intent_commitment(market) != order.intent_cm
            || terms.escrow_note(market).commitment() != order.escrow_cm
        {
            return Err("wrong intent or escrow opening".into());
        }
        if !passive_cow_only && terms.witness.side == FlowSide::Buy {
            let due = launch_fee_note(market, &terms)?;
            if due.commitment() != terms.cap.fee_cm || due.amount != order.fee_deposit {
                return Err("unfunded active buy fee".into());
            }
        } else if order.fee_deposit != 0 {
            return Err("unexpected fee deposit".into());
        }
        Ok(LaunchOrder {
            terms,
            escrow_cm: order.escrow_cm,
            passive_cow_only,
        })
    }
}

/// Private settlement witness. No Debug/serialization of the book.
pub struct Settlement {
    /// Locked openings refused before consumption. Their inputs remain unspent.
    pub refused: Vec<Hash>,
    /// Quorum-confirmed missing openings with no spend or payout.
    pub unopened: Vec<Hash>,
    pub batch: u64,
    /// Prices are re-centered at 64 for every batch. Compare the reserves
    /// or price arrays to measure actual spot movement.
    pub pre_spot_tick: u8,
    pub post_spot_tick: u8,
    pub crowd_ok: bool,
    pub k_passive_buy: u64,
    pub k_passive_sell: u64,
    /// A separate payment leg, never debited from trading principal.
    pub clearing_fees_collected: u64,
    pub clear: FlowClear,
    pub border: BatchBorder,
    pub entries: Vec<CompactDarkBatchEntry>,
}

impl Settlement {
    pub fn slots(&self) -> impl Iterator<Item = (Hash, Hash, Hash)> + '_ {
        self.entries
            .iter()
            .map(|e| (e.escrow_cm, e.out_money_cm, e.out_goods_cm))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Floor {
    pub key: VenueKey,
    pub pool: AutopoieticVenue,
}

/// Only one of these owns the reserves. No path gives a holder the floor shares.
enum Phase {
    Curve(CurveReserveState),
    Pool(Box<Floor>),
}

// The reference prover carries one funded horizon escrow. The live trio holds
// only its own per-seat state. Private book witnesses must stay off the tape.
type Slice = (FlowSide, u8, u64);

struct Resting {
    escrow: Hash,
    terms: StealthCeilingTerms,
    ladder: PriceLadder,
    book: Vec<BookRow>,
    end: u64,
    redeem_at: u64,
    remaining: u64,
    money: u64,
}

fn prices(ticks: &[CurveBorder; FLOW_TICKS]) -> PriceLadder {
    PriceLadder {
        prices: ticks.map(|t| t.price),
        size: 1,
    }
}

struct PendingPair {
    end: u64,
    money: u64,
    goods: u64,
    notes: [Hash; 2],
}

impl Resting {
    fn holdings(&self) -> (u64, u64) {
        match self.terms.order.witness.side {
            FlowSide::Sell => (self.money, self.remaining),
            FlowSide::Buy => (
                self.terms.order.cap.escrow_amount - self.money,
                self.terms.order.witness.lots * GRAINS - self.remaining,
            ),
        }
    }
}

pub struct ConfidentialLaunchVenue {
    resting: Option<Resting>,
    // Consensus slot and venue sequence diverge after a missed slot.
    opened_at: u64,
    resumed: Option<(LaunchAuctionWindow, Hash)>,
    pending: BTreeMap<Hash, PendingPair>,
    home: Key,
    params: ConfidentialCurveParams,
    phase: Phase,
    creator: Option<LockedCreator>,
    domain: Hash,
    spent: BTreeSet<Hash>,
    batch: u64,
    epoch: u64,
}

impl ConfidentialLaunchVenue {
    pub fn init_fair_launch(
        home: Key,
        params: ConfidentialCurveParams,
        launch_epoch: u64,
        creator: Option<CreatorAllocation>,
    ) -> Result<Self, String> {
        let p = params;
        if p.virtual_sol == 0
            || p.virtual_tokens == 0
            || p.total_supply == 0
            || p.max_creator_bps > 1000
            || p.min_cliff_epochs == 0
            || p.graduation_sol_target == 0
            || p.min_stealth_crowd < 2
        {
            return Err("invalid launch parameters".into());
        }
        let earliest = launch_epoch.checked_add(p.min_cliff_epochs).ok_or(OVERFLOW)?;
        let asset = derive_drg_right_sub_asset(&home, 0);
        let creator = if let Some(c) = creator {
            if c.amount == 0
                || u128::from(c.amount) * 10_000 > u128::from(p.total_supply) * u128::from(p.max_creator_bps)
                || c.unlock_epoch < earliest
            {
                return Err("creator allocation or cliff".into());
            }
            let tag = hash32(b"DRGCLIFF/v1", &[&home, &c.unlock_epoch.to_le_bytes()]);
            if tag == [0; 32] {
                return Err("reserved cliff tag".into());
            }
            let note = DrgPool5Note {
                app_tag: tag,
                ..DrgPool5Note::standard(note_asset(asset), c.amount, c.owner_root, c.salt)
            };
            Some(LockedCreator {
                note,
                unlock_epoch: c.unlock_epoch,
            })
        } else {
            None
        };
        let alloc = creator.as_ref().map_or(0, |c| c.note.amount);
        let r = CurveReserveState {
            sol_reserve: 0,
            token_reserve: p.total_supply.checked_sub(alloc).ok_or(OVERFLOW)?,
        };
        r.product(p)?;
        schedule(p, r)?;
        let terms = [
            p.virtual_sol,
            p.virtual_tokens,
            p.total_supply,
            p.max_creator_bps,
            p.min_cliff_epochs,
            p.graduation_sol_target,
            launch_epoch,
            u64::try_from(p.min_stealth_crowd).map_err(|_| OVERFLOW)?,
        ]
        .map(u64::to_le_bytes)
        .concat();
        let cm = creator.as_ref().map_or([0; 32], |c| c.note.commitment());
        let domain = hash32(b"DRGLAUNCH/v1", &[&home, &terms, &cm]);
        Ok(Self {
            home,
            params,
            phase: Phase::Curve(r),
            creator,
            domain,
            spent: BTreeSet::new(),
            resting: None,
            opened_at: 0,
            resumed: None,
            pending: BTreeMap::new(),
            batch: 0,
            epoch: launch_epoch,
        })
    }

    pub fn launch_asset(&self) -> Asset {
        derive_drg_right_sub_asset(&self.home, 0)
    }

    pub fn reserves(&self) -> CurveReserveState {
        match &self.phase {
            Phase::Curve(r) => *r,
            Phase::Pool(f) => CurveReserveState {
                sol_reserve: f.pool.vault.quote,
                token_reserve: f.pool.vault.base_lots,
            },
        }
    }

    pub fn batch_id(&self) -> Hash {
        let r = self.reserves();
        hash32(
            b"DRGLAUNCH/BATCH/v1",
            &[
                &self.domain,
                &self.batch.to_le_bytes(),
                &r.sol_reserve.to_le_bytes(),
                &r.token_reserve.to_le_bytes(),
            ],
        )
    }

    pub fn market(&self) -> CompactMarket {
        CompactMarket {
            venue: hash32(b"DRGLAUNCH/MARKET/v1", &[&self.home]),
            money: note_asset(NATIVE),
            goods: note_asset(self.launch_asset()),
        }
    }

    pub fn pool(&self) -> Option<&AutopoieticVenue> {
        match &self.phase {
            Phase::Pool(f) => Some(&f.pool),
            Phase::Curve(_) => None,
        }
    }

    pub fn pool_key(&self) -> Option<&VenueKey> {
        match &self.phase {
            Phase::Pool(f) => Some(&f.key),
            Phase::Curve(_) => None,
        }
    }

    /// Reserve holdings and share debt at the *launch* home. The regular
    /// pool.holds(key) derives a fresh genesis home, whereas this pool
    /// opened with step_at. Rebase only the cohort debt, keeping all pots.
    pub fn pool_holds(&self) -> Option<Balances> {
        let Phase::Pool(f) = &self.phase else { return None };
        let mut balances = f.pool.holds(&f.key);
        let ordinary = f.key.home();
        for c in &f.pool.vault.cohorts {
            super::bump(&mut balances, lp_sub_asset(&ordinary, c.epoch), i128::from(c.shares));
            super::bump(&mut balances, lp_sub_asset(&self.home, c.epoch), -i128::from(c.shares));
        }
        Some(balances)
    }

    pub fn creator_commitment(&self) -> Option<Hash> {
        self.creator.as_ref().map(|c| c.note.commitment())
    }

    /// Consume the app-locked note exactly once, returning an ordinary note
    /// to the same owner. The epoch is the authenticated ledger clock.
    pub fn release_creator(&mut self, epoch: u64) -> Result<DrgPool5Note, String> {
        let c = self.creator.as_ref().ok_or("no locked grant")?;
        if self.batch == 0 || epoch < self.epoch || epoch < c.unlock_epoch {
            return Err("creator vesting cliff".into());
        }
        let note = DrgPool5Note {
            app_tag: [0; 32],
            ..c.note
        };
        self.creator = None;
        self.epoch = epoch;
        Ok(note)
    }

    pub fn build_128_tick_border(&self) -> Result<[CurveBorder; FLOW_TICKS], String> {
        if self.pool().is_some() {
            return Err("already graduated".into());
        }
        schedule(self.params, self.reserves())
    }

    /// Match the consensus lock and rederive the compact fee openings.
    /// The escrow and fee notes must be spent in this very transaction.
    pub fn settle_locked(
        &mut self,
        window: &LaunchAuctionWindow,
        batch: u64,
        slot: u64,
        epoch: u64,
        orders: &[LaunchOrder],
    ) -> Result<Settlement, String> {
        self.resolve_locked(window, batch, slot, epoch, orders, &[])
    }

    /// The outer ledger authenticates the quorum's final missing set and
    /// settlement slot. Every original member is accounted for exactly once.
    /// A timed-out reservation was frozen separately and contributes zero.
    pub fn resolve_locked(
        &mut self,
        window: &LaunchAuctionWindow,
        batch: u64,
        slot: u64,
        epoch: u64,
        orders: &[LaunchOrder],
        unopened: &[Hash],
    ) -> Result<Settlement, String> {
        let mut remaining: BTreeSet<_> = window.escrows.iter().map(|(cm, _)| *cm).collect();
        match &self.resumed {
            Some((original, retired)) if original == window => {
                remaining.remove(retired);
            }
            Some(_) => return Err("different lock after timeout".into()),
            None if !unopened.is_empty() && slot <= self.opened_at => {
                return Err("opening window still live".into());
            }
            None => {}
        }
        if window.batch_id != self.batch_id()
            || unopened.iter().any(|cm| !remaining.remove(cm))
            || orders.iter().any(|o| {
                !remaining.remove(&o.escrow_cm) || !window.escrows.contains(&(o.escrow_cm, o.passive_cow_only))
            })
            || !remaining.is_empty()
        {
            return Err("incomplete or duplicate lock disposition".into());
        }
        let mut result = self.clear_locked(batch, slot, epoch, orders, None)?;
        result.unopened = unopened.to_vec();
        Ok(result)
    }

    /// If the original resumed set cannot clear (including no feasible
    /// quote), a second authenticated deadline closes it without any spends.
    /// The venue sequence advances, invalidating the old lock. The reserved
    /// pair stays frozen for the trader at the original redemption height.
    pub fn expire_resumed(&mut self, window: &LaunchAuctionWindow, slot: u64) -> Result<Vec<Hash>, String> {
        let (old, id) = self.resumed.as_ref().ok_or("no interrupted window")?;
        if window != old || slot <= self.opened_at {
            return Err("wrong lock or premature expiry".into());
        }
        let next = self.batch.checked_add(1).ok_or(OVERFLOW)?;
        let opening = slot.checked_add(1).ok_or(OVERFLOW)?;
        let released = window
            .escrows
            .iter()
            .filter_map(|(cm, _)| (cm != id).then_some(*cm))
            .collect();
        self.resumed = None;
        self.batch = next;
        self.opened_at = opening;
        Ok(released)
    }

    // A bad opening cannot displace a genuine committed order. For an exact
    // opening with invalid funding the deterministic refusal leaves the
    // escrow and its fee unspent. No keeper supplies a discretionary skip list.
    fn clear_locked(
        &mut self,
        batch: u64,
        slot: u64,
        epoch: u64,
        orders: &[LaunchOrder],
        views: Option<&[SharedOffer; 3]>,
    ) -> Result<Settlement, String> {
        let ticks = self.build_128_tick_border()?;
        let market = self.market();
        let mut distinct = BTreeSet::new();
        let mut refused = Vec::new();
        let mut accepted = BTreeSet::new();
        let mut fees = BTreeSet::new();
        let mut money = BTreeSet::new();
        let mut goods = BTreeSet::new();
        // Reusing the same payee salt is invalid even if the amounts differ.
        // Lowest valid escrow wins a conflict, independent of arrival order.
        let mut ranked: Vec<_> = orders.iter().collect();
        ranked.sort_unstable_by_key(|o| o.escrow_cm);
        for o in ranked {
            let t = &o.terms;
            if t.escrow_note(&market).commitment() != o.escrow_cm || !distinct.insert(o.escrow_cm) {
                return Err("wrong or duplicate opening".into());
            }
            let valid = ticks
                .get(usize::from(t.witness.limit_tick))
                .is_some_and(|p| t.check_well_funded(&p.ladder(), MAX_ORDER_LOTS).is_ok());
            let fee_ok = o.passive_cow_only
                || t.witness.side == FlowSide::Sell
                || launch_fee_note(&market, t)
                    .is_ok_and(|note| note.commitment() == t.cap.fee_cm && !self.spent.contains(&t.cap.fee_cm));
            let pays_fee = !o.passive_cow_only && t.witness.side == FlowSide::Buy;
            let m = (t.cap.money_owner, t.cap.salt_out);
            let g = (t.cap.goods_owner, t.cap.salt_out);
            if !valid
                || !fee_ok
                || (pays_fee && fees.contains(&t.cap.fee_cm))
                || money.contains(&m)
                || goods.contains(&g)
                || self.spent.contains(&o.escrow_cm)
                || (batch == 0 && (o.passive_cow_only || t.witness.side != FlowSide::Buy))
            {
                refused.push(o.escrow_cm);
            } else {
                if pays_fee {
                    fees.insert(t.cap.fee_cm);
                }
                money.insert(m);
                goods.insert(g);
                accepted.insert(o.escrow_cm);
            }
        }
        let good: Vec<_> = orders
            .iter()
            .filter(|o| accepted.contains(&o.escrow_cm))
            .cloned()
            .collect();
        let mut result = self.clear_batch(batch, slot, epoch, &good, views)?;
        result.refused = refused;
        Ok(result)
    }

    /// Trusted post-admission input. Session and RSS adapters must authenticate
    /// the locked set, policy and funded fee commitments. For compact orders
    /// use settle_locked. All checks, including the LP opening, precede commit.
    pub fn apply_dark_cow_clearing(
        &mut self,
        batch: u64,
        slot: u64,
        epoch: u64,
        orders: &[LaunchOrder],
    ) -> Result<Settlement, String> {
        if self.resumed.is_some() {
            return Err("resume the original auction lock".into());
        }
        self.clear_batch(batch, slot, epoch, orders, None)
    }

    /// Supply the independently funded note from the outer ledger. Reserve it
    /// now. Only close_ceiling consumes it. One resting order per window.
    pub fn lock_ceiling(
        &mut self,
        allocation: &LaunchAuctionWindow,
        opened_at: u64,
        funded: Hash,
        t: StealthCeilingTerms,
    ) -> Result<(), String> {
        let market = self.market();
        let ladder = prices(&self.build_128_tick_border()?);
        let end = t.validate(&market, &ladder).map_err(|_| "invalid ceiling")?;
        let redeem_at = opened_at.checked_add(t.horizon_batches).ok_or(OVERFLOW)?;
        if opened_at < self.opened_at || self.resumed.is_some() {
            return Err("unavailable slot".into());
        }
        if self.batch == 0
            || self.batch != t.start_batch
            || self.resting.is_some()
            || self.spent.contains(&funded)
            || self.pending.contains_key(&funded)
            || allocation.batch_id != self.batch_id()
            || allocation.escrows.len() != 1
            || !allocation.escrows.contains(&(funded, true))
            || t.escrow_cm(&market, &ladder) != funded
        {
            return Err("unfunded, duplicate or mistimed ceiling".into());
        }
        let remaining = t.order.witness.lots * GRAINS;
        if t.order.witness.side == FlowSide::Sell {
            let locked = self.creator.as_ref().map_or(0, |c| c.note.amount);
            let float = self
                .params
                .total_supply
                .checked_sub(self.reserves().token_reserve)
                .and_then(|f| f.checked_sub(locked))
                .ok_or(OVERFLOW)?;
            let float = self
                .pending
                .values()
                .try_fold(float, |f, p| f.checked_sub(p.goods).ok_or(OVERFLOW))?;
            if remaining > float {
                return Err("ceiling exceeds circulating supply".into());
            }
        }
        self.opened_at = opened_at;
        self.resting = Some(Resting {
            redeem_at,
            escrow: funded,
            terms: t,
            ladder,
            book: vec![],
            end,
            remaining,
            money: 0,
        });
        Ok(())
    }

    /// Private reference for one authenticated book transition. There is no
    /// ordinary escrow or user payout entry for the slice. Only active orders
    /// appear in the batch outputs. The caller authenticates the active set.
    pub fn clear_with_ceiling(
        &mut self,
        window: &LaunchAuctionWindow,
        batch: u64,
        slot: u64,
        epoch: u64,
        active: &[LaunchOrder],
        views: &[SharedOffer; 3],
    ) -> Result<Settlement, String> {
        let w = self.resting.as_ref().ok_or("missing reserved escrow")?;
        if window.batch_id != self.batch_id()
            || window.escrows.len() != active.len() + 1
            || !window.escrows.contains(&(w.escrow, true))
            || active.iter().any(|a| !window.escrows.contains(&(a.escrow_cm, false)))
        {
            return Err("ceiling differs from auction lock".into());
        }
        self.clear_locked(batch, slot, epoch, active, Some(views))
    }

    /// Private backing totals, separate from the curve or graduated pool.
    pub fn ceiling_holds(&self) -> (u128, u128) {
        let (m, g) = self.resting.as_ref().map_or((0, 0), Resting::holdings);
        self.pending.values().fold((u128::from(m), u128::from(g)), |(x, y), p| {
            (x + u128::from(p.money), y + u128::from(p.goods))
        })
    }

    /// The consensus clock must attest that the current slot timed out, or
    /// the book has reached the horizon or graduated. Release the venue now.
    /// Freeze the exact accrued payout, still payable only at the fixed end.
    pub fn retire_ceiling(&mut self, clock: u64, locked: Option<&LaunchAuctionWindow>) -> Result<(), String> {
        let w = self.resting.as_ref().ok_or("no resting ceiling")?;
        let timeout = self.batch < w.end && self.pool().is_none();
        if clock < self.opened_at || (timeout && clock == self.opened_at && clock < w.redeem_at) {
            return Err("no timeout or terminal event".into());
        }
        let resume = if timeout {
            let lock = locked.ok_or("need the current locked orders")?;
            if lock.batch_id != self.batch_id() || !lock.escrows.contains(&(w.escrow, true)) {
                return Err("wrong timeout lock".into());
            }
            Some((lock.clone(), w.escrow))
        } else {
            None
        };
        if self.batch != w.terms.start_batch + w.book.len() as u64 || self.pending.contains_key(&w.escrow) {
            return Err("wrong recorded prefix".into());
        }
        let rows = w
            .book
            .iter()
            .map(BookRow::public_clear)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| "bad stored book")?;
        let m = self.market();
        let h = replay_prefix(&m, &w.ladder, &w.terms, &rows).map_err(|_| "invalid recorded prefix")?;
        if (h.money, h.goods) != w.holdings() || h.remaining_grains != w.remaining {
            return Err("wrong reserved balance".into());
        }
        self.pending.insert(
            w.escrow,
            PendingPair {
                end: w.redeem_at,
                money: h.money,
                goods: h.goods,
                notes: h.notes(&m, &w.terms),
            },
        );
        self.opened_at = clock;
        self.resumed = resume;
        self.resting = None;
        Ok(())
    }

    /// No shares or committee-supplied amounts are needed for recovery.
    pub fn redeem_retired(&mut self, escrow: Hash, clock: u64) -> Result<[Hash; 2], String> {
        let p = self.pending.get(&escrow).ok_or("no retired ceiling")?;
        if clock < p.end || self.spent.contains(&escrow) {
            return Err("early or spent ceiling".into());
        }
        let notes = p.notes;
        self.pending.remove(&escrow);
        self.spent.insert(escrow);
        Ok(notes)
    }

    /// Exactly one spend and one output pair. Rebuild both the rations and
    /// the note openings from recorded private book data before committing.
    /// The outer ledger supplies the authenticated current slot. A complete
    /// tape at the end of the last trading slot does not allow early payment.
    pub fn close_ceiling(
        &mut self,
        clock: u64,
        shares: [HorizonShare; 3],
        claimed: [Hash; 2],
    ) -> Result<[Hash; 2], String> {
        let w = self.resting.as_ref().ok_or("no reserved horizon")?;
        if self.batch != w.end || clock < w.redeem_at || self.spent.contains(&w.escrow) {
            return Err("stale horizon".into());
        }
        let m = self.market();
        let tape = w
            .book
            .iter()
            .map(BookRow::public_clear)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| "invalid book")?;
        let pins = HorizonPins {
            escrow_cm: w.escrow,
            settlement_batch: self.batch,
            tape_cm: tape_commitment(&w.escrow, &w.ladder, &tape),
        };
        verify_book_horizon(&pins, &m, &w.ladder, &w.terms, &w.book, &claimed).map_err(|_| "wrong book payout")?;
        let notes =
            settle_shared(shares, &pins, &m, &w.ladder, &w.terms, &tape).map_err(|_| "wrong RSS payout")?;
        let paid = run_stealth_ceiling(&m, &w.ladder, &w.terms, &tape).map_err(|_| "bad replay")?;
        let (money, goods) = match w.terms.order.witness.side {
            FlowSide::Sell => (w.money, w.remaining),
            FlowSide::Buy => (
                w.terms.order.cap.escrow_amount.checked_sub(w.money).ok_or(OVERFLOW)?,
                w.terms.order.witness.lots * GRAINS - w.remaining,
            ),
        };
        if notes != claimed
            || notes[0] == notes[1]
            || (money, goods, w.remaining) != (paid.money, paid.goods, paid.remaining_grains)
        {
            return Err("unbalanced horizon".into());
        }
        self.spent.insert(w.escrow);
        self.resting = None;
        Ok(notes)
    }

    fn clear_batch(
        &mut self,
        batch: u64,
        slot: u64,
        epoch: u64,
        orders: &[LaunchOrder],
        views: Option<&[SharedOffer; 3]>,
    ) -> Result<Settlement, String> {
        if batch != self.batch || epoch < self.epoch || (batch == 0 && (epoch != self.epoch || orders.is_empty()))
        {
            return Err("wrong batch or open genesis window".into());
        }
        let next_batch = batch.checked_add(1).ok_or(OVERFLOW)?;
        if slot < self.opened_at {
            return Err("nonmonotone clearing slot".into());
        }
        let next_open = slot.checked_add(1).ok_or(OVERFLOW)?;
        let market = self.market();
        let ticks = self.build_128_tick_border()?;
        let old = self.reserves();
        let locked = self.creator.as_ref().map_or(0, |c| c.note.amount);
        let float = self
            .params
            .total_supply
            .checked_sub(old.token_reserve)
            .and_then(|n| n.checked_sub(locked))
            .ok_or(OVERFLOW)?;
        let float = self
            .pending
            .values()
            .try_fold(float, |f, p| f.checked_sub(p.goods).ok_or(OVERFLOW))?;
        let (mut book, consumed, fees) = Book::admit(orders, &market, batch, float, &ticks, &self.spent)?;
        if consumed.iter().any(|cm| self.pending.contains_key(cm)) {
            return Err("reserved escrow".into());
        }
        let slice = match (&self.resting, views) {
            (None, None) => None,
            (Some(w), Some(v))
                if batch < w.end
                    && slot < w.redeem_at
                    && !consumed.contains(&w.escrow)
                    && !orders.iter().any(|o| o.passive_cow_only)
                    && SharedOffer::binds(v, w.escrow, batch, &w.terms, w.remaining) =>
            {
                let inventory = match w.terms.order.witness.side {
                    FlowSide::Sell => w.remaining,
                    FlowSide::Buy => w.terms.order.witness.lots * GRAINS - w.remaining,
                };
                orders
                    .iter()
                    .filter(|x| x.terms.witness.side == FlowSide::Sell)
                    .try_fold(float.checked_sub(inventory).ok_or(OVERFLOW)?, |n, o| {
                        n.checked_sub(o.terms.cap.escrow_amount).ok_or(OVERFLOW)
                    })?;
                w.terms
                    .slice(&w.ladder, &prices(&ticks), w.remaining)
                    .map_err(|_| "bad private retick")?
            }
            _ => return Err("ceiling missing, expired or different from RSS offer".into()),
        };
        if let Some((side, tick, lots)) = slice {
            for (i, bin) in book.bins.iter_mut().enumerate() {
                match side {
                    FlowSide::Sell if i >= usize::from(tick) => bin.passive_sell = lots,
                    FlowSide::Buy if i <= usize::from(tick) => bin.passive_buy = lots,
                    _ => {}
                }
            }
        }
        let choice = book.select(&ticks, self.params.min_stealth_crowd)?;
        let clear = choice.clear;
        if self.resting.is_some() && !(1..=MAX_PRICE).contains(&clear.price) {
            return Err("ceiling clearing outside field range".into());
        }
        let settlement = settle(orders, market, batch, choice, fees, slice)?;
        let update = if let Some(w) = &self.resting {
            let i = usize::from(clear.tick);
            let at = book.bins[i];
            let mut buys = 0u128;
            let mut sells = 0u128;
            for e in &settlement.entries {
                match e.terms.witness.side {
                    FlowSide::Buy => buys += u128::from(e.filled_grains),
                    FlowSide::Sell => sells += u128::from(e.filled_grains),
                }
            }
            let row = BookRow {
                batch,
                clear,
                active_buy_grains: buys,
                active_sell_grains: sells,
                passive_buy_lots: if i <= SPOT_TICK { at.passive_buy } else { 0 },
                passive_sell_lots: if i >= SPOT_TICK { at.passive_sell } else { 0 },
                qualifying_orders: if buys >= sells { at.buyers } else { at.sellers },
                min_crowd_orders: self.params.min_stealth_crowd,
            };
            let canonical = row.public_clear().map_err(|_| "invalid passive allocation")?;
            if (canonical.k_passive_buy, canonical.k_passive_sell, canonical.crowd_ok)
                != (choice.passive_buy, choice.passive_sell, choice.crowd_ok)
            {
                return Err("passive ration differs from book".into());
            }
            let (_, fill) = slice_fill(slice, choice);
            let remaining = w.remaining.checked_sub(fill).ok_or(OVERFLOW)?;
            let money = w
                .money
                .checked_add(fill.checked_mul(clear.price).ok_or(OVERFLOW)?)
                .ok_or(OVERFLOW)?;
            Some((row, remaining, money))
        } else {
            None
        };
        let next = old.settle(self.params, ticks[usize::from(clear.tick)], settlement.border)?;
        let phase = if next.sol_reserve >= self.params.graduation_sol_target {
            Phase::Pool(Box::new(self.graduate_to_autopoietic(next, epoch)?))
        } else {
            // A bad future quote must not strand an otherwise valid state.
            schedule(self.params, next)?;
            Phase::Curve(next)
        };
        if let (Some(w), Some((row, remaining, money))) = (&mut self.resting, update) {
            w.book.push(row);
            w.remaining = remaining;
            w.money = money;
        }
        self.spent.extend(consumed);
        self.phase = phase;
        self.epoch = epoch;
        self.batch = next_batch;
        self.opened_at = next_open;
        self.resumed = None;
        Ok(settlement)
    }

    /// One sold bin and one open bin. Integer dust above their minimum
    /// backing stays in the vault. The launch wrapper owns and permanently
    /// offsets the whole LP debt at the original issuer address.
    fn graduate_to_autopoietic(&self, r: CurveReserveState, epoch: u64) -> Result<Floor, String> {
        if self.pool().is_some()
            || r.sol_reserve < self.params.graduation_sol_target
            || r.token_reserve == 0
            || epoch >= 1 << 62
        {
            return Err("invalid graduation".into());
        }
        Floor::open(self.home, r, epoch)
    }

    /// Only trading is exposed after graduation. The caller must balance
    /// these signed movements against its shielded settlement legs.
    pub fn trade_pool(&mut self, epoch: u64, delta_lots: i64) -> Result<Balances, String> {
        let Phase::Pool(f) = &mut self.phase else {
            return Err("curve still active".into());
        };
        if epoch < self.epoch {
            return Err("past epoch".into());
        }
        let action = AutopoieticMove::TradeWithFeeSplit {
            route: Route::Ladder { delta_lots },
        };
        let step = f
            .pool
            .step_at(self.home, &f.key, epoch, &action, &[0; 4], &Seen::default())?;
        if step.after.vault.depth() != f.pool.vault.depth() || !step.after.vault.is_backed(&f.key) {
            return Err("broken LP floor".into());
        }
        f.pool = step.after;
        self.epoch = epoch;
        Ok(step.moved)
    }
}

impl Floor {
    pub(crate) fn open(home: Key, r: CurveReserveState, epoch: u64) -> Result<Self, String> {
        if r.sol_reserve == 0 || r.token_reserve == 0 || epoch >= 1 << 62 {
            return Err("invalid graduation reserves".into());
        }
        let shares = r.sol_reserve.min(r.token_reserve);
        let bid = r.sol_reserve / shares;
        let ask = r.sol_reserve.div_ceil(shares);
        let (slbc, slrn) = demo_kernel();
        let key = VenueKey {
            base: derive_drg_right_sub_asset(&home, 0),
            lot_size: 1,
            quote: NATIVE,
            reward: NATIVE,
            prices: vec![bid, ask],
            kappa_bps: 0,
            kappa_prime_bps: 0,
            dealer: None,
            compile_bps: 0,
            keeper_bps: 0,
            reserve_floor: 0,
            epoch_cap: 0,
            epoch_slots: 1,
            liquidity: DepthCurve { target: 0, per_slot: 0 },
            feeds: vec![],
            keeper: Curve {
                grace: 0,
                per_slot: 0,
                cap: 0,
            },
            kernel: KernelTerms {
                owner: [0; 32],
                sponsor: [0; 32],
                reward: 0,
                given: 2,
                weights: Default::default(),
                max_steps: 8,
                max_nodes: 64,
                number: 0,
            },
            first_kernel: kernel_digest(&slbc, &slrn),
            min_shares: 1,
            start_slot: epoch,
            number: 0,
        };
        let lp = lp_sub_asset(&home, epoch);
        if lp == key.base || lp == NATIVE {
            return Err("aliased floor right".into());
        }
        let opening = AutopoieticMove::LockShieldedLp {
            shares,
            open_at: Some(1),
        };
        let step =
            key.genesis(slbc, slrn)?
                .step_at(home, &key, epoch, &opening, &[0; 4], &Seen::default())?;
        let mut pool = step.after;
        let v = &mut pool.vault;
        if v.depth() != shares
            || net(&step.moved, lp) != -i128::from(shares)
            || net(&step.moved, key.base) != i128::from(v.base_lots)
            || net(&step.moved, NATIVE) != i128::from(v.quote)
            || v.base_lots > r.token_reserve
            || v.quote > r.sol_reserve
        {
            return Err("unfunded floor opening".into());
        }
        // The opening consumed v.base_lots and v.quote of the two real
        // reserves. Deposit the remainders without issuing another share.
        v.base_lots = r.token_reserve;
        v.quote = r.sol_reserve;
        if !v.is_backed(&key) {
            return Err("unbacked LP floor".into());
        }
        Ok(Floor { key, pool })
    }
}

/// One histogram pass plus two prefix scans. All quantities here are
/// private. A lot strictly inside its limit always gets all 256 grains.
#[derive(Clone, Copy, Default)]
struct At {
    buyers: usize,
    sellers: usize,
    buy: u64,
    sell: u64,
    passive_buy: u64,
    passive_sell: u64,
}

struct Book {
    bins: [At; FLOW_TICKS],
}

#[derive(Clone, Copy)]
struct Choice {
    crowd_ok: bool,
    clear: FlowClear,
    passive_buy: u64,
    passive_sell: u64,
}

impl Book {
    fn admit(
        orders: &[LaunchOrder],
        market: &CompactMarket,
        batch: u64,
        mut float: u64,
        ticks: &[CurveBorder; FLOW_TICKS],
        spent: &BTreeSet<Hash>,
    ) -> Result<(Self, BTreeSet<Hash>, u64), String> {
        let mut bins = [At::default(); FLOW_TICKS];
        let mut consumed = BTreeSet::new();
        let mut fees = 0u64;
        for o in orders {
            let t = &o.terms;
            let w = &t.witness;
            let i = usize::from(w.limit_tick);
            let limit = ticks.get(i).ok_or("invalid limit")?;
            t.check_well_funded(&limit.ladder(), MAX_ORDER_LOTS)
                .map_err(|e| format!("compact admission: {e:?}"))?;
            if t.escrow_note(market).commitment() != o.escrow_cm
                || !consumed.insert(o.escrow_cm)
                || spent.contains(&o.escrow_cm)
            {
                return Err("wrong or repeated launch escrow".into());
            }
            if batch == 0 && (o.passive_cow_only || w.side != FlowSide::Buy) {
                return Err("genesis is active buy only".into());
            }
            if w.side == FlowSide::Sell {
                float = float
                    .checked_sub(t.cap.escrow_amount)
                    .ok_or("more escrowed than circulating")?;
            } else if !o.passive_cow_only {
                // Separate Pool5 fee inputs, consumed even on a missed limit.
                let cm = t.cap.fee_cm;
                let due = launch_fee_note(market, t)?;
                if cm != due.commitment() || cm == [0; 32] || !consumed.insert(cm) || spent.contains(&cm) {
                    return Err("missing or duplicate clearing fee".into());
                }
                fees = fees.checked_add(due.amount).ok_or(OVERFLOW)?;
            }
            let bin = &mut bins[i];
            let slot = match (w.side, o.passive_cow_only) {
                (FlowSide::Buy, false) => {
                    bin.buyers += 1;
                    &mut bin.buy
                }
                (FlowSide::Sell, false) => {
                    bin.sellers += 1;
                    &mut bin.sell
                }
                (FlowSide::Buy, true) => &mut bin.passive_buy,
                (FlowSide::Sell, true) => &mut bin.passive_sell,
            };
            *slot = slot.checked_add(w.lots).ok_or(OVERFLOW)?;
        }
        for i in (0..FLOW_TICKS - 1).rev() {
            bins[i].buyers += bins[i + 1].buyers;
            bins[i].buy = bins[i].buy.checked_add(bins[i + 1].buy).ok_or(OVERFLOW)?;
            bins[i].passive_buy = bins[i]
                .passive_buy
                .checked_add(bins[i + 1].passive_buy)
                .ok_or(OVERFLOW)?;
        }
        for i in 1..FLOW_TICKS {
            bins[i].sellers += bins[i - 1].sellers;
            bins[i].sell = bins[i].sell.checked_add(bins[i - 1].sell).ok_or(OVERFLOW)?;
            bins[i].passive_sell = bins[i]
                .passive_sell
                .checked_add(bins[i - 1].passive_sell)
                .ok_or(OVERFLOW)?;
        }
        Ok((Self { bins }, consumed, fees))
    }

    /// First active crosses, then passive against active excess, then the
    /// curve. Among feasible candidates prefer more active pairs, more
    /// passive pairs, more fills, proximity to spot, then the lower tick.
    /// The 256-grain pro-rata constraint can leave no feasible quote.
    fn select(&self, ticks: &[CurveBorder; FLOW_TICKS], crowd: usize) -> Result<Choice, String> {
        let full = |lots: u64| u128::from(lots) * u128::from(GRAINS);
        let mut best = None;
        for (i, t) in ticks.iter().enumerate() {
            let a = self.bins[i];
            let above = self.bins.get(i + 1).map_or(0, |x| x.buy);
            let below = if i == 0 { 0 } else { self.bins[i - 1].sell };
            let ps = if a.buyers >= crowd && i >= SPOT_TICK {
                a.passive_sell
            } else {
                0
            };
            let pb = if a.sellers >= crowd && i <= SPOT_TICK {
                a.passive_buy
            } else {
                0
            };
            let max_buy = full(a.sell) + full(ps) + u128::from(t.capacity.into);
            let max_sell = full(a.buy) + full(pb) + u128::from(t.capacity.out);
            let Some(kb) = ration(above, a.buy, max_buy) else {
                continue;
            };
            let Some(ks) = ration(below, a.sell, max_sell) else {
                continue;
            };
            // Lower the overfilled side's marginal share when a passive
            // division remainder cannot cross the border. At most 512
            // unit decreases. Each step keeps all strictly better limits.
            let (mut kb, mut ks) = (kb, ks);
            let kp =
                |excess: u128, lots: u64| excess.checked_div(u128::from(lots)).unwrap_or(0).min(GRAINS.into());
            let Some((buys, sells, kps, kpb, bought, sold)) = (loop {
                let buys = full(above) + u128::from(a.buy - above) * kb;
                let sells = full(below) + u128::from(a.sell - below) * ks;
                let kps = kp(buys.saturating_sub(sells), ps);
                let kpb = kp(sells.saturating_sub(buys), pb);
                let bought = buys + u128::from(pb) * kpb;
                let sold = sells + u128::from(ps) * kps;
                if bought > sold + u128::from(t.capacity.into) {
                    if kb == 0 || a.buy == above {
                        break None;
                    }
                    kb -= 1;
                } else if sold > bought + u128::from(t.capacity.out) {
                    if ks == 0 || a.sell == below {
                        break None;
                    }
                    ks -= 1;
                } else {
                    break Some((buys, sells, kps, kpb, bought, sold));
                }
            }) else {
                continue;
            };
            let rank = (
                buys.min(sells),
                bought.min(sold),
                bought + sold,
                std::cmp::Reverse(i.abs_diff(SPOT_TICK)),
            );
            if best.as_ref().is_none_or(|(old, _)| rank > *old) {
                let tick = u8::try_from(i).map_err(|_| OVERFLOW)?;
                let clear = FlowClear::new(&t.ladder(), tick, word(kb)?, word(ks)?).ok_or("invalid clearing")?;
                best = Some((
                    rank,
                    Choice {
                        clear,
                        crowd_ok: if buys >= sells {
                            a.buyers >= crowd
                        } else {
                            a.sellers >= crowd
                        },
                        passive_buy: word(kpb)?,
                        passive_sell: word(kps)?,
                    },
                ));
            }
        }
        best.map(|(_, c)| c)
            .ok_or_else(|| "no exact compact grain clearing".into())
    }
}

fn ration(past: u64, eligible: u64, available: u128) -> Option<u128> {
    let all = u128::from(GRAINS);
    let left = available.checked_sub(u128::from(past) * all)?;
    Some(left.checked_div(u128::from(eligible - past)).unwrap_or(all).min(all))
}

fn slice_fill(slice: Option<Slice>, c: Choice) -> (FlowSide, u64) {
    let i = usize::from(c.clear.tick);
    match slice {
        Some((FlowSide::Buy, t, n)) if t >= c.clear.tick && i <= SPOT_TICK => (FlowSide::Buy, n * c.passive_buy),
        Some((FlowSide::Sell, t, n)) if t <= c.clear.tick && i >= SPOT_TICK => {
            (FlowSide::Sell, n * c.passive_sell)
        }
        _ => (FlowSide::Sell, 0),
    }
}

fn settle(
    orders: &[LaunchOrder],
    market: CompactMarket,
    batch: u64,
    choice: Choice,
    fees: u64,
    slice: Option<Slice>,
) -> Result<Settlement, String> {
    let clear = choice.clear;
    let mut entries = Vec::with_capacity(orders.len());
    let (mut bought, mut sold, mut passive_buy, mut passive_sell) = (0u128, 0u128, 0u128, 0u128);
    let (mut cash_in, mut cash_out, mut tokens_in, mut tokens_out) = (0u128, 0u128, 0u128, 0u128);
    let mut outputs = BTreeSet::new();
    for o in orders {
        let t = &o.terms;
        // Below-limit buys need only fund their own limit. Use the compact
        // zero-fill refund branch for inactive orders on the projected
        // ladder. Launch batches charge no spoiler fee.
        let inactive = match t.witness.side {
            FlowSide::Buy => {
                t.witness.limit_tick < clear.tick || (o.passive_cow_only && usize::from(clear.tick) > SPOT_TICK)
            }
            FlowSide::Sell => {
                t.witness.limit_tick > clear.tick || (o.passive_cow_only && usize::from(clear.tick) < SPOT_TICK)
            }
        };
        let status = if inactive {
            OrderStatus::Malformed
        } else {
            OrderStatus::Active
        };
        // Passive orders are all marginal at the *same* money price. Set
        // the comparison index to their own limit after checking eligibility.
        let projection = if o.passive_cow_only {
            FlowClear {
                tick: t.witness.limit_tick,
                k_buy: choice.passive_buy,
                k_sell: choice.passive_sell,
                ..clear
            }
        } else {
            clear
        };
        let (fill, money, goods) = t
            .compute_settlement(&projection, status)
            .map_err(|e| format!("payout: {e:?}"))?;
        let out_money_cm = t.money_note(&market, money).commitment();
        let out_goods_cm = t.goods_note(&market, goods).commitment();
        if !outputs.insert(out_money_cm) || !outputs.insert(out_goods_cm) {
            return Err("reused payout commitment".into());
        }
        let escrow = u128::from(t.cap.escrow_amount);
        match t.witness.side {
            FlowSide::Buy => {
                bought = bought.checked_add(fill.into()).ok_or(OVERFLOW)?;
                cash_in = cash_in.checked_add(escrow).ok_or(OVERFLOW)?;
                if o.passive_cow_only {
                    passive_buy = passive_buy.checked_add(fill.into()).ok_or(OVERFLOW)?;
                }
            }
            FlowSide::Sell => {
                sold = sold.checked_add(fill.into()).ok_or(OVERFLOW)?;
                tokens_in = tokens_in.checked_add(escrow).ok_or(OVERFLOW)?;
                if o.passive_cow_only {
                    passive_sell = passive_sell.checked_add(fill.into()).ok_or(OVERFLOW)?;
                }
            }
        }
        cash_out = cash_out.checked_add(money.into()).ok_or(OVERFLOW)?;
        tokens_out = tokens_out.checked_add(goods.into()).ok_or(OVERFLOW)?;
        entries.push(CompactDarkBatchEntry {
            terms: t.clone(),
            status,
            filled_grains: fill,
            out_money_amount: money,
            out_goods_amount: goods,
            escrow_cm: o.escrow_cm,
            out_money_cm,
            out_goods_cm,
            fee_deposit: 0,
            fee_charged: 0,
            fee_refund: 0,
        });
    }
    // Delta of the reserved account only. The normal entries and their note
    // commitments are already complete. Include this delta in both asset sums.
    let (side, fill) = slice_fill(slice, choice);
    let n = u128::from(fill);
    let cost = n * u128::from(clear.price);
    match side {
        FlowSide::Sell => {
            sold += n;
            passive_sell += n;
            tokens_in += n;
            cash_out += cost;
        }
        FlowSide::Buy => {
            bought += n;
            passive_buy += n;
            tokens_out += n;
            cash_in += cost;
        }
    }
    let border = BatchBorder {
        into: word(bought.saturating_sub(sold))?,
        out: word(sold.saturating_sub(bought))?,
    };
    let cost = |n: u64| u128::from(n) * u128::from(clear.price);
    let active_buy = bought - passive_buy;
    let active_sell = sold - passive_sell;
    if passive_sell > active_buy.saturating_sub(active_sell)
        || passive_buy > active_sell.saturating_sub(active_buy)
        || cash_out.checked_add(cost(border.into)).ok_or(OVERFLOW)?
            != cash_in.checked_add(cost(border.out)).ok_or(OVERFLOW)?
        || tokens_out.checked_add(border.out.into()).ok_or(OVERFLOW)?
            != tokens_in.checked_add(border.into.into()).ok_or(OVERFLOW)?
    {
        return Err("compact batch conservation".into());
    }
    Ok(Settlement {
        refused: Vec::new(),
        unopened: Vec::new(),
        batch,
        pre_spot_tick: 64,
        post_spot_tick: 64,
        crowd_ok: choice.crowd_ok,
        k_passive_buy: choice.passive_buy,
        k_passive_sell: choice.passive_sell,
        clearing_fees_collected: fees,
        clear,
        border,
        entries,
    })
}

#[cfg(test)]
mod tests {
    use super::super::compact_dark_order::{KeeperMintCap, OrderWitness};
    use super::super::flow_curve::FlowSide::{Buy, Sell};
    use super::*;

    const HOME: Key = [7; 50];

    fn params() -> ConfidentialCurveParams {
        ConfidentialCurveParams {
            virtual_sol: 128_000_000,
            virtual_tokens: 1_000_000,
            total_supply: 1_000_000,
            max_creator_bps: 1000,
            min_cliff_epochs: 3,
            graduation_sol_target: u64::MAX,
            min_stealth_crowd: 2,
        }
    }

    fn venue() -> ConfidentialLaunchVenue {
        ConfidentialLaunchVenue::init_fair_launch(HOME, params(), 10, None).unwrap()
    }

    fn order(v: &ConfidentialLaunchVenue, side: FlowSide, tick: u8, lots: u64, id: u8) -> LaunchOrder {
        let ladder = v.build_128_tick_border().unwrap()[usize::from(tick)].ladder();
        let collateral = ladder.collateral(side, tick).unwrap();
        let mut terms = OrderTerms {
            witness: OrderWitness {
                side,
                limit_tick: tick,
                flags: 0,
                lots,
                blinding: [id; 32],
            },
            cap: KeeperMintCap {
                collateral_per_lot: collateral,
                escrow_amount: lots.checked_mul(collateral).unwrap(),
                fee_cm: [id; 32],
                money_owner: [13; 32],
                goods_owner: [14; 32],
                salt_out: [id; 24],
                escrow_owner: [15; 32],
                salt_in: [id; 24],
            },
        };
        if side == Buy {
            terms.cap.fee_cm = launch_fee_note(&v.market(), &terms).unwrap().commitment();
        }
        LaunchOrder {
            escrow_cm: terms.escrow_note(&v.market()).commitment(),
            terms,
            passive_cow_only: false,
        }
    }

    fn launch(v: &mut ConfidentialLaunchVenue, lots: u64) -> Settlement {
        let o = order(v, Buy, 127, lots, 1);
        v.apply_dark_cow_clearing(0, 0, 10, &[o]).unwrap()
    }

    #[test]
    fn supply_is_partitioned_and_creator_grant_cannot_move_early_or_twice() {
        let grant = |amount, unlock_epoch| {
            Some(CreatorAllocation {
                amount,
                unlock_epoch,
                owner_root: [9; 32],
                salt: [7; 24],
            })
        };
        let init = |p, grant| ConfidentialLaunchVenue::init_fair_launch(HOME, p, 10, grant);
        assert!(init(params(), grant(100_001, 13)).is_err());
        assert!(init(params(), grant(100_000, 12)).is_err());
        assert!(
            init(
                ConfidentialCurveParams {
                    max_creator_bps: 1001,
                    ..params()
                },
                None
            )
            .is_err()
        );
        assert!(
            init(
                ConfidentialCurveParams {
                    min_cliff_epochs: 0,
                    ..params()
                },
                None
            )
            .is_err()
        );
        assert!(ConfidentialLaunchVenue::init_fair_launch(HOME, params(), u64::MAX, None).is_err());
        assert_eq!(venue().reserves().token_reserve, params().total_supply);
        let mut v = init(params(), grant(100_000, 13)).unwrap();
        assert_eq!(v.launch_asset(), derive_drg_right_sub_asset(&HOME, 0));
        assert_eq!(v.market().goods, note_asset(v.launch_asset()));
        assert_eq!(v.reserves().token_reserve, 900_000);
        let cm = v.creator_commitment().unwrap();
        let trade = launch(&mut v, 1);
        let over = order(&v, Sell, 0, 2, 2);
        assert!(v.apply_dark_cow_clearing(1, 1, 12, &[over]).is_err());
        assert!(v.release_creator(12).is_err());
        assert_eq!(v.creator_commitment(), Some(cm));
        let note = v.release_creator(13).unwrap();
        assert_eq!(
            note,
            DrgPool5Note::standard(v.market().goods, 100_000, [9; 32], [7; 24])
        );
        assert_ne!(cm, note.commitment());
        assert_eq!(
            v.reserves().token_reserve + note.amount + trade.entries[0].out_goods_amount,
            params().total_supply
        );
        assert!(v.release_creator(13).is_err());
    }

    #[test]
    fn genesis_lock_permutation_and_failure_atomicity() {
        let mut a = venue();
        let mut b = venue();
        let mut orders = vec![
            order(&a, Buy, 127, 10, 1),
            order(&a, Buy, 100, 5, 2),
            order(&a, Buy, 64, 2, 3),
        ];
        let locked: Vec<_> = orders.iter().map(|o| (o.escrow_cm, false)).collect();
        let window = LaunchAuctionWindow::lock(a.batch_id(), &locked).unwrap();
        let before = a.batch_id();
        assert!(a.settle_locked(&window, 0, 0, 10, &orders[..2]).is_err());
        assert!(a.settle_locked(&window, 0, 0, 11, &orders).is_err());
        assert!(
            a.apply_dark_cow_clearing(0, 0, 10, &[orders[0].clone(), orders[0].clone()])
                .is_err()
        );
        let mut bad = orders[0].clone();
        bad.terms.witness.lots -= 1;
        assert!(a.apply_dark_cow_clearing(0, 0, 10, &[bad]).is_err());
        let mut bad_fee = orders[0].clone();
        bad_fee.terms.cap.fee_cm = [9; 32];
        bad_fee.escrow_cm = bad_fee.terms.escrow_note(&a.market()).commitment();
        assert!(a.apply_dark_cow_clearing(0, 0, 10, &[bad_fee]).is_err());
        assert_eq!(a.batch_id(), before);
        let x = a.settle_locked(&window, 0, 0, 10, &orders).unwrap();
        orders.reverse();
        let y = b.settle_locked(&window, 0, 0, 10, &orders).unwrap();
        assert_eq!(x.clear, y.clear);
        assert_eq!(x.clear.tick, 65);
        assert_eq!(
            x.entries.iter().collect::<Vec<_>>(),
            y.entries.iter().rev().collect::<Vec<_>>()
        );
        assert_eq!(x.entries[2].out_money_amount, x.entries[2].terms.cap.escrow_amount);
        assert_eq!(x.entries[2].out_goods_amount, 0);
        assert_eq!(x.clearing_fees_collected, 17 * 5000);
        for e in &x.entries[..2] {
            assert_eq!(e.filled_grains, e.terms.witness.lots * GRAINS);
            assert_eq!(
                e.terms.cap.escrow_amount - e.out_money_amount,
                e.filled_grains * x.clear.price
            );
            assert_eq!(
                e.out_goods_cm,
                e.terms.goods_note(&a.market(), e.filled_grains).commitment()
            );
        }
        assert_eq!(a.reserves(), b.reserves());
        assert_eq!(a.market(), b.market());
        assert_ne!(a.batch_id(), before);
        assert!(a.apply_dark_cow_clearing(1, 1, 11, &orders).is_err());
    }

    #[test]
    fn whale_vs_retail_half_million_cross_is_invisible_to_reserve_observer() {
        // Fixture denomination $200/SOL. 2,500 SOL on each side.
        let trillion = 1_000_000_000_000;
        let p = ConfidentialCurveParams {
            virtual_sol: 1994 * trillion,
            virtual_tokens: trillion,
            total_supply: trillion,
            ..params()
        };
        let mut v = ConfidentialLaunchVenue::init_fair_launch(HOME, p, 10, None).unwrap();
        let lots = 9_765_625;
        launch(&mut v, lots);
        let before = v.reserves();
        let ladder = v.build_128_tick_border().unwrap();
        let mut orders = vec![order(&v, Sell, 0, lots, 2)];
        orders.extend((3..8).map(|i| order(&v, Buy, 127, lots / 5, i)));
        let x = v.apply_dark_cow_clearing(1, 1, 10, &orders).unwrap();
        assert_eq!(x.clear.price, 1000);
        assert_eq!(x.entries[0].out_money_amount, 2_500_000_000_000);
        assert_eq!(
            x.entries.iter().skip(1).map(|e| e.out_goods_amount).sum::<u64>(),
            lots * GRAINS
        );
        assert_eq!(x.border, BatchBorder::default());
        assert_eq!(v.reserves(), before);
        assert_eq!(v.build_128_tick_border().unwrap(), ladder);
        assert_eq!(x.slots().count(), orders.len());
    }

    #[test]
    fn only_residual_moves_and_a_round_trip_never_extracts_cash() {
        let mut v = venue();
        launch(&mut v, 10);
        let start = v.reserves();
        let orders = [order(&v, Buy, 127, 6, 2), order(&v, Sell, 0, 4, 3)];
        let r = v.apply_dark_cow_clearing(1, 1, 10, &orders).unwrap();
        assert_eq!(r.border, BatchBorder { into: 512, out: 0 });
        let mid = v.reserves();
        assert_eq!(mid.sol_reserve, start.sol_reserve + 512 * r.clear.price);
        assert_eq!(mid.token_reserve + 512, start.token_reserve);
        assert!(mid.product(params()).unwrap() >= start.product(params()).unwrap());
        let back = order(&v, Sell, 0, 2, 4);
        let out = v.apply_dark_cow_clearing(2, 2, 11, &[back]).unwrap();
        assert_eq!(out.border, BatchBorder { into: 0, out: 512 });
        assert_eq!(v.reserves().token_reserve, start.token_reserve);
        assert!(v.reserves().sol_reserve >= start.sol_reserve);
        assert!(v.reserves().product(params()).unwrap() >= mid.product(params()).unwrap());
    }

    #[test]
    fn passive_slices_need_a_crowd_and_only_take_excess() {
        let mut v = venue();
        launch(&mut v, 500);
        let before = v.reserves();
        let passive = |v: &ConfidentialLaunchVenue, id| LaunchOrder {
            passive_cow_only: true,
            ..order(v, Sell, 0, 300, id)
        };
        let quiet = [passive(&v, 2)];
        let q = v.apply_dark_cow_clearing(1, 1, 10, &quiet).unwrap();
        assert_eq!((q.k_passive_sell, q.entries[0].filled_grains), (0, 0));
        assert_eq!(v.reserves(), before);
        let probe = [passive(&v, 3), order(&v, Buy, 64, 1, 4)];
        let p = v.apply_dark_cow_clearing(2, 2, 10, &probe).unwrap();
        assert!(!p.crowd_ok);
        assert_eq!((p.k_passive_sell, p.clearing_fees_collected), (0, 5000));
        let orders = [
            passive(&v, 5),
            order(&v, Buy, 127, 50, 6),
            order(&v, Buy, 127, 50, 7),
            order(&v, Sell, 0, 25, 8),
        ];
        let z = v.apply_dark_cow_clearing(3, 3, 10, &orders).unwrap();
        assert!(z.crowd_ok);
        assert_eq!(z.k_passive_sell, 64);
        assert_eq!(z.entries[0].filled_grains, 75 * GRAINS);
        assert_eq!(z.entries[3].filled_grains, 25 * GRAINS);
        assert_eq!(z.border, BatchBorder::default());
    }

    #[test]
    fn re_ration_at_spot_instead_of_losing_the_entire_cross() {
        // Reserve the 300 passive lots, keeping the effective price exactly integral.
        let p = ConfidentialCurveParams {
            virtual_sol: 128_000_000,
            virtual_tokens: 1_100_000,
            ..params()
        };
        let mut v = ConfidentialLaunchVenue::init_fair_launch(
            HOME,
            p,
            10,
            Some(CreatorAllocation {
                amount: 100_000,
                unlock_epoch: 13,
                owner_root: [4; 32],
                salt: [5; 24],
            }),
        )
        .unwrap();
        let miss = order(&v, Buy, 0, 1, 1);
        v.apply_dark_cow_clearing(0, 0, 10, &[miss]).unwrap();
        v.release_creator(13).unwrap();
        let before = v.reserves();
        let orders = [
            order(&v, Buy, 64, 50, 2),
            order(&v, Buy, 64, 50, 3),
            LaunchOrder {
                passive_cow_only: true,
                ..order(&v, Sell, 64, 300, 4)
            },
        ];
        let s = v.apply_dark_cow_clearing(1, 1, 13, &orders).unwrap();
        assert_eq!((s.clear.tick, s.clear.k_buy, s.k_passive_sell), (64, 255, 85));
        assert_eq!(s.entries[2].filled_grains, 25_500);
        assert_eq!(v.reserves(), before);
    }

    #[test]
    fn lean_border_schedule_kat_and_every_tick_extreme() {
        let p = ConfidentialCurveParams {
            virtual_sol: 600_000,
            virtual_tokens: 1000,
            total_supply: 10_000,
            ..params()
        };
        let r = CurveReserveState {
            sol_reserve: 40_000,
            token_reserve: 9000,
        };
        let ticks = schedule(p, r).unwrap();
        let mut kat = [0u128; 3];
        for (i, t) in ticks.iter().enumerate() {
            if i > 0 {
                assert!(ticks[i - 1].price <= t.price);
            }
            let d = t.capacity;
            for (k, n) in kat.iter_mut().zip([t.price, d.into, d.out]) {
                *k += (i as u128 + 1) * u128::from(n);
            }
            // Bid capacity quotes curve solvency. Apply the circulating-supply
            // cap separately, as the admitted order set does.
            let used = BatchBorder {
                into: d.into,
                out: d.out.min(1000),
            };
            assert!(r.settle(p, *t, used).unwrap().product(p).unwrap() >= r.product(p).unwrap());
        }
        assert_eq!(kat, [968831, 30458969, 2687259]);
        assert_eq!(ticks[63].capacity.out, 158);
        assert_eq!(ticks[64].capacity, BatchBorder::default());
        assert_eq!(ticks[65].capacity.into, 153);
        let under = CurveBorder {
            price: 64,
            capacity: BatchBorder { into: 1, out: 0 },
        };
        assert!(r.settle(p, under, under.capacity).is_err());
        let huge = CurveReserveState {
            sol_reserve: u64::MAX,
            token_reserve: u64::MAX,
        };
        assert!(huge.product(p).is_err());
    }

    #[test]
    fn atomic_graduation_locks_real_reserves_once_and_keeps_trading() {
        let p = ConfidentialCurveParams {
            graduation_sol_target: 16_640,
            ..params()
        };
        let mut v = ConfidentialLaunchVenue::init_fair_launch(HOME, p, 10, None).unwrap();
        let pre = v.reserves();
        assert!(v.graduate_to_autopoietic(pre, 10).is_err());
        let z = launch(&mut v, 1);
        let post = v.reserves();
        assert_eq!(post.sol_reserve, p.graduation_sol_target);
        assert_eq!(post.token_reserve + z.entries[0].out_goods_amount, pre.token_reserve);
        let vault = &v.pool().unwrap().vault;
        assert_eq!((vault.quote, vault.base_lots), (post.sol_reserve, post.token_reserve));
        assert!(vault.is_backed(v.pool_key().unwrap()));
        let depth = vault.depth();
        assert_eq!(depth, post.sol_reserve.min(post.token_reserve));
        let holdings = v.pool_holds().unwrap();
        assert_eq!(net(&holdings, lp_sub_asset(&HOME, 10)), -i128::from(depth));
        assert_eq!(net(&holdings, v.launch_asset()), i128::from(post.token_reserve));
        assert_eq!(net(&holdings, NATIVE), i128::from(post.sol_reserve));
        assert!(v.apply_dark_cow_clearing(1, 1, 10, &[]).is_err());
        assert!(v.build_128_tick_border().is_err());
        let flow = v.trade_pool(11, 1).unwrap();
        assert_eq!(net(&flow, v.launch_asset()), -1);
        assert_eq!(v.pool().unwrap().vault.depth(), depth);
    }
    #[test]
    fn sealed_genesis_binds_lock_shares_and_fee_before_settling() {
        let mut v = venue();
        let market = v.market();
        let batch = v.batch_id();
        let terms = order(&v, Buy, 127, 2, 1).terms;
        let fee = launch_fee_note(&market, &terms).unwrap();
        assert_eq!(terms.cap.fee_cm, fee.commitment());
        let (pk, seats) = compact::keygen_threshold_kem(compact::CompactProfile::K4, 10, 3, 4, &[22; 32]).unwrap();
        let (shamir_shares, share_root) =
            compact::deal_shamir_q1(&terms.witness, 3, 4, &batch, &[33; 32]).unwrap();
        let payload = compact::CompactOrderPayload {
            witness: terms.witness.clone(),
            share_root,
            keeper_cap: Some(terms.cap.clone()),
        };
        let intent_cm = terms.intent_commitment(&market);
        let escrow_cm = terms.escrow_note(&market).commitment();
        let envelope = compact::seal_compact_dark_order(&pk, &batch, &intent_cm, &payload, &[44; 32]).unwrap();
        let window = LaunchAuctionWindow::lock(batch, &[(escrow_cm, false)]).unwrap();
        let masks = compact::deal_zero_sum_smudge(&pk.digest(), 3, 4, &batch, &intent_cm, 0, &envelope, &[55; 32])
            .unwrap();
        let partials: Vec<_> = seats
            .iter()
            .zip(&masks)
            .take(3)
            .map(|(s, m)| compact::partial_decrypt_envelope(s, &envelope, Some(m)).unwrap())
            .collect();
        let mut submitted = compact::SubmittedCompactOrder {
            intent_cm,
            escrow_cm,
            fee_deposit: fee.amount - 1,
            envelope,
            fallback_terms: terms,
            shamir_shares,
        };
        assert!(window.open_sealed(&market, &pk, &submitted, &partials).is_err());
        submitted.fee_deposit = fee.amount;
        assert!(window.open_sealed(&market, &pk, &submitted, &partials[..2]).is_err());
        let opened = window.open_sealed(&market, &pk, &submitted, &partials).unwrap();
        submitted.shamir_shares.pop();
        assert!(window.open_sealed(&market, &pk, &submitted, &partials).is_err());
        let s = v.settle_locked(&window, 0, 0, 10, &[opened]).unwrap();
        assert_eq!(s.entries[0].filled_grains, 512);
        assert_eq!(s.clearing_fees_collected, fee.amount);
    }
}

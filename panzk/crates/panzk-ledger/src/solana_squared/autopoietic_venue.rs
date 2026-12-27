// SPDX-License-Identifier: AGPL-3.0-or-later
//! A venue without a key that people own shares of, and that pays for what it depends on (Lean `PanZk.Zkvm.AutopoieticVenue`).
//!
//! The account's key is its [`VenueKey`] and its commitment is of an [`AutopoieticVenue`]: a [`ShieldedLpVault`] and an [`AutopoieticGauge`].
//!
//! **Shares.** A share is a depth of one lot in every bin of the ladder, and its part of the dealer's book where there is one. Whoever locks reserves
//! ([`AutopoieticMove::LockShieldedLp`]) gets shares as units of a `DRGRIGHT/v1` sub-asset of the venue ([`lp_sub_asset`]), which a shielded account holds like any
//! other asset. The venue keeps two running sums, of the fees and of the patronage that each share earned, with 62 bits after the point. A trade moves the
//! reserves and the sums, and no note.
//!
//! * The shares of each epoch are an asset of their own ([`Cohort`]), which says from where on they earn. Whoever joins a cohort after it began pays in what its
//!   shares have earned, so all its shares are alike.
//! * Shares are redeemed in a later epoch than their own, so nobody joins, trades and leaves in one transaction.
//! * What is paid out is rounded down and what is paid in is rounded up. Shares are redeemed in kind: a part of every reserve, the dealer's claims among them.
//!
//! **The gauge** measures four things that the venue depends on ([`DependencyKind`]) and quotes a reward by how much of each is missing: depth, by a stream to the
//! shares; news of other chains, by the staleness that it takes away; a cheaper circuit, out of a part of the fees ([`KernelContract`]); and batches that come in time, out
//! of another. What leaves the endowment in an epoch is within [`VenueKey::epoch_cap`], and [`VenueKey::reserve_floor`] stays.
//!
//! **Who is paid.** The leg says what the venue gives. Who gets it is said by the other legs of the transaction. Only a cheaper circuit names its finder, and its prize goes
//! nowhere else. Evidence of a chain names nobody, so whoever sees it can bring it first: send it sealed.
//!
//! **What is public**: how many shares are locked and redeemed, of which epoch, and when. Whose they are is what a shielded note hides.

use std::collections::BTreeSet;

use super::bounty::{KernelContract, KernelMove, KernelPayout, KernelTerms, Paid, pays_finder};
use super::bounty_hunter::Weights;
use super::fission::Ask;
use super::market_evidence::{Seen, Shown};
use super::market_rule::{Bits, Block, Feed, Path, Read, Rule, Stat, Window};
use super::scoring_dealer::{
    FEE_BPS_DENOM, Q62_BITS, Q62_ONE, ScoringDealerFill, ScoringDealerState, derive_drg_right_sub_asset, dispersion_fee, hull_lmsr_value, read_dealer_fill, subsidy_of, write_dealer_fill,
};
use super::step::{Root, home_of, short, wide};
use super::{Asset, Balances, Digest, Key, LegStatement, NATIVE, bump, net};
use crate::bushel_host::digest50;

/// Bins of a ladder, feeds, and cohorts with shares at most.
pub const MAX_BINS: usize = 512;
pub const MAX_FEEDS: usize = 8;
pub const MAX_COHORTS: usize = 1024;
const MAX_LEGS: usize = 32;
const MAX_STATES: usize = 512;
/// Marks the kinds of shares among the sub-assets of an account (Lean `lpKind`).
const LP_KIND: u64 = 1 << 62;

const MUCH: &str = "an amount past what a word holds";

/// The kind of the shares of `epoch`.
pub const fn lp_kind(epoch: u64) -> u64 {
    LP_KIND.wrapping_add(epoch)
}

/// The asset that the shares of `epoch` are, of the venue at `home` (Lean `lpSubAsset`).
pub fn lp_sub_asset(home: &Key, epoch: u64) -> Asset {
    derive_drg_right_sub_asset(home, lp_kind(epoch))
}

// --- Rounding ---

/// `a * b / c`, rounded down.
fn part(a: u64, b: u64, c: u64) -> Result<u64, String> {
    (u128::from(a) * u128::from(b)).checked_div(c.into()).and_then(|q| q.try_into().ok()).ok_or_else(|| MUCH.into())
}

/// `a * b / c`, rounded up (Lean `up`).
fn part_up(a: u64, b: u64, c: u64) -> Result<u64, String> {
    if c == 0 {
        return Err(MUCH.into());
    }
    (u128::from(a) * u128::from(b)).div_ceil(c.into()).try_into().map_err(|_| MUCH.into())
}

/// `n` shares times what a sum grew by since `start`: the whole part, and whether there is more.
fn grown(cum: u128, start: u128, n: u64) -> Result<(u64, bool), String> {
    let (d, n) = (cum.saturating_sub(start), u128::from(n));
    let low = n * (d & u128::from(Q62_ONE - 1));
    let whole = n.checked_mul(d >> Q62_BITS).and_then(|h| h.checked_add(low >> Q62_BITS)).and_then(|w| w.try_into().ok()).ok_or(MUCH)?;
    Ok((whole, low & u128::from(Q62_ONE - 1) != 0))
}

/// What `n` shares that earn from `start` on have of a sum (Lean `earned`).
pub fn earned(cum: u128, start: u128, n: u64) -> Result<u64, String> {
    grown(cum, start, n).map(|g| g.0)
}

/// What of a sum a newcomer pays in, so that its shares are as those that are there (Lean `buyIn`).
pub fn buy_in(cum: u128, start: u128, n: u64) -> Result<u64, String> {
    let (whole, more) = grown(cum, start, n)?;
    whole.checked_add(more.into()).ok_or_else(|| MUCH.into())
}

/// The step of a sum by which `depth` shares have `n` between them (Lean `perShare`).
fn per_share(n: u64, depth: u64) -> u128 {
    (u128::from(n) << Q62_BITS).checked_div(depth.into()).unwrap_or(0)
}

fn add(a: u64, b: u64) -> Result<u64, String> {
    a.checked_add(b).ok_or_else(|| MUCH.into())
}

fn sub(a: u64, b: u64) -> Result<u64, String> {
    a.checked_sub(b).ok_or_else(|| "more than there is".into())
}

fn word(n: u128) -> Result<u64, String> {
    n.try_into().map_err(|_| MUCH.into())
}

// --- What is missing, and what it is worth ---

/// Nothing up to `grace`, then `per_slot` for each slot, and `cap` at most.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Curve {
    pub grace: u64,
    pub per_slot: u64,
    pub cap: u64,
}

impl Curve {
    pub fn quote(&self, slots: u64) -> u64 {
        self.per_slot.saturating_mul(slots.saturating_sub(self.grace)).min(self.cap)
    }
}

/// What the shares earn a slot, by how much of the depth `target` is missing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepthCurve {
    pub target: u64,
    pub per_slot: u64,
}

impl DepthCurve {
    pub fn quote(&self, depth: u64) -> u64 {
        // No more than `per_slot`.
        part(self.per_slot, self.target.saturating_sub(depth), self.target).unwrap_or(0)
    }
}

/// A chain that the venue wants news of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WatchedFeed {
    pub feed: Feed,
    pub curve: Curve,
    /// How many slots of the ledger a block of the chain is worth.
    pub slots_per_block: u64,
    /// The block that counts as known when the venue is made.
    pub from_block: u64,
}

impl WatchedFeed {
    /// What news of `blocks` blocks earns where the last is `stale` slots old: the quote that it takes away. At a fixed slot these differences telescope (Lean `relay_in_parts`).
    pub fn pay(&self, stale: u64, blocks: u64) -> u64 {
        self.curve.quote(stale) - self.curve.quote(stale.saturating_sub(blocks.saturating_mul(self.slots_per_block)))
    }
}

/// What the venue depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DependencyKind {
    /// Depth in the pool. The quote is for a slot, for all shares together.
    ShieldedLiquidity,
    /// News of the feed with this number. The quote is for all of it.
    FinalityRelayer { feed: usize },
    /// A lighter circuit. The quote is for a unit of weight.
    CircuitSupercompile,
    /// A batch. The quote is before what the batch's own fee bounds it to.
    BatchKeeper,
}

// --- What a venue is, for good ---

/// The scoring dealer beside the ladder. Its depth grows and shrinks with the shares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DealerSleeve {
    /// The asset of each leg's claims.
    pub claims: Vec<Asset>,
    /// What each state pays the legs.
    pub states: Vec<Vec<u64>>,
    /// The first depth `b`, for each share.
    pub b_per_share: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VenueKey {
    /// What the ladder sells, by the lot.
    pub base: Asset,
    pub lot_size: u64,
    /// What it is paid in. Fees and the pots made of them are in it.
    pub quote: Asset,
    /// The endowment is in it. It may be one of the two.
    pub reward: Asset,
    /// The price of a lot in each bin, none lower than the one before.
    pub prices: Vec<u64>,
    pub kappa_bps: u64,
    pub kappa_prime_bps: u64,
    pub dealer: Option<DealerSleeve>,
    /// Of ten thousand parts of a fee, those for a cheaper circuit and those for batches in time. The rest is the shares'.
    pub compile_bps: u64,
    pub keeper_bps: u64,
    /// Of the endowment, what stays, and what may leave in an epoch.
    pub reserve_floor: u64,
    pub epoch_cap: u64,
    pub epoch_slots: u64,
    pub liquidity: DepthCurve,
    pub feeds: Vec<WatchedFeed>,
    pub keeper: Curve,
    /// What improvements of the venue's circuit are asked and paid, in the quote asset. Its owner and its sponsor have no say here: there is no principal, and no refund.
    pub kernel: KernelTerms,
    /// [`kernel_digest`] of the first circuit.
    pub first_kernel: Digest,
    /// The fewest shares that are locked at once.
    pub min_shares: u64,
    pub start_slot: u64,
    pub number: u64,
}

/// `c = a + b` without carries, by way of a word of its own.
/// The redundant copy gives the demo's circuit bounty a real improvement.
pub fn demo_kernel() -> (Vec<u8>, Vec<u8>) {
    use dsig_slab::word_ops::ShiftOp;
    use super::bounty_hunter::{Circuit, Def, Form, Kind, Order, Row};

    let mut empty = b"SLBC".to_vec();
    empty.extend([1u32, 0, 0, 0, 0, 0, 0].iter().flat_map(|n| n.to_le_bytes()));
    let is = |x: u32, of: &[u32]| {
        let terms = std::iter::once(x).chain(of.iter().copied()).map(|w| (w, ShiftOp::Id)).collect();
        Row([Form::default(), Form::default(), Form { k: 0, terms }])
    };
    let mut c = Circuit::decode(&empty).expect("empty SLBC v1");
    (c.words, c.public, c.rows) = (4, vec![0, 1, 2], vec![is(3, &[0, 1]), is(2, &[3])]);
    let word = |x, row| Def::Word { kind: Kind::Row, x, row };
    let order = Order { inputs: vec![(0, 0), (1, 1)], defs: vec![word(3, 0), word(2, 1)] };
    (c.encode(), order.encode(&c))
}

/// What a circuit and its order are called in the venue's state.
pub fn kernel_digest(slbc: &[u8], slrn: &[u8]) -> Digest {
    digest50(b"solana-squared.autopoietic-venue.kernel/v1", &[slbc, slrn])
}

impl VenueKey {
    /// Whether anybody can use a venue with these terms.
    pub fn sound(&self) -> bool {
        let dealer = self.dealer.as_ref().is_none_or(|d| {
            let own: BTreeSet<Asset> = d.claims.iter().copied().collect();
            let row = |r: &Vec<u64>| r.len() == d.claims.len() && r.iter().map(|x| u128::from(*x)).sum::<u128>() == u128::from(Q62_ONE);
            (1..=MAX_LEGS).contains(&d.claims.len())
                && own.len() == d.claims.len()
                && ![self.base, self.quote, self.reward].iter().any(|a| own.contains(a))
                && (1..=MAX_STATES).contains(&d.states.len())
                && d.states.iter().all(row)
                && d.b_per_share != 0
        });
        let bps = |a: u64, b: u64| a.checked_add(b).is_some_and(|s| s <= FEE_BPS_DENOM);
        dealer
            && self.base != self.quote
            && self.lot_size != 0
            && (1..=MAX_BINS).contains(&self.prices.len())
            && self.prices[0] != 0
            && self.prices.is_sorted()
            && bps(self.kappa_bps, self.kappa_prime_bps)
            && bps(self.compile_bps, self.keeper_bps)
            && self.epoch_slots != 0
            && self.min_shares != 0
            && self.feeds.len() <= MAX_FEEDS
            && self.feeds.iter().all(|f| f.slots_per_block != 0)
            && self.kernel.fits()
    }

    /// The venue as it begins, but for the bytes of its circuit, which its digest stands for.
    fn begins(&self, kernel: KernelContract) -> AutopoieticVenue {
        let vault = ShieldedLpVault { dealer: self.dealer.as_ref().map(|d| DealerBook { b: 0, cash: 0, inventory: vec![0; d.claims.len()] }), ..ShieldedLpVault::default() };
        let heads = self.feeds.iter().map(|f| Head { block: f.from_block, clock: self.start_slot, value: [0; 4] }).collect();
        let gauge = AutopoieticGauge {
            endowment: 0,
            kernel,
            keeper_pot: 0,
            epoch: self.start_slot.checked_div(self.epoch_slots).unwrap_or(0),
            spent: 0,
            last_slot: self.start_slot,
            last_batch: self.start_slot,
            heads,
        };
        AutopoieticVenue { vault, gauge }
    }

    /// The venue as it begins: with nothing, and nobody's shares.
    pub fn genesis(&self, slbc: Vec<u8>, slrn: Vec<u8>) -> Result<AutopoieticVenue, String> {
        if !self.sound() {
            return Err("terms that nobody can use".into());
        }
        if kernel_digest(&slbc, &slrn) != self.first_kernel {
            return Err("another circuit than the first".into());
        }
        let kernel = KernelContract::new(slbc, slrn);
        kernel.direct(&self.kernel)?;
        Ok(self.begins(kernel))
    }

    /// The address of the venue: of its key and of how it begins. So whoever knows the key knows that a venue there began with no shares, and what its shares are called.
    pub fn home(&self) -> Key {
        wide(&home_of(&short(&self.digest()), None, &short(&self.first_commitment()), 0))
    }

    fn first_commitment(&self) -> Digest {
        self.begins(KernelContract::new(vec![], vec![])).commitment_with(&self.first_kernel)
    }

    /// Kernel accounts use full digests in the address derivation.
    pub fn kernel_home(&self) -> Key {
        super::evidence::home(&self.digest(), None, &self.first_commitment(), 0)
    }

    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.vk.autopoietic-venue/v1", &[&self.to_bytes()])
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Vec::new();
        let curve = |c: &Curve| [c.grace, c.per_slot, c.cap];
        words(&mut w, &[self.base, self.lot_size, self.quote, self.reward]);
        list(&mut w, &self.prices);
        words(&mut w, &[self.kappa_bps, self.kappa_prime_bps]);
        w.push(self.dealer.is_some().into());
        if let Some(d) = &self.dealer {
            list(&mut w, &d.claims);
            w.extend((d.states.len() as u32).to_le_bytes());
            d.states.iter().for_each(|r| list(&mut w, r));
            words(&mut w, &[d.b_per_share]);
        }
        words(&mut w, &[self.compile_bps, self.keeper_bps, self.reserve_floor, self.epoch_cap, self.epoch_slots, self.liquidity.target, self.liquidity.per_slot]);
        w.extend((self.feeds.len() as u32).to_le_bytes());
        for f in &self.feeds {
            f.feed.write(&mut w);
            words(&mut w, &curve(&f.curve));
            words(&mut w, &[f.slots_per_block, f.from_block]);
        }
        words(&mut w, &curve(&self.keeper));
        let k = &self.kernel;
        w.extend(k.owner);
        w.extend(k.sponsor);
        words(&mut w, &[k.reward, k.given, k.weights.mul, k.weights.and, k.weights.shifted, k.weights.shout, k.max_steps, k.max_nodes, k.number]);
        w.extend(self.first_kernel);
        words(&mut w, &[self.min_shares, self.start_slot, self.number]);
        w
    }

    fn read(r: &mut Bytes<'_>) -> Option<Self> {
        let curve = |r: &mut Bytes<'_>| Some(Curve { grace: r.word()?, per_slot: r.word()?, cap: r.word()? });
        let (base, lot_size, quote, reward) = (r.word()?, r.word()?, r.word()?, r.word()?);
        let prices = r.list(MAX_BINS)?;
        let (kappa_bps, kappa_prime_bps) = (r.word()?, r.word()?);
        let dealer = if r.flag()? {
            let claims = r.list(MAX_LEGS)?;
            let states = (0..r.count(MAX_STATES)?).map(|_| r.list(MAX_LEGS)).collect::<Option<_>>()?;
            Some(DealerSleeve { claims, states, b_per_share: r.word()? })
        } else {
            None
        };
        let (compile_bps, keeper_bps, reserve_floor, epoch_cap, epoch_slots) = (r.word()?, r.word()?, r.word()?, r.word()?, r.word()?);
        let liquidity = DepthCurve { target: r.word()?, per_slot: r.word()? };
        let watched = |r: &mut Bytes<'_>| Some(WatchedFeed { feed: Feed::read(&mut r.0)?, curve: curve(r)?, slots_per_block: r.word()?, from_block: r.word()? });
        let feeds = (0..r.count(MAX_FEEDS)?).map(|_| watched(r)).collect::<Option<_>>()?;
        let keeper = curve(r)?;
        let kernel = KernelTerms {
            owner: r.fixed()?,
            sponsor: r.fixed()?,
            reward: r.word()?,
            given: r.word()?,
            weights: Weights { mul: r.word()?, and: r.word()?, shifted: r.word()?, shout: r.word()? },
            max_steps: r.word()?,
            max_nodes: r.word()?,
            number: r.word()?,
        };
        let first_kernel = r.fixed()?;
        let (min_shares, start_slot, number) = (r.word()?, r.word()?, r.word()?);
        Some(VenueKey {
            base,
            lot_size,
            quote,
            reward,
            prices,
            kappa_bps,
            kappa_prime_bps,
            dealer,
            compile_bps,
            keeper_bps,
            reserve_floor,
            epoch_cap,
            epoch_slots,
            liquidity,
            feeds,
            keeper,
            kernel,
            first_kernel,
            min_shares,
            start_slot,
            number,
        })
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Bytes(b);
        let key = Self::read(&mut r)?;
        r.0.is_empty().then_some(key)
    }

    /// What was paid for the bins below `k`, of one lot each.
    fn cost(&self, k: usize) -> u128 {
        self.prices[..k].iter().map(|p| u128::from(*p)).sum()
    }
}

// --- Shares ---

/// The shares issued in one epoch, and the two sums from which on they earn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cohort {
    pub epoch: u64,
    pub fee_start: u128,
    pub inc_start: u128,
    pub shares: u64,
}

/// What the dealer has. It is one of [`ScoringDealerState`] with the key's states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DealerBook {
    /// 0 where it does not trade.
    pub b: u64,
    pub cash: u64,
    pub inventory: Vec<u64>,
}

/// The reserves, the shares and what these earned.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ShieldedLpVault {
    /// How many bins are sold, and how many lots of the next one.
    pub cursor: u32,
    pub sold: u64,
    /// The reserves: lots, and what was paid for those that are sold.
    pub base_lots: u64,
    pub quote: u64,
    pub dealer: Option<DealerBook>,
    /// Those with shares, the oldest first.
    pub cohorts: Vec<Cohort>,
    pub cum_fee: u128,
    pub cum_inc: u128,
    pub fee_pot: u64,
    pub inc_pot: u64,
}

/// What shares are paid with, or redeemed for.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Redeemed {
    pub base_lots: u64,
    /// Of the ladder and of the dealer's cash.
    pub quote: u64,
    pub claims: Vec<u64>,
    pub fees: u64,
    pub patronage: u64,
}

impl ShieldedLpVault {
    /// All shares there are, which is the depth of the pool in every bin.
    pub fn depth(&self) -> u64 {
        self.cohorts.iter().map(|c| c.shares).sum()
    }

    fn cohort(&self, epoch: u64) -> Cohort {
        self.cohorts.iter().find(|c| c.epoch == epoch).copied().unwrap_or(Cohort { epoch, fee_start: self.cum_fee, inc_start: self.cum_inc, shares: 0 })
    }

    /// What the ladder has to hold where it is, at the depth `depth`: lots, and quote (Lean `Ladder.Holds`).
    fn owes(&self, key: &VenueKey, depth: u64) -> Option<(u128, u128)> {
        let k = self.cursor as usize;
        let left = key.prices.len().checked_sub(k)? as u128;
        let price = if self.sold == 0 { 0 } else { *key.prices.get(k)? };
        let base = (u128::from(depth) * left).checked_sub(self.sold.into())?;
        Some((base, u128::from(depth).checked_mul(key.cost(k))?.checked_add(u128::from(self.sold) * u128::from(price))?))
    }

    /// Whether the reserves hold every lot that is not sold and all that was paid for the others.
    pub fn is_backed(&self, key: &VenueKey) -> bool {
        let depth = self.depth();
        (self.sold == 0 || self.sold < depth) && self.owes(key, depth).is_some_and(|(b, q)| b <= self.base_lots.into() && q <= self.quote.into())
    }

    /// The dealer as [`super::scoring_dealer`] has it.
    pub fn dealer_state(&self, key: &VenueKey) -> Option<ScoringDealerState> {
        let (book, sleeve) = (self.dealer.as_ref()?, key.dealer.as_ref()?);
        Some(ScoringDealerState {
            b: book.b,
            cash: book.cash.into(),
            inventory: book.inventory.clone(),
            states: sleeve.states.clone(),
            kappa_bps: key.kappa_bps,
            kappa_prime_bps: key.kappa_prime_bps,
        })
    }

    /// What `n` shares of the cohort of `epoch` have now.
    pub fn worth(&self, epoch: u64, n: u64) -> Result<Redeemed, String> {
        let (depth, c) = (self.depth(), self.cohort(epoch));
        let (cash, claims) = match &self.dealer {
            Some(d) => (part(n, d.cash, depth)?, d.inventory.iter().map(|x| part(n, *x, depth)).collect::<Result<_, _>>()?),
            None => (0, vec![]),
        };
        Ok(Redeemed {
            base_lots: part(n, self.base_lots, depth)?,
            quote: add(part(n, self.quote, depth)?, cash)?,
            claims,
            fees: earned(self.cum_fee, c.fee_start, n)?,
            patronage: earned(self.cum_inc, c.inc_start, n)?,
        })
    }

    /// The ladder at the same place and the dealer's depth in the same ratio, at another number of shares.
    fn rescale(&mut self, key: &VenueKey, was: u64, is: u64) -> Result<(), String> {
        self.sold = part(self.sold, is, was)?;
        if let (Some(d), Some(sleeve)) = (&mut self.dealer, &key.dealer) {
            d.b = covered(part(d.b, is, was)?.min(Q62_ONE), d, &sleeve.states)?;
        }
        if self.is_backed(key) { Ok(()) } else { Err("the ladder does not hold what it owes".into()) }
    }

    /// `n` shares are issued in `epoch`. The first ones say in which bin the ladder begins.
    fn lock(&mut self, key: &VenueKey, epoch: u64, n: u64, open_at: Option<u32>) -> Result<Redeemed, String> {
        let depth = self.depth();
        let c = self.cohort(epoch);
        let mut cost = Redeemed { fees: buy_in(self.cum_fee, c.fee_start, n)?, patronage: buy_in(self.cum_inc, c.inc_start, n)?, ..Redeemed::default() };
        let (base, quote, cash);
        match (depth, open_at) {
            (0, Some(k)) if k as usize <= key.prices.len() => {
                (self.cursor, self.sold) = (k, 0);
                let (b, q) = self.owes(key, n).ok_or(MUCH)?;
                (base, quote) = (word(b)?, word(q)?);
                cash = match (&mut self.dealer, &key.dealer) {
                    (Some(d), Some(s)) => {
                        d.b = s.b_per_share.checked_mul(n).filter(|b| *b <= Q62_ONE).ok_or(MUCH)?;
                        cost.claims = vec![0; d.inventory.len()];
                        subsidy_of(d.b, s.states.len()).map_err(|e| format!("{e:?}"))?
                    }
                    _ => 0,
                };
            }
            (0, _) => return Err("the first shares say in which bin the ladder begins".into()),
            (_, Some(_)) => return Err("the ladder has begun".into()),
            _ => {
                (base, quote) = (part_up(n, self.base_lots, depth)?, part_up(n, self.quote, depth)?);
                cash = match &self.dealer {
                    Some(d) => {
                        cost.claims = d.inventory.iter().map(|x| part_up(n, *x, depth)).collect::<Result<_, _>>()?;
                        part_up(n, d.cash, depth)?
                    }
                    None => 0,
                };
            }
        }
        (self.base_lots, self.quote) = (add(self.base_lots, base)?, add(self.quote, quote)?);
        (self.fee_pot, self.inc_pot) = (add(self.fee_pot, cost.fees)?, add(self.inc_pot, cost.patronage)?);
        if let Some(d) = &mut self.dealer {
            d.cash = add(d.cash, cash)?;
            for (x, y) in d.inventory.iter_mut().zip(&cost.claims) {
                *x = add(*x, *y)?;
            }
        }
        let after = add(depth, n)?;
        match self.cohorts.iter().position(|c| c.epoch == epoch) {
            Some(i) => self.cohorts[i].shares += n,
            None if self.cohorts.len() < MAX_COHORTS => self.cohorts.push(Cohort { shares: n, ..c }),
            None => return Err("more cohorts than a venue keeps".into()),
        }
        if depth != 0 {
            self.rescale(key, depth, after)?;
        }
        (cost.base_lots, cost.quote) = (base, add(quote, cash)?);
        Ok(cost)
    }

    /// `n` shares of the cohort of `epoch` are redeemed.
    fn burn(&mut self, key: &VenueKey, epoch: u64, n: u64) -> Result<Redeemed, String> {
        let depth = self.depth();
        let at = self.cohorts.iter().position(|c| c.epoch == epoch && c.shares >= n).ok_or("more shares than the cohort has")?;
        let out = self.worth(epoch, n)?;
        let mut cash = 0;
        if let Some(d) = &mut self.dealer {
            cash = part(n, d.cash, depth)?;
            d.cash = sub(d.cash, cash)?;
            for (x, y) in d.inventory.iter_mut().zip(&out.claims) {
                *x = sub(*x, *y)?;
            }
        }
        (self.base_lots, self.quote) = (sub(self.base_lots, out.base_lots)?, sub(self.quote, sub(out.quote, cash)?)?);
        (self.fee_pot, self.inc_pot) = (sub(self.fee_pot, out.fees)?, sub(self.inc_pot, out.patronage)?);
        self.cohorts[at].shares -= n;
        self.cohorts.retain(|c| c.shares != 0);
        self.rescale(key, depth, depth - n)?;
        Ok(out)
    }
}

/// The greatest of a few depths up to `b` at which the dealer's potential is not below zero. What rounding took from a dealer that covered itself is an atom of each
/// reserve, so the first or the second is right; and depth 0, where it does not trade, always is. So nobody who leaves is ever refused.
fn covered(mut b: u64, d: &DealerBook, states: &[Vec<u64>]) -> Result<u64, String> {
    while b != 0 && i128::from(d.cash) + hull_lmsr_value(b, states, &d.inventory).map_err(|e| format!("{e:?}"))? < 0 {
        b -= (b / 64).max(1);
    }
    Ok(b)
}

// --- The gauge ---

/// The last block known of a chain, the slot up to which it counts as known, and what it had.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Head {
    pub block: u64,
    pub clock: u64,
    pub value: Block,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AutopoieticGauge {
    pub endowment: u64,
    /// The circuit in force, and as its bounty the pot for a lighter one.
    pub kernel: KernelContract,
    pub keeper_pot: u64,
    pub epoch: u64,
    /// What left the endowment in this epoch.
    pub spent: u64,
    pub last_slot: u64,
    pub last_batch: u64,
    pub heads: Vec<Head>,
}

impl AutopoieticGauge {
    /// What may still leave the endowment in this epoch (Lean `Terms.room`).
    pub fn room(&self, key: &VenueKey) -> u64 {
        key.epoch_cap.saturating_sub(self.spent).min(self.endowment.saturating_sub(key.reserve_floor))
    }

    fn give(&mut self, n: u64) -> Result<u64, String> {
        (self.endowment, self.spent) = (sub(self.endowment, n)?, add(self.spent, n)?);
        Ok(n)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AutopoieticVenue {
    pub vault: ShieldedLpVault,
    pub gauge: AutopoieticGauge,
}

/// Where a trade goes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Route {
    /// So many lots out of the ladder, or into it where the number is negative. What a sealed batch comes to is one number too.
    Ladder { delta_lots: i64 },
    /// A fill of the scoring dealer. Its claims move with it.
    Dealer { fill: ScoringDealerFill },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AutopoieticMove {
    /// Anybody adds to the endowment.
    Endow { amount: u64 },
    /// `shares` for a part of each reserve. The first ones say in which bin the ladder begins.
    LockShieldedLp { shares: u64, open_at: Option<u32> },
    /// Shares of an epoch that is over, for what they have.
    BurnShieldedLp { epoch: u64, shares: u64 },
    TradeWithFeeSplit { route: Route },
    /// Evidence of the current finalized tip of the feed, strictly newer than its last paid block.
    ClaimRelayerBounty { feed: u32, block: u64, shown: Box<Shown> },
    /// A lighter circuit in force ([`KernelMove::Improve`]). The prize is the finder's that the certificate names.
    ClaimSupercompileUpgrade { slbc: Vec<u8>, slrn: Vec<u8>, certificate: Vec<u8>, finder: [u8; 32], salt: Root, payout: KernelPayout },
    /// The stream to the shares up to now, and nothing else. Every move does it first.
    TickGauge,
}

/// How a venue fills a batch's residual ([`AutopoieticVenue::flow_fill`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowFill {
    /// The way of the venue's that fills it: the move is [`AutopoieticMove::TradeWithFeeSplit`] by it.
    pub route: Route,
    /// What the orders' account gives the venue: the tokens of a sale, or of a purchase's lamports what the venue takes. Lots are whole, so that may be less than the order has.
    pub gave: u64,
    /// What it has for that, the fee taken off: lamports of a sale, tokens of a purchase.
    pub paid: u64,
    /// The fee, and what of it whoever brings the batch has back ([`AutopoieticVenue::split`]): the rest is the shares' and the two pots'.
    pub fee: u64,
    pub back: u64,
    pub after: AutopoieticVenue,
}

/// The venue after a move, and what its account takes in by it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stepped {
    pub after: AutopoieticVenue,
    pub moved: Balances,
    /// The finder of a lighter circuit, and the prize.
    pub finder: Option<([u8; 32], u64)>,
}

impl AutopoieticVenue {
    /// What of the thing `what` is worth at `slot`, as far as there is money for it.
    pub fn quote(&self, key: &VenueKey, slot: u64, what: DependencyKind) -> u64 {
        let g = &self.gauge;
        match what {
            DependencyKind::ShieldedLiquidity => key.liquidity.quote(self.vault.depth()).min(g.room(key)),
            DependencyKind::FinalityRelayer { feed } => match (key.feeds.get(feed), g.heads.get(feed)) {
                (Some(f), Some(h)) => f.curve.quote(slot.saturating_sub(h.clock)).min(g.room(key)),
                _ => 0,
            },
            DependencyKind::CircuitSupercompile => key.kernel.reward.min(g.kernel.bounty),
            DependencyKind::BatchKeeper => key.keeper.quote(slot.saturating_sub(g.last_batch)).min(g.keeper_pot),
        }
    }

    /// The evidence required and the exact payment for a tip at the gauge's
    /// last slot. To price a future slot, first take that slot's TickGauge
    /// step, which pays liquidity and updates the remaining epoch budget.
    pub fn relayer_quote(&self, key: &VenueKey, feed: usize, block: u64, here: &Root, seen: &Seen) -> Result<(Rule, u64), String> {
        let g = &self.gauge;
        let (f, h) = key.feeds.get(feed).zip(g.heads.get(feed)).ok_or("no such feed")?;
        let blocks = block.checked_sub(h.block).filter(|n| *n != 0).ok_or("no newer than what is known")?;
        let tip = seen.finalized_tip(&f.feed, here).ok_or("this receiver does not have a finalized tip for the feed")?;
        if block != tip {
            return Err("not the feed's current finalized tip".into());
        }
        let rule = Rule::Path(Path { feed: f.feed.clone(), read: Read::Whole(Bits::word(0)), window: Window::at(block), stat: Stat::Last });
        if !rule.sound() {
            return Err("a block that no rule asks".into());
        }
        Ok((rule, f.pay(g.last_slot.saturating_sub(h.clock), blocks).min(g.room(key))))
    }

    /// What the shares earned of the endowment since the last move. It comes first in every move, so whoever comes now has nothing of what was earned before.
    fn touch(&mut self, key: &VenueKey, slot: u64) -> Result<(), String> {
        let g = &mut self.gauge;
        let slots = slot.checked_sub(g.last_slot).ok_or("a slot before the last one")?;
        let epoch = slot / key.epoch_slots;
        if epoch != g.epoch {
            (g.epoch, g.spent) = (epoch, 0);
        }
        g.last_slot = slot;
        let depth = self.vault.depth();
        if depth != 0 {
            let n = g.give(key.liquidity.quote(depth).saturating_mul(slots).min(g.room(key)))?;
            self.vault.inc_pot = add(self.vault.inc_pot, n)?;
            self.vault.cum_inc = self.vault.cum_inc.checked_add(per_share(n, depth)).ok_or(MUCH)?;
        }
        Ok(())
    }

    /// The parts of a fee, and what whoever brings the batch gets back: more the longer none came, and no more than the part of its fee that is not the shares', so that
    /// trading with oneself earns nothing (Lean `own_trade_never_profits`).
    fn split(&mut self, key: &VenueKey, slot: u64, fee: u64) -> Result<u64, String> {
        let (compile, keeper) = (part(fee, key.compile_bps, FEE_BPS_DENOM)?, part(fee, key.keeper_bps, FEE_BPS_DENOM)?);
        let shares = fee - compile - keeper;
        let (g, v) = (&mut self.gauge, &mut self.vault);
        v.cum_fee = v.cum_fee.checked_add(per_share(shares, v.depth())).ok_or(MUCH)?;
        v.fee_pot = add(v.fee_pot, shares)?;
        g.kernel.bounty = add(g.kernel.bounty, compile)?;
        let pot = add(g.keeper_pot, keeper)?;
        let back = key.keeper.quote(slot.saturating_sub(g.last_batch)).min(pot).min(compile + keeper);
        (g.keeper_pot, g.last_batch) = (pot - back, slot);
        Ok(back)
    }

    fn sweep(&mut self, key: &VenueKey, delta_lots: i64) -> Result<(u64, Balances), String> {
        let v = &mut self.vault;
        let depth = v.depth();
        let at = i128::from(depth) * i128::from(v.cursor) + i128::from(v.sold);
        let to = at + i128::from(delta_lots);
        if delta_lots == 0 || depth == 0 || to < 0 || to > i128::from(depth) * key.prices.len() as i128 {
            return Err("no such lots in the ladder".into());
        }
        let was = v.owes(key, depth).ok_or(MUCH)?.1;
        (v.cursor, v.sold) = ((to / i128::from(depth)) as u32, (to % i128::from(depth)) as u64);
        let paid = v.owes(key, depth).ok_or(MUCH)?.1 as i128 - was as i128;
        v.base_lots = word(u128::try_from(i128::from(v.base_lots) - i128::from(delta_lots)).map_err(|_| MUCH)?)?;
        v.quote = word(u128::try_from(i128::from(v.quote) + paid).map_err(|_| MUCH)?)?;
        // Rounded up, or lots one at a time would trade for nothing.
        let fee = dispersion_fee(key.kappa_bps, key.kappa_prime_bps, FEE_BPS_DENOM, &[paid, 0]).map_err(|e| format!("{e:?}"))?;
        Ok((add(fee, 1)?, vec![(key.base, -i128::from(delta_lots) * i128::from(key.lot_size)), (key.quote, paid)]))
    }

    fn fill(&mut self, key: &VenueKey, fill: &ScoringDealerFill) -> Result<(u64, Balances), String> {
        let sleeve = key.dealer.as_ref().ok_or("a venue without a dealer")?;
        let state = self.vault.dealer_state(key).filter(|s| s.b != 0).ok_or("the dealer does not trade")?;
        let after = state.apply_fill(fill).map_err(|e| format!("the dealer refuses: {e:?}"))?;
        let book = self.vault.dealer.as_mut().ok_or("a venue without a dealer")?;
        // The fee is the shares' and not the dealer's, whose potential holds without it.
        let cash = i128::from(book.cash).checked_sub(fill.debit).ok_or(MUCH)?;
        book.cash = u64::try_from(cash).map_err(|_| "more than the dealer has")?;
        book.inventory = after.inventory;
        let moved = sleeve.claims.iter().zip(fill.receive.iter().zip(&fill.deliver)).map(|(a, (r, d))| (*a, i128::from(*r) - i128::from(*d)));
        Ok((fill.fee, std::iter::once((key.quote, -fill.debit)).chain(moved).collect()))
    }

    /// The venue after `action` at `slot`, with finality and evidence checked against the same receiver view (Lean `Venue.step`). Whom a prize goes to is not looked at.
    pub fn step(&self, key: &VenueKey, slot: u64, action: &AutopoieticMove, here: &Root, seen: &Seen) -> Result<Stepped, String> {
        self.step_at(key.home(), key, slot, action, here, seen)
    }

    /// Use the issuer's ledger address when deriving bearer rights.
    pub fn step_at(&self, home: Key, key: &VenueKey, slot: u64, action: &AutopoieticMove, here: &Root, seen: &Seen) -> Result<Stepped, String> {
        let mut s = self.clone();
        s.touch(key, slot)?;
        let mut moved = Balances::new();
        let mut finder = None;
        // Shares, for or against what they have.
        let shares = |moved: &mut Balances, x: &Redeemed, epoch: u64, n: u64, sign: i128| {
            bump(moved, key.base, sign * i128::from(x.base_lots) * i128::from(key.lot_size));
            bump(moved, key.quote, sign * (i128::from(x.quote) + i128::from(x.fees)));
            bump(moved, key.reward, sign * i128::from(x.patronage));
            let claims = key.dealer.iter().flat_map(|d| &d.claims);
            claims.zip(&x.claims).for_each(|(a, c)| bump(moved, *a, sign * i128::from(*c)));
            bump(moved, lp_sub_asset(&home, epoch), -sign * i128::from(n));
        };
        match action {
            AutopoieticMove::Endow { amount } => {
                s.gauge.endowment = add(s.gauge.endowment, *amount)?;
                bump(&mut moved, key.reward, (*amount).into());
            }
            AutopoieticMove::LockShieldedLp { shares: n, open_at } => {
                if *n < key.min_shares {
                    return Err("fewer shares than are locked at once".into());
                }
                let epoch = s.gauge.epoch;
                let cost = s.vault.lock(key, epoch, *n, *open_at)?;
                shares(&mut moved, &cost, epoch, *n, 1);
            }
            AutopoieticMove::BurnShieldedLp { epoch, shares: n } => {
                if *n == 0 || *epoch >= s.gauge.epoch {
                    return Err("shares of an epoch that is not over".into());
                }
                let out = s.vault.burn(key, *epoch, *n)?;
                shares(&mut moved, &out, *epoch, *n, -1);
            }
            AutopoieticMove::TradeWithFeeSplit { route } => {
                let (m, ..) = s.trade(key, slot, route)?;
                m.into_iter().for_each(|(a, n)| bump(&mut moved, a, n));
            }
            AutopoieticMove::ClaimRelayerBounty { feed, block, shown } => {
                let i = *feed as usize;
                let (rule, pay) = s.relayer_quote(key, i, *block, here, seen)?;
                let value = *shown.shows(&rule, here, seen)?.get(&(key.feeds[i].feed.clone(), *block)).ok_or("evidence of another block")?;
                s.gauge.give(pay)?;
                s.gauge.heads[i] = Head { block: *block, clock: slot, value };
                bump(&mut moved, key.reward, -i128::from(pay));
            }
            AutopoieticMove::ClaimSupercompileUpgrade { slbc, slrn, certificate, finder: who, .. } => {
                let improve = KernelMove::Improve { slbc: slbc.clone(), slrn: slrn.clone(), certificate: certificate.clone(), finder: *who };
                let (kernel, gain, Paid::Finder(to, prize)) = s.gauge.kernel.after(&key.kernel, &improve)? else {
                    return Err("an improvement that pays no finder".into());
                };
                s.gauge.kernel = kernel;
                bump(&mut moved, key.quote, gain);
                finder = Some((to, prize));
            }
            AutopoieticMove::TickGauge => {}
        }
        Ok(Stepped { after: s, moved, finder })
    }

    /// A trade by `route`, after [`Self::touch`]: what the venue's account takes in by it, its fee, and what whoever brings it has back of the fee. The fee is over and above what
    /// the ladder or the dealer takes, and is split as [`Self::split`] says.
    fn trade(&mut self, key: &VenueKey, slot: u64, route: &Route) -> Result<(Balances, u64, u64), String> {
        if self.vault.depth() == 0 {
            return Err("a venue without shares".into());
        }
        let (fee, m) = match route {
            Route::Ladder { delta_lots } => self.sweep(key, *delta_lots)?,
            Route::Dealer { fill } => self.fill(key, fill)?,
        };
        let mut moved = Balances::new();
        m.into_iter().for_each(|(a, n)| bump(&mut moved, a, n));
        let back = self.split(key, slot, fee)?;
        bump(&mut moved, key.quote, i128::from(fee) - i128::from(back));
        Ok((moved, fee, back))
    }

    /// **What the venue gives for a batch's residual** (Lean `PanZk.Zkvm.VenueFlowCrossing`): `ask` is the order that a batch of a flow curve's orders leaves, of `goods` against
    /// lamports, for the grains that the orders do not have of each other ([`super::shielded_amm::FlowCrossing`]). The venue fills it out of its ladder, where `goods` is what the
    /// ladder sells, or out of its dealer's book, where `goods` is one of the dealer's claims and the fill moves that claim alone; of the two, by the one that pays the orders more,
    /// and by the ladder where they pay alike. A sale is filled whole. Of a purchase's lamports the venue takes what the most lots or claims cost that they pay for, and no more.
    ///
    /// The fill is one [`AutopoieticMove::TradeWithFeeSplit`], which the leg of the venue's account shows as any other ([`AutopoieticLeg`]). So its fee is `κG + κ'R` of what moved
    /// and goes where every trade's goes: to the shares, to the pot for a lighter circuit, and to the pot for batches in time. `None`: the venue fills no such order, or pays less
    /// than `ask.least`. Whoever makes a batch and whoever checks it find the same fill.
    pub fn flow_fill(&self, key: &VenueKey, slot: u64, goods: Asset, ask: &Ask) -> Option<FlowFill> {
        if !key.sound() || key.quote != NATIVE || goods == NATIVE || ask.amount == 0 {
            return None;
        }
        let mut now = self.clone();
        now.touch(key, slot).ok()?;
        // The trade by `route`, as the order's side sees it: what it gives, and what it has for that.
        let tried = |route: Route| -> Option<FlowFill> {
            let mut after = now.clone();
            let (moved, fee, back) = after.trade(key, slot, &route).ok()?;
            if moved.iter().any(|(a, n)| *n != 0 && *a != NATIVE && *a != goods) {
                return None;
            }
            let (cash, tokens) = (net(&moved, NATIVE), net(&moved, goods));
            let (gave, paid) = if ask.sell { (tokens, -cash) } else { (cash, -tokens) };
            Some(FlowFill { route, gave: u64::try_from(gave).ok()?, paid: u64::try_from(paid).ok()?, fee, back, after })
        };
        // The most of `1..=most` that a purchase's lamports pay for, by the route that `of` makes of a number. What the venue takes grows with the number.
        let most_for = |most: u64, of: &dyn Fn(u64) -> Option<Route>| -> Option<FlowFill> {
            let fits = |n: u64| of(n).and_then(&tried).filter(|f| f.gave <= ask.amount);
            let (mut low, mut high, mut best) = (1, most, None);
            while low <= high {
                let mid = low + (high - low) / 2;
                match fits(mid) {
                    Some(f) => {
                        best = Some(f);
                        if mid == high {
                            break;
                        }
                        low = mid + 1;
                    }
                    None => high = mid - 1,
                }
            }
            best
        };
        let v = &now.vault;
        let ladder = || -> Option<FlowFill> {
            if key.base != goods {
                return None;
            }
            if ask.sell {
                let lots = i64::try_from(ask.amount / key.lot_size).ok().filter(|_| ask.amount % key.lot_size == 0)?;
                return tried(Route::Ladder { delta_lots: -lots });
            }
            let (depth, bins) = (u128::from(v.depth()), key.prices.len() as u128);
            let left = (depth * bins).checked_sub(depth * u128::from(v.cursor) + u128::from(v.sold))?;
            let most = left.min(u128::from(ask.amount / key.prices[0])).min(i64::MAX as u128) as u64;
            most_for(most, &|lots| Some(Route::Ladder { delta_lots: lots as i64 }))
        };
        let dealer = || -> Option<FlowFill> {
            let at = key.dealer.as_ref()?.claims.iter().position(|a| *a == goods)?;
            let state = v.dealer_state(key).filter(|s| s.b != 0)?;
            let legs = state.inventory.len();
            let one = |receive: u64, deliver: u64| {
                let leg = |n: u64| (0..legs).map(|i| if i == at { n } else { 0 }).collect::<Vec<u64>>();
                state.quote_fill(leg(receive), leg(deliver)).ok().map(|fill| Route::Dealer { fill })
            };
            if ask.sell {
                return one(ask.amount, 0).and_then(&tried);
            }
            // What it delivers leaves its book with nothing of some claim. Where no other claim is at nothing, that is all it has of this one.
            let has = state.inventory[at];
            let free = state.inventory.iter().enumerate().any(|(i, n)| i != at && *n == 0);
            if free { most_for(has, &|n| one(0, n)) } else { one(0, has).and_then(&tried).filter(|f| f.gave <= ask.amount) }
        };
        let good = |f: &FlowFill| f.paid >= ask.least && f.paid != 0 && (!ask.sell || f.gave == ask.amount);
        match (ladder().filter(good), dealer().filter(good)) {
            (Some(l), Some(d)) => Some(if d.paid > l.paid { d } else { l }),
            (l, d) => l.or(d),
        }
    }

    /// What the venue's account holds by its state. Of its own shares it holds less than nothing: those that are out (Lean `Venue.holds`).
    pub fn holds(&self, key: &VenueKey) -> Balances {
        let (v, g, home) = (&self.vault, &self.gauge, key.home());
        let mut b = Balances::new();
        bump(&mut b, key.base, i128::from(v.base_lots) * i128::from(key.lot_size));
        [v.quote, v.fee_pot, g.kernel.bounty, g.keeper_pot].iter().for_each(|n| bump(&mut b, key.quote, (*n).into()));
        [v.inc_pot, g.endowment].iter().for_each(|n| bump(&mut b, key.reward, (*n).into()));
        if let (Some(d), Some(s)) = (&v.dealer, &key.dealer) {
            bump(&mut b, key.quote, d.cash.into());
            s.claims.iter().zip(&d.inventory).for_each(|(a, n)| bump(&mut b, *a, (*n).into()));
        }
        v.cohorts.iter().for_each(|c| bump(&mut b, lp_sub_asset(&home, c.epoch), -i128::from(c.shares)));
        b
    }

    fn commitment_with(&self, kernel: &Digest) -> Digest {
        let mut w = Vec::new();
        self.write_books(&mut w);
        digest50(b"solana-squared.autopoietic-venue.state/v1", &[&w, kernel])
    }

    pub fn commitment(&self) -> Digest {
        self.commitment_with(&kernel_digest(&self.gauge.kernel.slbc, &self.gauge.kernel.slrn))
    }

    /// All but the circuit's bytes.
    fn write_books(&self, w: &mut Vec<u8>) {
        let (v, g) = (&self.vault, &self.gauge);
        words(w, &[v.cursor.into(), v.sold, v.base_lots, v.quote]);
        w.push(v.dealer.is_some().into());
        if let Some(d) = &v.dealer {
            words(w, &[d.b, d.cash]);
            list(w, &d.inventory);
        }
        w.extend((v.cohorts.len() as u32).to_le_bytes());
        for c in &v.cohorts {
            words(w, &[c.epoch]);
            w.extend(c.fee_start.to_le_bytes());
            w.extend(c.inc_start.to_le_bytes());
            words(w, &[c.shares]);
        }
        w.extend(v.cum_fee.to_le_bytes());
        w.extend(v.cum_inc.to_le_bytes());
        words(w, &[v.fee_pot, v.inc_pot, g.endowment, g.kernel.principal, g.kernel.bounty, g.keeper_pot, g.epoch, g.spent, g.last_slot, g.last_batch]);
        w.extend((g.heads.len() as u32).to_le_bytes());
        for h in &g.heads {
            words(w, &[h.block, h.clock]);
            words(w, &h.value);
        }
    }

    fn write(&self, w: &mut Vec<u8>) {
        self.write_books(w);
        blob(w, &self.gauge.kernel.slbc);
        blob(w, &self.gauge.kernel.slrn);
    }

    fn read(r: &mut Bytes<'_>) -> Option<Self> {
        let (cursor, sold, base_lots, quote) = (r.word()?.try_into().ok()?, r.word()?, r.word()?, r.word()?);
        let dealer = if r.flag()? { Some(DealerBook { b: r.word()?, cash: r.word()?, inventory: r.list(MAX_LEGS)? }) } else { None };
        let cohort = |r: &mut Bytes<'_>| Some(Cohort { epoch: r.word()?, fee_start: r.wide()?, inc_start: r.wide()?, shares: r.word()? });
        let cohorts = (0..r.count(MAX_COHORTS)?).map(|_| cohort(r)).collect::<Option<_>>()?;
        let (cum_fee, cum_inc, fee_pot, inc_pot) = (r.wide()?, r.wide()?, r.word()?, r.word()?);
        let vault = ShieldedLpVault { cursor, sold, base_lots, quote, dealer, cohorts, cum_fee, cum_inc, fee_pot, inc_pot };
        let (endowment, principal, bounty, keeper_pot) = (r.word()?, r.word()?, r.word()?, r.word()?);
        let (epoch, spent, last_slot, last_batch) = (r.word()?, r.word()?, r.word()?, r.word()?);
        let head = |r: &mut Bytes<'_>| Some(Head { block: r.word()?, clock: r.word()?, value: [r.word()?, r.word()?, r.word()?, r.word()?] });
        let heads = (0..r.count(MAX_FEEDS)?).map(|_| head(r)).collect::<Option<_>>()?;
        let kernel = KernelContract { slbc: r.blob()?, slrn: r.blob()?, principal, bounty };
        Some(AutopoieticVenue { vault, gauge: AutopoieticGauge { endowment, kernel, keeper_pot, epoch, spent, last_slot, last_batch, heads } })
    }
}

// --- The leg ---

/// A leg of the venue's account (`Proof::AutopoieticVenue`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AutopoieticLeg {
    pub key: VenueKey,
    pub before: AutopoieticVenue,
    pub action: AutopoieticMove,
}

impl AutopoieticLeg {
    /// Whether the leg `st` of the ledger `here` is this move, for a receiver that has `seen` what it has of the chains.
    pub fn check(&self, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, here: &Root, seen: &Seen) -> Result<(), String> {
        self.check_at(self.key.home(), name, st, here, seen)
    }

    /// What the venue's account took in by a trade, where this leg is one that moves lamports and one token: the token, the lamports and the tokens. A batch of a flow curve's
    /// orders may have crossed its residual with it ([`super::fission::Book::traded`]).
    pub(super) fn trade_of(&self, st: &LegStatement) -> Option<(Asset, i128, i128)> {
        if !matches!(self.action, AutopoieticMove::TradeWithFeeSplit { .. }) {
            return None;
        }
        let moved: Balances = st.deltas.iter().map(|d| (d.asset, d.delta.into())).collect();
        let mut tokens = moved.iter().map(|m| m.0).filter(|a| *a != NATIVE && net(&moved, *a) != 0).collect::<BTreeSet<Asset>>().into_iter();
        let asset = tokens.next().filter(|_| tokens.next().is_none())?;
        Some((asset, net(&moved, NATIVE), net(&moved, asset)))
    }

    pub(super) fn check_kernel(&self, st: &LegStatement, here: &Root, seen: &Seen) -> Result<(), String> {
        self.check_at(self.key.kernel_home(), &|d| *d, st, here, seen)
    }

    fn check_at(&self, home: Key, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, here: &Root, seen: &Seen) -> Result<(), String> {
        let key = &self.key;
        if !key.sound() || st.key != home {
            return Err("not where a venue with these terms begins".into());
        }
        if name(&self.before.commitment()) != st.before {
            return Err("not the venue as it is now".into());
        }
        let done = self.before.step_at(home, key, st.slot, &self.action, here, seen)?;
        if name(&done.after.commitment()) != st.after {
            return Err("the venue after it is another".into());
        }
        let stated: Balances = st.deltas.iter().map(|d| (d.asset, d.delta.into())).collect();
        if stated.iter().chain(&done.moved).any(|(a, _)| net(&stated, *a) != net(&done.moved, *a)) {
            return Err("the leg does not move what the venue does".into());
        }
        match (&self.action, done.finder) {
            (AutopoieticMove::ClaimSupercompileUpgrade { salt, payout, .. }, Some((finder, prize))) => {
                if *payout == KernelPayout::Above && key.quote != NATIVE {
                    return Err("only lamports leave the ledger with a prize".into());
                }
                pays_finder(salt, *payout, st, &finder, prize)
            }
            (_, None) => Ok(()),
            _ => Err("a prize for nothing".into()),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Vec::new();
        blob(&mut w, &self.key.to_bytes());
        self.before.write(&mut w);
        match &self.action {
            AutopoieticMove::Endow { amount } => {
                w.push(0);
                words(&mut w, &[*amount]);
            }
            AutopoieticMove::LockShieldedLp { shares, open_at } => {
                w.push(1);
                words(&mut w, &[*shares]);
                w.push(open_at.is_some().into());
                words(&mut w, open_at.map(u64::from).as_slice());
            }
            AutopoieticMove::BurnShieldedLp { epoch, shares } => {
                w.push(2);
                words(&mut w, &[*epoch, *shares]);
            }
            AutopoieticMove::TradeWithFeeSplit { route: Route::Ladder { delta_lots } } => {
                w.push(3);
                w.extend(delta_lots.to_le_bytes());
            }
            AutopoieticMove::TradeWithFeeSplit { route: Route::Dealer { fill } } => {
                w.push(4);
                write_dealer_fill(&mut w, fill);
            }
            AutopoieticMove::ClaimRelayerBounty { feed, block, shown } => {
                w.push(5);
                words(&mut w, &[(*feed).into(), *block]);
                shown.write(&mut w);
            }
            AutopoieticMove::ClaimSupercompileUpgrade { slbc, slrn, certificate, finder, salt, payout } => {
                w.push(6);
                [slbc, slrn, certificate].iter().for_each(|b| blob(&mut w, b));
                w.extend(finder);
                words(&mut w, salt);
                match payout {
                    KernelPayout::Above => w.push(0),
                    KernelPayout::Here(to) => {
                        w.push(1);
                        words(&mut w, to);
                    }
                }
            }
            AutopoieticMove::TickGauge => w.push(7),
        }
        w
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Bytes(b);
        let key = VenueKey::from_bytes(&r.blob()?)?;
        let before = AutopoieticVenue::read(&mut r)?;
        let root = |r: &mut Bytes<'_>| Some([r.word()?, r.word()?, r.word()?, r.word()?]);
        let action = match r.fixed::<1>()?[0] {
            0 => AutopoieticMove::Endow { amount: r.word()? },
            1 => AutopoieticMove::LockShieldedLp { shares: r.word()?, open_at: if r.flag()? { Some(r.word()?.try_into().ok()?) } else { None } },
            2 => AutopoieticMove::BurnShieldedLp { epoch: r.word()?, shares: r.word()? },
            3 => AutopoieticMove::TradeWithFeeSplit { route: Route::Ladder { delta_lots: r.word()? as i64 } },
            4 => AutopoieticMove::TradeWithFeeSplit { route: Route::Dealer { fill: read_dealer_fill(&mut r.0)? } },
            5 => AutopoieticMove::ClaimRelayerBounty { feed: r.word()?.try_into().ok()?, block: r.word()?, shown: Box::new(Shown::read(&mut r.0)?) },
            6 => {
                let (slbc, slrn, certificate) = (r.blob()?, r.blob()?, r.blob()?);
                let (finder, salt) = (r.fixed()?, root(&mut r)?);
                let payout = if r.flag()? { KernelPayout::Here(root(&mut r)?) } else { KernelPayout::Above };
                AutopoieticMove::ClaimSupercompileUpgrade { slbc, slrn, certificate, finder, salt, payout }
            }
            7 => AutopoieticMove::TickGauge,
            _ => return None,
        };
        r.0.is_empty().then_some(Self { key, before, action })
    }
}

// --- Bytes ---

fn words(w: &mut Vec<u8>, l: &[u64]) {
    w.extend(l.iter().flat_map(|n| n.to_le_bytes()));
}

fn list(w: &mut Vec<u8>, l: &[u64]) {
    w.extend((l.len() as u32).to_le_bytes());
    words(w, l);
}

fn blob(w: &mut Vec<u8>, b: &[u8]) {
    w.extend((b.len() as u32).to_le_bytes());
    w.extend(b);
}

struct Bytes<'a>(&'a [u8]);

impl Bytes<'_> {
    fn fixed<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (h, rest) = self.0.split_first_chunk::<N>()?;
        self.0 = rest;
        Some(*h)
    }

    fn word(&mut self) -> Option<u64> {
        self.fixed().map(u64::from_le_bytes)
    }

    fn wide(&mut self) -> Option<u128> {
        self.fixed().map(u128::from_le_bytes)
    }

    fn flag(&mut self) -> Option<bool> {
        match self.fixed::<1>()?[0] {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn count(&mut self, most: usize) -> Option<usize> {
        self.fixed().map(|b| u32::from_le_bytes(b) as usize).filter(|n| *n <= most)
    }

    fn list(&mut self, most: usize) -> Option<Vec<u64>> {
        (0..self.count(most)?).map(|_| self.word()).collect()
    }

    fn blob(&mut self) -> Option<Vec<u8>> {
        let n = self.count(self.0.len())?;
        let (b, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(b.to_vec())
    }
}

#[cfg(test)]
#[path = "autopoietic_venue_tests.rs"]
mod tests;

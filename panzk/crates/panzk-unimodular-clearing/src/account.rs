// SPDX-License-Identifier: AGPL-3.0-or-later
//! The account that holds a market's deposits (Lean `PanZk.Zkvm.BasketMarket`, step by step).
//!
//! A deposit is a note's commitment, paid for in the open: its batch, asset, amount and owner are seen, and its order is behind the note's
//! tag. When a batch has closed, the orders listed are opened with the prices and their fills, and [`State::resolve`] takes them when they are
//! the equilibrium with the least prices of the deposits listed, each of which holds what its order may cost. Then [`State::leave`]
//! pays: a filled deposit what its order came to; one that was passed over, or still waits at the deadline, itself.
//!
//! **Bundles for sale.** A seller of goods in a row deposits all of them, and sells of each as many or none. In a ledger whose transactions move one asset
//! beside its money they come one at a time ([`Stage::Paying`]). When somebody wants one good of a bundle and nobody the other, the other has no price, and
//! its sellers have it back beside the bundle's ([`shared_back`], Lean `a_cleared_batch_resolves`).
//!
//! **Room.** A batch takes [`MOST_WAITING`] orders that hold money and as many that hold goods. When they are there, one with more in it takes the place of the one with the least, which
//! leaves as one that was passed over (Lean `room_for_more`). And what is over is kept aside, under one root, for as long as its owner lets it lie: it is in the way of no order, and a leg
//! that has nothing to do with it does not show it. So nobody closes a market by orders that are worth nothing, or that nobody takes out.
//!
//! So who lists the orders decides which take part, and nothing else. What the account holds is what its deposits may take out, whoever that
//! is (Lean `port_is_claims`).

use std::borrow::Cow;
use std::collections::BTreeMap;

use dreggference_wire::pool5::DrgPool5Note;

use crate::aside::{Aside, Thing, Unseen};
use crate::bind::{Terms, hash};
use crate::order::OrderShape;
use crate::solver::solve_unimodular_equilibrium;
use crate::unimodular::{
    BasketShape, DualOrderWitness, OrderSide, TightArc, UnimodularOrder, ValuationTier,
    VenueSetFacility, WalrasianCertificate, verify_least_prefix_witness,
    verify_walrasian_certificate,
};
use crate::{ClearingError, Hash, MAX_GOODS};

/// The id an asset has in its ledger.
pub type Asset = u64;

/// Amounts are below this.
pub const LIMIT: u64 = 1 << 62;

/// Orders of one side that wait for a batch at once. A leg that pays one in shows them all, and whoever makes the batch solves for them.
pub const MOST_WAITING: usize = 256;

/// What an account is under (Lean `Market`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Market {
    pub money: Asset,
    /// In the order whose runs are baskets.
    pub goods: Vec<Asset>,
    /// Atoms of a good in a lot.
    pub lot: u64,
    /// The money a lot costs at each level. An order's limit is a level.
    pub table: Vec<u64>,
    pub shape: OrderShape,
    /// Who pays complete sets in, or takes them, does so at this price.
    pub facility: Option<VenueSetFacility>,
    /// Batch `b` closes at slot `start + (b + 1) * open` and dies `clear` slots after.
    pub start: u64,
    pub open: u64,
    pub clear: u64,
    /// Who lists the orders: the digest of a roster.
    pub committee: Hash,
}

impl Market {
    pub fn validate(&self) -> Result<(), ClearingError> {
        self.shape.validate()?;
        let k = self.goods.len();
        let named = |i: usize| self.goods[i] == self.money || self.goods[..i].contains(&self.goods[i]);
        let ok = (1..=MAX_GOODS).contains(&k)
            && !(0..k).any(named)
            && self.lot != 0
            && self.open != 0
            && self.clear != 0
            && !self.table.is_empty()
            && self.table.len() as u64 <= 1 << self.shape.price_bits
            && self.table.is_sorted();
        // What a full order may cost, or be paid, in money and in a good.
        let (top, most) = (self.table.last().copied().unwrap_or(0) as u128, self.shape.max_quantity() as u128);
        let small = |n: Option<u128>| n.is_some_and(|n| n < LIMIT as u128);
        let sets = self.facility.is_none_or(|f| f.set_price >= 0 && small((f.set_price as u128).checked_mul(f.max_sets as u128)));
        if ok && sets && small(top.checked_mul(most)) && small((self.lot as u128).checked_mul(most)) {
            Ok(())
        } else {
            Err(ClearingError::InvalidMarketConfig)
        }
    }

    pub fn id(&self) -> Hash {
        let ints = |l: &[u64]| l.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let (s, f) = (&self.shape, self.facility.map_or([0; 3], |f| [1, f.set_price as u64, f.max_sets]));
        let sizes = [self.goods.len() as u64, self.table.len() as u64, self.money, self.lot, self.start, self.open, self.clear];
        let shape = [u64::from(s.price_bits), u64::from(s.digit_bits), s.qty_bits as u64, u64::from(s.field.p)];
        hash(&[b"pqtr/settle/market/v2", &ints(&sizes), &ints(&self.goods), &ints(&self.table), &ints(&shape), &ints(&f), &self.committee])
    }

    /// The id inside a note of an asset, or of `span` goods in a row from it on.
    pub fn note_asset(&self, a: Asset, span: u8) -> Hash {
        let mut h = [0; 32];
        h[..8].copy_from_slice(&a.to_le_bytes());
        h[8] = span.saturating_sub(1);
        h
    }

    /// The slot from which batch `b` takes no more deposits, and the one from which it is dead.
    pub fn window(&self, b: u64) -> Option<(u64, u64)> {
        let closes = b.checked_add(1)?.checked_mul(self.open)?.checked_add(self.start)?;
        Some((closes, closes.checked_add(self.clear)?))
    }

    fn limit(&self, t: &Terms) -> Result<u64, ClearingError> {
        usize::try_from(t.limit).ok().and_then(|l| self.table.get(l)).copied().ok_or(ClearingError::InvalidEncoding)
    }

    /// What an order needs at its worst (Lean `Market.collateral`): the first asset, how many goods in a row from it on, and the amount of each.
    pub fn collateral(&self, t: &Terms) -> Result<(Asset, u8, u64), ClearingError> {
        let (l, r) = t.shape().span(self.goods.len())?;
        let limit = self.limit(t)?;
        if t.lots == 0 || t.lots > self.shape.max_quantity() {
            return Err(ClearingError::InvalidEncoding);
        }
        let (asset, span, each) = if t.sell { (self.goods[l], (r - l + 1) as u8, self.lot) } else { (self.money, 1, limit) };
        Ok((asset, span, each.checked_mul(t.lots).ok_or(ClearingError::ArithmeticOutOfBounds)?))
    }

    /// Whether `d` is the deposit of the order `t`: under its tag, of its owner, and with what the order may cost.
    pub fn backs(&self, d: &Deposit, t: &Terms) -> Result<(), ClearingError> {
        if (t.tag(), t.market, t.batch, t.owner) != (d.tag, self.id(), d.batch, d.owner) {
            return Err(ClearingError::InvalidNoteOpening);
        }
        if self.collateral(t)? != (d.asset, d.span, d.amount) {
            return Err(ClearingError::CollateralMismatch);
        }
        Ok(())
    }

    /// The order as the certificate reads it (Lean `Order.book`).
    pub fn order(&self, t: &Terms) -> Result<UnimodularOrder, ClearingError> {
        let limit = i64::try_from(self.limit(t)?).map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
        UnimodularOrder::limit(t.shape(), if t.sell { OrderSide::Sell } else { OrderSide::Buy }, limit, t.lots)
    }

    /// What an order takes out when `fill` lots of it are filled at `prices` and `back` lots of each good of its basket come back (Lean `owed`): the lots
    /// it has then, and the money it did not spend, or was paid.
    pub fn owed(&self, t: &Terms, fill: u64, prices: &[i64], back: &[u64]) -> Result<Vec<(Asset, u64)>, ClearingError> {
        let budget = if t.sell {
            0
        } else {
            i128::from(self.limit(t)?).checked_mul(i128::from(t.lots)).ok_or(ClearingError::ArithmeticOutOfBounds)?
        };
        self.pays(t.shape(), t.sell, t.lots, budget, fill, prices, back)
    }

    /// [`Self::owed`] of `lots` lots for which a buyer paid `budget` in.
    #[allow(clippy::too_many_arguments)]
    fn pays(&self, shape: BasketShape, sell: bool, lots: u64, budget: i128, fill: u64, prices: &[i64], back: &[u64]) -> Result<Vec<(Asset, u64)>, ClearingError> {
        let (l, r) = shape.span(self.goods.len())?;
        if prices.len() != self.goods.len() || back.len() != r - l + 1 || fill > lots {
            return Err(ClearingError::InvalidDimensions);
        }
        let price: i128 = prices[l..=r].iter().map(|p| *p as i128).sum();
        let gained = if sell { fill as i128 - lots as i128 } else { fill as i128 };
        let amount = |n: i128| u64::try_from(n).ok().filter(|n| *n < LIMIT).ok_or(ClearingError::ArithmeticOutOfBounds);
        let money = amount(price.checked_mul(gained).and_then(|p| budget.checked_sub(p)).ok_or(ClearingError::ArithmeticOutOfBounds)?)?;
        let lots = |b: &u64| {
            let n = i128::from(fill) + i128::from(*b);
            amount(i128::from(self.lot).checked_mul(n).ok_or(ClearingError::ArithmeticOutOfBounds)?)
        };
        let goods = self.goods[l..=r].iter().zip(back).map(|(g, b)| Ok((*g, lots(b)?))).collect::<Result<Vec<_>, ClearingError>>()?;
        Ok(std::iter::once((self.money, money)).chain(goods).filter(|x| x.1 != 0).collect())
    }

    /// Resolve a tier table index into its unit price.
    fn table_limit(&self, level: u32) -> Result<u64, ClearingError> {
        usize::try_from(level)
            .ok()
            .and_then(|l| self.table.get(l))
            .copied()
            .ok_or(ClearingError::InvalidEncoding)
    }

    /// Worst-case collateral required for a multi-tier piecewise-concave order [`TieredTerms`]:
    /// for buyers, `sum_i (table[tier_i.level] * tier_i.lots)` in money; for sellers,
    /// `lot * total_lots` across the basket span.
    pub fn collateral_tiered(&self, t: &TieredTerms) -> Result<(Asset, u8, u64), ClearingError> {
        let (l, r) = t.shape().span(self.goods.len())?;
        if t.tiers.is_empty() {
            return Err(ClearingError::InvalidEncoding);
        }
        let mut total_lots = 0u64;
        let mut total_budget = 0u128;
        let mut prev_price: Option<u64> = None;
        for &(level, lots) in &t.tiers {
            if lots == 0 {
                return Err(ClearingError::InvalidEncoding);
            }
            let p = self.table_limit(level)?;
            if let Some(prev) = prev_price {
                if p > prev {
                    return Err(ClearingError::NonConcaveValuation);
                }
            }
            prev_price = Some(p);
            total_lots = total_lots
                .checked_add(lots)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            total_budget = total_budget
                .checked_add(u128::from(p) * u128::from(lots))
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
        }
        if total_lots == 0 || total_lots > self.shape.max_quantity() {
            return Err(ClearingError::InvalidEncoding);
        }
        if t.sell {
            let amt = self
                .lot
                .checked_mul(total_lots)
                .filter(|&a| a < LIMIT)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            Ok((self.goods[l], (r - l + 1) as u8, amt))
        } else {
            let amt = u64::try_from(total_budget)
                .ok()
                .filter(|&a| a < LIMIT)
                .ok_or(ClearingError::ArithmeticOutOfBounds)?;
            Ok((self.money, 1, amt))
        }
    }

    /// Check that deposit `d` backs multi-tier order `t` under its domain-separated tag.
    pub fn backs_tiered(&self, d: &Deposit, t: &TieredTerms) -> Result<(), ClearingError> {
        if (t.tag(), t.market, t.batch, t.owner) != (d.tag, self.id(), d.batch, d.owner) {
            return Err(ClearingError::InvalidNoteOpening);
        }
        if self.collateral_tiered(t)? != (d.asset, d.span, d.amount) {
            return Err(ClearingError::CollateralMismatch);
        }
        Ok(())
    }

    /// Lift [`TieredTerms`] into a multi-tier piecewise-concave [`UnimodularOrder`].
    pub fn order_tiered(&self, t: &TieredTerms) -> Result<UnimodularOrder, ClearingError> {
        let mut tiers = Vec::with_capacity(t.tiers.len());
        for &(level, lots) in &t.tiers {
            let p = i64::try_from(self.table_limit(level)?)
                .map_err(|_| ClearingError::ArithmeticOutOfBounds)?;
            tiers.push(ValuationTier {
                limit_price: p,
                lots,
            });
        }
        UnimodularOrder::concave(
            t.shape(),
            if t.sell { OrderSide::Sell } else { OrderSide::Buy },
            tiers,
        )
    }

    /// [`Self::owed`] of a multi-tier order. Its budget is what all its lots cost at their own limits, so a lot that is filled below its
    /// limit gives the difference back.
    pub fn owed_tiered(
        &self,
        t: &TieredTerms,
        fill: u64,
        prices: &[i64],
        back: &[u64],
    ) -> Result<Vec<(Asset, u64)>, ClearingError> {
        let budget = if t.sell { 0 } else { i128::from(self.collateral_tiered(t)?.2) };
        self.pays(t.shape(), t.sell, t.total_lots()?, budget, fill, prices, back)
    }
}

/// Multi-tier piecewise-concave order terms (lifting 1-tier [`Terms`] to arbitrary descending
/// `(table_level, lots)` schedules backed by one escrowed deposit).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TieredTerms {
    pub market: Hash,
    pub batch: u64,
    pub owner: Hash,
    pub sell: bool,
    pub basket: (u8, u8),
    /// `(price_table_index, lots)` steps ordered from highest marginal price downward.
    pub tiers: Vec<(u32, u64)>,
    pub salt: Hash,
}

impl TieredTerms {
    pub fn shape(&self) -> BasketShape {
        BasketShape::IntervalBasket {
            start: usize::from(self.basket.0),
            end: usize::from(self.basket.1),
        }
    }

    pub fn total_lots(&self) -> Result<u64, ClearingError> {
        self.tiers.iter().try_fold(0u64, |acc, &(_, lots)| {
            acc.checked_add(lots)
                .ok_or(ClearingError::ArithmeticOutOfBounds)
        })
    }

    /// Domain-separated BLAKE3 tag bound into the deposit commitment.
    pub fn tag(&self) -> Hash {
        let mut tier_bytes = Vec::with_capacity(self.tiers.len() * 12);
        for &(level, lots) in &self.tiers {
            tier_bytes.extend(level.to_le_bytes());
            tier_bytes.extend(lots.to_le_bytes());
        }
        let header = [
            u8::from(self.sell),
            self.basket.0,
            self.basket.1,
        ];
        hash(&[
            b"pqtr/settle/tiered-terms/v1",
            &self.market,
            &self.batch.to_le_bytes(),
            &self.owner,
            &header,
            &(self.tiers.len() as u64).to_le_bytes(),
            &tier_bytes,
            &self.salt,
        ])
    }
}

/// One listed multi-tier order in a [`TieredResolution`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TieredListed {
    pub deposit: Hash,
    pub terms: TieredTerms,
    pub fill: u64,
}

/// Verified multi-tier clearing resolution for one batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TieredResolution {
    pub batch: u64,
    pub listed: Vec<TieredListed>,
    pub prices: Vec<i64>,
    pub sets: i64,
    pub left: Vec<u64>,
    pub least: Vec<TightArc>,
}

impl TieredResolution {
    pub fn digest(&self, market: &Hash) -> Hash {
        let mut listed = Vec::with_capacity(self.listed.len() * (64 + 8));
        for l in &self.listed {
            listed.extend([l.deposit, l.terms.tag()].concat());
            listed.extend(l.fill.to_le_bytes());
        }
        let numbers = [self.batch, self.listed.len() as u64, self.sets as u64]
            .into_iter()
            .chain(self.prices.iter().map(|p| *p as u64));
        let numbers: Vec<u8> = numbers
            .chain(self.left.iter().copied())
            .flat_map(u64::to_le_bytes)
            .collect();
        hash(&[b"pqtr/settle/tiered-result/v1", market, &numbers, &listed])
    }
}

/// A deposit as it is paid in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Deposit {
    pub batch: u64,
    pub asset: Asset,
    /// How many goods it has, in a row from `asset` on: 1 but of a bundle for sale.
    pub span: u8,
    /// Of each.
    pub amount: u64,
    /// Whose signature takes out what it comes to.
    pub owner: Hash,
    /// [`Terms::tag`] of what it is for.
    pub tag: Hash,
    pub salt: [u8; 24],
}

impl Deposit {
    /// The note's commitment, which is the deposit's name in the account.
    pub fn commitment(&self, market: &Market) -> Hash {
        let asset_id = market.note_asset(self.asset, self.span);
        DrgPool5Note { asset_id, amount: self.amount, owner_root: self.owner, app_tag: self.tag, salt: self.salt }.commitment()
    }

    /// Its assets and amounts (Lean `Deposit.held`). `None`: it is of none of the market's.
    pub fn held(&self, market: &Market) -> Option<Vec<(Asset, u64)>> {
        if self.asset == market.money {
            return (self.span == 1).then(|| vec![(self.asset, self.amount)]);
        }
        let at = market.goods.iter().position(|g| *g == self.asset)?;
        let goods = market.goods.get(at..at + usize::from(self.span)).filter(|g| !g.is_empty())?;
        Some(goods.iter().map(|g| (*g, self.amount)).collect())
    }
}

/// Where a deposit is (Lean `Entry`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stage {
    /// This has come of it (Lean `PartStep.more`). It has no part in a batch, and its owner takes it out at any time.
    Paying(Vec<(Asset, u64)>),
    Waiting,
    /// Its batch was resolved without it.
    Passed,
    /// Its order was filled, and comes to this.
    Filled(Vec<(Asset, u64)>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub deposit: Deposit,
    pub stage: Stage,
}

impl Entry {
    fn payout(&self, market: &Market, now: u64) -> Result<Cow<'_, [(Asset, u64)]>, ClearingError> {
        match &self.stage {
            Stage::Filled(owed) | Stage::Paying(owed) => Ok(Cow::Borrowed(owed)),
            Stage::Waiting if !market.window(self.deposit.batch).is_some_and(|(_, dead)| now >= dead) => Err(ClearingError::NoExit),
            Stage::Passed | Stage::Waiting => self.deposit.held(market).map(Cow::Owned).ok_or(ClearingError::CollateralMismatch),
        }
    }

    /// Amounts a single deposit can withdraw, using the same deadlines and totals as [`State::leave`].
    pub fn quote_leave(&self, market: &Market, now: u64) -> Result<BTreeMap<Asset, u64>, ClearingError> {
        let mut out = BTreeMap::new();
        add_payout(&mut out, &self.payout(market, now)?)?;
        Ok(out)
    }
}

fn add_payout(out: &mut BTreeMap<Asset, u64>, takes: &[(Asset, u64)]) -> Result<(), ClearingError> {
    for &(a, n) in takes {
        let sum = out.entry(a).or_default();
        *sum = sum.checked_add(n).filter(|n| *n < LIMIT).ok_or(ClearingError::ArithmeticOutOfBounds)?;
    }
    Ok(())
}

/// An order of a batch, opened, with the lots it is filled by: those a buyer gets, or a seller keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Listed {
    pub deposit: Hash,
    pub terms: Terms,
    pub fill: u64,
}

/// What a batch comes to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Resolution {
    pub batch: u64,
    /// By rising commitments.
    pub listed: Vec<Listed>,
    /// Of a lot of each good.
    pub prices: Vec<i64>,
    /// Complete sets the venue mints, or merges when below zero.
    pub sets: i64,
    /// Lots of each good that nobody took. They have no price, and go to the venue.
    pub left: Vec<u64>,
    /// That no lower prices clear the batch.
    pub least: Vec<TightArc>,
}

impl Resolution {
    /// Its orders as [`shared_back`] has them.
    pub fn sales(&self) -> Vec<(bool, (u8, u8), u64, u64)> {
        self.listed.iter().map(|l| (l.terms.sell, l.terms.basket, l.terms.lots, l.fill)).collect()
    }

    /// What the committee signs.
    pub fn digest(&self, market: &Hash) -> Hash {
        let mut listed = Vec::with_capacity(self.listed.len() * (64 + 8));
        for l in &self.listed {
            listed.extend([l.deposit, l.terms.tag()].concat());
            listed.extend(l.fill.to_le_bytes());
        }
        let numbers = [self.batch, self.listed.len() as u64, self.sets as u64].into_iter().chain(self.prices.iter().map(|p| *p as u64));
        let numbers: Vec<u8> = numbers.chain(self.left.iter().copied()).flat_map(u64::to_le_bytes).collect();
        hash(&[b"pqtr/settle/result/v2", market, &numbers, &listed])
    }
}

/// The lots of each good of its basket that each listed order has back, of `left` that nobody took: a venue keeps the `sets` it minted, and sellers of the good have
/// the rest in the order they are listed, none more than it sold (Lean `FillsAll.give`). An order is whether it sells, its first and last good, its lots and its
/// fill. `None`: more is left than was sold.
pub fn shared_back(listed: &[(bool, (u8, u8), u64, u64)], left: &[u64], sets: i64) -> Option<Vec<Vec<u64>>> {
    let mut left: Vec<u64> = left.iter().map(|n| n.saturating_sub(sets.max(0) as u64)).collect();
    let one = |(sell, (first, last), lots, fill): &(bool, (u8, u8), u64, u64)| {
        let sold = if *sell { lots.checked_sub(*fill)? } else { 0 };
        let goods = left.get_mut(usize::from(*first)..=usize::from(*last))?;
        Some(goods.iter_mut().map(|n| { let b = sold.min(*n); *n -= b; b }).collect())
    };
    let back = listed.iter().map(one).collect::<Option<_>>()?;
    left.iter().all(|n| *n == 0).then_some(back)
}

impl Thing for Entry {
    fn write(&self, out: &mut Vec<u8>) {
        let Entry { deposit: d, stage } = self;
        out.extend([&d.owner[..], &d.tag, &d.salt].concat());
        [d.batch, d.asset, d.span.into(), d.amount].iter().for_each(|w| out.extend(w.to_le_bytes()));
        let (kind, owed) = match stage {
            Stage::Waiting => (0u64, &[][..]),
            Stage::Passed => (1, &[][..]),
            Stage::Filled(owed) => (2, &owed[..]),
            Stage::Paying(came) => (3, &came[..]),
        };
        [kind, owed.len() as u64].iter().chain(owed.iter().flat_map(|(a, n)| [a, n])).for_each(|w| out.extend(w.to_le_bytes()));
    }

    fn read(b: &mut &[u8]) -> Option<Self> {
        let (owner, tag, salt) = (take(b)?, take(b)?, take(b)?);
        let deposit = Deposit { batch: word(b)?, asset: word(b)?, span: word(b)?.try_into().ok()?, amount: word(b)?, owner, tag, salt };
        let (kind, owed) = (word(b)?, word(b)?);
        let owed = (0..owed).map(|_| Some((word(b)?, word(b)?))).collect::<Option<Vec<_>>>()?;
        let stage = match (kind, owed.is_empty()) {
            (0, true) => Stage::Waiting,
            (1, true) => Stage::Passed,
            (2, _) => Stage::Filled(owed),
            (3, false) => Stage::Paying(owed),
            _ => return None,
        };
        Some(Entry { deposit, stage })
    }
}

fn take<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
    let (x, rest) = b.split_first_chunk()?;
    *b = rest;
    Some(*x)
}

fn word(b: &mut &[u8]) -> Option<u64> {
    take::<8>(b).map(u64::from_le_bytes)
}

impl From<Unseen> for ClearingError {
    fn from(_: Unseen) -> Self {
        ClearingError::Unseen
    }
}

/// The deposits in the account, by commitment (Lean `State.entries`): those that wait for their batches, and the others aside. What the account holds of each asset is its port in the ledger.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    waiting: BTreeMap<Hash, Entry>,
    /// Filled, passed over, or not whole yet.
    others: Aside<Entry>,
}

impl State {
    /// All deposits that are here.
    pub fn entries(&self) -> impl Iterator<Item = (&Hash, &Entry)> + Clone {
        self.waiting.iter().chain(self.others.iter())
    }

    /// The path authenticating a deposit outside the waiting list, from the leaf up.
    pub fn resolved_path(&self, name: &Hash) -> Option<Vec<Hash>> {
        self.others.path(name)
    }

    /// The deposit with this name, if it is here.
    pub fn entry(&self, name: &Hash) -> Option<&Entry> {
        self.waiting.get(name).or_else(|| self.others.get(name).ok().flatten())
    }

    pub fn waits(&self, deposit: &Hash, batch: u64) -> bool {
        self.waiting.get(deposit).is_some_and(|e| e.deposit.batch == batch)
    }

    /// The deposits that wait for batch `b`, by rising commitments.
    pub fn waiting(&self, b: u64) -> impl Iterator<Item = &Hash> {
        self.waiting.iter().filter(move |(_, e)| e.deposit.batch == b).map(|(name, _)| name)
    }

    fn write_waiting(&self, out: &mut Vec<u8>) {
        out.extend((self.waiting.len() as u64).to_le_bytes());
        for (name, e) in &self.waiting {
            out.extend(name);
            e.write(out);
        }
    }

    /// What the state's commitment is of: the deposits that wait, and the root of the others.
    pub fn committed(&self) -> Vec<u8> {
        let mut out = vec![];
        self.write_waiting(&mut out);
        out.extend(self.others.root());
        out
    }

    /// What a receiver is shown of this state, to follow it to `after` by a move of the deposits `names`: all that wait, and of the others those that the move is about.
    pub fn part(&self, names: &[Hash], after: &State) -> State {
        State { waiting: self.waiting.clone(), others: self.others.part(names.iter().copied(), &after.others) }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = vec![];
        self.write_waiting(&mut out);
        self.others.write(&mut out);
        out
    }

    /// Read [`Self::to_bytes`]. Each deposit is under its own name.
    pub fn from_bytes(market: &Market, mut b: &[u8]) -> Option<Self> {
        let b = &mut b;
        let mut waiting = BTreeMap::new();
        for _ in 0..word(b)? {
            let name = take(b)?;
            if waiting.last_key_value().is_some_and(|(last, _)| *last >= name) {
                return None;
            }
            waiting.insert(name, Entry::read(b)?);
        }
        let s = State { waiting, others: Aside::read(b)? };
        let placed = s.waiting.values().all(|e| e.stage == Stage::Waiting) && s.others.iter().all(|(n, e)| e.stage != Stage::Waiting && !s.waiting.contains_key(n));
        (b.is_empty() && placed && s.entries().all(|(n, e)| e.deposit.commitment(market) == *n)).then_some(s)
    }

    /// Let `d` wait for its batch, under its name. Where [`MOST_WAITING`] of its side do, the one with the least in it makes room if `d` has more: it is over, as one that was passed over (Lean
    /// `enter`).
    fn seat(&mut self, market: &Market, name: Hash, d: Deposit, completing: bool) -> Result<(), ClearingError> {
        let side = |x: &Deposit| (x.batch, x.asset == market.money);
        let mut count = 0;
        let least = self.waiting.iter()
            .filter(|(_, e)| side(&e.deposit) == side(&d))
            .inspect(|_| count += 1)
            .min_by_key(|(n, e)| (e.deposit.amount, **n))
            .map(|(n, e)| (*n, e.deposit));
        // The last payment and any eviction must succeed together, even on a partial tree.
        let mut changes = Vec::new();
        if completing {
            changes.push((name, None));
        }
        let evicted = if count >= MOST_WAITING {
            let (out, deposit) = least.filter(|(_, x)| x.amount < d.amount).ok_or(ClearingError::NoRoom)?;
            changes.push((out, Some(Entry { deposit, stage: Stage::Passed })));
            Some(out)
        } else {
            None
        };
        if !changes.is_empty() {
            self.others.change_all(changes)?;
        }
        if let Some(out) = evicted {
            self.waiting.remove(&out);
        }
        self.waiting.insert(name, Entry { deposit: d, stage: Stage::Waiting });
        Ok(())
    }

    /// Lean `Step.payIn`: the deposit's name. With `only`, the part of it that is of that asset (`PartStep.begin`, `more`, `enter`): it waits when all are
    /// there. The caller sees to it that the account is paid. The state is as it was when it is refused.
    pub fn pay_in(&mut self, market: &Market, now: u64, d: Deposit, only: Option<Asset>) -> Result<Hash, ClearingError> {
        market.validate()?;
        if market.window(d.batch).is_none_or(|(closes, _)| now >= closes) {
            return Err(ClearingError::OutsideWindow);
        }
        let held = d.held(market).filter(|_| d.amount != 0 && d.amount < LIMIT).ok_or(ClearingError::CollateralMismatch)?;
        let name = d.commitment(market);
        let previous = match self.others.get(&name)?.map(|e| &e.stage) {
            None if !self.waiting.contains_key(&name) => None,
            Some(Stage::Paying(came)) => Some(came),
            _ => return Err(ClearingError::DuplicateDeposit),
        };
        // A whole fresh payment needs neither a second lookup nor a list of instalments.
        if previous.is_none() && only.is_none() {
            self.seat(market, name, d, false)?;
            return Ok(name);
        }
        let part = held.iter().filter(|h| only.is_none_or(|a| h.0 == a));
        let mut came = previous.cloned().unwrap_or_default();
        for &item in part {
            if previous.is_some_and(|paid| paid.contains(&item)) {
                return Err(ClearingError::DuplicateDeposit);
            }
            came.push(item);
        }
        if came.len() == previous.map_or(0, Vec::len) {
            return Err(ClearingError::CollateralMismatch);
        }
        if came.len() == held.len() {
            self.seat(market, name, d, previous.is_some())?;
        } else {
            self.others.put(name, Entry { deposit: d, stage: Stage::Paying(came) })?;
        }
        Ok(name)
    }

    /// The orders of a batch, checked against its deposits.
    fn book<'a, T: Opened + 'a>(&self, market: &Market, batch: u64, listed: impl Iterator<Item = (&'a Hash, &'a T)>) -> Result<Vec<UnimodularOrder>, ClearingError> {
        let mut last = None;
        listed
            .map(|(deposit, terms)| {
                if last.replace(*deposit).is_some_and(|l| l >= *deposit) || !self.waits(deposit, batch) {
                    return Err(ClearingError::NoSuchDeposit);
                }
                terms.backed_by(market, &self.waiting[deposit].deposit)?;
                terms.order(market)
            })
            .collect()
    }

    /// Lean `Step.resolve`: what comes into the account of each asset, for the venue's sets. The state is as it was when it is refused.
    pub fn resolve(&mut self, market: &Market, now: u64, r: &Resolution) -> Result<Vec<(Asset, i64)>, ClearingError> {
        let listed: Vec<_> = r.listed.iter().map(|l| (&l.deposit, &l.terms, l.fill)).collect();
        self.settle(market, now, &Outcome { batch: r.batch, listed, prices: &r.prices, sets: r.sets, left: &r.left, least: &r.least })
    }

    fn settle<T: Opened>(&mut self, market: &Market, now: u64, r: &Outcome<'_, T>) -> Result<Vec<(Asset, i64)>, ClearingError> {
        market.validate()?;
        if market.window(r.batch).is_none_or(|(closes, dead)| now < closes || now >= dead) {
            return Err(ClearingError::OutsideWindow);
        }
        let k = market.goods.len();
        if [r.prices.len(), r.left.len()] != [k; 2] {
            return Err(ClearingError::InvalidDimensions);
        }
        let orders = self.book(market, r.batch, r.listed.iter().map(|l| (l.0, l.1)))?;
        let dual = |o: &UnimodularOrder| Ok(DualOrderWitness { indirect_utility: o.evaluate_at_prices(r.prices)?.0 });
        let cert = WalrasianCertificate {
            prices: r.prices.to_vec(),
            lot_allocations: r.listed.iter().map(|l| l.2).collect(),
            dual_witnesses: orders.iter().map(dual).collect::<Result<_, ClearingError>>()?,
            venue_minted_sets: r.sets,
            free_disposal: r.left.to_vec(),
        };
        verify_walrasian_certificate(k, &orders, &vec![0; k], market.facility, &cert, false)?;
        verify_least_prefix_witness(k, &orders, market.facility, &cert, r.least)?;
        let sales = r.listed.iter().map(|(_, t, fill)| t.sale(*fill)).collect::<Result<Vec<_>, _>>()?;
        let back = shared_back(&sales, r.left, r.sets).ok_or(ClearingError::InvalidDimensions)?;
        let owed = r.listed.iter().zip(&back).map(|((_, t, fill), b)| t.owed(market, *fill, r.prices, b)).collect::<Result<Vec<_>, _>>()?;
        let cross = cross(market, r.prices, r.sets, r.left)?;
        let mut filled: BTreeMap<Hash, Vec<(Asset, u64)>> = r.listed.iter().map(|l| *l.0).zip(owed).collect();
        let over: Vec<(Hash, Stage)> = self
            .waiting(r.batch)
            .map(|name| (*name, filled.remove(name).map_or(Stage::Passed, Stage::Filled)))
            .collect();
        // One that comes to nothing has nothing to wait for.
        let kept = over
            .iter()
            .filter(|(_, stage)| !matches!(stage, Stage::Filled(owed) if owed.is_empty()))
            .map(|(name, stage)| (*name, Entry { deposit: self.waiting[name].deposit, stage: stage.clone() }))
            .collect();
        self.others.put_all(kept)?;
        over.iter().for_each(|(name, _)| {
            self.waiting.remove(name);
        });
        Ok(cross)
    }

    /// Check all claims, including the totals of assets left behind, before changing either map.
    fn withdraw(
        &mut self,
        market: &Market,
        now: u64,
        names: &[Hash],
        only: Option<Asset>,
    ) -> Result<(Hash, Vec<(Asset, u64)>), ClearingError> {
        let mut seen = std::collections::BTreeSet::new();
        let mut changes = Vec::with_capacity(names.len());
        let mut out: BTreeMap<Asset, u64> = BTreeMap::new();
        let mut owner = None;
        for &name in names {
            if !seen.insert(name) {
                return Err(ClearingError::NoSuchDeposit);
            }
            let waiting = self.waiting.get(&name);
            let entry = match waiting {
                Some(e) => e,
                None => self.others.get(&name)?.ok_or(ClearingError::NoSuchDeposit)?,
            };
            let d = entry.deposit;
            let takes = entry.payout(market, now)?;
            if *owner.get_or_insert(d.owner) != d.owner {
                return Err(ClearingError::NoExit);
            }
            add_payout(&mut out, &takes)?;
            let mut takes = if only.is_some() { takes.into_owned() } else { Vec::new() };
            takes.retain(|&(a, _)| only != Some(a));
            if !takes.is_empty() {
                let stage = if matches!(&entry.stage, Stage::Paying(_)) { Stage::Paying(takes) } else { Stage::Filled(takes) };
                changes.push((name, Some(Entry { deposit: d, stage })));
            } else if waiting.is_none() {
                changes.push((name, None));
            }
        }
        let owner = owner.ok_or(ClearingError::NoSuchDeposit)?;
        let paid = match only {
            Some(asset) => vec![(asset, out.remove(&asset).ok_or(ClearingError::NoSuchDeposit)?)],
            None => out.into_iter().collect(),
        };
        self.others.change_all(changes)?;
        for name in names {
            self.waiting.remove(name);
        }
        Ok((owner, paid))
    }

    /// Lean `Step.settle` and `Step.refund`, of deposits of one owner: the owner, and what they take out.
    pub fn leave(&mut self, market: &Market, now: u64, names: &[Hash]) -> Result<(Hash, Vec<(Asset, u64)>), ClearingError> {
        self.withdraw(market, now, names, None)
    }

    /// The part of [`Self::leave`] that is of `asset`: a ledger whose transactions move one asset beside its money pays a filled order in as many (Lean
    /// `PartStep`). A deposit is gone with the last of it.
    pub fn leave_part(&mut self, market: &Market, now: u64, names: &[Hash], asset: Asset) -> Result<(Hash, u64), ClearingError> {
        let (owner, paid) = self.withdraw(market, now, names, Some(asset))?;
        Ok((owner, paid[0].1))
    }

    /// What the deposits may take out (Lean `claims`): what the account must hold.
    pub fn claims(&self, market: &Market) -> BTreeMap<Asset, u128> {
        let mut all = BTreeMap::new();
        for (_, Entry { deposit: d, stage }) in self.entries() {
            let claim = if let Stage::Filled(owed) | Stage::Paying(owed) = stage { owed.clone() } else { d.held(market).unwrap_or_default() };
            claim.iter().for_each(|(a, n)| *all.entry(*a).or_default() += *n as u128);
        }
        all
    }

    /// Clear batch `batch` with the orders `opened`, by their deposits' names. Those that are not the deposits' are an error: who lists orders
    /// leaves them out.
    pub fn clear(&self, market: &Market, batch: u64, opened: &BTreeMap<Hash, Terms>) -> Result<Resolution, ClearingError> {
        market.validate()?;
        let mut listed: Vec<Listed> = opened.iter().map(|(deposit, terms)| Listed { deposit: *deposit, terms: *terms, fill: 0 }).collect();
        let orders = self.book(market, batch, opened.iter())?;
        let k = market.goods.len();
        let s = solve_unimodular_equilibrium(k, &orders, &vec![0; k], market.facility)?;
        listed.iter_mut().zip(&s.certificate.lot_allocations).for_each(|(l, z)| l.fill = *z);
        let c = s.certificate;
        Ok(Resolution { batch, listed, prices: c.prices, sets: c.venue_minted_sets, left: c.free_disposal, least: s.least_prefix_witness })
    }

    /// Clear batch `batch` over multi-tier piecewise-concave [`TieredTerms`] schedules.
    pub fn clear_tiered(
        &self,
        market: &Market,
        batch: u64,
        opened: &BTreeMap<Hash, TieredTerms>,
    ) -> Result<TieredResolution, ClearingError> {
        market.validate()?;
        let mut listed: Vec<TieredListed> = opened
            .iter()
            .map(|(deposit, terms)| TieredListed {
                deposit: *deposit,
                terms: terms.clone(),
                fill: 0,
            })
            .collect();
        let orders = self.book(market, batch, opened.iter())?;
        let k = market.goods.len();
        let s = solve_unimodular_equilibrium(k, &orders, &vec![0; k], market.facility)?;
        listed
            .iter_mut()
            .zip(&s.certificate.lot_allocations)
            .for_each(|(l, z)| l.fill = *z);
        let c = s.certificate;
        Ok(TieredResolution {
            batch,
            listed,
            prices: c.prices,
            sets: c.venue_minted_sets,
            left: c.free_disposal,
            least: s.least_prefix_witness,
        })
    }

    /// [`Self::resolve`] of a batch of multi-tier orders.
    pub fn resolve_tiered(
        &mut self,
        market: &Market,
        now: u64,
        r: &TieredResolution,
    ) -> Result<Vec<(Asset, i64)>, ClearingError> {
        let listed: Vec<_> = r.listed.iter().map(|l| (&l.deposit, &l.terms, l.fill)).collect();
        self.settle(market, now, &Outcome { batch: r.batch, listed, prices: &r.prices, sets: r.sets, left: &r.left, least: &r.least })
    }
}

/// What a resolution says, whatever the kind of its orders: by rising commitments the deposit, its terms and its fill.
struct Outcome<'a, T> {
    batch: u64,
    listed: Vec<(&'a Hash, &'a T, u64)>,
    prices: &'a [i64],
    sets: i64,
    left: &'a [u64],
    least: &'a [TightArc],
}

/// An order as it is opened to be cleared.
trait Opened {
    /// Whether `d` is its deposit.
    fn backed_by(&self, market: &Market, d: &Deposit) -> Result<(), ClearingError>;
    fn order(&self, market: &Market) -> Result<UnimodularOrder, ClearingError>;
    /// As [`shared_back`] has it.
    fn sale(&self, fill: u64) -> Result<(bool, (u8, u8), u64, u64), ClearingError>;
    fn owed(&self, market: &Market, fill: u64, prices: &[i64], back: &[u64]) -> Result<Vec<(Asset, u64)>, ClearingError>;
}

impl Opened for Terms {
    fn backed_by(&self, market: &Market, d: &Deposit) -> Result<(), ClearingError> {
        market.backs(d, self)
    }
    fn order(&self, market: &Market) -> Result<UnimodularOrder, ClearingError> {
        market.order(self)
    }
    fn sale(&self, fill: u64) -> Result<(bool, (u8, u8), u64, u64), ClearingError> {
        Ok((self.sell, self.basket, self.lots, fill))
    }
    fn owed(&self, market: &Market, fill: u64, prices: &[i64], back: &[u64]) -> Result<Vec<(Asset, u64)>, ClearingError> {
        market.owed(self, fill, prices, back)
    }
}

impl Opened for TieredTerms {
    fn backed_by(&self, market: &Market, d: &Deposit) -> Result<(), ClearingError> {
        market.backs_tiered(d, self)
    }
    fn order(&self, market: &Market) -> Result<UnimodularOrder, ClearingError> {
        market.order_tiered(self)
    }
    fn sale(&self, fill: u64) -> Result<(bool, (u8, u8), u64, u64), ClearingError> {
        Ok((self.sell, self.basket, self.total_lots()?, fill))
    }
    fn owed(&self, market: &Market, fill: u64, prices: &[i64], back: &[u64]) -> Result<Vec<(Asset, u64)>, ClearingError> {
        market.owed_tiered(self, fill, prices, back)
    }
}

/// What comes into the account when a batch is resolved (Lean `cross`): the venue's sets, less those that nobody took, for their price.
fn cross(market: &Market, prices: &[i64], sets: i64, left: &[u64]) -> Result<Vec<(Asset, i64)>, ClearingError> {
    let amount = |n: Option<i128>| {
        n.and_then(|n| i64::try_from(n).ok()).filter(|n| n.unsigned_abs() < LIMIT).ok_or(ClearingError::ArithmeticOutOfBounds)
    };
    let price: i128 = prices.iter().map(|p| *p as i128).sum();
    let mut out = vec![(market.money, amount((sets as i128).checked_mul(-price))?)];
    for (g, l) in market.goods.iter().zip(left) {
        let unsold = i128::from(*l).min(i128::from(sets).max(0));
        out.push((*g, amount((sets as i128 - unsold).checked_mul(market.lot as i128))?));
    }
    out.retain(|x| x.1 != 0);
    Ok(out)
}

#[cfg(test)]
#[path = "account_tests.rs"]
mod tests;

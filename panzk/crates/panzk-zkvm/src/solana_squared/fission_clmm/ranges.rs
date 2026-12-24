// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whose the liquidity of a concentrated pool is (Lean `PanZk.Zkvm.ProofFission.ClmmRange`, `ClmmRangeSound`, `ClmmRangeLeg`).
//!
//! The pool's account is a [`Ranged`]: the [`ClmmPool`] that orders trade with, what a unit of liquidity earned above each tick, and the
//! ranges. The ticks and the liquidity in force are what the ranges make them. A leg of the account is of orders ([`OrdersLeg`]) or one
//! [`Act`] on a range ([`RangeLeg`]):
//!
//! * [`Act::Mint`]: a range, paid for by the transaction. The payer says what it pays at most, since the price can move until then, and what
//!   the liquidity does not need is owed back to the range;
//! * [`Act::Burn`]: the owner takes liquidity out. What that comes to at the price, and the range's fees so far, are owed to it. With no
//!   liquidity it takes the fees alone;
//! * [`Act::Collect`]: the owner takes out what the range is owed. That is a number both sides know before, so an account can sign for it.
//!
//! **Fees** go to the ranges in force where and when they were paid: an order's fee is divided among its lanes by the lamports each moved. A
//! receiver of an [`OrdersLeg`] has the pool and the orders, walks them itself, and compares where they end with what the proof is of (Lean
//! `leg_is_trades`). The book is as it is without ranges, and its lanes hash nothing for them.
//!
//! **Everybody can leave** at any time, whatever the others did: what the account holds covers every range at once, because each amount is
//! rounded for the pool (Lean `every_range_leaves`, `Runs.good`). When the last range at the price leaves, the pool takes no orders until somebody
//! makes one there.

use dsig_binfield::BinZkProfile;
pub use panzk_unimodular_clearing::range_ticket::{self as ticket, Wanted};

use super::super::operator::signed_by;
use super::super::shielded_amm::Opening;
use super::super::step::{LIMIT, Root, chain, h, narrow, short};
use super::super::{Digest, LegStatement};
use super::{ClmmKey, ClmmLeg, ClmmOrder, ClmmPool, Outcome, PRICE_LIMIT, Pool, Tick, Wide, lamports_between, moved, mul, small, tokens_between, words};
use crate::sem_vm::SemVmError;

/// The fixed ticks at the ends of all prices (Lean `bottom`, `top`). A range is between them.
pub const BOTTOM: u128 = 1;
pub const TOP: u128 = PRICE_LIMIT - 1;
/// Ranges a pool takes: each has two ticks at most, and a proof has a lane for a tick.
pub const MOST_RANGES: usize = 256;
const RANGES_TAG: Root = [u64::from_le_bytes(*b"clm-rngs"), 0, 0, 0];

/// Liquidity between two square-root prices (Lean `Range`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    /// Its name in the pool.
    pub id: u64,
    /// Whose signature takes it out.
    pub owner: [u8; 32],
    pub lower: u128,
    pub upper: u128,
    pub liquidity: u64,
    /// What a unit of liquidity between its ends had earned when its fees were last taken out: lamports in Q64.64.
    pub seen: u128,
    /// Lamports and tokens it is owed beside its liquidity.
    pub owed: [u64; 2],
    /// How many times its owner has signed for it.
    pub acts: u64,
}

impl Range {
    fn words(&self) -> [Root; 4] {
        let ([a, b], [c, d], [e, f]) = (words(self.lower), words(self.upper), words(self.seen));
        let owner = std::array::from_fn(|i| u64::from_le_bytes(self.owner[8 * i..8 * i + 8].try_into().expect("8 bytes")));
        [owner, [self.id, self.liquidity, self.owed[0], self.owed[1]], [a, b, c, d], [e, f, self.acts, 0]]
    }
}

/// `liquidity * grown / 2^64`, rounded down.
fn part(liquidity: u64, grown: u128) -> Option<u64> {
    let p = mul(&[liquidity], &words(grown));
    small(&[p[1], p[2], p[3], 0])
}

fn both(a: Wide, b: Wide) -> Option<[u64; 2]> {
    Some([small(&a).filter(|n| *n < LIMIT)?, small(&b).filter(|n| *n < LIMIT)?])
}

/// The lamports and tokens that `liquidity` between two prices is at `price`: rounded up, what making it takes, or down, what it comes to
/// (Lean `needs`, `comes`). `None`: over the limit of amounts.
pub fn amounts(liquidity: u64, lower: u128, upper: u128, price: u128, up: bool) -> Option<[u64; 2]> {
    if lower == 0 || lower > upper {
        return None;
    }
    let at = price.clamp(lower, upper);
    both(lamports_between(liquidity, lower, at, up), tokens_between(liquidity, at, upper, up))
}

/// The most liquidity between two prices that `most` lamports and tokens can make at `price`.
pub fn liquidity_for(lower: u128, upper: u128, price: u128, most: [u64; 2]) -> u64 {
    if lower == 0 || lower >= upper || upper >= PRICE_LIMIT || most.iter().any(|n| *n >= LIMIT) {
        return 0;
    }
    let at = price.clamp(lower, upper);
    let cap = |w: Wide| small(&w).map_or(LIMIT - 1, |n| n.min(LIMIT - 1));
    let [l0, l1] = words(at - lower);
    let [t0, t1] = words(upper - at);
    let by_lamports = if at == lower { LIMIT - 1 } else { cap(super::div(&[0, most[0], 0, 0], &[l0, l1, 0, 0], false)) };
    let by_tokens = if at == upper { LIMIT - 1 } else { cap(super::div(&mul(&mul(&words(upper), &words(at)), &[most[1]]), &[0, t0, t1, 0], false)) };
    by_lamports.min(by_tokens)
}

/// A pool and whose it is (Lean `Ranged`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ranged {
    /// As the ranges make it (Lean `Ranged.pool`).
    pub pool: ClmmPool,
    /// Beside each tick, what a unit of liquidity earned while the price was between it and the next.
    pub grown: Vec<u128>,
    /// By rising names.
    pub ranges: Vec<Range>,
    /// The next range's name.
    pub next: u64,
}

/// What a leg that moves no range knows of them.
pub fn ranges_root(ranges: &[Range], next: u64) -> Root {
    h(chain(&ranges.iter().flat_map(Range::words).collect::<Vec<_>>()), [next, ranges.len() as u64, 0, 0])
}

/// What is hashed beside the pool's own commitment, from the inside out.
fn beside(grown: &[u128], ranges: &Root) -> [Root; 3] {
    let grown: Vec<Root> = grown.iter().map(|g| [words(*g)[0], words(*g)[1], 0, 0]).collect();
    [chain(&grown), *ranges, RANGES_TAG]
}

/// The commitment of an account whose pool is `pool`.
fn commit(pool: &ClmmPool, grown: &[u128], ranges: &Root) -> Root {
    beside(grown, ranges).into_iter().fold(pool.commitment(), h)
}

/// What a lane of an order moved in lamports, above which tick, and the liquidity in force (Lean `Lane`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Lane {
    pub tick: usize,
    pub liquidity: u64,
    pub lamports: u64,
}

/// The fee of an order to the lanes that earned it (Lean `credit`). `None`: more than a tick's number has room for, which takes `2^64` lamports of fees.
fn credit(grown: &mut [u128], lanes: &[Lane], fee: u64) -> Option<()> {
    let all: u128 = lanes.iter().map(|l| u128::from(l.lamports)).sum();
    for l in lanes.iter().filter(|_| all != 0) {
        let share = u128::from(fee) * u128::from(l.lamports) / all;
        let g = &mut grown[l.tick];
        *g = g.checked_add((share << 64) / u128::from(l.liquidity))?;
    }
    Some(())
}

/// The walk of `orders` on `pool` with what they earn above each tick: the pool after, and what each was paid.
fn walk(key: &ClmmKey, pool: &ClmmPool, grown: &mut [u128], orders: &[ClmmOrder]) -> Option<(ClmmPool, Vec<u64>)> {
    if grown.len() != pool.ticks.len() || !pool.ok() {
        return None;
    }
    let mut after = pool.clone();
    let mut paid = Vec::with_capacity(orders.len());
    for o in orders {
        let had = after.reserves.fees;
        let t = after.take(&key.terms, o)?;
        if t.paid != 0 {
            credit(grown, &t.lanes, after.reserves.fees - had)?;
        }
        paid.push(t.paid);
    }
    Some((after, paid))
}

impl Ranged {
    /// A pool that has nothing yet, at a price between [`BOTTOM`] and [`TOP`] (Lean `start`).
    pub fn start(sqrt_price: u128) -> Option<Self> {
        let ticks = vec![Tick { sqrt_price: BOTTOM, net: 0 }, Tick { sqrt_price: TOP, net: 0 }];
        let pool = ClmmPool { reserves: Pool { lamports: 0, tokens: 0, fees: 0, withheld: 0 }, sqrt_price, liquidity: 0, tick: 0, ticks };
        (BOTTOM..TOP).contains(&sqrt_price).then_some(Ranged { pool, grown: vec![0; 2], ranges: vec![], next: 0 })
    }

    pub fn commitment(&self) -> Root {
        commit(&self.pool, &self.grown, &ranges_root(&self.ranges, self.next))
    }

    /// The way from the commitment down to the block that begins with the root of the price: through the ranges to the pool, and on by [`ClmmPool::SPOT`].
    pub const SPOT: [bool; 6] = {
        let [a, b, c] = ClmmPool::SPOT;
        [false, false, false, a, b, c]
    };

    /// The two sides of a digest that is on that way.
    pub fn sides(&self, x: &Root) -> Option<[Root; 2]> {
        let mut left = self.pool.commitment();
        let above = beside(&self.grown, &ranges_root(&self.ranges, self.next)).into_iter().find_map(|right| {
            let both = [left, right];
            left = h(left, right);
            (left == *x).then_some(both)
        });
        above.or_else(|| self.pool.sides(x))
    }

    pub fn holds(&self) -> [u64; 2] {
        self.pool.holds()
    }

    pub fn range(&self, id: u64) -> Option<&Range> {
        self.ranges.iter().find(|r| r.id == id)
    }

    /// What a unit of liquidity between two prices has earned (Lean `inside`).
    fn inside(&self, lower: u128, upper: u128) -> Option<u128> {
        let cells = self.pool.ticks.iter().zip(&self.grown).filter(|(t, _)| lower <= t.sqrt_price && t.sqrt_price < upper);
        cells.map(|c| *c.1).try_fold(0u128, u128::checked_add)
    }

    /// The fees that a range has earned and not taken out (Lean `earned`).
    pub fn earned(&self, r: &Range) -> Option<u64> {
        part(r.liquidity, self.inside(r.lower, r.upper)?.checked_sub(r.seen)?)
    }

    /// All that a range comes to now (Lean `Range.all`): what its liquidity is, and beside it its fees and what it is owed.
    pub fn worth(&self, r: &Range) -> Option<[[u64; 2]; 2]> {
        let is = if r.liquidity == 0 { [0; 2] } else { amounts(r.liquidity, r.lower, r.upper, self.pool.sqrt_price, false)? };
        Some([is, [r.owed[0].checked_add(if r.liquidity == 0 { 0 } else { self.earned(r)? })?, r.owed[1]]])
    }

    /// A tick at `at`, if there is none (Lean `putTick`).
    fn put(&mut self, at: u128) {
        if let Err(i) = self.pool.ticks.binary_search_by_key(&at, |t| t.sqrt_price) {
            self.pool.ticks.insert(i, Tick { sqrt_price: at, net: 0 });
            self.grown.insert(i, 0);
        }
    }

    /// Take out the ticks at which no liquidity ends; what one had earned is its neighbour's below (Lean `tidy`).
    fn tidy(&mut self) -> Option<()> {
        let keeps = |x: u128| x == BOTTOM || x == TOP || self.ranges.iter().any(|r| r.liquidity != 0 && (r.lower == x || r.upper == x));
        let (mut ticks, mut grown): (Vec<Tick>, Vec<u128>) = (Vec::new(), Vec::new());
        for (t, g) in self.pool.ticks.iter().zip(&self.grown) {
            match grown.last_mut() {
                Some(below) if !keeps(t.sqrt_price) => *below = below.checked_add(*g)?,
                _ => {
                    ticks.push(*t);
                    grown.push(*g);
                }
            }
        }
        (self.pool.ticks, self.grown) = (ticks, grown);
        Some(())
    }

    /// The nets, the place and the liquidity in force, as the ranges make them (Lean `netAt`, `below`, `force`).
    fn derive(&mut self) {
        let of = |f: &dyn Fn(&Range) -> bool| self.ranges.iter().filter(|r| f(r)).map(|r| r.liquidity).sum::<u64>();
        for t in &mut self.pool.ticks {
            t.net = of(&|r| r.lower == t.sqrt_price) as i64 - of(&|r| r.upper == t.sqrt_price) as i64;
        }
        let p = self.pool.sqrt_price;
        self.pool.tick = self.pool.ticks.partition_point(|t| t.sqrt_price <= p) - 1;
        let here = self.pool.ticks[self.pool.tick].sqrt_price;
        self.pool.liquidity = of(&|r| r.lower <= here && here < r.upper);
    }

    /// The account after `orders`, and what each was paid, with nothing proved (Lean `Ranged.trades`).
    pub fn replay(&self, key: &ClmmKey, orders: &[ClmmOrder]) -> Option<(Ranged, Vec<u64>)> {
        let mut after = self.clone();
        let (pool, paid) = walk(key, &self.pool, &mut after.grown, orders)?;
        after.pool = pool;
        Some((after, paid))
    }

    /// Prove that `orders` take the account where [`Self::replay`] does.
    pub fn prove(&self, key: &ClmmKey, orders: &[ClmmOrder], profile: BinZkProfile, entropy: [u8; 32]) -> Result<(Ranged, Outcome, OrdersLeg), SemVmError> {
        let (o, proof) = super::prove(key, &self.pool, orders, profile, entropy)?;
        let (after, paid) = self.replay(key, orders).ok_or(SemVmError::Execution("orders the pool has no lane for".into()))?;
        debug_assert_eq!((&after.pool, &paid), (&o.after, &o.paid));
        let leg = OrdersLeg { proof, pool: self.pool.clone(), grown: self.grown.clone(), ranges: ranges_root(&self.ranges, self.next), orders: orders.to_vec() };
        Ok((after, o, leg))
    }

    /// [`Self::prove`] without the proof.
    pub fn run(&self, key: &ClmmKey, orders: &[ClmmOrder]) -> Result<(Ranged, Outcome), SemVmError> {
        let o = super::run(key, &self.pool, orders)?.0;
        let (after, _) = self.replay(key, orders).ok_or(SemVmError::Execution("orders the pool has no lane for".into()))?;
        Ok((after, o))
    }

    /// Carry out `act`, signatures aside: the account after, and the lamports and tokens it gains (Lean `Step`).
    pub fn act(&self, act: &Act) -> Result<(Ranged, [i64; 2]), String> {
        let mut s = self.clone();
        let find = |s: &Ranged, id: u64| s.ranges.iter().position(|r| r.id == id).ok_or("no such range");
        let r = self.pool.reserves;
        let moves = match act {
            Act::Mint { range: n, paid, .. } => {
                if !(BOTTOM < n.lower && n.lower < n.upper && n.upper < TOP) || n.liquidity == 0 {
                    return Err("not a range of prices with something in it".into());
                }
                let all = self.ranges.iter().map(|r| r.liquidity).sum::<u64>().checked_add(n.liquidity);
                if self.ranges.len() >= MOST_RANGES || all.is_none_or(|n| n >= LIMIT) {
                    return Err("the pool has all the ranges it takes".into());
                }
                let need = amounts(n.liquidity, n.lower, n.upper, self.pool.sqrt_price, true).ok_or("an amount")?;
                let [Some(lamports), Some(tokens)] = [0, 1].map(|i| paid[i].checked_sub(need[i])) else {
                    return Err("the price has moved: this range takes more than was paid in".into());
                };
                if paid.iter().any(|n| *n >= LIMIT) || self.holds().iter().zip(paid).any(|(a, b)| a + b >= LIMIT) {
                    return Err("an amount".into());
                }
                s.pool.reserves = Pool { lamports: r.lamports + need[0], tokens: r.tokens + need[1], fees: r.fees + lamports, withheld: r.withheld + tokens };
                s.put(n.lower);
                s.put(n.upper);
                let seen = s.inside(n.lower, n.upper).ok_or("an amount")?;
                s.ranges.push(Range { id: s.next, owner: n.owner, lower: n.lower, upper: n.upper, liquidity: n.liquidity, seen, owed: [lamports, tokens], acts: 0 });
                s.next += 1;
                s.derive();
                paid.map(|n| n as i64)
            }
            Act::Burn { id, liquidity, .. } => {
                let at = find(&s, *id)?;
                let x = s.ranges[at];
                let less = x.liquidity.checked_sub(*liquidity).ok_or("more liquidity than the range has")?;
                let out = amounts(*liquidity, x.lower, x.upper, self.pool.sqrt_price, false).ok_or("an amount")?;
                let fees = if x.liquidity == 0 { 0 } else { self.earned(&x).ok_or("an amount")? };
                if *liquidity == 0 && fees == 0 {
                    return Err("the range has earned nothing since".into());
                }
                let sum = |a: u64, b: u64| a.checked_add(b).filter(|n| *n < LIMIT).ok_or("an amount");
                s.pool.reserves = Pool {
                    lamports: r.lamports.checked_sub(out[0]).ok_or("an amount")?, tokens: r.tokens.checked_sub(out[1]).ok_or("an amount")?,
                    fees: sum(r.fees, out[0])?, withheld: sum(r.withheld, out[1])?,
                };
                let seen = self.inside(x.lower, x.upper).ok_or("an amount")?;
                let owed = [sum(sum(x.owed[0], out[0])?, fees)?, sum(x.owed[1], out[1])?];
                s.ranges[at] = Range { liquidity: less, seen, owed, acts: x.acts + 1, ..x };
                s.tidy().ok_or("an amount")?;
                s.derive();
                [0; 2]
            }
            Act::Collect { id, .. } => {
                let at = find(&s, *id)?;
                let owed = s.ranges[at].owed;
                if owed == [0; 2] && s.ranges[at].liquidity != 0 {
                    return Err("the range is owed nothing".into());
                }
                let less = |a: u64, b: u64| a.checked_sub(b).ok_or("an amount");
                s.pool.reserves = Pool { fees: less(r.fees, owed[0])?, withheld: less(r.withheld, owed[1])?, ..r };
                if s.ranges[at].liquidity == 0 {
                    s.ranges.remove(at);
                } else {
                    s.ranges[at].owed = [0; 2];
                    s.ranges[at].acts += 1;
                }
                owed.map(|n| -(n as i64))
            }
        };
        Ok((s, moves))
    }
}

#[derive(Clone, Debug)]
pub enum Act {
    /// `paid`: the lamports and tokens that the transaction pays in. `nonce` tells like ones apart.
    Mint { range: Wanted, paid: [u64; 2], nonce: u64, opening: Opening },
    Burn { id: u64, liquidity: u64, signature: [u8; 64] },
    Collect { id: u64, signature: [u8; 64] },
}

// --- Legs ---

/// A leg of a pool's account by an act on a range.
#[derive(Clone, Debug)]
pub struct RangeLeg {
    pub key: ClmmKey,
    pub before: Ranged,
    pub act: Act,
}

impl RangeLeg {
    /// Check the leg that `st` states in `ledger`. The account's key is compared by the caller.
    pub fn verify(&self, ledger: &Digest, st: &LegStatement) -> Result<(), String> {
        if Some(self.before.commitment()) != narrow(&st.before) {
            return Err("not the pool's ranges".into());
        }
        let owner = |id: u64| self.before.range(id).ok_or("no such range");
        let ok = match &self.act {
            Act::Mint { range, paid, nonce, opening } => opening.opens(&st.tx, &short(&ticket::mint(&st.key, range, *paid, *nonce))),
            Act::Burn { id, liquidity, signature } => {
                let r = owner(*id)?;
                signed_by(&r.owner, &ticket::burn_signed(ledger, &st.key, &st.tx, *id, r.acts, *liquidity), signature)
            }
            Act::Collect { id, signature } => {
                let r = owner(*id)?;
                signed_by(&r.owner, &ticket::collect_signed(ledger, &st.key, &st.tx, *id, r.acts, r.owed), signature)
            }
        };
        if !ok {
            return Err("an act on a range that its owner did not sign, or that nobody pays for".into());
        }
        let (after, moves) = self.before.act(&self.act)?;
        if Some(after.commitment()) != narrow(&st.after) {
            return Err("the pool's ranges after".into());
        }
        if moved(st, self.key.asset)? != moves {
            return Err("the leg does not move what the range does".into());
        }
        Ok(())
    }
}

/// A leg of a pool's account by orders: the proof that they take its pool where they do, and what its receiver needs to divide their fees.
#[derive(Clone, Debug)]
pub struct OrdersLeg {
    pub proof: ClmmLeg,
    pub pool: ClmmPool,
    pub grown: Vec<u128>,
    /// [`ranges_root`]: no order changes a range.
    pub ranges: Root,
    pub orders: Vec<ClmmOrder>,
}

impl OrdersLeg {
    /// Check the leg of a pool's account that `st` states (Lean `leg_is_trades`). The account's key is compared by the caller.
    pub fn verify_leg(&self, st: &LegStatement, profile: BinZkProfile) -> Result<(), String> {
        let gained = moved(st, self.proof.key.asset)?;
        let refused = |why: &str| Err(format!("a concentrated pool's orders: {why}"));
        if Some(commit(&self.pool, &self.grown, &self.ranges)) != narrow(&st.before) {
            return refused("not the pool");
        }
        let mut grown = self.grown.clone();
        let Some((after, paid)) = walk(&self.proof.key, &self.pool, &mut grown, &self.orders) else { return refused("no lane for them") };
        let fills = chain(&self.orders.iter().zip(&paid).flat_map(|(o, p)| o.blocks(*p)).collect::<Vec<_>>());
        if (self.orders.len() as u64, fills) != (self.proof.orders, self.proof.fills) {
            return refused("not those of the proof");
        }
        if Some(commit(&after, &grown, &self.ranges)) != narrow(&st.after) {
            return refused("the pool after");
        }
        self.proof.verify(&self.pool.commitment(), &after.commitment(), &gained, profile).map_err(|e| format!("a concentrated pool's orders: {e:?}"))
    }
}

#[cfg(test)]
#[path = "ranges_tests.rs"]
mod tests;

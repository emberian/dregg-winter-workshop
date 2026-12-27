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
//!
//! **Everybody can come in** who brings more than somebody who is there (Lean `a_place_for_more`). [`MOST_RANGES`] have liquidity at once. When they do, a new one that is worth more at the
//! price than the least takes its place, and all that this one comes to is owed to it, with its fees, as if its owner had taken it out. What is worth something is measured in lamports: much liquidity
//! between two prices that are close together, or far above the price, is worth nearly nothing. A range has at most [`MOST_LIQUIDITY`], so nobody uses up what the pool's sum has room for.
//! Ranges without liquidity that are owed something are kept [`Aside`]: they are in nobody's way however long their owners leave them.

use dsig_binfield::BinZkProfile;
use panzk_unimodular_clearing::Hash;
use panzk_unimodular_clearing::aside::{Aside, Thing};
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
/// Ranges with liquidity that a pool has at once: each has two ticks at most, and a proof has a lane for a tick.
pub const MOST_RANGES: usize = 256;
/// The liquidity of one range is below this, so that of all of them is below [`LIMIT`].
pub const MOST_LIQUIDITY: u64 = LIMIT / MOST_RANGES as u64;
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

impl Thing for Range {
    fn write(&self, out: &mut Vec<u8>) {
        out.extend(self.words().as_flattened().iter().flat_map(|w| w.to_le_bytes()));
    }

    fn read(b: &mut &[u8]) -> Option<Self> {
        let (x, rest) = b.split_at_checked(128)?;
        *b = rest;
        let w = |i: usize| u64::from_le_bytes(x[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        let two = |i: usize| u128::from(w(i)) | u128::from(w(i + 1)) << 64;
        let r = Range { id: w(4), owner: x[..32].try_into().expect("32 bytes"), lower: two(8), upper: two(10), liquidity: w(5), seen: two(12), owed: [w(6), w(7)], acts: w(14) };
        (w(15) == 0).then_some(r)
    }
}

/// What a range is kept under.
fn name(id: u64) -> Hash {
    std::array::from_fn(|i| if i < 8 { id.to_le_bytes()[i] } else { 0 })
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
    /// Those with liquidity, by rising names.
    pub ranges: Vec<Range>,
    /// Those without, which are owed something.
    pub over: Aside<Range>,
    /// The next range's name.
    pub next: u64,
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
        (BOTTOM..TOP).contains(&sqrt_price).then_some(Ranged { pool, grown: vec![0; 2], ranges: vec![], over: Aside::default(), next: 0 })
    }

    /// What a leg that moves no range knows of them.
    pub fn ranges_root(&self) -> Root {
        let over: Vec<u64> = self.over.root().as_chunks().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
        let there = h(chain(&self.ranges.iter().flat_map(Range::words).collect::<Vec<_>>()), [self.next, self.ranges.len() as u64, 0, 0]);
        h(there, std::array::from_fn(|i| over[i]))
    }

    pub fn commitment(&self) -> Root {
        commit(&self.pool, &self.grown, &self.ranges_root())
    }

    /// The way from the commitment down to the block that begins with the root of the price: through the ranges to the pool, and on by [`ClmmPool::SPOT`].
    pub const SPOT: [bool; 6] = {
        let [a, b, c] = ClmmPool::SPOT;
        [false, false, false, a, b, c]
    };

    /// The two sides of a digest that is on that way.
    pub fn sides(&self, x: &Root) -> Option<[Root; 2]> {
        let mut left = self.pool.commitment();
        let above = beside(&self.grown, &self.ranges_root()).into_iter().find_map(|right| {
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
        self.ranges.iter().find(|r| r.id == id).or_else(|| self.over.get(&name(id)).ok().flatten())
    }

    /// All ranges that are here.
    pub fn all(&self) -> impl Iterator<Item = &Range> {
        self.ranges.iter().chain(self.over.iter().map(|x| x.1))
    }

    /// What `liquidity` between two prices comes to now, in lamports (Lean `Ranged.value`).
    pub fn value(&self, liquidity: u64, lower: u128, upper: u128) -> u128 {
        let p = self.pool.sqrt_price;
        let [lamports, tokens] = amounts(liquidity, lower, upper, p, false).unwrap_or_default();
        let t = mul(&mul(&words(p), &words(p)), &[tokens]);
        u128::from(lamports) + (u128::from(t[2]) | u128::from(t[3]) << 64)
    }

    /// Whose place a new range takes: nobody's while there is room, and else that of the one that is worth the least, the youngest of several (Lean `Ranged.enter`).
    pub fn makes_room(&self, n: &Wanted) -> Result<Option<usize>, String> {
        if self.ranges.len() < MOST_RANGES {
            return Ok(None);
        }
        let value = |r: &Range| self.value(r.liquidity, r.lower, r.upper);
        let least = self.ranges.iter().enumerate().map(|(i, r)| (value(r), std::cmp::Reverse(i))).min().ok_or("no range")?;
        if self.value(n.liquidity, n.lower, n.upper) > least.0 {
            Ok(Some(least.1.0))
        } else {
            Err(format!("the pool has all the ranges it takes, and each is worth as much as this one or more: put in what is worth over {} lamports", least.0))
        }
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
        let leg = OrdersLeg { proof, pool: self.pool.clone(), grown: self.grown.clone(), ranges: self.ranges_root(), orders: orders.to_vec() };
        Ok((after, o, leg))
    }

    /// [`Self::prove`] without the proof.
    pub fn run(&self, key: &ClmmKey, orders: &[ClmmOrder]) -> Result<(Ranged, Outcome), SemVmError> {
        let o = super::run(key, &self.pool, orders)?.0;
        let (after, _) = self.replay(key, orders).ok_or(SemVmError::Execution("orders the pool has no lane for".into()))?;
        Ok((after, o))
    }

    /// Take `liquidity` out of the range at `at`: what that comes to, and the range's fees, are owed to it (Lean `Ranged.burn`). With no liquidity left it is over.
    fn burn(&mut self, at: usize, liquidity: u64) -> Result<(), &'static str> {
        const NO: &str = "an amount";
        let (x, r) = (self.ranges[at], self.pool.reserves);
        let less = x.liquidity.checked_sub(liquidity).ok_or("more liquidity than the range has")?;
        let (out, fees) = (amounts(liquidity, x.lower, x.upper, self.pool.sqrt_price, false).ok_or(NO)?, self.earned(&x).ok_or(NO)?);
        let sum = |a: u64, b: u64| a.checked_add(b).filter(|n| *n < LIMIT).ok_or(NO);
        self.pool.reserves = Pool {
            lamports: r.lamports.checked_sub(out[0]).ok_or(NO)?, tokens: r.tokens.checked_sub(out[1]).ok_or(NO)?, fees: sum(r.fees, out[0])?, withheld: sum(r.withheld, out[1])?,
        };
        let (seen, owed) = (self.inside(x.lower, x.upper).ok_or(NO)?, [sum(sum(x.owed[0], out[0])?, fees)?, sum(x.owed[1], out[1])?]);
        let x = Range { liquidity: less, seen, owed, acts: x.acts + 1, ..x };
        if less != 0 {
            self.ranges[at] = x;
        } else {
            self.ranges.remove(at);
            if owed != [0; 2] {
                self.over.put(name(x.id), x).map_err(|_| HIDDEN)?;
            }
        }
        self.tidy().ok_or(NO)?;
        self.derive();
        Ok(())
    }

    /// What a receiver is shown of this account, to follow it to `after` by `act`.
    fn part(&self, act: &Act, after: &Ranged) -> Ranged {
        let id = match act {
            Act::Mint { .. } => None,
            Act::Burn { id, .. } | Act::Collect { id, .. } => Some(name(*id)),
        };
        Ranged { over: self.over.part(id, &after.over), ..self.clone() }
    }

    /// Carry out `act`, signatures aside: the account after, and the lamports and tokens it gains (Lean `Step`).
    pub fn act(&self, act: &Act) -> Result<(Ranged, [i64; 2]), String> {
        let mut s = self.clone();
        let find = |s: &Ranged, id: u64| s.ranges.iter().position(|r| r.id == id);
        let moves = match act {
            Act::Mint { range: n, paid, .. } => {
                if !(BOTTOM < n.lower && n.lower < n.upper && n.upper < TOP) || n.liquidity == 0 {
                    return Err("not a range of prices with something in it".into());
                }
                if n.liquidity >= MOST_LIQUIDITY {
                    return Err("more liquidity than one range has: make it wider, or make several".into());
                }
                if let Some(least) = self.makes_room(n)? {
                    s.burn(least, s.ranges[least].liquidity)?;
                }
                let r = s.pool.reserves;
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
                let at = find(&s, *id).ok_or("no such range")?;
                if *liquidity == 0 && self.earned(&s.ranges[at]).ok_or("an amount")? == 0 {
                    return Err("the range has earned nothing since".into());
                }
                s.burn(at, *liquidity)?;
                [0; 2]
            }
            Act::Collect { id, .. } => {
                let owed = match find(&s, *id) {
                    Some(at) if s.ranges[at].owed == [0; 2] => return Err("the range is owed nothing".into()),
                    Some(at) => {
                        s.ranges[at].acts += 1;
                        std::mem::take(&mut s.ranges[at].owed)
                    }
                    None => s.over.take(&name(*id)).map_err(|_| HIDDEN)?.ok_or("no such range")?.owed,
                };
                let (r, less) = (s.pool.reserves, |a: u64, b: u64| a.checked_sub(b).ok_or("an amount"));
                s.pool.reserves = Pool { fees: less(r.fees, owed[0])?, withheld: less(r.withheld, owed[1])?, ..r };
                owed.map(|n| -(n as i64))
            }
        };
        Ok((s, moves))
    }
}

/// Why an act does not follow from what a receiver was shown.
const HIDDEN: &str = "a range that is not shown";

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
    /// The leg by which `act` takes a pool's account from `before` to `after`, with what a receiver has to see of the first.
    pub fn new(key: ClmmKey, before: &Ranged, after: &Ranged, act: Act) -> Self {
        RangeLeg { before: before.part(&act, after), key, act }
    }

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
    /// [`Ranged::ranges_root`]: no order changes a range.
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

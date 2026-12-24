// SPDX-License-Identifier: AGPL-3.0-or-later
//! A concentrated-liquidity pool that many orders of one transaction trade with, and whose account moves once
//! (Lean `PanZk.Zkvm.ProofFission.Clmm`).
//!
//! The pool is of the kind of Orca's Whirlpool: a square-root price in Q64.64, the liquidity in force at it, and a list of ticks at
//! whose prices that liquidity changes. An order moves the price along `x * y = L^2` from tick to tick until it is used up, with every
//! amount rounded for the pool. As with a constant-product pool ([`super::fission`]) the pool's one leg is a proof that some orders
//! take its one commitment to the other, and the digest of the orders with what each was paid ties them to what their owners signed.
//! The ticks are opened and hashed once a proof, and an order is a lane for each tick it reaches.
//!
//! **An order is filled whole or not at all.** It is not when it would be paid less than its owner takes, when the price would pass its
//! owner's limit, or when the ticks end before it does; whatever ticks it had crossed, the pool is then as it was.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};

use super::fission::{self, Ask, PARTS, Pool, Terms, fee_of, moved};
use super::step::{LIMIT, Root, chain, h, narrow};
use super::{Asset, Digest, LegStatement};
use crate::bushel_host::digest50;
use crate::sem_vm::{SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, StateAbi};

const FUEL: u64 = 1 << 32;
/// Lean `clmmPoolTag`.
const POOL_TAG: Root = [u64::from_le_bytes(*b"clm-pool"), 0, 0, 0];
/// Lean `ticksAt`: the cell of the first tick.
const TICKS_AT: u64 = 6;
/// Prices are below this.
pub const PRICE_LIMIT: u128 = 1 << 96;

/// The program, as Lean emits it.
pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../artifacts/sem_vm/clmm_fission.semstate"))
            .expect("the emitted book of a concentrated pool's orders loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 7 }));
        b
    })
}

// --- Numbers of 256 bits ---

type Wide = [u64; 4];

fn words(x: u128) -> [u64; 2] {
    [x as u64, (x >> 64) as u64]
}

/// `a * b`, which has 256 bits at most.
fn mul(a: &[u64], b: &[u64]) -> Wide {
    let mut r = [0u64; 8];
    for (i, x) in a.iter().enumerate() {
        let mut c = 0u128;
        for (j, y) in b.iter().enumerate() {
            c += *x as u128 * *y as u128 + r[i + j] as u128;
            r[i + j] = c as u64;
            c >>= 64;
        }
        r[i + b.len()] = c as u64;
    }
    debug_assert_eq!(r[4..], [0; 4]);
    [r[0], r[1], r[2], r[3]]
}

fn less(a: &Wide, b: &Wide) -> bool {
    a.iter().rev().lt(b.iter().rev())
}

fn sub(a: &Wide, b: &Wide) -> Wide {
    let mut borrow = false;
    std::array::from_fn(|i| {
        let (d, p) = a[i].overflowing_sub(b[i]);
        let (d, q) = d.overflowing_sub(borrow as u64);
        borrow = p | q;
        d
    })
}

fn add(a: &Wide, b: &Wide) -> Wide {
    let mut carry = false;
    std::array::from_fn(|i| {
        let (d, p) = a[i].overflowing_add(b[i]);
        let (d, q) = d.overflowing_add(carry as u64);
        carry = p | q;
        d
    })
}

/// `n / d` rounded down or up. `n` is below `2^255`, `d` is not zero.
fn div(n: &Wide, d: &Wide, up: bool) -> Wide {
    let (mut q, mut r) = ([0u64; 4], [0u64; 4]);
    for i in (0..256).rev() {
        r = std::array::from_fn(|k| r[k] << 1 | if k == 0 { n[i / 64] >> (i % 64) & 1 } else { r[k - 1] >> 63 });
        if !less(&r, d) {
            r = sub(&r, d);
            q[i / 64] |= 1 << (i % 64);
        }
    }
    if up && r != [0; 4] { add(&q, &[1, 0, 0, 0]) } else { q }
}

fn small(x: &Wide) -> Option<u64> {
    (x[1..] == [0; 3]).then_some(x[0])
}

/// The tokens between two prices, rounded down or up (Lean `deltaA`).
fn tokens_between(liq: u64, lo: u128, hi: u128, up: bool) -> Wide {
    let [d0, d1] = words(hi - lo);
    let n = mul(&[0, d0, d1], &[liq]);
    div(&n, &mul(&words(hi), &words(lo)), up)
}

/// The lamports between two prices, rounded down or up (Lean `deltaB`).
fn lamports_between(liq: u64, lo: u128, hi: u128, up: bool) -> Wide {
    let p = mul(&[liq], &words(hi - lo));
    add(&[p[1], p[2], p[3], 0], &[(up && p[0] != 0) as u64, 0, 0, 0])
}

// --- The pool ---

/// Where the liquidity in force changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tick {
    /// Its square-root price, in Q64.64.
    pub sqrt_price: u128,
    /// The liquidity a rising price finds more of behind it.
    pub net: i64,
}

/// What a pool's account is under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClmmKey {
    pub terms: Terms,
    pub asset: Asset,
}

impl ClmmKey {
    pub fn digest(&self) -> Digest {
        let words: Vec<u8> = self.terms.words().iter().chain([&self.asset]).flat_map(|w| w.to_le_bytes()).collect();
        digest50(b"solana-squared.vk.fissioned-clmm/v1", &[book().book_digest(), &words])
    }
}

/// A concentrated-liquidity pool (Lean `Clmm.Pool`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClmmPool {
    /// What the account holds.
    pub reserves: Pool,
    /// The square root of the lamports a token costs, in Q64.64.
    pub sqrt_price: u128,
    pub liquidity: u64,
    /// The last tick at or below the price.
    pub tick: usize,
    /// By rising price.
    pub ticks: Vec<Tick>,
}

/// An order as the pool sees it. A filled one takes all of `ask.amount`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClmmOrder {
    pub ask: Ask,
    /// The square-root price that this order may not take the pool past.
    pub limit: Option<u128>,
}

impl From<Ask> for ClmmOrder {
    fn from(ask: Ask) -> Self {
        ClmmOrder { ask, limit: None }
    }
}

impl ClmmOrder {
    /// The blocks of the order in the digest of a proof's orders: one, and a second when it has a limit.
    pub fn blocks(&self, paid: u64) -> Vec<Root> {
        fission::blocks(&self.ask, self.limit, paid)
    }
}

/// What the lanes of one order read.
#[derive(Clone, Debug)]
pub(super) struct Taken {
    paid: u64,
    order: [u64; 8],
    steps: Vec<Root>,
}

impl ClmmPool {
    fn spot(&self) -> Root {
        let [lo, hi] = words(self.sqrt_price);
        [lo, hi, self.liquidity, self.tick as u64]
    }

    /// Lean `Clmm.commitOf`.
    pub fn commitment(&self) -> Root {
        let ticks: Vec<Root> = self.ticks.iter().map(tick_words).collect();
        h(h(h(self.reserves.words(), self.spot()), chain(&ticks)), POOL_TAG)
    }

    /// The way from the commitment down to the block that begins with the root of the price: `true` is the right side.
    pub const SPOT: [bool; 3] = [false, false, true];

    /// The two sides of a digest that is on that way, for whoever shows the price under a root of the ledger ([`super::market_evidence::show_ledger`]).
    pub fn sides(&self, x: &Root) -> Option<[Root; 2]> {
        let ticks: Vec<Root> = self.ticks.iter().map(tick_words).collect();
        let mut left = self.reserves.words();
        [self.spot(), chain(&ticks), POOL_TAG].into_iter().find_map(|right| {
            let both = [left, right];
            left = h(left, right);
            (left == *x).then_some(both)
        })
    }

    /// The lamports and the tokens its account must have.
    pub fn holds(&self) -> [u64; 2] {
        self.reserves.holds()
    }

    /// Lean `Clmm.Pool.Ok`.
    pub fn ok(&self) -> bool {
        let t = &self.ticks;
        self.reserves.ok()
            && t.first().is_some_and(|t| t.sqrt_price > 0)
            && t.windows(2).all(|w| w[0].sqrt_price < w[1].sqrt_price)
            && t.last().is_some_and(|t| t.sqrt_price < PRICE_LIMIT)
            && (1..LIMIT).contains(&self.liquidity)
            && self.tick.checked_add(1).and_then(|i| t.get(i)).is_some_and(|hi| t[self.tick].sqrt_price <= self.sqrt_price && self.sqrt_price <= hi.sqrt_price)
    }

    /// Take `o` (Lean `Clmm.fill`): what it is paid, `0` when the pool stays as it was, and what its lanes read. `None` for an order no
    /// lane takes: one over the limit, or to a pool whose reserves are not those of its liquidity.
    pub(super) fn take(&mut self, t: &Terms, o: &ClmmOrder) -> Option<Taken> {
        let Ask { sell, amount, least } = o.ask;
        if t.fee.parts > PARTS || t.transfer.parts > PARTS || amount >= LIMIT {
            return None;
        }
        let (into, out_of) = if sell { (t.transfer, t.fee) } else { (t.fee, t.transfer) };
        let (raw_in, fee_in) = fee_of(into, amount);
        let net = amount - fee_in;
        let (mut cur, mut liq, mut tick) = (self.sqrt_price, self.liquidity, self.tick);
        let (mut used, mut gross) = (0u64, 0u64);
        let mut steps = Vec::new();
        let filled = loop {
            let rem = net - used;
            let at = self.ticks[if sell { tick } else { tick + 1 }];
            let (lo, hi) = if sell { (at.sqrt_price, cur) } else { (cur, at.sqrt_price) };
            // What the way to the tick takes.
            let need = if sell { tokens_between(liq, lo, hi, true) } else { lamports_between(liq, lo, hi, true) };
            let cross = small(&need).is_some_and(|n| n <= rem);
            let next = if cross {
                at.sqrt_price
            } else if sell {
                let n = mul(&[0, words(cur)[0], words(cur)[1]], &[liq]);
                let d = add(&[0, liq, 0, 0], &mul(&[rem], &words(cur)));
                let q = div(&n, &d, true);
                q[0] as u128 | (q[1] as u128) << 64
            } else {
                cur + ((rem as u128) << 64) / liq as u128
            };
            let (lo, hi) = if sell { (next, cur) } else { (cur, next) };
            let (din, out) = match (sell, cross) {
                (true, _) => (if cross { need[0] } else { rem }, small(&lamports_between(liq, lo, hi, false))?),
                (false, _) => (if cross { need[0] } else { rem }, small(&tokens_between(liq, lo, hi, false))?),
            };
            used += din;
            gross = gross.checked_add(out).filter(|g| *g < LIMIT && out < LIMIT)?;
            let (raw_out, fee_out) = fee_of(out_of, gross);
            steps.push([words(next)[0], words(next)[1], if sell { din } else { out }, raw_out]);
            let passed = if cross {
                let more = if sell { at.net.checked_neg() } else { Some(at.net) };
                let l = more.and_then(|n| liq.checked_add_signed(n)).filter(|l| (1..LIMIT).contains(l));
                let inner = if sell { tick != 0 } else { tick + 2 != self.ticks.len() };
                l.filter(|_| inner).map(|l| (l, if sell { tick - 1 } else { tick + 1 }))
            } else {
                Some((liq, tick))
            };
            let past = o.limit.is_some_and(|l| if sell { next < l } else { l < next });
            let Some((l, i)) = passed.filter(|_| !past) else { break None };
            (cur, liq, tick) = (next, l, i);
            if used == net {
                break Some(fee_out);
            }
        };
        let (mut a, mut b) = ((self.reserves.lamports, self.reserves.fees), (self.reserves.tokens, self.reserves.withheld));
        if sell {
            std::mem::swap(&mut a, &mut b);
        }
        let mut paid = 0;
        if let Some(fee_out) = filled {
            let out = gross - fee_out;
            if a.0 + a.1 + amount < LIMIT && least <= out && out != 0 && gross <= b.0 {
                a = (a.0 + net, a.1 + fee_in);
                b = (b.0 - gross, b.1 + fee_out);
                if sell {
                    std::mem::swap(&mut a, &mut b);
                }
                self.reserves = Pool { lamports: a.0, fees: a.1, tokens: b.0, withheld: b.1 };
                (self.sqrt_price, self.liquidity, self.tick, paid) = (cur, liq, tick, out);
            }
        }
        let l = words(o.limit.unwrap_or(0));
        Some(Taken { paid, order: [fission::how(&o.ask, o.limit.is_some()), amount, least, raw_in, l[0], l[1], 0, 0], steps })
    }
}

fn tick_words(t: &Tick) -> Root {
    let [lo, hi] = words(t.sqrt_price);
    [lo, hi, t.net as u64, 0]
}

/// A leg of a pool's account: the proof of the orders it took.
#[derive(Clone, Debug)]
pub struct ClmmLeg {
    pub key: ClmmKey,
    pub orders: u64,
    /// The digest of the orders with what each was paid.
    pub fills: Root,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

/// What a run of orders comes to.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub after: ClmmPool,
    /// What each order was paid.
    pub paid: Vec<u64>,
    /// What the pool's account gained in lamports and in its token.
    pub gained: [i64; 2],
    /// Lanes: one an order, and one more for each tick an order goes on past.
    pub steps: usize,
}

fn arena(pool: &ClmmPool, taken: &[Taken]) -> Vec<u64> {
    let (m, n) = (pool.ticks.len() as u64, taken.len() as u64);
    let orders = TICKS_AT + 2 * m;
    let mut a = [pool.reserves.words(), pool.spot(), [m, n, orders, orders + 4 * n]].concat();
    a.extend(pool.ticks.iter().flat_map(tick_words));
    a.extend(taken.iter().flat_map(|t| t.order));
    a.extend(taken.iter().flat_map(|t| t.steps.as_flattened()));
    a
}

/// Run the book on orders, from what its lanes read.
fn execute(key: &ClmmKey, pool: &ClmmPool, taken: &[Taken]) -> Result<SemExecution, SemVmError> {
    book().execute_with_args(0, 0, 0, &key.terms.words(), FUEL, pool.commitment(), arena(pool, taken))
}

fn take_all(key: &ClmmKey, pool: &ClmmPool, orders: &[ClmmOrder]) -> Option<(ClmmPool, Vec<Taken>)> {
    if !pool.ok() {
        return None;
    }
    let mut after = pool.clone();
    let taken = orders.iter().map(|o| after.take(&key.terms, o)).collect::<Option<_>>()?;
    Some((after, taken))
}

/// Run `orders` on `pool`, in order.
pub fn run(key: &ClmmKey, pool: &ClmmPool, orders: &[ClmmOrder]) -> Result<(Outcome, SemExecution), SemVmError> {
    let refuse = |e: &str| SemVmError::Execution(e.into());
    let (after, taken) = take_all(key, pool, orders).filter(|t| !t.1.is_empty()).ok_or(refuse("orders the pool has no lane for"))?;
    let exec = execute(key, pool, &taken)?;
    if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != after.commitment() {
        return Err(refuse("the book does not take these orders so"));
    }
    let gained = std::array::from_fn(|i| after.holds()[i].wrapping_sub(pool.holds()[i]) as i64);
    Ok((Outcome { after, paid: taken.iter().map(|t| t.paid).collect(), gained, steps: taken.iter().map(|t| t.steps.len()).sum() }, exec))
}

/// The pool after `orders`, and what each was paid, with nothing proved.
pub fn replay(key: &ClmmKey, pool: &ClmmPool, orders: &[ClmmOrder]) -> Option<(ClmmPool, Vec<u64>)> {
    let (after, taken) = take_all(key, pool, orders)?;
    Some((after, taken.iter().map(|t| t.paid).collect()))
}

/// Prove that `orders` take `pool` where [`run`] does.
pub fn prove(key: &ClmmKey, pool: &ClmmPool, orders: &[ClmmOrder], profile: BinZkProfile, entropy: [u8; 32]) -> Result<(Outcome, ClmmLeg), SemVmError> {
    let (outcome, exec) = run(key, pool, orders)?;
    let s = &exec.statement;
    let fills = chain(&orders.iter().zip(&outcome.paid).flat_map(|(o, p)| o.blocks(*p)).collect::<Vec<_>>());
    let proof = book().prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), entropy))?;
    let leg = ClmmLeg { key: *key, orders: orders.len() as u64, fills, ret0: s.ret0, fuel_out: s.fuel_out, proof };
    debug_assert_eq!(leg.statement(&pool.commitment(), &outcome.after.commitment(), &outcome.gained), *s);
    Ok((outcome, leg))
}

impl ClmmLeg {
    fn statement(&self, before: &Root, after: &Root, gained: &[i64; 2]) -> SemVmStatement {
        fission::statement(&self.key.terms, self.orders, &self.fills, [self.ret0, self.fuel_out], before, after, gained)
    }

    /// Check that the leg's orders take the pool committed by `before` to the one committed by `after`, and move `gained` into its
    /// account (Lean `clmmFissionBook_sound`).
    pub fn verify(&self, before: &Root, after: &Root, gained: &[i64; 2], profile: BinZkProfile) -> Result<(), SemVmError> {
        book().verify(&self.statement(before, after, gained), &self.proof, &SemHidingPolicy::new(profile, Destination::Offchain))
    }

    /// Check the leg of a pool's account that `st` states. The account's key is compared by the caller.
    pub fn verify_leg(&self, st: &LegStatement, profile: BinZkProfile) -> Result<(), String> {
        let root = |d: &Digest| narrow(d).ok_or("a pool's commitment has 32 bytes");
        let gained = moved(st, self.key.asset)?;
        self.verify(&root(&st.before)?, &root(&st.after)?, &gained, profile).map_err(|e| format!("a concentrated pool's orders: {e:?}"))
    }
}

#[cfg(test)]
#[path = "fission_clmm_tests.rs"]
mod tests;

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The liquidity that the concentrated pool begins with, and the bytes of its state and of a leg of its orders. The rule is [`fission_clmm::ranges`](panzk_zkvm::solana_squared::fission_clmm::ranges)'s.

use panzk_unimodular_clearing::aside::Aside;
use panzk_zkvm::solana_squared::fission_clmm::ranges::{
    Act, MOST_RANGES, OrdersLeg, Range, Ranged, Wanted, amounts,
};

use super::*;

/// The house's ranges, in steps of a fortieth from the first price: their ends, and units of [`UNIT`]. The liquidity is thickest at the price and ends a
/// tenth from its root.
const PLACES: [(i64, i64, u64); 5] = [(-4, 4, 1), (-2, 3, 1), (-2, 2, 1), (-1, 2, 1), (-1, 1, 2)];
const UNIT: u64 = 500_000_000_000;

/// The pool of a network that begins, at `price` lamports for tokens: the ranges of `house`, for just what they take. `over`: it has that part of the usual liquidity.
pub fn first(price: [u64; 2], house: [u8; 32], over: u64) -> Result<Ranged, String> {
    let [lamports, tokens] = price.map(u128::from);
    let root = (lamports << 64).checked_div(tokens).ok_or("a price")?.isqrt() << 32;
    let at = |k: i64| root / 1_000 * (1_000 + 25 * k) as u128;
    PLACES.iter().try_fold(Ranged::start(root).ok_or("a price")?, |s, (a, b, n)| {
        let range = Wanted { owner: house, lower: at(*a), upper: at(*b), liquidity: n * UNIT / over };
        let paid = amounts(range.liquidity, range.lower, range.upper, root, true).ok_or("a price that is too far out")?;
        Ok(s.act(&Act::Mint { range, paid, nonce: 0, opening: Opening { exits: vec![], keys: vec![] } })?.0)
    })
}

// --- Bytes ---

fn write_root(w: &mut BinWriter, p: u128) {
    w.fixed(&p.to_le_bytes());
}

fn read_root(r: &mut BinReader<'_>) -> Option<u128> {
    r.fixed().map(u128::from_le_bytes)
}

fn write_clmm(w: &mut BinWriter, p: &ClmmPool, grown: &[u128]) {
    write_pool(w, &p.reserves);
    write_root(w, p.sqrt_price);
    w.u64(p.liquidity);
    w.u64(p.tick as u64);
    w.u32(p.ticks.len() as u32);
    for (t, g) in p.ticks.iter().zip(grown) {
        write_root(w, t.sqrt_price);
        w.i64(t.net);
        write_root(w, *g);
    }
}

fn read_clmm(r: &mut BinReader<'_>) -> Option<(ClmmPool, Vec<u128>)> {
    let reserves = read_pool(r)?;
    let (sqrt_price, liquidity, tick) = (read_root(r)?, r.u64()?, usize::try_from(r.u64()?).ok()?);
    let n = r.u32().filter(|n| *n as usize <= 2 * MOST_RANGES + 2)?;
    let cells = (0..n).map(|_| Some((Tick { sqrt_price: read_root(r)?, net: r.i64()? }, read_root(r)?))).collect::<Option<Vec<_>>>()?;
    let (ticks, grown) = cells.into_iter().unzip();
    Some((ClmmPool { reserves, sqrt_price, liquidity, tick, ticks }, grown))
}

pub fn write(w: &mut BinWriter, s: &Ranged) {
    write_clmm(w, &s.pool, &s.grown);
    w.u32(s.ranges.len() as u32);
    for x in &s.ranges {
        w.u64(x.id);
        w.fixed(&x.owner);
        [x.lower, x.upper, x.seen].into_iter().for_each(|p| write_root(w, p));
        [x.liquidity, x.owed[0], x.owed[1], x.acts].into_iter().for_each(|n| w.u64(n));
    }
    let mut over = vec![];
    s.over.write(&mut over);
    w.bytes(&over);
    w.u64(s.next);
}

pub fn read(r: &mut BinReader<'_>) -> Option<Ranged> {
    let (pool, grown) = read_clmm(r)?;
    let one = |r: &mut BinReader<'_>| {
        let (id, owner, lower, upper, seen) = (r.u64()?, r.fixed()?, read_root(r)?, read_root(r)?, read_root(r)?);
        Some(Range { id, owner, lower, upper, seen, liquidity: r.u64()?, owed: [r.u64()?, r.u64()?], acts: r.u64()? })
    };
    let n = r.u32().filter(|n| *n as usize <= MOST_RANGES)?;
    let ranges = (0..n).map(|_| one(r)).collect::<Option<_>>()?;
    let mut b = r.slice(MOST)?;
    let over = Aside::read(&mut b).filter(|_| b.is_empty())?;
    Some(Ranged { pool, grown, ranges, over, next: r.u64()? })
}

/// What a leg of orders has beside its proof.
pub fn write_orders(w: &mut BinWriter, l: &OrdersLeg) {
    write_clmm(w, &l.pool, &l.grown);
    w.root(&l.ranges);
    w.u32(l.orders.len() as u32);
    for o in &l.orders {
        w.bool(o.ask.sell);
        w.u64(o.ask.amount);
        w.u64(o.ask.least);
        w.opt(o.limit.as_ref(), |w, p| write_root(w, *p));
    }
}

pub fn read_orders(r: &mut BinReader<'_>, proof: ClmmLeg) -> Option<OrdersLeg> {
    let ((pool, grown), ranges) = (read_clmm(r)?, r.root()?);
    let one = |r: &mut BinReader<'_>| Some(ClmmOrder { ask: Ask { sell: r.bool()?, amount: r.u64()?, least: r.u64()? }, limit: r.opt(read_root)? });
    let orders = (0..r.u32()?).map(|_| one(r)).collect::<Option<_>>()?;
    Some(OrdersLeg { proof, pool, grown, ranges, orders })
}

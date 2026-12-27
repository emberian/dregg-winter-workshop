// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ranges of the concentrated pool: what the house begins with, the acts of whoever makes one or takes one out, their bytes, and what a node tells of
//! them. The rule is [`fission_clmm::ranges`](panzk_zkvm::solana_squared::fission_clmm::ranges)'s.

use panzk_unimodular_clearing::aside::Aside;
use panzk_zkvm::solana_squared::fission_clmm::ranges::{
    Act, MOST_LIQUIDITY, MOST_RANGES, OrdersLeg, Range, RangeLeg, Ranged, Wanted, amounts, liquidity_for, ticket,
};

use super::*;

/// The house's ranges, in steps of a fortieth from the first price: their ends, and units of [`UNIT`]. The liquidity is thickest at the price and ends a
/// tenth from its root.
const PLACES: [(i64, i64, u64); 5] = [(-4, 4, 1), (-2, 3, 1), (-2, 2, 1), (-1, 2, 1), (-1, 1, 2)];
const UNIT: u64 = 500_000_000_000;
/// Slack is in parts of this many.
const PARTS: u128 = 10_000;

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

pub fn write_leg(w: &mut BinWriter, l: &RangeLeg) {
    write_clmm_key(w, &l.key);
    write(w, &l.before);
    match &l.act {
        Act::Mint { range: n, paid, nonce, opening } => {
            w.u8(0);
            w.fixed(&n.owner);
            write_root(w, n.lower);
            write_root(w, n.upper);
            [n.liquidity, paid[0], paid[1], *nonce].into_iter().for_each(|n| w.u64(n));
            w.u32(opening.keys.len() as u32);
            opening.keys.iter().for_each(|k| w.root(k));
        }
        Act::Burn { id, liquidity, signature } => {
            w.u8(1);
            w.u64(*id);
            w.u64(*liquidity);
            w.fixed(signature);
        }
        Act::Collect { id, signature } => {
            w.u8(2);
            w.u64(*id);
            w.fixed(signature);
        }
    }
}

pub fn read_leg(r: &mut BinReader<'_>) -> Option<RangeLeg> {
    let (key, before) = (read_clmm_key(r)?, read(r)?);
    let act = match r.u8()? {
        0 => {
            let range = Wanted { owner: r.fixed()?, lower: read_root(r)?, upper: read_root(r)?, liquidity: r.u64()? };
            let (paid, nonce) = ([r.u64()?, r.u64()?], r.u64()?);
            let keys = (0..r.u32()?).map(|_| r.root()).collect::<Option<_>>()?;
            Act::Mint { range, paid, nonce, opening: Opening { exits: vec![], keys } }
        }
        1 => Act::Burn { id: r.u64()?, liquidity: r.u64()?, signature: r.fixed()? },
        2 => Act::Collect { id: r.u64()?, signature: r.fixed()? },
        _ => return None,
    };
    Some(RangeLeg { key, before, act })
}

// --- Acts ---

fn price(s: &str) -> Result<u128, String> {
    s.parse::<u128>().map_err(|_| "a price".into())
}

impl Work {
    /// Carry out an act on a range: what to tell who asked.
    pub(super) fn range(&mut self, e: &MarketsEnv, m: &mut Markets, a: &MarketAct) -> Result<Value, String> {
        let sig = |s: &str| decode_hex_exact::<64>("a signature", s);
        let at = wide(&e.clmm);
        // The other account of the transaction: whose it is, what it gains, the fee, and its owner's signature.
        let (act, salt, other) = match a {
            MarketAct::MintRange { owner_key, signer_pubkey_hex, lower, upper, liquidity, lamports, tokens, nonce, fee, signature_hex } => {
                let owner = decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?;
                let range = Wanted { owner, lower: price(lower)?, upper: price(upper)?, liquidity: *liquidity };
                let paid = [*lamports, *tokens];
                let salt = short(&ticket::mint(&at, &range, paid, *nonce));
                let out = signed(lamports.checked_add(*fee).ok_or("an amount")?)?;
                (Act::Mint { range, paid, nonce: *nonce, opening: Opening { exits: vec![], keys: vec![*owner_key, e.clmm] } }, salt, Some((*owner_key, owner, [-out, -signed(*tokens)?], *fee, sig(signature_hex)?)))
            }
            MarketAct::BurnRange { range, liquidity, signature_hex } => {
                let acts = m.clmm.range(*range).ok_or("no such range")?.acts;
                (Act::Burn { id: *range, liquidity: *liquidity, signature: sig(signature_hex)? }, short(&ticket::burn(&at, *range, acts, *liquidity)), None)
            }
            MarketAct::CollectRange { owner_key, signer_pubkey_hex, range, leave_hex, to_hex } => {
                let r = m.clmm.range(*range).ok_or("no such range")?;
                let gains = [signed(r.owed[0])?, signed(r.owed[1])?];
                let to = (*owner_key, decode_hex_exact("signer_pubkey_hex", signer_pubkey_hex)?, gains, 0, sig(to_hex)?);
                (Act::Collect { id: *range, signature: sig(leave_hex)? }, short(&ticket::collect(&at, *range, r.acts, r.owed)), Some(to))
            }
            _ => return Err("not an act on a range".into()),
        };
        let before = m.clmm.clone();
        let (after, gains) = before.act(&act)?;
        let told = match &act {
            Act::Mint { .. } => json!({ "range": dec(before.next), "owed": owed(after.ranges.last().ok_or("a range")?) }),
            Act::Burn { id, .. } => json!({ "range": dec(*id), "owed": after.range(*id).map_or(pair([0; 2]), owed) }),
            Act::Collect { id, .. } => json!({ "range": dec(*id), "takes": { "lamports": dec(gains[0].unsigned_abs()), "tokens": dec(gains[1].unsigned_abs()) } }),
        };
        let (mut legs, mut proofs, mut fee) = (vec![], vec![], 0);
        if let Some((key, signer, [lamports, tokens], pays, signature)) = other {
            let com = narrow(&vk_account(self.batch.ledger(), &key)?.commitment).ok_or("a commitment")?;
            legs.push(leg(key, com, lamports, (e.asset, tokens), Auth::Claimed));
            proofs.push(Proof::Signed { desc: VkDesc::Signer(signer), signature });
            fee = pays;
        }
        // The account of whoever pays is named first, and the one that is paid last.
        let mine = if matches!(act, Act::Collect { .. }) { 0 } else { legs.len() };
        legs.insert(mine, leg(e.clmm, after.commitment(), gains[0], (e.asset, gains[1]), Auth::Claimed));
        proofs.insert(mine, Proof::ClmmRange(Box::new(RangeLeg::new(e.clmm_key, &before, &after, act))));
        self.run(&Transaction { salt, legs, fee, ..Transaction::default() }, proofs)?;
        m.clmm = after;
        Ok(told)
    }
}

// --- What a node tells ---

fn pair([lamports, tokens]: [u64; 2]) -> Value {
    json!({ "lamports": dec(lamports), "tokens": dec(tokens) })
}

fn owed(r: &Range) -> Value {
    pair(r.owed)
}

/// The ranges, each with what it comes to now.
pub fn view(e: &MarketsEnv, s: &Ranged) -> Value {
    let one = |r: &Range| {
        let [is, due] = s.worth(r).unwrap_or_default();
        json!({ "id": dec(r.id), "owner": hex::encode(r.owner), "house": r.owner == e.house, "lower": r.lower.to_string(), "upper": r.upper.to_string(),
            "liquidity": dec(r.liquidity), "is": pair(is), "due": pair(due), "owed": owed(r), "acts": dec(r.acts) })
    };
    s.all().map(one).collect()
}

/// The most liquidity between two prices that `most` pays for while the price is no further than `slack` parts of 10,000 from where it is, and what it
/// takes now.
pub fn quote(s: &Ranged, lower: &str, upper: &str, most: [&str; 2], slack: u32) -> Result<Value, String> {
    let (lower, upper, now) = (price(lower)?, price(upper)?, s.pool.sqrt_price);
    let amount = |n: &str| n.parse::<u64>().map_err(|_| "an amount");
    let most = [amount(most[0])?, amount(most[1])?];
    if lower >= upper || u128::from(slack) >= PARTS {
        return Err("the lower price comes first".into());
    }
    // The higher the price the more lamports, and the lower the more tokens: so the two ends say it for all between.
    let ends = [now - now / PARTS * u128::from(slack), now + now / PARTS * u128::from(slack)];
    let liquidity = ends.map(|p| liquidity_for(lower, upper, p, most)).into_iter().min().unwrap_or(0).min(MOST_LIQUIDITY - 1);
    let takes = amounts(liquidity, lower, upper, now, true).filter(|_| liquidity != 0).ok_or("these amounts make no range there: one with the price in it takes both")?;
    s.makes_room(&Wanted { owner: [0; 32], lower, upper, liquidity })?;
    Ok(json!({ "liquidity": dec(liquidity), "takes": pair(takes), "in": lower <= now && now < upper }))
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ranges that come, earn and go while others trade through them.
use dsig_binfield::BinZkProfile;
use ed25519_dalek::{Signer, SigningKey};

use super::super::super::fission::{Ask, Rate, Terms};
use super::super::super::step::{tx_of, wide};
use super::super::super::{Delta, Key, NATIVE};
use super::super::replay;
use super::*;

const E80: BinZkProfile = BinZkProfile::Everyday80;
const ONE: u128 = 1 << 64;
const LEDGER: Digest = [9; 50];
const POOL: Key = [7; 50];

fn key() -> ClmmKey {
    ClmmKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } }, asset: 7 }
}

/// `i` hundredths of the price from one.
fn at(i: i64) -> u128 {
    (ONE as i128 + i as i128 * (ONE / 200) as i128) as u128
}

fn who(i: u8) -> SigningKey {
    SigningKey::from_bytes(&[i; 32])
}

fn wanted(i: u8, lower: i64, upper: i64, liquidity: u64) -> Wanted {
    Wanted { owner: who(i).verifying_key().to_bytes(), lower: at(lower), upper: at(upper), liquidity }
}

/// Make a range for just what it takes, or `more` than that.
fn mint(s: &Ranged, w: Wanted, more: [u64; 2]) -> Ranged {
    let need = amounts(w.liquidity, w.lower, w.upper, s.pool.sqrt_price, true).unwrap();
    let paid = [need[0] + more[0], need[1] + more[1]];
    let (after, moves) = s.act(&Act::Mint { range: w, paid, nonce: 0, opening: Opening { exits: vec![], keys: vec![] } }).unwrap();
    assert_eq!(moves, paid.map(|n| n as i64));
    after
}

fn burn(s: &Ranged, id: u64, liquidity: u64) -> Ranged {
    let (after, moves) = s.act(&Act::Burn { id, liquidity, signature: [0; 64] }).unwrap();
    assert_eq!((moves, after.holds()), ([0; 2], s.holds()), "it stays in the account until it is taken out");
    after
}

fn collect(s: &Ranged, id: u64) -> (Ranged, [u64; 2]) {
    let (after, moves) = s.act(&Act::Collect { id, signature: [0; 64] }).unwrap();
    (after, moves.map(|n| (-n) as u64))
}

/// Two ranges about a price of one, the second inside the first.
fn two() -> Ranged {
    let s = Ranged::start(ONE).unwrap();
    let s = mint(&s, wanted(1, -4, 4, 1_000_000_000), [0, 0]);
    mint(&s, wanted(2, -1, 1, 2_000_000_000), [5, 9])
}

fn order(sell: bool, amount: u64) -> ClmmOrder {
    Ask { sell, amount, least: 1 }.into()
}

#[test]
fn the_ranges_make_the_pool() {
    let s = two();
    let ticks: Vec<_> = s.pool.ticks.iter().map(|t| (t.sqrt_price, t.net)).collect();
    assert_eq!(ticks, [(BOTTOM, 0), (at(-4), 1_000_000_000), (at(-1), 2_000_000_000), (at(1), -2_000_000_000), (at(4), -1_000_000_000), (TOP, 0)]);
    assert_eq!((s.pool.liquidity, s.pool.tick), (3_000_000_000, 2));
    assert!(s.pool.ok());
    assert_eq!(s.ranges[1].owed, [5, 9], "what it did not need is owed back");
    // Between two ranges that touch, the net is zero and the tick stays.
    let s = mint(&s, wanted(3, 4, 6, 1_000_000_000), [0, 0]);
    assert_eq!(s.pool.ticks[4], Tick { sqrt_price: at(4), net: 0 });
    let s = burn(&s, 0, 1_000_000_000);
    assert_eq!(s.pool.ticks[3], Tick { sqrt_price: at(4), net: 1_000_000_000 }, "one still begins there, and the tick under it is gone with who ended there");
}

#[test]
fn a_trade_across_a_range_pays_those_it_passed() {
    let s = two();
    // Past the inner range's lower end: the outer earns in both lanes, the inner in one.
    let (after, paid) = s.replay(&key(), &[order(true, 25_000_000)]).unwrap();
    assert!(paid[0] != 0 && after.pool.tick == 1);
    let fee = after.pool.reserves.fees - s.pool.reserves.fees;
    let [outer, inner] = [0, 1].map(|i| after.earned(&after.ranges[i]).unwrap());
    assert!(outer > inner / 2 && inner > 0 && outer + inner <= fee && outer + inner + 4 >= fee, "{outer} {inner} of {fee}");
    // Down there the outer range is alone, and has all of the next order's fee.
    let (later, _) = after.replay(&key(), &[order(true, 1_000_000)]).unwrap();
    let next = later.pool.reserves.fees - after.pool.reserves.fees;
    assert_eq!(later.earned(&later.ranges[1]), Some(inner));
    assert!(later.earned(&later.ranges[0]).unwrap() + 1 >= outer + next);
    // One that comes now has earned nothing of what was before.
    let new = mint(&later, wanted(3, -4, 4, 5_000_000_000), [0, 0]);
    assert_eq!(new.earned(&new.ranges[2]), Some(0));
    // The inner one is all in tokens now, and leaves with its fees.
    let gone = burn(&new, 1, 2_000_000_000);
    assert_eq!(gone.pool.ticks.len(), 4);
    let (_, out) = collect(&gone, 1);
    let need = amounts(2_000_000_000, at(-1), at(1), later.pool.sqrt_price, false).unwrap();
    assert_eq!(need[0], 0);
    assert_eq!(out, [inner + 5, need[1] + 9]);
    // The others earned what they had.
    assert_eq!(gone.earned(&gone.ranges[0]), later.earned(&later.ranges[0]));
}

/// The last range at the price leaves too, and the pool takes no orders until there is another.
#[test]
fn the_last_range_leaves() {
    let s = two();
    let (mut s, paid) = s.replay(&key(), &[order(true, 25_000_000), order(false, 40_000_000)]).unwrap();
    assert!(paid.iter().all(|n| *n != 0));
    for id in [0, 1] {
        s = burn(&s, id, s.range(id).unwrap().liquidity);
        s = collect(&s, id).0;
    }
    assert!(s.all().next().is_none() && s.pool.liquidity == 0 && s.pool.ticks.len() == 2);
    // A few units that rounding left.
    assert!(s.holds().iter().all(|n| *n < 10), "{:?}", s.holds());
    assert_eq!(replay(&key(), &s.pool, &[order(true, 1_000)]), None);
    let s = mint(&s, wanted(5, -2, 2, 1_000_000_000), [0, 0]);
    assert!(s.replay(&key(), &[order(true, 1_000_000)]).unwrap().1[0] != 0);
}

/// Whatever comes, everybody is covered at once at every step, and then all of them leave.
#[test]
fn everybody_leaves_whatever_the_others_did() {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |n: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x >> 11) % n
    };
    for _ in 0..40 {
        let mut s = mint(&Ranged::start(at(0) + u128::from(next(1 << 50))).unwrap(), wanted(1, -40, 40, 1 + next(1 << 30)), [0, 0]);
        let mut filled = 0;
        for _ in 0..120 {
            let some = *s.all().nth(next(s.all().count() as u64) as usize).unwrap();
            match next(10) {
                0 | 1 => {
                    let (lower, bits) = (next(60) as i64 - 30, 10 + next(25));
                    s = mint(&s, wanted(next(5) as u8, lower, lower + 1 + next(20) as i64, 1 + next(1 << bits)), [next(3), next(3)]);
                }
                2 => {
                    let d = if next(2) == 0 { some.liquidity } else { next(some.liquidity + 1) };
                    // The first range stays, so that there is always something at the price.
                    if some.id != 0 && let Ok((after, _)) = s.act(&Act::Burn { id: some.id, liquidity: d, signature: [0; 64] }) {
                        s = after;
                    }
                }
                3 => {
                    if let Ok((after, _)) = s.act(&Act::Collect { id: some.id, signature: [0; 64] }) {
                        s = after;
                    }
                }
                _ => {
                    let (sell, bits) = (next(2) == 0, 4 + next(26));
                    let (after, paid) = s.replay(&key(), &[order(sell, 1 + next(1 << bits))]).unwrap();
                    filled += usize::from(paid[0] != 0);
                    s = after;
                }
            }
            let all = s.all().map(|r| s.worth(r).unwrap()).fold([0u64; 4], |a, w| [a[0] + w[0][0], a[1] + w[0][1], a[2] + w[1][0], a[3] + w[1][1]]);
            let r = &s.pool.reserves;
            assert!(all[0] <= r.lamports && all[1] <= r.tokens && all[2] <= r.fees && all[3] <= r.withheld, "{all:?} of {r:?}");
        }
        assert!(filled > 10);
        let ids: Vec<u64> = s.all().map(|r| r.id).collect();
        for id in ids {
            let r = *s.range(id).unwrap();
            let all = s.worth(&r).unwrap();
            if r.liquidity != 0 {
                s = burn(&s, r.id, r.liquidity);
            }
            // One that comes to nothing is gone with that.
            let (after, out) = if s.range(r.id).is_some() { collect(&s, r.id) } else { (s, [0; 2]) };
            assert_eq!(out, [all[0][0] + all[1][0], all[0][1] + all[1][1]]);
            s = after;
        }
        assert!(s.pool.reserves.fees < 2_000 && s.pool.ticks.len() == 2);
    }
}

#[test]
fn what_is_not_a_range_is_refused() {
    let s = two();
    let refused = |s: &Ranged, act: Act| s.act(&act).unwrap_err();
    let ask = |range: Wanted, paid| Act::Mint { range, paid, nonce: 0, opening: Opening { exits: vec![], keys: vec![] } };
    let w = wanted(3, -2, 2, 1_000);
    let need = amounts(w.liquidity, w.lower, w.upper, s.pool.sqrt_price, true).unwrap();
    assert!(refused(&s, ask(w, [need[0] - 1, need[1]])).contains("the price has moved"));
    for bad in [Wanted { upper: w.lower, ..w }, Wanted { lower: BOTTOM, ..w }, Wanted { upper: TOP, ..w }, Wanted { liquidity: 0, ..w }] {
        assert!(refused(&s, ask(bad, [LIMIT / 4; 2])).contains("not a range"));
    }
    // Not between two prices that are next to each other either, where as much liquidity costs a lamport.
    assert!(refused(&s, ask(Wanted { liquidity: MOST_LIQUIDITY, ..w }, [1; 2])).contains("more liquidity than one range has"));
    let burn = |id, liquidity| Act::Burn { id, liquidity, signature: [0; 64] };
    assert!(refused(&s, burn(0, 1_000_000_001)).contains("more liquidity"));
    assert!(refused(&s, burn(0, 0)).contains("earned nothing"));
    assert!(refused(&s, burn(9, 1)).contains("no such range"));
    assert!(refused(&s, Act::Collect { id: 0, signature: [0; 64] }).contains("owed nothing"));
}

/// **A stranger's ranges are in nobody's way** (Lean `a_place_for_more`). As many as the pool takes, each with all the liquidity that a lamport or two can make: whoever brings more comes in, pays what the
/// range takes and nothing else, and the one that makes room is owed all it came to. What a receiver is shown does not grow with those that nobody takes out.
#[test]
fn nobody_fills_the_pool_with_dust() {
    let mut s = mint(&Ranged::start(ONE).unwrap(), wanted(1, -4, 4, 1_000_000_000), [0, 0]);
    let first = s.value(1_000_000_000, at(-4), at(4));
    // Between neighbouring prices, where a lamport is a lot of liquidity, and far above, where a token is worth nothing.
    for i in 1..MOST_RANGES as u128 {
        let near = Wanted { owner: [9; 32], lower: ONE + 64 * i, upper: ONE + 64 * i + 64, liquidity: MOST_LIQUIDITY - 1 };
        let far = Wanted { lower: PRICE_LIMIT / 2 + i, upper: PRICE_LIMIT / 2 + 2 * i, ..near };
        s = mint(&s, if i % 2 == 0 { near } else { far }, [0, 0]);
    }
    assert!(s.ranges.len() == MOST_RANGES && s.pool.ok());
    let ask = |w: Wanted| Act::Mint { range: w, paid: amounts(w.liquidity, w.lower, w.upper, ONE, true).unwrap(), nonce: 0, opening: Opening { exits: vec![], keys: vec![] } };
    let dust = s.act(&ask(Wanted { owner: [9; 32], lower: PRICE_LIMIT / 2, upper: PRICE_LIMIT / 2 + 1, liquidity: 1 })).unwrap_err();
    assert!(dust.contains("all the ranges it takes"), "{dust}");
    // As many again as there are places, each with its owner: the dust goes, and then the least of them.
    let shown = |s: &Ranged, act: &Act, after: &Ranged| {
        let part = s.part(act, after);
        let (then, _) = part.act(act).unwrap();
        assert_eq!((part.commitment(), then.commitment()), (s.commitment(), after.commitment()));
        let mut b = vec![];
        part.over.write(&mut b);
        b.len()
    };
    for i in 0..2 * MOST_RANGES as u64 {
        let act = ask(wanted(2, -2, 2, 1_000_000 + 1_000 * i));
        let (after, _) = s.act(&act).unwrap();
        assert!(after.ranges.len() == MOST_RANGES && after.pool.ok() && shown(&s, &act, &after) < 2_000);
        s = after;
    }
    assert!(s.ranges.iter().all(|r| r.owner != [9; 32]) && s.range(0).unwrap().liquidity != 0, "{first}");
    // Who made room has all of it, less what rounding left, by one signature.
    let gone: Vec<Range> = s.over.iter().map(|x| *x.1).filter(|r| r.owner != [9; 32]).collect();
    assert_eq!(gone.len(), MOST_RANGES + 1);
    for r in gone.iter().step_by(40) {
        let put = amounts(1_000_000 + 1_000 * (r.id - MOST_RANGES as u64), r.lower, r.upper, ONE, true).unwrap();
        assert!(r.owed.iter().zip(put).all(|(o, p)| *o + 1 >= p));
        let act = Act::Collect { id: r.id, signature: [0; 64] };
        let (after, out) = s.act(&act).unwrap();
        assert!(shown(&s, &act, &after) < 2_000 && out == r.owed.map(|n| -(n as i64)) && after.range(r.id).is_none());
    }
    // All of it is covered, and all of it leaves.
    let ids: Vec<u64> = s.all().map(|r| r.id).collect();
    for id in ids {
        if s.range(id).unwrap().liquidity != 0 {
            s = burn(&s, id, s.range(id).unwrap().liquidity);
        }
        if s.range(id).is_some() {
            s = collect(&s, id).0;
        }
    }
    assert!(s.all().next().is_none() && s.pool.ticks.len() == 2);
}

#[test]
fn liquidity_for_amounts_is_the_most_they_make() {
    for (price, most) in [(ONE, [10_000_000, 10_000_000]), (at(-9), [77, 1_000_003]), (at(30), [5_000_001, 3]), (at(3) + 1, [1 << 40, 1 << 20])] {
        let (lower, upper) = (at(-8), at(7));
        let l = liquidity_for(lower, upper, price, most);
        let fits = |l| amounts(l, lower, upper, price, true).is_some_and(|n| n[0] <= most[0] && n[1] <= most[1]);
        assert!(l != 0 && fits(l) && !fits(l + 1 + l / 1_000), "{l}");
    }
}

fn statement(tx: Digest, before: &Ranged, after: &Ranged, moves: [i64; 2]) -> LegStatement {
    let deltas = [NATIVE, 7].into_iter().zip(moves).filter(|x| x.1 != 0).map(|(asset, delta)| Delta { asset, delta }).collect();
    LegStatement { tx, key: POOL, before: wide(&before.commitment()), after: wide(&after.commitment()), deltas, slot: 3, nonce: 0 }
}

/// A range is its owner's: nobody else takes anything out, nobody makes the owner's word serve twice, and a payment is for the range it names.
#[test]
fn a_range_is_its_owners() {
    let s = two();
    let (s, _) = s.replay(&key(), &[order(true, 4_000_000)]).unwrap();
    let leg = |before: &Ranged, act: Act, tx: &Root| {
        let (after, moves) = before.act(&act).unwrap();
        let st = statement(wide(tx), before, &after, moves);
        (RangeLeg { key: key(), before: before.clone(), act }.verify(&LEDGER, &st), after)
    };
    let burned = |by: u8, id: u64, acts: u64, d: u64| {
        let tx = tx_of(&short(&ticket::burn(&POOL, id, acts, d)), &[], std::iter::once(short(&POOL)));
        (Act::Burn { id, liquidity: d, signature: who(by).sign(&ticket::burn_signed(&LEDGER, &POOL, &wide(&tx), id, acts, d)).to_bytes() }, tx)
    };
    // Range 1 is of owner 2.
    let (act, tx) = burned(2, 1, 0, 1_000);
    let (ok, after) = leg(&s, act.clone(), &tx);
    ok.unwrap();
    let (stranger, tx1) = burned(1, 1, 0, 1_000);
    assert!(leg(&s, stranger, &tx1).0.unwrap_err().contains("did not sign"));
    assert!(leg(&after, act, &tx).0.unwrap_err().contains("did not sign"), "the same word again");

    let owed = after.ranges[1].owed;
    let to = [5, 6, 7, 8];
    let tx = tx_of(&short(&ticket::collect(&POOL, 1, 1, owed)), &[], [short(&POOL), to].into_iter());
    let taken = |by: u8, tx: &Root| Act::Collect { id: 1, signature: who(by).sign(&ticket::collect_signed(&LEDGER, &POOL, &wide(tx), 1, 1, owed)).to_bytes() };
    leg(&after, taken(2, &tx), &tx).0.unwrap();
    assert!(leg(&after, taken(3, &tx), &tx).0.unwrap_err().contains("did not sign"));
    let elsewhere = tx_of(&short(&ticket::collect(&POOL, 1, 1, owed)), &[], [short(&POOL), [1; 4]].into_iter());
    assert!(leg(&after, taken(2, &tx), &elsewhere).0.unwrap_err().contains("did not sign"), "to another account");

    let w = wanted(4, -3, 3, 1_000_000);
    let need = amounts(w.liquidity, w.lower, w.upper, s.pool.sqrt_price, true).unwrap();
    let keys = vec![to, short(&POOL)];
    let tx = tx_of(&short(&ticket::mint(&POOL, &w, need, 8)), &[], keys.iter().copied());
    let made = |range: Wanted, paid| Act::Mint { range, paid, nonce: 8, opening: Opening { exits: vec![], keys: keys.clone() } };
    leg(&s, made(w, need), &tx).0.unwrap();
    assert!(leg(&s, made(Wanted { owner: [3; 32], ..w }, need), &tx).0.unwrap_err().contains("nobody pays for"));
    // Another state after, and other amounts than the range's.
    let (after, moves) = s.act(&made(w, need)).unwrap();
    let good = RangeLeg { key: key(), before: s.clone(), act: made(w, need) };
    let mut richer = after.clone();
    richer.ranges[2].liquidity += 1;
    assert!(good.verify(&LEDGER, &statement(wide(&tx), &s, &richer, moves)).unwrap_err().contains("ranges after"));
    assert!(good.verify(&LEDGER, &statement(wide(&tx), &s, &after, [moves[0] - 1, moves[1]])).unwrap_err().contains("does not move"));
}

/// Orders through ranges, by the book's proof: a receiver divides the fees itself, and takes no other division.
#[test]
fn orders_through_ranges_have_a_proof() {
    let s = two();
    let l = [order(true, 25_000_000), order(false, 3_000_000), Ask { sell: false, amount: 1_000_000, least: LIMIT - 1 }.into()];
    let (after, o, leg) = s.prove(&key(), &l, E80, [4; 32]).unwrap();
    let tx = [1; 50];
    let st = statement(tx, &s, &after, o.gained);
    leg.verify_leg(&st, E80).unwrap();
    // The inner range's fees said to be the outer's.
    let mut other = after.clone();
    other.grown.swap(1, 2);
    assert!(leg.verify_leg(&statement(tx, &s, &other, o.gained), E80).unwrap_err().contains("the pool after"));
    // Another order than the proof's, a pool that is not the account's, and ranges that changed on the way.
    let mut bad = leg.clone();
    bad.orders[1].ask.least = 2;
    assert!(bad.verify_leg(&st, E80).unwrap_err().contains("not those of the proof"));
    let mut bad = leg.clone();
    bad.grown[1] += 1;
    assert!(bad.verify_leg(&st, E80).unwrap_err().contains("not the pool"));
    let mut other = after.clone();
    other.ranges[0].owed[0] += 1;
    assert!(leg.verify_leg(&statement(tx, &s, &other, o.gained), E80).unwrap_err().contains("the pool after"));
}

/// The price can be shown under the commitment, by the way that every pool has.
#[test]
fn the_price_is_on_its_way() {
    let s = two();
    let mut x = s.commitment();
    for right in Ranged::SPOT {
        let [l, r] = s.sides(&x).unwrap();
        assert_eq!(h(l, r), x);
        x = if right { r } else { l };
    }
    assert_eq!(x[..2], words(s.pool.sqrt_price));
}

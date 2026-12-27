// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check receiver-side transitions against integer cash flows and exact fractions.
use super::fission::{self, Ask, PARTS, Pool, PoolKey, Rate, Terms};
use super::fission_clmm::{ClmmKey, ClmmOrder, ranges::{Act, Ranged, Wanted}};
use super::partition_key::{Basis, even};
use super::shielded_amm::Opening;
use super::step::LIMIT;

#[path = "../../../seeded.rs"]
mod seeded;
use seeded::{Rng, check};

fn fee(r: Rate, n: u64) -> u64 {
    let product = u128::from(n) * u128::from(r.parts);
    ((product + u128::from(PARTS - 1)) / u128::from(PARTS)).min(r.cap.into()) as u64
}

#[test]
fn swaps_round_in_and_fees_are_monotone() {
    check(0x4350_4d4d, 24, |words| {
        let mut r = Rng(words[0]);
        let mut rate = || Rate { parts: r.below(PARTS + 1), cap: r.below(100_000) };
        let terms = Terms { fee: rate(), transfer: rate() };
        let key = PoolKey { terms, asset: 7 };
        let mut pool = Pool { lamports: 1 + r.below(1 << 50), tokens: 1 + r.below(1 << 50), fees: 0, withheld: 0 };
        for &word in words {
            let mut r = Rng(word);
            let amount = [0, 1, PARTS - 1, PARTS, LIMIT - 1, r.below(1 << 40), r.below(100_000)][r.below(7) as usize];
            let sell = r.below(2) == 1;
            let (a, b, input, output) = if sell {
                (pool.tokens, pool.lamports, terms.transfer, terms.fee)
            } else {
                (pool.lamports, pool.tokens, terms.fee, terms.transfer)
            };
            for rate in [input, output] {
                let charged = |n| fission::fee_of(rate, n).1;
                assert_eq!(charged(amount), fee(rate, amount));
                assert!(charged(amount) <= charged(amount + 1));
            }
            let net = amount - fee(input, amount);
            let denom = u128::from(a + net);
            let numerator = u128::from(b) * u128::from(net);
            let gross = (numerator / denom) as u64;
            let out = gross - fee(output, gross);
            let least = if r.below(4) == 0 { out + 1 } else { out };
            let ask = Ask { sell, amount, least };
            let (after, paid) = fission::replay(&key, &pool, &[ask]).unwrap();
            let i = usize::from(sell);
            if out == 0 || least > out || pool.holds()[i] + amount >= LIMIT {
                assert_eq!((after, paid), (pool, vec![0]));
            } else {
                assert_eq!(paid, [out]);
                assert!(u128::from(paid[0]) * denom <= numerator);
                assert_eq!(after.holds()[i], pool.holds()[i] + amount);
                assert_eq!(after.holds()[1 - i] + out, pool.holds()[1 - i]);
                let charged = [after.fees - pool.fees, after.withheld - pool.withheld];
                assert_eq!([charged[i], charged[1 - i]], [amount - net, gross - out]);
                assert!(u128::from(after.lamports) * u128::from(after.tokens) >= u128::from(pool.lamports) * u128::from(pool.tokens));
            }
            pool = after;
        }
    });
}

#[test]
fn partition_prefixes_and_remainders() {
    check(0x5041_5254, 31, |words| {
        let mut r = Rng(words[0]);
        let q = [0, 1, u64::MAX, r.next(), r.below(10_000)][r.below(5) as usize];
        let unit = 1 + r.below(1000);
        let mut owed: Vec<_> = words.iter().map(|n| n % 100_000).collect();
        owed.sort_unstable();
        let k = owed.len() + 1;
        let degree = r.below(5) as u32;
        let spline = Basis::Spline { cells: 2 + r.below(26) as u32, width: 1 + r.below(128), degree };
        for x in [0, 1, r.below(2048), r.next()] {
            let waterfall = Basis::Waterfall { unit, owed: owed.clone() }.pays(q, x).unwrap();
            let split = even(k, q);
            let mut sum = 0u128;
            for (i, &debt) in owed.iter().enumerate() {
                sum += u128::from(waterfall[i]);
                let claim = u128::from(debt * unit);
                if debt == 0 || x == 0 {
                    assert_eq!(sum, if debt == 0 { 0 } else { q.into() });
                } else {
                    assert!(sum == u128::from(q) || sum * u128::from(x) >= claim);
                    assert!(sum == 0 || (sum - 1) * u128::from(x) < claim);
                }
                assert_eq!(split[..=i].iter().sum::<u64>() as u128, q as u128 * (i + 1) as u128 / k as u128);
            }
            for parts in [split, waterfall, spline.pays(q, x).unwrap(), Basis::Tranches { attach: owed.clone() }.pays(q, x).unwrap()] {
                assert_eq!(parts.iter().map(|n| u128::from(*n)).sum::<u128>(), u128::from(q));
            }
        }
    });
}

const Q: u128 = 1 << 64;

// All generated prices lie strictly between 0 and Q. Subtract two fractions
// L*Q/a - L*Q/b by comparing their remainders, so even the cross products
// fit u128. This avoids using the pool's wide division as its own oracle.
fn exact(l: u64, lo: u128, hi: u128, price: u128, up: bool) -> [u64; 2] {
    let p = price.clamp(lo, hi);
    let n = u128::from(l) * Q;
    let cash = u128::from(l) * (p - lo);
    let left = (n % p) * hi;
    let right = (n % hi) * p;
    let tokens = n / p - n / hi;
    if up {
        [cash.div_ceil(Q) as u64, (tokens + u128::from(left > right)) as u64]
    } else {
        [(cash / Q) as u64, (tokens - u128::from(left < right)) as u64]
    }
}

fn solvent(s: &Ranged, shares: &[u64]) {
    let mut principal = [0u64; 2];
    let mut due = [0u64; 2];
    let mut active = 0;
    for (id, &l) in shares.iter().enumerate() {
        assert_eq!(s.range(id as u64).map_or(0, |x| x.liquidity), l);
    }
    for x in s.all() {
        let [is, owed] = s.worth(x).unwrap();
        assert_eq!(is, exact(x.liquidity, x.lower, x.upper, s.pool.sqrt_price, false));
        for i in 0..2 {
            principal[i] += is[i];
            due[i] += owed[i];
        }
        if (x.lower..x.upper).contains(&s.pool.ticks[s.pool.tick].sqrt_price) {
            active += x.liquidity;
        }
    }
    assert_eq!(s.pool.liquidity, active);
    let r = s.pool.reserves;
    assert!(principal[0] <= r.lamports && principal[1] <= r.tokens);
    assert!(due[0] <= r.fees && due[1] <= r.withheld);
}

fn mint(s: &Ranged, shares: &mut Vec<u64>, r: &mut Rng) -> Ranged {
    let lower = (8 + u128::from(r.below(23))) * (Q / 64);
    let upper = (34 + u128::from(r.below(28))) * (Q / 64);
    let liquidity = 100_000 + r.below(1_000_000);
    let range = Wanted { owner: [s.next as u8; 32], lower, upper, liquidity };
    let need = exact(liquidity, lower, upper, s.pool.sqrt_price, true);
    let change = [1 + r.below(100), r.below(100)];
    let paid = [0, 1].map(|i| need[i] + change[i]);
    let (next, moves) = s.act(&Act::Mint { range, paid, nonce: s.next, opening: Opening { exits: vec![], keys: vec![] } }).unwrap();
    shares.push(liquidity);
    assert_eq!(moves, paid.map(|n| n as i64));
    assert_eq!(next.holds(), [0, 1].map(|i| s.holds()[i] + paid[i]));
    assert_eq!(next.range(s.next).unwrap().owed, change);
    next
}

fn burn(s: &Ranged, shares: &mut [u64], id: u64, liquidity: u64) -> Ranged {
    let x = s.range(id).unwrap();
    let [a, b] = exact(liquidity, x.lower, x.upper, s.pool.sqrt_price, false);
    let owed = [x.owed[0] + s.earned(x).unwrap() + a, x.owed[1] + b];
    let (next, moves) = s.act(&Act::Burn { id, liquidity, signature: [0; 64] }).unwrap();
    shares[id as usize] -= liquidity;
    assert_eq!((moves, next.holds()), ([0; 2], s.holds()));
    assert_eq!(next.range(id).map_or([0; 2], |x| x.owed), owed);
    next
}

fn collect(s: &Ranged, id: u64) -> Ranged {
    let owed = s.range(id).unwrap().owed;
    let act = Act::Collect { id, signature: [0; 64] };
    let (next, moves) = s.act(&act).unwrap();
    assert_eq!(moves, owed.map(|n| -(n as i64)));
    assert_eq!(next.holds(), [0, 1].map(|i| s.holds()[i] - owed[i]));
    assert!(next.act(&act).is_err());
    next
}

fn trade(s: &Ranged, key: &ClmmKey, sell: bool, amount: u64) -> Ranged {
    let order = ClmmOrder::from(Ask { sell, amount, least: 1 });
    let (next, paid) = s.replay(key, &[order]).unwrap();
    if paid[0] == 0 {
        assert_eq!(&next, s);
        return next;
    }
    let i = usize::from(sell);
    assert_eq!(next.holds()[i], s.holds()[i] + amount);
    assert_eq!(next.holds()[1 - i] + paid[0], s.holds()[1 - i]);
    let (from, to) = (s.pool.sqrt_price, next.pool.sqrt_price);
    assert_eq!(to < from, sell);
    // Independent sum over the price intervals traversed. Each interval
    // rounds the output down once, even with many overlapping owners.
    let mut gross = 0;
    for pair in s.pool.ticks.windows(2) {
        let lo = pair[0].sqrt_price.max(from.min(to));
        let hi = pair[1].sqrt_price.min(from.max(to));
        if lo >= hi { continue; }
        let l = s.ranges.iter().filter(|x| x.lower <= lo && hi <= x.upper).map(|x| x.liquidity).sum();
        gross += exact(l, lo, hi, if sell { hi } else { lo }, false)[1 - i];
    }
    let (a, b) = (s.pool.reserves, next.pool.reserves);
    let rates = [key.terms.fee, key.terms.transfer];
    let charged = [b.fees - a.fees, b.withheld - a.withheld];
    assert_eq!(charged[i], fee(rates[i], amount));
    assert_eq!(charged[1 - i], fee(rates[1 - i], gross));
    assert_eq!(paid[0] + charged[1 - i], gross);
    assert!(s.grown.iter().zip(&next.grown).all(|(old, new)| old <= new));
    next
}

#[test]
fn range_shares_fees_and_full_withdrawal() {
    check(0x434c_4d4d, 16, |words| {
        let mut rng = Rng(words[0]);
        let terms = Terms { fee: Rate { parts: 30 + rng.below(200), cap: 300 }, transfer: Rate { parts: rng.below(100), cap: 80 } };
        let key = ClmmKey { asset: 7, terms };
        let mut shares = vec![];
        let mut s = mint(&Ranged::start(Q / 2).unwrap(), &mut shares, &mut rng);
        // Ensure even a one-word run accrues and collects actual fees.
        s = trade(&s, &key, false, 1000 + rng.below(1000));
        assert!(s.earned(&s.ranges[0]).unwrap() > 0);
        s = burn(&s, &mut shares, 0, 0);
        s = collect(&s, 0);
        for &word in words {
            let mut r = Rng(word);
            if s.pool.liquidity == 0 {
                s = mint(&s, &mut shares, &mut r);
            }
            let op = r.below(5);
            s = if op == 0 || s.pool.liquidity == 0 {
                mint(&s, &mut shares, &mut r)
            } else if op <= 2 {
                trade(&s, &key, op == 1, 1 + r.below(60_000))
            } else {
                let x = s.ranges[r.below(s.ranges.len() as u64) as usize];
                if op == 4 && x.owed != [0; 2] {
                    collect(&s, x.id)
                } else {
                    let n = if op == 3 { x.liquidity } else { 1 + r.below(x.liquidity) };
                    burn(&s, &mut shares, x.id, n)
                }
            };
            solvent(&s, &shares);
        }
        while !s.ranges.is_empty() {
            let x = s.ranges[rng.below(s.ranges.len() as u64) as usize];
            s = burn(&s, &mut shares, x.id, x.liquidity);
            solvent(&s, &shares);
        }
        for id in 0..s.next {
            if s.range(id).is_some() {
                s = collect(&s, id);
            }
        }
        assert!(s.all().next().is_none() && shares.iter().all(|&n| n == 0));
    });
}

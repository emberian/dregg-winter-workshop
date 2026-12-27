// SPDX-License-Identifier: AGPL-3.0-or-later
//! The book of a concentrated pool's orders on what it must take and what it must not.
use super::super::fission::Rate;
use super::super::refusals::refused_by;
use super::*;
use crate::sem_vm::SemBinPcsPolicy;
use dsig_binfield::BinTarget;

const E80: BinZkProfile = BinZkProfile::Everyday80;
const ONE: u128 = 1 << 64;

fn key() -> ClmmKey {
    ClmmKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } }, asset: 7 }
}

/// Nine ticks, a hundredth of the price apart, about a price of one, with less liquidity the further away.
pub(super) fn pool() -> ClmmPool {
    let at = |i: i64| (ONE as i128 + i as i128 * (ONE / 200) as i128) as u128;
    let net = [1_000_000_000i64, 2_000_000_000, 3_000_000_000, 4_000_000_000, -500_000_000, -3_500_000_000, -3_000_000_000, -2_000_000_000, -1_000_000_000];
    let ticks: Vec<Tick> = (-4..5).zip(net).map(|(i, net)| Tick { sqrt_price: at(i), net }).collect();
    ClmmPool {
        reserves: Pool { lamports: 1_000_000_007, tokens: 1_000_000_019, fees: 11, withheld: 5 },
        sqrt_price: ONE + 12_345_678_901,
        liquidity: 9_500_000_000,
        tick: 4,
        ticks,
    }
}

/// `n` orders; of 1,000, `probes` ask more than the pool pays and `long` reach past a tick.
pub(super) fn orders(n: u64, probes: u64, long: u64) -> Vec<ClmmOrder> {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    (0..n)
        .map(|i| {
            x = x.wrapping_mul(0xd134_2543_de82_ef95).wrapping_add(i | 1);
            let least = if (x >> 20) % 1_000 < probes { LIMIT } else { 1 };
            let amount = if (x >> 8) % 1_000 < long { 50_000_000 + (x >> 44) } else { 1_000 + (x >> 44) % 900_000 };
            ClmmOrder { ask: Ask { sell: i & 1 == 1, amount, least }, limit: None }
        })
        .collect()
}

#[test]
fn the_book_takes_orders_as_the_pool_does() {
    for (n, probes, long) in [(1, 0, 0), (1, 1_000, 0), (1, 0, 1_000), (1, 1_000, 1_000), (16, 500, 300), (64, 900, 100), (64, 0, 200), (128, 1_000, 500)] {
        let l = orders(n, probes, long);
        let (o, exec) = run(&key(), &pool(), &l).unwrap();
        let s = &exec.statement;
        assert_eq!(s.outs[..3], [n, o.gained[0] as u64, o.gained[1] as u64]);
        assert_eq!(s.outs[3..], chain(&l.iter().zip(&o.paid).flat_map(|(a, p)| a.blocks(*p)).collect::<Vec<_>>()));
        assert!(o.paid.iter().zip(&l).all(|(p, a)| a.ask.least == 1 || *p == 0) && (probes == 1_000 || o.paid.iter().any(|p| *p != 0)));
        assert_eq!(probes == 1_000, o.after == pool());
        if long == 1_000 {
            assert!(o.steps > n as usize, "an order past a tick is several lanes");
        }
    }
}

/// The outcome of the book on what `f` leaves of what honest lanes read.
fn with(l: &[ClmmOrder], f: impl FnOnce(&mut ClmmPool, &mut Vec<Taken>)) -> SemOutcome {
    let mut p = pool();
    let mut taken = l.iter().map(|o| p.take(&key().terms, o).unwrap()).collect();
    let mut start = pool();
    f(&mut start, &mut taken);
    execute(&key(), &start, &taken).map_or(SemOutcome::Trap, |e| e.statement.outcome)
}

/// The price after a step, the tokens it moves and the fees are advice: a lane with another traps.
#[test]
fn wrong_advice_is_refused() {
    // A sale and a purchase inside an interval, and one of each past a tick.
    let ask = |sell, amount| ClmmOrder::from(Ask { sell, amount, least: 1 });
    let l = [ask(true, 40_000), ask(false, 70_001), ask(true, 60_000_000), ask(false, 90_000_000)];
    assert_eq!(with(&l, |_, _| ()), SemOutcome::Ok);
    for i in 0..4 {
        for at in 0..4 {
            for d in [1u64, u64::MAX] {
                assert_ne!(with(&l, |_, t| t[i].steps[0][at] = t[i].steps[0][at].wrapping_add(d)), SemOutcome::Ok, "word {at} of order {i}");
            }
        }
        assert_ne!(with(&l, |_, t| t[i].order[3] += 1), SemOutcome::Ok, "the fee on what comes in");
        assert_ne!(with(&l, |_, t| t[i].order[1] = LIMIT), SemOutcome::Ok, "an amount over the limit");
    }
    // A step past the tick without stopping at it.
    let skipped = with(&l, |_, t| {
        t[2].steps.remove(0);
    });
    assert_ne!(skipped, SemOutcome::Ok);
    // Ticks other than the committed ones, and ticks out of order under their own commitment.
    let bad = |f: &dyn Fn(&mut ClmmPool)| with(&l[..2], |p, _| f(p));
    assert_ne!(bad(&|p| p.ticks.swap(0, 1)), SemOutcome::Ok);
    assert_ne!(bad(&|p| p.ticks[8].sqrt_price = PRICE_LIMIT), SemOutcome::Ok);
    assert_ne!(bad(&|p| p.tick = 3), SemOutcome::Ok);
    assert_ne!(bad(&|p| p.tick = 8), SemOutcome::Ok);
    assert_ne!(bad(&|p| p.liquidity = 0), SemOutcome::Ok);
    assert_ne!(bad(&|p| p.reserves.lamports = LIMIT), SemOutcome::Ok);
}

/// Orders that are not filled leave the price, the liquidity and the tick, however far they went.
#[test]
fn an_order_is_filled_whole_or_not_at_all() {
    let one = |o: ClmmOrder| run(&key(), &pool(), &[o]).unwrap().0;
    let far = |sell| ClmmOrder::from(Ask { sell, amount: 80_000_000, least: 1 });
    for sell in [false, true] {
        let o = one(far(sell));
        assert!(o.steps >= 3 && o.paid[0] != 0 && o.after.tick != pool().tick && o.after.liquidity != pool().liquidity);
        // One unit more than it is paid; a price limit it meets, and one it passes by a unit.
        let ask = Ask { least: o.paid[0], ..far(sell).ask };
        assert_eq!(one(ask.into()).after, o.after);
        assert_eq!(one(Ask { least: o.paid[0] + 1, ..ask }.into()).after, pool());
        let short = if sell { o.after.sqrt_price + 1 } else { o.after.sqrt_price - 1 };
        assert_eq!(one(ClmmOrder { ask, limit: Some(o.after.sqrt_price) }).after, o.after);
        let missed = one(ClmmOrder { ask, limit: Some(short) });
        assert_eq!((missed.after, missed.paid), (pool(), vec![0]));
        // More than all the ticks have.
        let all = one(ClmmOrder::from(Ask { sell, amount: 900_000_000, least: 1 }));
        assert_eq!((all.after, all.paid), (pool(), vec![0]));
    }
    // An order for nothing, and a tick behind which there would be no liquidity.
    assert_eq!(one(ClmmOrder::from(Ask { sell: true, amount: 0, least: 0 })).paid, [0]);
    let mut dry = pool();
    dry.ticks[4].net = 9_500_000_000;
    let (after, paid) = replay(&key(), &dry, &[far(true)]).unwrap();
    assert_eq!((after, paid), (dry.clone(), vec![0]));
    run(&key(), &dry, &[far(true), far(false)]).unwrap();
}

/// The ends of the range of prices, where the products have the most words.
#[test]
fn prices_at_the_ends_of_the_range() {
    // Whirlpool's least and greatest.
    let (lo, hi) = (4_295_048_016u128, 79_226_673_515_401_279_992_447_579_055u128);
    let ticks = vec![Tick { sqrt_price: lo, net: 1 << 40 }, Tick { sqrt_price: hi, net: -(1 << 40) }];
    let reserves = Pool { lamports: LIMIT / 2, tokens: LIMIT / 2, fees: 0, withheld: 0 };
    for sqrt_price in [lo, lo + 1, 1 << 40, ONE, 1 << 80, hi - 1, hi] {
        let p = ClmmPool { reserves, sqrt_price, liquidity: 1 << 40, tick: 0, ticks: ticks.clone() };
        for sell in [false, true] {
            for amount in [1, 1_000, 1 << 30, 1 << 50] {
                let l = [ClmmOrder::from(Ask { sell, amount, least: 0 })];
                if replay(&key(), &p, &l).is_some() {
                    run(&key(), &p, &l).unwrap();
                }
            }
        }
    }
}

#[test]
fn a_proof_is_of_its_statement_alone() {
    let l = [orders(12, 500, 300), vec![ClmmOrder { ask: Ask { sell: false, amount: 9_000, least: 1 }, limit: Some(ONE + ONE / 300) }]].concat();
    let (o, leg) = prove(&key(), &pool(), &l, E80, [3; 32]).unwrap();
    let (before, after) = (pool().commitment(), o.after.commitment());
    leg.verify(&before, &after, &o.gained, E80).unwrap();
    let refused = |leg: &ClmmLeg, before: &Root, after: &Root, gained: &[i64; 2]| assert!(leg.verify(before, after, gained, E80).is_err());
    refused(&leg, &before, &after, &[o.gained[0] - 1, o.gained[1]]);
    refused(&leg, &before, &after, &[o.gained[0], o.gained[1] - 1]);
    // Another pool before or after: its price, its tick, its ticks.
    refused(&leg, &ClmmPool { sqrt_price: pool().sqrt_price + 1, ..pool() }.commitment(), &after, &o.gained);
    refused(&leg, &before, &ClmmPool { tick: o.after.tick + 1, ..o.after.clone() }.commitment(), &o.gained);
    let mut moved = o.after.clone();
    moved.ticks[0].net += 1;
    refused(&leg, &before, &moved.commitment(), &o.gained);
    // Other terms, an order fewer, and the last order without its limit.
    let mut other = leg.clone();
    other.key.terms.fee.parts -= 1;
    refused(&other, &before, &after, &o.gained);
    refused(&ClmmLeg { orders: leg.orders - 1, ..leg.clone() }, &before, &after, &o.gained);
    let free = l.iter().zip(&o.paid).flat_map(|(a, p)| ClmmOrder::from(a.ask).blocks(*p)).collect::<Vec<_>>();
    refused(&ClmmLeg { fills: chain(&free), ..leg }, &before, &after, &o.gained);
}

/// A lane that is not the run's is refused by its own rows, or by the links to its neighbours where every row of it holds.
#[test]
fn lanes_that_were_changed_have_no_proof() {
    let far = |least| ClmmOrder::from(Ask { sell: true, amount: 60_000_000, least });
    let l = [orders(2, 0, 0), vec![far(LIMIT - 1), far(1)], orders(2, 0, 0)].concat();
    let (o, exec) = run(&key(), &pool(), &l).unwrap();
    assert_eq!((o.steps, o.paid[2]), (9, 0));
    let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Offchain);
    let proof = book().prove(&exec, &SemProveOptions::new(policy, [8; 32])).unwrap();
    book().verify(&exec.statement, &proof, &policy).unwrap();
    // Word `at` of step lane `i`, one more: the carried words are after the two arguments.
    let changed = |i: usize, at: usize| {
        let mut e = exec.clone();
        e.region_lane_inputs[2][i][at] += 1;
        e
    };
    // The reserves, the pool's price, tick and liquidity, the order's own on its way past the tick, and what it had put in by then.
    let who = [(1, 2), (4, 6), (4, 8), (4, 9), (3, 10), (3, 12), (3, 26), (3, 27), (6, 28)].map(|(i, at)| refused_by(book(), &changed(i, at), 2, i));
    let next = "adjacent_link";
    assert_eq!(who, [next, next, next, next, next, "its products", next, next, "its rows"]);
}

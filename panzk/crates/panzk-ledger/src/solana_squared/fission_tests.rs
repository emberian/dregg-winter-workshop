// SPDX-License-Identifier: AGPL-3.0-or-later
//! The book of orders on what it must take and what it must not.
use super::super::refusals::refused_by;
use super::*;
use crate::sem_vm::SemBinPcsPolicy;
use dsig_binfield::BinTarget;

const E80: BinZkProfile = BinZkProfile::Everyday80;

fn key() -> PoolKey {
    // 30 parts in ten thousand for the pool, one in a hundred up to 5,000 for the token.
    PoolKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } }, asset: 7 }
}

fn pool() -> Pool {
    Pool { lamports: 1_000_000_007, tokens: 3_000_000_019, fees: 11, withheld: 5 }
}

/// `n` orders, of which `probes` in 1,000 ask more than the pool pays.
pub(super) fn orders(n: u64, probes: u64) -> Vec<Ask> {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    (0..n)
        .map(|i| {
            x = x.wrapping_mul(0xd134_2543_de82_ef95).wrapping_add(i | 1);
            let least = if (x >> 20) % 1_000 < probes { LIMIT } else { 1 };
            Ask { sell: x >> 40 & 1 == 1, amount: 1_000 + (x >> 44) % 900_000, least }
        })
        .collect()
}

/// The outcome of the book on the blocks `f` leaves of honest ones.
fn with(asks: &[Ask], f: impl FnOnce(&mut Vec<[Root; 2]>)) -> SemOutcome {
    let mut p = pool();
    let mut blocks = asks.iter().map(|o| p.take(&key().terms, o).unwrap().1).collect();
    f(&mut blocks);
    execute(&key(), &pool(), &blocks).unwrap().statement.outcome
}

#[test]
fn the_book_takes_orders_as_the_pool_does() {
    for (n, probes) in [(1, 0), (1, 1_000), (2, 500), (16, 965), (64, 965), (64, 0), (256, 1_000)] {
        let asks = orders(n, probes);
        let (o, exec) = run(&key(), &pool(), &asks).unwrap();
        let s = &exec.statement;
        assert_eq!(s.outs[..3], [n, o.gained[0] as u64, o.gained[1] as u64]);
        assert_eq!(s.outs[3..], chain(&asks.iter().zip(&o.paid).map(|(a, p)| block(a, *p)).collect::<Vec<_>>()));
        let k = |p: &Pool| p.lamports as u128 * p.tokens as u128;
        assert!(k(&o.after) >= k(&pool()));
        assert_eq!(o.paid.iter().filter(|p| **p == 0).count() as u64, asks.iter().filter(|a| a.least == LIMIT).count() as u64);
        if probes == 1_000 {
            assert_eq!(o.after, pool());
        }
    }
    // The fee's cap, the ends of the range and an order for nothing.
    let small = Pool { lamports: 1, tokens: LIMIT - 1, fees: 0, withheld: 0 };
    for amount in [0, 1, LIMIT - 1] {
        for sell in [false, true] {
            run(&key(), &small, &[Ask { sell, amount, least: 0 }]).unwrap();
        }
    }
    assert!(run(&key(), &pool(), &[Ask { sell: false, amount: LIMIT, least: 0 }]).is_err());
    assert!(run(&key(), &pool(), &[]).is_err());
}

/// The quotients are advice: a lane with another traps.
#[test]
fn wrong_quotients_are_refused() {
    let asks = orders(4, 0);
    assert_eq!(with(&asks, |_| ()), SemOutcome::Ok);
    // One unit more for the trader, whose remainder is then negative; one less, whose remainder is the divisor or more.
    for d in [1u64, u64::MAX] {
        assert_ne!(with(&asks, |b| b[2][1][0] = b[2][1][0].wrapping_add(d)), SemOutcome::Ok, "the quote");
        assert_ne!(with(&asks, |b| b[1][0][3] = b[1][0][3].wrapping_add(d)), SemOutcome::Ok, "the fee on what comes in");
        assert_ne!(with(&asks, |b| b[3][1][1] = b[3][1][1].wrapping_add(d)), SemOutcome::Ok, "the fee on what goes out");
    }
    assert_ne!(with(&asks, |b| b[0][0][1] = LIMIT), SemOutcome::Ok, "an amount over the limit");
    // An order quoted against the reserves before the last order.
    let mut stale = pool();
    let first = stale.take(&key().terms, &asks[0]).unwrap().1;
    assert_ne!(first, stale.take(&key().terms, &asks[0]).unwrap().1);
    assert_ne!(with(&[asks[0], asks[0]], |b| b[1] = first), SemOutcome::Ok, "a quote of stale reserves");
}

#[test]
fn a_proof_is_of_its_statement_alone() {
    let asks = orders(16, 500);
    let (o, leg) = prove(&key(), &pool(), &asks, E80, [3; 32]).unwrap();
    let (before, after) = (pool().commitment(), o.after.commitment());
    leg.verify(&before, &after, &o.gained, E80).unwrap();
    let refused = |leg: &PoolLeg, before: &Root, after: &Root, gained: &[i64; 2]| assert!(leg.verify(before, after, gained, E80).is_err());
    // More out of the pool than the orders were paid.
    refused(&leg, &before, &after, &[o.gained[0] - 1, o.gained[1]]);
    refused(&leg, &before, &after, &[o.gained[0], o.gained[1] - 1]);
    // Another pool before or after.
    refused(&leg, &Pool { lamports: pool().lamports + 1, ..pool() }.commitment(), &after, &o.gained);
    refused(&leg, &before, &Pool { fees: o.after.fees + 1, ..o.after }.commitment(), &o.gained);
    refused(&leg, &before, &before, &o.gained);
    // Other terms.
    let mut other = leg.clone();
    other.key.terms.fee.parts -= 1;
    refused(&other, &before, &after, &o.gained);
    // An order fewer, and a probe that was paid.
    other = PoolLeg { orders: leg.orders - 1, ..leg.clone() };
    refused(&other, &before, &after, &o.gained);
    let probe = o.paid.iter().position(|p| *p == 0).unwrap();
    let mut paid = o.paid.clone();
    paid[probe] = 1;
    other = PoolLeg { fills: chain(&asks.iter().zip(&paid).map(|(a, p)| block(a, *p)).collect::<Vec<_>>()), ..leg.clone() };
    refused(&other, &before, &after, &o.gained);
}

/// A probe leaves the reserves, so its proof says the pool did not move and was paid nothing.
#[test]
fn probes_leave_the_pool() {
    let asks = orders(16, 1_000);
    let (o, leg) = prove(&key(), &pool(), &asks, E80, [4; 32]).unwrap();
    assert_eq!((o.after, o.gained), (pool(), [0, 0]));
    leg.verify(&pool().commitment(), &pool().commitment(), &[0, 0], E80).unwrap();
    let moved = Pool { lamports: pool().lamports - 1, ..pool() };
    assert!(leg.verify(&pool().commitment(), &moved.commitment(), &[-1, 0], E80).is_err());
}

/// A lane that is not the run's is refused by its own rows, or by the links to its neighbours where every row of it holds.
#[test]
fn lanes_that_were_changed_have_no_proof() {
    let asks = [orders(3, 0), vec![Ask { sell: false, amount: 5_000, least: LIMIT - 1 }], orders(4, 0)].concat();
    let (o, exec) = run(&key(), &pool(), &asks).unwrap();
    // The pool before each order, and after all.
    let mut p = pool();
    let mut pools = vec![p];
    for a in &asks {
        p.take(&key().terms, a).unwrap();
        pools.push(p);
    }
    assert_eq!(pools[3], pools[4], "the fourth order is not filled");
    let policy = SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Offchain);
    let proof = book().prove(&exec, &SemProveOptions::new(policy, [8; 32])).unwrap();
    book().verify(&exec.statement, &proof, &policy).unwrap();
    // `now` wherever lane `i` has the word `was`.
    let changed = |i: usize, was: u64, now: u64| {
        let mut e = exec.clone();
        let lane = &mut e.region_lane_inputs[1][i];
        let at: Vec<usize> = (0..lane.len()).filter(|&j| lane[j] == was).collect();
        assert!(!at.is_empty() && was != now, "a word to change");
        at.iter().for_each(|&j| lane[j] = now);
        e
    };
    let quote = |i: usize| pools[i].clone().take(&key().terms, &asks[i]).unwrap().1[1][0];
    // The four numbers of a quote are held by the divisions, which are products; an order's own terms by the block of the arena that it was
    // read from; and the first pool by the call that the settled root makes.
    let who = [
        ("reserves of an order before the last one", 2, pools[2].lamports, pools[1].lamports),
        ("an order that is not filled takes a token with it", 4, pools[4].tokens, pools[4].tokens - 1),
        ("a quote rounded up", 5, quote(5), quote(5) + 1),
        ("a quote rounded down twice", 5, quote(5), quote(5) - 1),
        ("an order without its owner's limit", 3, LIMIT - 1, 1),
        ("what the pool held at first", 7, pool().holds()[0], pool().holds()[0] + 1),
    ]
    .map(|(what, i, was, now)| (what, refused_by(book(), &changed(i, was, now), 1, i)));
    assert_eq!(who.each_ref().map(|(_, by)| by.as_str()), ["its products", "its products", "its products", "its products", "arena_link", "exec_link"], "{who:?}");
    assert_eq!(o.after, pools[8]);
}

/// Out-of-range fee rates (`parts > PARTS`) or over-limit pool reserves return `None`/`Err` cleanly without arithmetic panic.
#[test]
fn invalid_terms_or_overlimit_pool_are_refused_without_panic() {
    let asks = orders(2, 0);
    let mut bad_fee = key();
    bad_fee.terms.fee.parts = PARTS + 1;
    assert!(replay(&bad_fee, &pool(), &asks).is_none());
    assert!(run(&bad_fee, &pool(), &asks).is_err());

    let mut bad_transfer = key();
    bad_transfer.terms.transfer.parts = u64::MAX;
    assert!(replay(&bad_transfer, &pool(), &asks).is_none());
    assert!(run(&bad_transfer, &pool(), &asks).is_err());

    for bad_pool in [
        Pool { lamports: LIMIT, ..pool() },
        Pool { lamports: LIMIT - 5, fees: 5, ..pool() },
        Pool { tokens: u64::MAX, withheld: 1, ..pool() },
    ] {
        assert!(replay(&key(), &bad_pool, &asks).is_none());
        assert!(replay(&key(), &bad_pool, &[]).is_none());
        assert!(run(&key(), &bad_pool, &asks).is_err());
    }
}

/// The orders of a pool whose proof another proof takes in are those that one-time keys signed, all of them, and no other pool's are: a proof of a batch takes in nothing else, so a
/// batch with either would never settle.
#[test]
fn a_pools_orders_are_of_the_kind_that_its_proof_goes_with() {
    let at: Place = ([1; 50], [2; 50], 7);
    let slip = [0, 10, 1, 5];
    let settles = |ordered: u64, taken: bool| {
        let b = Book::default();
        b.add(at, vec![slip]);
        b.venues.borrow_mut().insert(at, Proved { orders: 1, fills: chain(&[slip]), makers: Vec::new() });
        if ordered > 0 {
            b.ordered.borrow_mut().insert(at, ordered);
        }
        if taken {
            b.taken.borrow_mut().insert(at);
        }
        b.settle()
    };
    settles(0, false).unwrap();
    settles(1, true).unwrap();
    assert!(settles(0, true).unwrap_err().contains("another kind"), "a signer's order with a pool whose proof is taken in");
    assert!(settles(1, false).unwrap_err().contains("another kind"), "a one-time key's order with a pool that shows its own leg");
}

/// What a batch of a flow curve's orders does not have of each other crosses with the account's pool, whose proof shows the order, or with a self-funding venue, whose trade in the
/// same transaction does (Lean `VenueFlowCrossing`): it took the tokens of a sale and gave what the order was paid, or gave the tokens of a purchase for no more lamports than the
/// order has. Any other trade shows nothing, and an order that is no batch's residual is its pool's to show.
#[test]
fn a_batchs_residual_is_shown_by_its_pool_or_by_a_venues_trade() {
    let (tx, pool, asset): (Digest, Key, Asset) = ([7; 50], [8; 50], 9);
    let sale = Ask { sell: true, amount: 300, least: 100 };
    let purchase = Ask { sell: false, amount: 1_000, least: 40 };
    let shown = |crossing: bool, ask: &Ask, paid: u64, trades: &[(i128, i128)]| {
        let b = Book::default();
        if crossing { b.crossing(tx, pool, asset, ask, paid) } else { b.order(tx, pool, asset, ask, paid) }
        trades.iter().for_each(|(lamports, tokens)| b.traded(tx, asset, *lamports, *tokens));
        b.settle().is_ok()
    };
    // A sale of 300 tokens that was paid 120 lamports: the venue's account took the tokens and gave the lamports, to the unit.
    assert!(shown(true, &sale, 120, &[(-120, 300)]) && shown(true, &sale, 120, &[(5, -9), (-120, 300)]));
    assert!(!shown(true, &sale, 120, &[]));
    for other in [(-119, 300), (-121, 300), (-120, 299), (-120, 301), (120, -300)] {
        assert!(!shown(true, &sale, 120, &[other]), "{other:?}");
    }
    // A purchase that was paid 50 tokens for 1,000 lamports: the venue gave them and took no more than the order has. Its whole lots may take less.
    assert!(shown(true, &purchase, 50, &[(1_000, -50)]) && shown(true, &purchase, 50, &[(990, -50)]) && shown(true, &purchase, 50, &[(0, -50)]));
    for other in [(1_001, -50), (990, -49), (990, -51), (-1, -50), (990, 50)] {
        assert!(!shown(true, &purchase, 50, &[other]), "{other:?}");
    }
    // An order of somebody's own is its pool's to show, whatever a venue traded beside it, and a trade in another transaction or of another token shows nothing here.
    assert!(!shown(false, &sale, 120, &[(-120, 300)]));
    let b = Book::default();
    b.crossing(tx, pool, asset, &sale, 120);
    b.traded([6; 50], asset, -120, 300);
    b.traded(tx, asset + 1, -120, 300);
    assert!(b.settle().is_err());
    // Without any order the book is settled, with a venue's trade or without.
    let b = Book::default();
    b.traded(tx, asset, -120, 300);
    assert!(b.settle().is_ok());
}

#[test]
fn shared_clob_matches_only_the_full_notes_residual() {
    let (tx, pool, asset): (Digest, Key, Asset) = ([7; 50], [8; 50], 9);
    for (ask, paid, cash, base) in [
        (Ask { sell: true, amount: 300, least: 100 }, 120, -120, 300),
        (Ask { sell: false, amount: 1000, least: 40 }, 50, 1000, -50),
    ] {
        for (delta, other, yes) in [(0, asset, true), (-1, asset, false), (1, asset, false), (0, asset+1, false)] {
            let b = Book::default();
            b.order(tx, pool, asset, &ask, paid);
            b.shared_trade(tx, pool, other, cash+delta, base).unwrap();
            assert_eq!(b.settle().is_ok(), yes);
        }
        let b = Book::default();
        b.order(tx, pool, asset, &ask, paid);
        b.shared_trade(tx, pool, asset, cash, base+1).unwrap();
        assert!(b.settle().is_err());
        let b = Book::default();
        b.shared_trade(tx, pool, asset, cash, base).unwrap();
        assert!(b.settle().is_err());
    }
}

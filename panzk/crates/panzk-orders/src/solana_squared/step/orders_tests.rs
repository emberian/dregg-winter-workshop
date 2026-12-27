// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

const INST: Root = [11, 22, 33, 44];
const TX: Root = [5, 6, 7, 8];
const BEFORE: Root = [9, 9, 9, 9];

fn order(sell: bool, least: u64) -> Order {
    Order { market: [3, 0, 0, 0], asset: 77, sell, amount: 1_000, least, fee: 5, last: 9 }
}

/// Three owners' orders: one that buys, one that sells, one that the market did not fill.
fn orders() -> Vec<Filled> {
    [(false, 700, 900), (true, 800, 800), (true, 2_000, 0)]
        .into_iter()
        .zip(1..)
        .map(|((sell, least, paid), i)| {
            let (keys, key, order) = (Keys::new([i; 32]), [i as u64, 0, 0, 0], order(sell, least));
            let nonce = 3 * i as u64;
            let signature = keys.sign(nonce, &order.said(&INST, &key, nonce)).unwrap();
            Filled { key, commitment: [i as u64; 4], vk: keys.vk(), order, limit: None, paid, slot: 9, signature }
        })
        .collect()
}

/// The program names the legs as a batch does, and refuses any change of an order, its owner, its signature or its payment.
#[test]
fn owners_get_what_they_signed_for() {
    let l = orders();
    assert!(l.iter().all(|f| f.good(&INST)));
    let exec = run(&INST, &TX, &BEFORE, &l).unwrap();
    assert_eq!(exec.statement.outs[..10], [&[3][..], &TX, &[3, 0, 0, 0], &[77]].concat());
    let moved: Vec<Moves> = l.iter().map(|f| f.order.moves(f.paid).unwrap()).collect();
    let of = |lamports, amount| Moves { lamports, asset: 77, amount };
    assert_eq!(moved, [of(-1_005, 900), of(795, -1_000), of(-5, 0)]);

    let heap = arena(&TX, &l).unwrap();
    let ok = |inst: &Root, heap: Vec<u64>| execute(inst, &BEFORE, heap).is_ok();
    assert!(ok(&INST, heap.clone()));
    // A signature is for one ledger, one market and one asset.
    assert!(!ok(&[11, 22, 33, 45], heap.clone()));
    for (what, i) in [("the market", 4), ("the asset", 8)] {
        let mut heap = heap.clone();
        heap[i] ^= 1;
        assert!(!ok(&INST, heap), "{what}");
    }
    // One order too many is none that anybody signed. One less is a run on the others, and its statement says so.
    let count = |n: u64| {
        let mut heap = heap.clone();
        heap[11] = n;
        execute(&INST, &BEFORE, heap).ok().map(|e| e.statement)
    };
    assert!(count(0).is_none() && count(4).is_none());
    let two = count(2).unwrap();
    assert_eq!((two.outs[0], two.settled_root == exec.statement.settled_root), (2, false));
    let second = 12 + 28;
    for (what, i) in [
        ("the account", 0),
        ("the key", 8),
        ("the count", 12),
        ("the way", 14),
        ("the amount", 15),
        ("the least", 16),
        ("the fee", 18),
        ("the last slot", 19),
        ("the salt", 20),
        ("the signature", 21),
        ("the path", 22),
    ] {
        let mut heap = heap.clone();
        heap[second + i] ^= 1;
        assert!(!ok(&INST, heap), "{what}");
    }
    // What is not signed is in the leg and in the slip: another payment makes another statement, and one below the least none.
    let with = |i: usize, w: u64| {
        let mut heap = heap.clone();
        heap[second + i] = w;
        execute(&INST, &BEFORE, heap).ok().map(|e| (e.statement.settled_root, e.statement.outs[10..].to_vec()))
    };
    let honest = with(17, 800).unwrap();
    assert_ne!(with(17, 801).unwrap(), honest);
    assert_eq!(with(17, 799), None);
    assert_eq!(with(13, 10), None, "past its last slot");
    assert_ne!(with(4, 7).unwrap().0, honest.0, "the commitment");
}

#[test]
fn payments_require_the_whole_claim_block_and_anchor() {
    let signers = [31, 32, 33, 34].map(|b| Keys::new([b; 32]));
    let group = Group { tx: TX, market: [19; 4], receipt: [20; 4] };
    let claims: Vec<_> = signers.iter().enumerate().map(|(i, k)| {
        let n = if i % 2 == 0 { -9 } else { 9 };
        let moves = if i < 2 { Moves::lamports(n * 80) } else { Moves { lamports: 0, asset: 7, amount: n } };
        Claim::Leg { tx: [1 + i as u64 / 2; 4], key: [i as u64 + 1; 4], commitment: ZERO, moves,
            before: ZERO, vk: k.vk(), nonce: 2, slot: 3 }
    }).collect();
    let signatures: Vec<_> = signers.iter().enumerate().map(|(i, k)| k.sign(2, &group.said(&INST, &claims, i).unwrap()).unwrap()).collect();
    group.verify(&INST, &claims, &signatures).unwrap();
    let heap = group.arena(&INST, &claims, &signatures).unwrap();
    let exec = execute(&INST, &BEFORE, heap.clone()).unwrap();
    assert_eq!(exec.statement.outs[10..], group.receipt);
    let after = claims.iter().fold(BEFORE, |d, c| h(d, c.digest(&INST).unwrap()));
    assert_eq!(exec.statement.settled_root, after);
    // The cash transaction alone is balanced but nobody signed that prefix.
    assert!(group.verify(&INST, &claims[..2], &signatures[..2]).is_err());
    let short = group.arena(&INST, &claims[..2], &signatures[..2]).unwrap();
    assert!(execute(&INST, &BEFORE, short).is_err());
    let mut prefix = heap.clone();
    prefix[11] = 2;
    assert!(execute(&INST, &BEFORE, prefix).is_err());
    // Bypass verification in Rust. Alter the anchor transaction, account,
    // selector, group digest, receipt, or any field of the second payment.
    for i in [0, 4, 8, 12, 16].into_iter().chain(44..68) {
        let mut bad = heap.clone();
        bad[i] ^= 1;
        assert!(execute(&INST, &BEFORE, bad).is_err(), "changed heap word {i}");
    }
    let mut swapped = heap;
    for i in 0..24 { swapped.swap(20+i, 44+i); }
    assert!(execute(&INST, &BEFORE, swapped).is_err());
    // Maximum group size (ORDERS = 8) must fit the padded room.
    let full_signers: Vec<_> = (0..ORDERS).map(|i| Keys::new([50 + i as u8; 32])).collect();
    let full_claims: Vec<_> = full_signers.iter().enumerate().map(|(i, k)| {
        let n = if i % 2 == 0 { -5 } else { 5 };
        let moves = if i < 2 { Moves::lamports(n * 80) } else { Moves { lamports: 0, asset: 7 + (i / 2) as u64, amount: n } };
        Claim::Leg { tx: [10 + i as u64 / 2; 4], key: [100 + i as u64; 4], commitment: ZERO, moves,
            before: ZERO, vk: k.vk(), nonce: 1, slot: 3 }
    }).collect();
    let full_sigs: Vec<_> = full_signers.iter().enumerate().map(|(i, k)| k.sign(1, &group.said(&INST, &full_claims, i).unwrap()).unwrap()).collect();
    let full_exec = execute(&INST, &BEFORE, group.arena(&INST, &full_claims, &full_sigs).unwrap()).unwrap();
    assert!(SemTileCounts::of(&full_exec).fits(room()), "{:?} vs {:?}", SemTileCounts::of(&full_exec), room());
}

#[test]
fn signed_limits_are_the_second_block_of_exactly_one_order() {
    let mut l = orders();
    let price = (21u128 << 64) + 13;
    let f = &mut l[1];
    // Use a fresh key for this message, distinct from the unbounded fixture.
    let keys = Keys::new([77; 32]);
    f.vk = keys.vk();
    f.limit = Some(price);
    f.signature = keys.sign(6, &f.order.said_with_limit(&INST, &f.key, 6, f.limit)).unwrap();
    assert!(f.good(&INST));
    let exec = run(&INST, &TX, &BEFORE, &l).unwrap();
    let expected = chain(&[[0, 1_000, 700, 900], [3, 1_000, 800, 800], [13, 21, 0, 0], [1, 1_000, 2_000, 0]]);
    assert_eq!(exec.statement.outs[0], 3);
    assert_eq!(exec.statement.outs[10..], expected);
    assert!(SemTileCounts::of(&exec).fits(room()));
    let heap = arena(&TX, &l).unwrap();
    for offset in [23, 24, 25] {
        let mut bad = heap.clone();
        bad[12 + 28 + offset] ^= 1;
        assert!(execute(&INST, &BEFORE, bad).is_err(), "changed limit word {offset}");
    }
    for bad in [None, Some(13), Some(price + 1)] {
        l[1].limit = bad;
        assert!(!l[1].good(&INST));
        assert!(run(&INST, &TX, &BEFORE, &l).is_err());
    }
}

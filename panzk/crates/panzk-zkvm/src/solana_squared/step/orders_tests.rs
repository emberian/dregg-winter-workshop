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
            Filled { key, commitment: [i as u64; 4], vk: keys.vk(), order, paid, slot: 9, signature }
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
    let second = 12 + 24;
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

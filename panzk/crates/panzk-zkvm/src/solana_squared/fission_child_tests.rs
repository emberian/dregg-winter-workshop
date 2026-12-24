// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_binfield::{BinExt192 as E, ChallengeField};

use super::super::step::last_wire::tests::{descriptor, drawn, one_verifier_takes};
use super::*;

fn key() -> PoolKey {
    PoolKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } }, asset: 7 }
}

const POOL: Pool = Pool { lamports: 1_000_000_007, tokens: 3_000_000_019, fees: 11, withheld: 5 };

/// `n` orders of both directions, of which every third asks more than the pool pays.
fn asks(n: u64) -> Vec<Ask> {
    (0..n).map(|i| Ask { sell: i % 2 == 1, amount: 1_000 + 77_777 * i, least: if i % 3 == 2 { LIMIT } else { 1 } }).collect()
}

/// The room is what [`ORDERS`] orders take.
#[test]
fn the_room_is_of_its_orders() {
    assert_eq!(SemTileCounts::of(&run(&key(), &POOL, &asks(ORDERS as u64)).unwrap().1), room());
}

/// The verifier that reads the shape of its proof takes the proofs of a pool's orders, of few and of as many as the room has, under one
/// descriptor, and refuses them with a changed word of each kind.
#[test]
fn the_one_verifier_takes_a_pools_orders() {
    for n in [1, ORDERS as u64] {
        let (_, p) = prove(&key(), &POOL, &asks(n), [7; 32]).unwrap();
        p.verify().unwrap();
        one_verifier_takes("cpmm", &p);
    }
}

/// The program of the integer products checks what the native verifier does: when any one value of the run's messages is another and the
/// transcript is drawn again from it, a check of the run's own fails, not only the claims it hands on.
#[test]
fn every_message_of_the_products_is_checked() {
    let (_, p) = prove(&key(), &POOL, &asks(ORDERS as u64), [9; 32]).unwrap();
    let t = p.transcript().unwrap();
    let at = t.runs.iter().position(|r| r.name == "intmul").unwrap();
    // The descriptor's programs are of the header and then of the runs.
    let descriptor = descriptor("cpmm");
    let checks = |streams: &[Vec<u64>; 4]| descriptor.checks(streams).unwrap().swap_remove(1 + at);
    let [absorbed, exposed, exports, trees] = p.streams().unwrap();
    let honest = checks(&[absorbed.clone(), exposed, exports.clone(), trees.clone()]);
    assert!(honest.iter().all(|x| *x == E::ZERO));
    // The run's words before its first draw: its index, the header and the rows' digest, and then the root's value.
    let words = E::WORDS;
    let first = t.runs[at].absorbed + 1 + 6 + 7 + 6 + 4;
    let end = t.runs.get(at + 1).unwrap_or(&t.end).absorbed;
    assert_eq!((end - first) % words, 0);
    println!("intmul: {} checks, {} values sent", honest.len(), (end - first) / words);
    // Seven layers of the first reduction, the step between, six of the second, and one for each segment; the rest state the claims.
    const OWN: usize = 7 + 1 + 6 + 2;
    for i in (first..end).step_by(words) {
        let mut absorbed = absorbed.clone();
        absorbed[i] ^= 1 << (i % 64);
        let exposed = drawn(&absorbed, &t.calls).concat();
        let changed = checks(&[absorbed, exposed, exports.clone(), trees.clone()]);
        assert!(changed[..OWN].iter().any(|x| *x != E::ZERO), "the value at word {}", i - first);
    }
}

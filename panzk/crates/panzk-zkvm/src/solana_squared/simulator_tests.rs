// SPDX-License-Identifier: AGPL-3.0-or-later
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};

use super::*;
use crate::solana_squared::pq_wallet::WALLET_CTX;

/// The seeds are run in eight parts, so that tests that run beside one another share them.
fn seeds(part: u64) {
    let devices: Vec<_> = (0..3u8).map(|i| ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x30 + i; 32]))).collect();
    let keys: Vec<Vec<u8>> = devices.iter().map(|d| d.verifying_key().encode().as_slice().to_vec()).collect();
    let sign = |i: usize, d: &Digest| devices[i].sign_deterministic(d, WALLET_CTX).expect("the context fits").encode().as_slice().to_vec();
    let mut all = Outcome::default();
    for seed in (0..52).filter(|s| s % 8 == part) {
        // Every fourth seed of a part has seven members, two of them corrupt.
        let members = if seed / 8 % 4 == 3 { (7, 2) } else { (4, 1) };
        let cfg = Config { members, wallet: Some(Devices { keys: &keys, sign: &sign }), ..Config::new(seed) };
        let o = run(&cfg).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
        assert!(o.actions >= 1_000 && o.handoffs == 5, "seed {seed}: {o:?}");
        let add = |a: &mut u64, b: u64| *a += b;
        add(&mut all.actions, o.actions);
        add(&mut all.filled, o.filled);
        add(&mut all.garbage, o.garbage);
        add(&mut all.refused_by_kernel, o.refused_by_kernel);
        add(&mut all.over_their_bits, o.over_their_bits);
        add(&mut all.rounds_failed, o.rounds_failed);
        add(&mut all.equivocations, o.equivocations);
        add(&mut all.broken_promises, o.broken_promises);
        add(&mut all.lapses, o.lapses);
        add(&mut all.bad_strips, o.bad_strips);
        add(&mut all.refunds, o.refunds);
        add(&mut all.child_overdrafts_refused, o.child_overdrafts_refused);
        add(&mut all.unpromised, o.unpromised);
        add(&mut all.peeks, o.peeks);
        add(&mut all.false_accusations, o.false_accusations);
    }
    println!("part {part}: {all:?}");
    // The script does all of it, or the checks above check nothing.
    let some = [all.filled, all.garbage, all.refused_by_kernel, all.over_their_bits, all.rounds_failed, all.equivocations, all.broken_promises, all.lapses, all.bad_strips, all.refunds];
    assert!(some.iter().all(|&n| n > 0) && all.child_overdrafts_refused > 0 && all.unpromised > 0 && all.peeks > 0, "{all:?}");
}

#[test]
fn seeds_0() {
    seeds(0);
}
#[test]
fn seeds_1() {
    seeds(1);
}
#[test]
fn seeds_2() {
    seeds(2);
}
#[test]
fn seeds_3() {
    seeds(3);
}
#[test]
fn seeds_4() {
    seeds(4);
}
#[test]
fn seeds_5() {
    seeds(5);
}
#[test]
fn seeds_6() {
    seeds(6);
}
#[test]
fn seeds_7() {
    seeds(7);
}

/// One seed is one script.
#[test]
fn a_seed_is_a_script() {
    let cfg = Config { epochs: 2, batches: 3, bits: 3, ..Config::new(9) };
    assert_eq!(run(&cfg).unwrap(), run(&cfg).unwrap());
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches that L1 settles together because they wait together, by one proof of the ordinary kind. L1 and the provers take their time as in [`super::pace`].

use super::pace::run;
use super::*;

/// L1 takes 8 s for a settlement and a batch comes every 4. One by one they would wait longer and longer.
#[test]
fn a_queue_does_not_grow() {
    let r = run("twice as many as L1 takes", 24, 4_000, |_| {});
    // Two at once is what it takes to keep up, and the first go alone.
    assert!(3 * r.needed <= 2 * r.batches as usize, "{} settlements of {} batches", r.needed, r.batches);
    // The committee's proof, L1's, the settlement before and its own are 22 s. One by one the last of them would wait for more than 100.
    assert!(r.mean_ms <= 32_000 && r.most_ms <= 45_000, "a batch waited {} ms, {} at the most", r.mean_ms, r.most_ms);
}

/// Where L1 keeps up each batch goes as soon as it is there, by its own proof.
#[test]
fn whoever_has_nobody_behind_it_waits_for_nobody() {
    let r = run("fewer than L1 takes", 6, 20_000, |_| {});
    assert_eq!(r.needed as u64, r.batches);
    assert!(r.most_ms <= 25_000, "a batch waited {} ms at the most", r.most_ms);
}

/// L1 takes nothing for a while. Then what waits goes, several batches at a time, though more come.
fn after_a_gap(batches: u64, away_ms: u64) {
    let mut most = 0;
    let r = run(&format!("L1 away for {away_ms} ms"), batches, 4_000, |s| {
        if most == 0 {
            s.pace.as_mut().unwrap().away_until = s.now + away_ms;
        }
        let made = s.nodes.values().flatten().filter_map(|n| n.chain()).map(|k| k.locked()).max().unwrap_or(0);
        most = most.max(1).max(made - s.settled());
    });
    println!("{most} batches waited at the most");
    assert!(3 * r.needed <= r.batches as usize + 6, "{} settlements of {} batches", r.needed, r.batches);
    // Four in ten seconds: a proof may have to be made while L1 waits.
    assert!(r.took_ms <= away_ms + batches * 2_500 + 40_000, "{} ms", r.took_ms);
}

#[test]
fn what_waited_while_l1_was_away_goes_together() {
    after_a_gap(32, 100_000);
}

/// As many as waited with fifty people on 2026-12-27.
#[test]
#[ignore = "a quarter of an hour"]
fn a_hundred_and_twenty_eight_that_waited_go_together() {
    after_a_gap(128, 480_000);
}

#[path = "venue_progress.rs"]
mod venue_progress;

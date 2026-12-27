// SPDX-License-Identifier: AGPL-3.0-or-later
//! Somebody is away for more batches than anybody keeps with their proofs, and comes back to a network at rest: L1 has settled all that there is, and nobody makes another batch.
use super::*;

/// Host `gone` with its producer and its member is away for 70 batches.
fn back_to_rest(two_gear: bool, gone: u32) -> Sim {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { two_gear, ..options(&[30, 25, 20, 15, 10], 160, 16, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    let host = [PeerId::Producer(gone), PeerId::Committee(gone)];
    host.iter().for_each(|p| drop(s.nodes.insert(*p, None)));
    let locked = |s: &Sim| s.producer(1).chain().unwrap().locked();
    let from = locked(&s);
    while locked(&s) < from + 70 {
        let n = locked(&s);
        s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
        s.until("one more batch", 400_000, |s| locked(s) > n);
    }
    if two_gear {
        s.until("L1 has all of it", 120_000, |s| s.settled() >= locked(s));
        s.run(10_000);
        assert!(s.settled() == locked(&s) && s.producer(1).last_certified().unwrap().number == locked(&s), "the network is at rest");
    }
    host.iter().for_each(|p| s.up(*p));
    s
}

fn comes_back(two_gear: bool) {
    let mut s = back_to_rest(two_gear, 0);
    s.until("who was away has the chain", 60_000, Sim::agree);
    // Now it has to vote, or there is no quorum: 30 and 45 of 100 are up.
    s.falls(PeerId::Committee(1), false, 1 << 40);
    let n = s.settled();
    s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
    s.until("a batch by the vote of who was away", 400_000, |s| s.settled() > n + 1 || two_gear && s.settled() > n);
    check_chain(&s);
}

#[test]
fn gone_for_long_and_back_to_a_network_at_rest() {
    comes_back(true);
}

#[test]
fn gone_for_long_and_back_to_one_that_goes_on() {
    comes_back(false);
}

/// Two hosts are away one after the other, as in a slow rollout. The network needs one of them at the least.
#[test]
fn two_gone_for_long_in_turn_are_a_quorum_with_the_rest() {
    let mut s = back_to_rest(true, 0);
    s.run(60_000);
    // The next goes while the first should be back.
    s.falls(PeerId::Committee(2), false, 1 << 40);
    s.falls(PeerId::Producer(2), false, 1 << 40);
    let n = s.settled();
    s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
    s.until("a batch by the vote of who was away", 600_000, |s| s.settled() > n);
}

/// Host 0 misses forty batches, fewer than anybody keeps, and reads four megabytes a second. Each of them comes by itself, with its proof: it has them all within ten seconds, and not among the proofs of the
/// blocks after it, again with each.
#[test]
fn forty_batches_are_made_up_on_a_slow_link() {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { two_gear: true, ..options(&[30, 25, 20, 15, 10], 160, 16, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    s.fixed_link_ms = Some(20);
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    s.nodes.insert(PeerId::Producer(0), None);
    let locked = |s: &Sim| s.producer(1).chain().unwrap().locked();
    let from = locked(&s);
    while locked(&s) < from + 40 {
        let n = locked(&s);
        s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
        s.until("one more batch", 400_000, |s| locked(s) > n);
    }
    s.until("L1 has all of it", 120_000, |s| s.settled() >= locked(s));
    s.run(5_000);
    s.weather.takes(&super::scenario::Step::Reads(4_000));
    s.up(PeerId::Producer(0));
    s.until("the state after them", 10_000, |s| s.producer(0).head().unwrap().seq == locked(s));
}

/// A member goes down when it has a block and its batch, and neither the block's lock nor the state before it. When it is back it hears of all states up to the last at once, and has let go of the one that the
/// batch would run on. The lock of the block is enough: it comes level, and votes.
#[test]
fn a_member_that_went_past_the_state_before_its_block_takes_the_lock() {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { two_gear: true, ..options(&[30, 25, 20, 15, 10], 160, 16, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    s.fixed_link_ms = Some(50);
    s.until("a batch", 60_000, |s| s.settled() >= 1);
    let it = PeerId::Committee(0);
    let locked = |s: &Sim| s.producer(1).chain().unwrap().locked();
    // It is slow to hear the certified batches, as one that reads much is, and so has none of the states.
    let has = |s: &Sim| {
        let n = s.nodes[&it].as_ref().unwrap();
        let k = n.chain().unwrap();
        k.of_number(k.locked()) > 0 && n.view().map_or(0, |v| v.header.seq + 1) < k.locked()
    };
    s.no_strips = Some(it);
    for _ in 0..12 {
        let n = locked(&s);
        s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
        let end = s.now + 60_000;
        while locked(&s) <= n && !has(&s) && s.now < end { s.run(10); }
        if has(&s) { break; }
        s.until("one more batch", 60_000, |s| locked(s) > n);
    }
    assert!(has(&s), "it never had a block without its lock");
    s.falls(it, false, 1 << 40);
    for _ in 0..5 {
        let n = locked(&s);
        s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
        s.until("one more batch", 400_000, |s| locked(s) > n);
    }
    s.until("L1 has all of it", 120_000, |s| s.settled() >= locked(s));
    s.no_strips = None;
    s.up(it);
    // The first that it lacks comes last, and with it all states up to now, before it looks at anything.
    for seq in (0..locked(&s)).rev() {
        s.feed(PeerId::Committee(1), NodeIn::Net { from: it, msg: WireMsg::SampleDa { seq, include_full_data: true } });
    }
    s.until("it has the chain", 60_000, Sim::agree);
    // The others are no quorum without it and one more.
    s.falls(PeerId::Committee(1), false, 1 << 40);
    let n = s.settled();
    s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap();
    s.until("a batch by its vote", 400_000, |s| s.settled() > n);
}

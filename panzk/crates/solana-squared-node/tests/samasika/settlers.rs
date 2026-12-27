// SPDX-License-Identifier: AGPL-3.0-or-later
//! Who settles, where L1 settles by proofs and the provers take their time as in [`super::pace`]: whoever has a proof first is mostly not the batch's maker, and with nothing said all five have it made and send it.

use super::pace::{SETTLES_MS, run};
use super::*;

/// What `by` says to the other producers: that it settles all that comes.
fn lies(s: &mut Sim, by: impl IntoIterator<Item = u32>) {
    if s.now % 1_000 != 0 {
        return;
    }
    let next = s.settled();
    for i in by {
        for to in (0..5).filter(|j| *j != i) {
            for first in next..next + 4 {
                s.send(PeerId::Producer(i), PeerId::Producer(to), WireMsg::Settles { first, last: first + 7 });
            }
        }
    }
}

/// In a queue, where batches come faster than L1 takes them, each settlement is begun once, or nearly, and its proof made once.
#[test]
fn a_settlement_is_begun_once() {
    let r = run("a queue", 16, 4_000, |_| {});
    assert!(10 * r.begun <= 13 * r.needed, "{} begun for {}", r.begun, r.needed);
    assert!(r.proofs <= 3 * r.batches as usize, "{} proofs of {} batches", r.proofs, r.batches);
    // Each producer looks at L1 once a second. Whoever settled last wakes the one that settles next.
    let mean = r.idle_ms.iter().sum::<u64>() / r.idle_ms.len() as u64;
    assert!(mean <= 250, "L1 has nothing to do for {mean} ms between two settlements: {:?}", r.idle_ms);
}

/// One says that it settles four batches together, and another has settled the first of them alone. The other three are not left to that word, though it goes on past them.
#[test]
fn an_overtaken_word_holds_nothing_back() {
    let mut said = BTreeSet::new();
    let r = run("overtaken", 10, 4_000, |s| {
        // Of a producer that settles nothing: it says it of the batch that is just being settled and the three after it.
        let next = s.settled();
        if s.pace.as_ref().unwrap().begun.iter().any(|b| b.1 == next && s.now > b.3 + 2_000) && said.insert(next) {
            for to in 0..4 {
                s.send(PeerId::Producer(4), PeerId::Producer(to), WireMsg::Settles { first: next, last: next + 3 });
            }
        }
    });
    assert!(said.len() > 5);
    assert!(r.took_ms <= 10 * (SETTLES_MS + 400) + 30_000, "{} ms", r.took_ms);
}

/// One that begins a settlement and goes down for good amid it is waited for once.
#[test]
fn whoever_said_it_may_go_away() {
    let mut gone = None;
    let r = run("one goes away", 12, 4_000, |s| {
        if gone.is_none()
            && let Some(b) = s.pace.as_ref().unwrap().begun.get(3).copied().filter(|b| s.now >= b.3 + 4_000)
        {
            s.falls(b.0, false, 1 << 40);
            gone = Some(b.0);
        }
    });
    assert!(gone.is_some());
    // Eight seconds each, and the time that one is given.
    assert!(r.took_ms <= 12 * (SETTLES_MS + 400) + 40_000, "{} ms", r.took_ms);
    assert!(10 * r.begun <= 15 * r.needed, "{} begun for {}", r.begun, r.needed);
}

/// Whoever says that it settles whatever there is and settles nothing costs its time once. Four of five may do so.
#[test]
fn whoever_says_it_and_does_not_is_waited_for_once() {
    for liars in [1, 4] {
        let who = move || 5 - liars..5;
        let r = run(&format!("{liars} lie"), 12, 4_000, |s| {
            s.pace.as_mut().unwrap().never.extend(who().map(PeerId::Producer));
            lies(s, who());
        });
        let honest = 12 * (SETTLES_MS + 400) + 20_000;
        assert!(r.took_ms <= honest + u64::from(liars) * 20_000, "{liars} lie: {} ms", r.took_ms);
    }
}

/// Producers that know nothing of the word, and words that are lost: more is paid, and nobody waits.
#[test]
fn a_network_goes_on_without_the_word() {
    for old in [1, 5] {
        let r = run(&format!("{old} old"), 10, 4_000, |s| s.pace.as_mut().unwrap().old.extend((0..old).map(PeerId::Producer)));
        assert!(r.took_ms <= 10 * (SETTLES_MS + 400) + 20_000, "{old} old: {} ms", r.took_ms);
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Which producer settles a batch, where all of them could. Whoever has the proof says so ([`crate::wire::WireMsg::Settles`]), and the others leave the batch to it: they have no proof of it made and send Solana nothing.
//! Without that each of five has the same proof made and pays for the same settlement, and one of them is paid.
//!
//! While L1 is at one settlement, whoever has given its word for a later one has that one checked there already ([`Settlers::ahead`]), so that one transaction of it is left when its turn comes. A producer has one check at a
//! time on L1, so among several that could settle a batch it goes to one that is not at an earlier one. Whoever has begun says so, and from then on it is that one's, whoever comes later with the same proof.
//!
//! **Slow is not gone.** Whoever has begun says so again every [`AGAIN_MS`] for as long as it is at it, and as long as that is heard the batch is left to it for longer: a second one that sends the same takes L1's room from the
//! first, and both end later. When it is heard no more the next one begins, and also when it says it for longer than any settlement takes.
//!
//! A word forbids nothing, and nobody needs one. Of whoever gives it and does not settle the others wait for a time, once, and then go by its words no more for many batches. So with every word a lie, or none, each batch is
//! settled as if there were none: whoever has its proof settles it.

use super::roots::L1;
use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::MOST_AT_ONCE;

/// The time that a settlement has here at the least and at the most, by whether L1 is shown proofs about private notes, which it checks one after another.
/// Most take less than half of the least, so all producers reckon with the same, and whoever comes after one that did not keep its word has its time from the same moment everywhere.
const TIMES_MS: [(u64, u64); 2] = [(12_000, 30_000), (30_000, 60_000)];
/// The time that one has which says that it is at it, by the same: more than any took that was seen where one producer sent it.
const AT_IT_MS: [u64; 2] = [40_000, 80_000];
/// How often it says so, and after how long without that it is thought to have stopped.
const AGAIN_MS: u64 = 3_000;
const SILENT_MS: u64 = 3 * AGAIN_MS;
/// What one is thought to take before one was seen.
const FIRST_MS: [u64; 2] = [6_000, 15_000];
/// Settled batches for which nobody goes by the words of a producer that did not keep one. Each time it is twice as many, up to the last.
const VOID_FOR: u64 = 64;
const MOST_TIMES: u32 = 6;
/// Words of one producer that are kept: more than batches can wait for L1.
const MOST_WORDS: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Word {
    last: u64,
    /// L1 has begun to check the proof, and is paid for that.
    begun: bool,
}

/// A producer that did not keep its word.
struct Void {
    times: u32,
    /// The first batch for which it is believed again.
    until: u64,
}

/// The producer we currently wait for at the front of L1's queue.
#[derive(Clone, Copy)]
struct Turn {
    by: u32,
    at_ms: u64,
    /// Since when this same check has been under way here, if it has begun.
    since_ms: Option<u64>,
}

pub(super) struct Settlers {
    /// This producer among all, by their numbers.
    place: (u32, u32),
    /// By the first of its batches, and who gave it.
    words: BTreeMap<(u64, u32), Word>,
    void: BTreeMap<u32, Void>,
    /// The batch that L1 waits for, and for how long it has been left to each that has given its word for it. While it is left to one the time of no other runs: so nobody's word is void because another came before it with
    /// a lie.
    next: u64,
    left: BTreeMap<u32, u64>,
    /// To whom it was left at the last look, and when that was.
    looked: Option<Turn>,
    /// What a settlement of this producer's own takes.
    took: [u64; 2],
    /// Up to where each has said last that it settled.
    done: BTreeMap<u32, u64>,
    /// The batch from which on each has said last that it is at a settlement, and when that was.
    at_it: BTreeMap<u32, (u64, u64)>,
}

impl Settlers {
    pub fn new(place: (u32, u32)) -> Self {
        Settlers { place, words: BTreeMap::new(), void: BTreeMap::new(), next: 0, left: BTreeMap::new(), looked: None, took: FIRST_MS, done: BTreeMap::new(), at_it: BTreeMap::new() }
    }

    /// Producer `by` says that it settles the batches `first` to `last`, and whether it has `begun`.
    pub fn hear(&mut self, by: u32, first: u64, last: u64, begun: bool) {
        if by >= self.place.1 || last < first || last - first >= MOST_AT_ONCE as u64 || first < self.next || self.words.keys().filter(|k| k.1 == by).count() >= MOST_WORDS {
            return;
        }
        self.gives(by, first, last, begun);
    }

    /// Producer `by` says at `now_ms` that it is at the settlement from the batch `first` on, for the first time or again.
    pub fn hears_at_it(&mut self, by: u32, first: u64, now_ms: u64) {
        if by < self.place.1 && first >= self.next {
            self.at_it.insert(by, (first, now_ms));
        }
    }

    /// Whether this producer, which is at the settlement from the batch `first` on, is to say so again.
    pub fn says_again(&mut self, first: u64, now_ms: u64) -> bool {
        let due = self.at_it.get(&self.place.0).is_none_or(|(of, at)| *of != first || now_ms.saturating_sub(*at) >= AGAIN_MS);
        if due {
            self.at_it.insert(self.place.0, (first, now_ms));
        }
        due
    }

    /// Whether `by` was heard of late to be at the settlement from the batch `first` on.
    fn is_at_it(&self, by: u32, first: u64, now_ms: u64) -> bool {
        self.words.get(&(first, by)).is_some_and(|w| w.begun) && self.at_it.get(&by).is_some_and(|(of, at)| *of == first && now_ms.saturating_sub(*at) < SILENT_MS)
    }

    /// Whether this producer is still to say that it settles those, or that it has begun.
    pub fn says(&mut self, first: u64, last: u64, begun: bool) -> bool {
        self.gives(self.place.0, first, last, begun)
    }

    /// Whether that word is another than the one before it. That one has begun stays so, also when the messages come in another order.
    fn gives(&mut self, by: u32, first: u64, last: u64, begun: bool) -> bool {
        let was = self.words.get(&(first, by)).copied();
        let word = Word { last, begun: begun || was.is_some_and(|w| w.last == last && w.begun) };
        if was != Some(word) && first == self.next && let Some(turn) = self.looked.as_mut().filter(|t| t.by == by) {
            turn.since_ms = None;
        }
        self.words.insert((first, by), word);
        was != Some(word)
    }

    fn is_believed(&self, by: u32) -> bool {
        self.void.get(&by).is_none_or(|v| v.until <= self.next)
    }

    /// For how long a settlement is left to whoever gave its word for it.
    fn time(&self, long: bool) -> u64 {
        let (least, most) = TIMES_MS[usize::from(long)];
        (2 * self.took[usize::from(long)]).clamp(least, most)
    }

    /// Of those that gave their word from the batch `first` on, the one that the others leave it to: one that has begun, then one that is not `busy`, then whose settlement goes the farthest, and of those the batch's `maker`, or
    /// who comes next after it. All choose the same.
    fn best(&self, first: u64, maker: u32, busy: &[u32]) -> Option<(u32, u64)> {
        let n = self.place.1;
        let of = self.words.range((first, 0)..=(first, u32::MAX)).map(|(k, w)| (k.1, *w)).filter(|w| self.is_believed(w.0));
        of.max_by_key(|(by, w)| (w.begun, !busy.contains(by), w.last, std::cmp::Reverse((by + n - maker % n) % n))).map(|(by, w)| (by, w.last))
    }

    /// The batches that this producer settles next while others settle what is before them, from the batch `first` on, which L1 waits for: the first that no other is to settle. `None` where nobody has given a word for
    /// something before them, for whoever comes with a proof of that may settle these with it.
    pub fn ahead(&self, first: u64, maker: impl Fn(u64) -> Option<u32>) -> Option<(u64, u64)> {
        let (mut at, mut busy) = (first, vec![]);
        while busy.len() < self.place.1 as usize {
            let (by, last) = self.best(at, maker(at)?, &busy)?;
            if by == self.place.0 {
                return (at > first).then_some((at, last));
            }
            busy.push(by);
            at = last.checked_add(1)?;
        }
        None
    }

    /// To whom the settlement from the batch `first`, which L1 waits for, is left at `now_ms`, and up to which batch. `None`: this producer settles it if it can.
    pub fn leaves(&mut self, first: u64, maker: u32, long: bool, now_ms: u64) -> Option<(u32, u64)> {
        self.settled(first);
        let time = self.time(long);
        let previous = self.looked.take();
        if let Some(turn) = previous {
            *self.left.entry(turn.by).or_default() += now_ms.saturating_sub(turn.at_ms);
        }
        while let Some((by, last)) = self.best(first, maker, &[]).filter(|b| b.0 != self.place.0) {
            let time = if self.is_at_it(by, first, now_ms) { AT_IT_MS[usize::from(long)] } else { time };
            if *self.left.entry(by).or_default() < time {
                let since_ms = self.words[&(first, by)].begun.then(|| {
                    previous.filter(|t| t.by == by).and_then(|t| t.since_ms).unwrap_or(now_ms)
                });
                self.looked = Some(Turn { by, at_ms: now_ms, since_ms });
                return Some((by, last));
            }
            let v = self.void.entry(by).or_insert(Void { times: 0, until: 0 });
            v.until = first + (VOID_FOR << v.times);
            v.times = (v.times + 1).min(MOST_TIMES);
            eprintln!("producer {by} said that it settles batch {first} and has not in {time} ms: until batch {} nobody waits for it here", v.until);
        }
        None
    }

    /// Producer `by` says that L1 waits for the batch `next` now. Whether this producer settles that one, and so should look: once for each word of more than the last.
    pub fn looks(&mut self, by: u32, next: u64) -> bool {
        by < self.place.1 && next > self.next && self.words.contains_key(&(next, self.place.0)) && self.done.insert(by, next).is_none_or(|was| was < next)
    }

    /// Up to where another settles from the batch `seq` on, if one has said that it does.
    pub fn past(&self, seq: u64) -> Option<u64> {
        self.words.range(..=(seq, u32::MAX)).filter(|(k, w)| k.1 != self.place.0 && seq <= w.last && self.is_believed(k.1)).map(|w| w.1.last).max()
    }

    /// Time left before the next direct proof is needed. Count time already spent on
    /// the peer's check only for its immediate successor. A promise farther down
    /// the queue can still be overtaken, and has not begun at the frontier.
    pub fn for_direct(&self, mut at: L1, now_ms: u64) -> L1 {
        if let Some(Turn { by, since_ms: Some(since), .. }) = self.looked
            && self.words.get(&(self.next, by)).is_some_and(|w| w.last.checked_add(1) == Some(at.next))
        {
            at.busy_ms = at.busy_ms.saturating_sub(now_ms.saturating_sub(since));
        }
        at
    }

    /// Whether others have said that they settle all of the batches `first` to `last`, so that no proof of them is needed here.
    pub fn have(&self, first: u64, last: u64) -> bool {
        (first..=last).all(|n| self.past(n).is_some())
    }

    /// L1 has settled what is before `next`.
    pub fn settled(&mut self, next: u64) {
        if self.next < next {
            // Whoever the last one was left to has kept its word.
            for by in std::mem::take(&mut self.left).into_keys().filter(|by| self.is_believed(*by)).collect::<Vec<_>>() {
                if let Some(v) = self.void.get_mut(&by) {
                    v.times = v.times.saturating_sub(1);
                }
            }
            (self.next, self.looked) = (next, None);
            // Of a word whose first batch somebody else settled L1 can take nothing any more, also where its last is still to come. Nobody would come to its time, for that runs from its first batch on.
            self.words.retain(|k, _| k.0 >= next);
        }
    }

    /// A settlement of this producer's own took `ms`.
    pub fn took(&mut self, long: bool, ms: u64) {
        let x = &mut self.took[usize::from(long)];
        *x = (3 * *x + ms) / 4;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_direct_proof_comes_due_while_a_peer_settles() {
        let mut s = Settlers::new((2, 5));
        let waiting = L1 { next: 17, busy_ms: 4_625 };
        s.hear(0, 15, 16, false);
        assert_eq!(s.leaves(15, 0, false, 60_000), Some((0, 16)));
        assert_eq!(s.for_direct(waiting, 70_000).busy_ms, 4_625, "only a promise");
        s.hear(0, 15, 16, true);
        assert_eq!(s.leaves(15, 0, false, 70_000), Some((0, 16)));
        s.hear(0, 15, 16, false);
        s.hear(0, 15, 16, true);
        assert_eq!(s.leaves(15, 0, false, 70_250), Some((0, 16)));
        let due = s.for_direct(waiting, 70_500);
        assert_eq!((due.next, due.busy_ms), (17, 4_125), "repeated words must not restart a check");
        assert_eq!(s.for_direct(waiting, 75_000).busy_ms, 0);
        s.hear(1, 17, 17, false);
        let later = L1 { next: 18, busy_ms: 9_250 };
        assert_eq!(s.for_direct(later, 75_000).busy_ms, 9_250);
        s.hear(3, 15, 18, false);
        assert_eq!(s.past(15), Some(18));
        assert_eq!(s.for_direct(L1 { next: 19, ..waiting }, 75_000).busy_ms, 4_625);
        s.hear(0, 15, 15, true);
        assert_eq!(s.for_direct(L1 { next: 16, ..waiting }, 75_000).busy_ms, 4_625);
        s.settled(17);
        assert_eq!(s.for_direct(waiting, 78_050).busy_ms, 4_625);
    }

    #[test]
    fn changing_settlers_restarts_the_estimate_but_not_the_timeout() {
        let mut s = Settlers::new((2, 5));
        let limit = s.time(false);
        let waiting = L1 { next: 17, busy_ms: 4_625 };
        s.hear(1, 15, 16, true);
        assert_eq!(s.leaves(15, 0, false, 0), Some((1, 16)));
        assert_eq!(s.for_direct(waiting, 500).busy_ms, 4_125);
        // The maker now begins, then disappears.
        s.hear(0, 15, 16, true);
        assert_eq!(s.leaves(15, 0, false, 500), Some((0, 16)));
        assert_eq!(s.for_direct(waiting, 600).busy_ms, 4_525);
        s.hear(0, 15, 16, true);
        assert_eq!(s.leaves(15, 0, false, 500 + limit), Some((1, 16)));
        assert_eq!(s.for_direct(waiting, 550 + limit).busy_ms, 4_575);
        s.hear(0, 15, 18, true);
        assert_eq!(s.past(15), Some(16), "the maker ran out of time");
        assert_eq!(s.leaves(15, 0, false, 2 * limit), None);
        assert_eq!(s.for_direct(waiting, 2 * limit).busy_ms, 4_625);
        assert!(!s.have(15, 16));
    }

    /// One that says that it is at it has the time that a slow settlement takes. One that says it no more is taken over from, and one that says it for ever as well.
    #[test]
    fn whoever_is_at_it_is_not_overtaken_and_whoever_stops_is() {
        // For how long the batch is left to a producer that says it until `until`.
        let left = |until: u64| {
            let mut s = Settlers::new((2, 5));
            s.hear(0, 7, 7, true);
            (0..).map(|n| n * 100).find(|now| {
                if *now < until && now % AGAIN_MS == 0 {
                    s.hears_at_it(0, 7, *now);
                }
                s.leaves(7, 0, false, *now).is_none()
            }).unwrap()
        };
        let time = Settlers::new((2, 5)).time(false);
        assert_eq!(left(0), time, "it says once that it begins");
        assert!(left(33_000) > 33_000, "a slow one is not overtaken");
        assert!(left(20_000) <= 20_000 + SILENT_MS, "one that stops is");
        assert_eq!(left(u64::MAX), AT_IT_MS[0]);
        // Of another batch it says nothing by that.
        let mut s = Settlers::new((2, 5));
        s.hear(0, 7, 7, true);
        (0..=time).step_by(100).for_each(|now| {
            s.hears_at_it(0, 8, now);
            s.leaves(7, 0, false, now);
        });
        assert_eq!(s.leaves(7, 0, false, time), None);
        assert!(s.says_again(7, 0) && !s.says_again(7, AGAIN_MS - 1) && s.says_again(7, AGAIN_MS) && s.says_again(8, AGAIN_MS));
    }

    /// Liars, however many, cost each batch no more than their one time each, and none of the batches after it.
    #[test]
    fn a_word_that_is_not_kept_costs_its_time_once() {
        for liars in 1..5 {
            let mut s = Settlers::new((0, 5));
            let (mut now, mut waited) = (0, vec![]);
            for n in 0..VOID_FOR {
                // They say it of everything, again and again, and of longer spans each time.
                let began = now;
                loop {
                    (1..=liars).for_each(|by| (n..n + 8).for_each(|f| s.hear(by, f, f + 1 + (now + u64::from(by)) % 7, now % 200 == 0)));
                    if s.leaves(n, 1, false, now).is_none() {
                        break;
                    }
                    now += 100;
                }
                assert!(!s.have(n, n + 1));
                waited.push(now - began);
                s.settled(n + 1);
            }
            assert!((s.time(false)..=u64::from(liars) * s.time(false)).contains(&waited[0]), "{waited:?}");
            assert!(waited[1..].iter().all(|w| *w == 0), "{waited:?}");
        }
    }

    /// One that says it settles more than an honest one does comes before it, and the honest one, which waits as well, keeps its good name.
    #[test]
    fn a_lie_makes_nobody_elses_word_void() {
        let mut s = Settlers::new((0, 5));
        s.hear(1, 0, 0, false);
        assert_eq!(s.leaves(0, 1, false, 0), Some((1, 0)));
        s.hear(4, 0, 9, false);
        let time = s.time(false);
        assert_eq!(s.leaves(0, 1, false, 100), Some((4, 9)));
        assert_eq!(s.leaves(0, 1, false, time), Some((4, 9)));
        assert_eq!(s.leaves(0, 1, false, 100 + time), Some((1, 0)));
        assert_eq!(s.leaves(0, 1, false, 2 * time - 1), Some((1, 0)));
        s.settled(1);
        s.hear(1, 1, 1, false);
        s.hear(4, 1, 9, false);
        assert_eq!(s.leaves(1, 1, false, 3 * time), Some((1, 1)));
    }

    /// A word for more batches than L1 settles at once is none: whoever reckons on from where it ends would come to no end.
    #[test]
    fn nobody_says_more_than_a_settlement_has() {
        let mut s = Settlers::new((0, 5));
        s.hear(1, 0, u64::MAX, true);
        s.hear(2, 0, MOST_AT_ONCE as u64, true);
        assert_eq!(s.past(0), None);
        s.hear(2, 0, MOST_AT_ONCE as u64 - 1, true);
        assert_eq!(s.past(0), Some(MOST_AT_ONCE as u64 - 1));
    }

    /// Another settles the first of the batches that one said it settles together. The rest are left to nobody.
    #[test]
    fn a_word_is_over_when_its_first_batch_is_settled() {
        let mut s = Settlers::new((0, 5));
        s.hear(1, 12, 15, false);
        assert!(s.have(12, 15) && s.past(15) == Some(15));
        s.settled(15);
        assert!(!s.have(15, 15) && s.past(15).is_none() && s.leaves(15, 2, false, 0).is_none());
        s.hear(1, 12, 15, false);
        assert!(!s.have(15, 15));
    }

    /// All choose the same one of those that say it, whoever they heard first.
    #[test]
    fn everybody_leaves_it_to_the_same() {
        for maker in 0..5 {
            for words in [vec![(1, 7), (3, 7)], vec![(0, 7), (4, 9), (2, 9)], vec![(0, 7), (1, 7), (2, 7), (3, 7), (4, 7)]] {
                let chosen: Vec<_> = (0..5).map(|me| {
                    let mut s = Settlers::new((me, 5));
                    words.iter().cycle().skip(me as usize).take(words.len()).for_each(|w| s.hear(w.0, 7, w.1, false));
                    s.leaves(7, maker, false, 0).map_or(me, |w| w.0)
                }).collect();
                let who: Vec<u32> = words.iter().map(|w| w.0).collect();
                let first = who.iter().map(|w| chosen[*w as usize]).collect::<std::collections::BTreeSet<_>>();
                assert_eq!(first.len(), 1, "{chosen:?}");
                assert!(chosen.iter().all(|c| first.contains(c)), "{chosen:?}");
            }
        }
    }
    /// What each of five would have checked early, where all have heard the same `words`: by whom, from which batch, to which, and whether it has begun.
    fn early(words: &[(u32, u64, u64, bool)], first: u64) -> Vec<(u32, u64, u64)> {
        let all = (0..5).filter_map(|me| {
            let mut s = Settlers::new((me, 5));
            words.iter().cycle().skip(me as usize).take(words.len()).for_each(|w| s.hear(w.0, w.1, w.2, w.3));
            s.ahead(first, |n| Some((n % 5) as u32)).map(|(a, b)| (me, a, b))
        });
        all.collect()
    }

    /// However the proofs came to the producers, no batch is checked early by two, none that L1 waits for already, and none that somebody may still settle with one before it.
    #[test]
    fn nobody_checks_early_what_another_settles() {
        let mut x = 7u64;
        let mut below = |n: u64| {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (x >> 33) % n
        };
        let mut most = 0;
        for _ in 0..5_000 {
            let mut words = vec![];
            for first in 3..12 {
                for by in 0..5 {
                    if below(3) == 0 {
                        words.push((by, first, first + below(2) * below(4), below(6) == 0));
                    }
                }
            }
            let mut early = early(&words, 3);
            early.sort_by_key(|e| e.1);
            most = most.max(early.len());
            assert!(early.windows(2).all(|w| w[0].2 < w[1].1), "{early:?} of {words:?}");
            for (by, a, b) in early {
                assert!(a > 3 && words.iter().any(|w| (w.0, w.1, w.2) == (by, a, b)));
                // Words that others gave lead there, one after another.
                let mut ends = std::collections::BTreeSet::from([3]);
                (3..a).for_each(|at| if ends.contains(&at) { ends.extend(words.iter().filter(|w| w.0 != by && w.1 == at).map(|w| w.2 + 1)) });
                assert!(ends.contains(&a), "nobody settles what is before {a}: {words:?}");
            }
        }
        assert_eq!(most, 4, "all but the one that L1 is at");
    }

    /// One producer has many of the proofs, and others have some of the same: they share them out. Whoever has begun keeps its batch, also when the batch's maker comes with the proof.
    #[test]
    fn the_checks_are_shared_out() {
        let all = [(1, 5, 5, false), (1, 6, 6, false), (3, 6, 6, false), (1, 7, 7, false), (3, 7, 7, false), (0, 7, 7, false)];
        assert_eq!(early(&all, 5), [(0, 7, 7), (3, 6, 6)]);
        assert_eq!(early(&[(2, 5, 5, false), (4, 6, 6, true), (1, 6, 6, false)], 5), [(4, 6, 6)]);
        assert_eq!(early(&[(2, 5, 5, false), (4, 6, 6, false), (1, 6, 6, false)], 5), [(1, 6, 6)]);
        // And when L1 comes to it, it is still the one that has begun.
        let mut s = Settlers::new((1, 5));
        assert!(s.says(6, 6, false) && !s.says(6, 6, false));
        s.hear(4, 6, 6, true);
        s.hear(4, 6, 6, false);
        assert_eq!(s.leaves(6, 1, false, 0), Some((4, 6)));
    }
}

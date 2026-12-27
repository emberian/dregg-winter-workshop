// SPDX-License-Identifier: AGPL-3.0-or-later
//! Which producer settles a batch, where all of them could. Whoever has the proof says so ([`crate::wire::WireMsg::Settles`]), and the others leave the batch to it: they have no proof of it made and send Solana nothing.
//! Without that each of five has the same proof made and pays for the same settlement, and one of them is paid.
//!
//! A word forbids nothing, and nobody needs one. Of whoever gives it and does not settle the others wait for a time, once, and then go by its words no more for many batches. So with every word a lie, or none, each batch is
//! settled as if there were none: whoever has its proof settles it.

use std::collections::BTreeMap;

/// The time that a settlement has here at the least and at the most, by whether L1 is shown proofs about private notes, which it checks one after another.
/// Most take less than half of the least, so all producers reckon with the same, and whoever comes after one that did not keep its word has its time from the same moment everywhere.
const TIMES_MS: [(u64, u64); 2] = [(12_000, 30_000), (30_000, 60_000)];
/// What one is thought to take before one was seen.
const FIRST_MS: [u64; 2] = [6_000, 15_000];
/// Settled batches for which nobody goes by the words of a producer that did not keep one. Each time it is twice as many, up to the last.
const VOID_FOR: u64 = 64;
const MOST_TIMES: u32 = 6;
/// Words of one producer that are kept: more than batches can wait for L1.
const MOST_WORDS: usize = 256;

struct Word {
    last: u64,
}

/// A producer that did not keep its word.
struct Void {
    times: u32,
    /// The first batch for which it is believed again.
    until: u64,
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
    looked: Option<(u32, u64)>,
    /// What a settlement of this producer's own takes.
    took: [u64; 2],
    /// Up to where each has said last that it settled.
    done: BTreeMap<u32, u64>,
}

impl Settlers {
    pub fn new(place: (u32, u32)) -> Self {
        Settlers { place, words: BTreeMap::new(), void: BTreeMap::new(), next: 0, left: BTreeMap::new(), looked: None, took: FIRST_MS, done: BTreeMap::new() }
    }

    /// Producer `by` says that it settles the batches `first` to `last`.
    pub fn hear(&mut self, by: u32, first: u64, last: u64) {
        if by >= self.place.1 || last < first || first < self.next || self.words.keys().filter(|k| k.1 == by).count() >= MOST_WORDS {
            return;
        }
        self.words.insert((first, by), Word { last });
    }

    /// Whether this producer is still to say that it settles those.
    pub fn says(&mut self, first: u64, last: u64) -> bool {
        self.words.insert((first, self.place.0), Word { last }).is_none_or(|was| was.last != last)
    }

    fn is_believed(&self, by: u32) -> bool {
        self.void.get(&by).is_none_or(|v| v.until <= self.next)
    }

    /// For how long a settlement is left to whoever gave its word for it.
    fn time(&self, long: bool) -> u64 {
        let (least, most) = TIMES_MS[usize::from(long)];
        (2 * self.took[usize::from(long)]).clamp(least, most)
    }

    /// Of those that gave their word from the batch `first` on, the one that the others leave it to: whose settlement goes the farthest, and of those the batch's `maker`, or who comes next after it. All choose the same.
    fn best(&self, first: u64, maker: u32) -> Option<(u32, u64)> {
        let n = self.place.1;
        let of = self.words.range((first, 0)..=(first, u32::MAX)).map(|(k, w)| (k.1, w.last)).filter(|w| self.is_believed(w.0));
        of.max_by_key(|w| (w.1, std::cmp::Reverse((w.0 + n - maker % n) % n)))
    }

    /// To whom the settlement from the batch `first`, which L1 waits for, is left at `now_ms`, and up to which batch. `None`: this producer settles it if it can.
    pub fn leaves(&mut self, first: u64, maker: u32, long: bool, now_ms: u64) -> Option<(u32, u64)> {
        self.settled(first);
        let time = self.time(long);
        if let Some((by, at)) = self.looked.take() {
            *self.left.entry(by).or_default() += now_ms.saturating_sub(at);
        }
        while let Some((by, last)) = self.best(first, maker).filter(|b| b.0 != self.place.0) {
            if *self.left.entry(by).or_default() < time {
                self.looked = Some((by, now_ms));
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
                    (1..=liars).for_each(|by| (n..n + 8).for_each(|f| s.hear(by, f, f + 1 + (now + u64::from(by)) % 7)));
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
        s.hear(1, 0, 0);
        assert_eq!(s.leaves(0, 1, false, 0), Some((1, 0)));
        s.hear(4, 0, 9);
        let time = s.time(false);
        assert_eq!(s.leaves(0, 1, false, 100), Some((4, 9)));
        assert_eq!(s.leaves(0, 1, false, time), Some((4, 9)));
        assert_eq!(s.leaves(0, 1, false, 100 + time), Some((1, 0)));
        assert_eq!(s.leaves(0, 1, false, 2 * time - 1), Some((1, 0)));
        s.settled(1);
        s.hear(1, 1, 1);
        s.hear(4, 1, 9);
        assert_eq!(s.leaves(1, 1, false, 3 * time), Some((1, 1)));
    }

    /// Another settles the first of the batches that one said it settles together. The rest are left to nobody.
    #[test]
    fn a_word_is_over_when_its_first_batch_is_settled() {
        let mut s = Settlers::new((0, 5));
        s.hear(1, 12, 15);
        assert!(s.have(12, 15) && s.past(15) == Some(15));
        s.settled(15);
        assert!(!s.have(15, 15) && s.past(15).is_none() && s.leaves(15, 2, false, 0).is_none());
        s.hear(1, 12, 15);
        assert!(!s.have(15, 15));
    }

    /// All choose the same one of those that say it, whoever they heard first.
    #[test]
    fn everybody_leaves_it_to_the_same() {
        for maker in 0..5 {
            for words in [vec![(1, 7), (3, 7)], vec![(0, 7), (4, 9), (2, 9)], vec![(0, 7), (1, 7), (2, 7), (3, 7), (4, 7)]] {
                let chosen: Vec<_> = (0..5).map(|me| {
                    let mut s = Settlers::new((me, 5));
                    words.iter().cycle().skip(me as usize).take(words.len()).for_each(|w| s.hear(w.0, 7, w.1));
                    s.leaves(7, maker, false, 0).map_or(me, |w| w.0)
                }).collect();
                let who: Vec<u32> = words.iter().map(|w| w.0).collect();
                let first = who.iter().map(|w| chosen[*w as usize]).collect::<std::collections::BTreeSet<_>>();
                assert_eq!(first.len(), 1, "{chosen:?}");
                assert!(chosen.iter().all(|c| first.contains(c)), "{chosen:?}");
            }
        }
    }
}

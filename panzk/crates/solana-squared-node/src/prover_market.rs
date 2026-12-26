// SPDX-License-Identifier: AGPL-3.0-or-later
//! The tree of proofs under a settlement, and who is paid for which of them (`PanZk.Zkvm.SplitRangeProverMarket`).
//!
//! **One tree for each span.** The batches `[a, b)` that settle at once are folded at [`split`]: the number strictly between `a` and `b` that the largest power of two divides. Both halves are folded the same
//! way. So which proofs a span is made of follows from its two ends. Two provers who never heard of each other make proofs that fit, no fold is ever begun that another choice of pairs has made useless, and
//! a span of `n` batches is at most `log2 n + 2` folds deep (`tree_depth`). An aligned block `[k 2^j, (k + 1) 2^j)` is in the tree of every span that has it ([`is_node`]), so it is worth making before anybody knows
//! where a settlement begins or ends.
//!
//! **Claims lock nothing.** Whoever brings the first good proof of a node has made it, whoever else said that they were at it. That a span is settled needs one honest prover at each proof that is still to be made, and
//! no lease of anybody's to run out (`dyadic_tree_race_liveness`).
//!
//! **What is paid.** `n` batches under one root are `n` leaves, `n - 1` folds and the root, whatever the tree, so what L1's settlement of them costs is known from `n` ([`pool`]) before anybody proves. It is paid when L1
//! has settled them, each node to who made it: all of it and no more (`split_range_pay_exact_conservation`). A node's pay does not depend on whose the others are, so one prover under many keys earns what it does
//! under one (`sybil_split_neutrality`).

use std::collections::BTreeMap;

use panzk_zkvm::solana_squared::evidence::Address;

use crate::core::Task;

/// Where the last span ends of which no end is known yet: every aligned block after its beginning is in its tree.
pub const OPEN: u64 = 1 << 63;

/// Where the batches `[a, b)`, two or more, are folded: the number strictly between that the largest power of two divides. There is one.
pub fn split(a: u64, b: u64) -> u64 {
    split_inclusive(a, b - 1)
}

fn split_inclusive(a: u64, last: u64) -> u64 {
    last & (u64::MAX << (63 - (a ^ last).leading_zeros()))
}

/// Whether `[a, b)` is a node of the tree of `[lo, hi)`.
pub fn is_node(mut lo: u64, mut hi: u64, a: u64, b: u64) -> bool {
    if a < lo || b > hi || a >= b {
        return false;
    }
    while (lo, hi) != (a, b) {
        let m = split(lo, hi);
        if b <= m {
            hi = m;
        } else if a >= m {
            lo = m;
        } else {
            return false;
        }
    }
    true
}

/// The folds of the tree of the batches `first` to `last`.
pub fn folds(first: u64, last: u64) -> Vec<Task> {
    let (mut all, mut left) = (vec![], vec![(first, last)]);
    while let Some((a, z)) = left.pop() {
        if a < z {
            let mid = split_inclusive(a, z);
            all.push(Task::Fold { first: a, mid, last: z });
            left.extend([(a, mid - 1), (mid, z)]);
        }
    }
    all
}

/// The work of a proof, by that of the one by which a full batch settles alone: as long as each took on one machine.
pub fn worth(t: &Task) -> u64 {
    match t {
        Task::Alone(_) => 1,
        Task::Committee(_) | Task::Child(_) => 2,
        Task::Fold { .. } | Task::Root { .. } => 8,
    }
}

/// The work under one root over `n` batches, whoever does it.
pub fn pool(n: u64) -> u64 {
    let of = |t| worth(&t);
    n * of(Task::Child(0)) + (n - 1) * of(Task::Fold { first: 0, mid: 0, last: 0 }) + of(Task::Root { first: 0, last: 0 })
}

/// One of `n` tasks, the most urgent first, for somebody whose word is worth nothing: each magnitude of places in the list is drawn as often as any other, so the first task
/// once in `log2 n + 1` times. It looks at nobody else's claims: with any rule that did, whoever claims under many keys would decide what an honest prover is given.
pub fn draw(n: usize, seed: u64) -> Option<usize> {
    let sizes = u64::from(n.checked_ilog2()?) + 1;
    let from = 1u64 << (seed % sizes);
    let many = from.min(n as u64 + 1 - from);
    Some((from - 1 + (seed >> 8) % many) as usize)
}

/// What happens to the proofs of batches. `W`: how a prover is named.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event<W> {
    /// The proof of `task` that `by` brought is the first good one.
    Proved { by: W, task: Task },
    /// The proof chosen for submission at the current L1 frontier.
    Selected { task: Task },
    /// L1 does not take the root over these batches: they settle in another way.
    GivenUp { first: u64, last: u64 },
    /// L1 has settled the batches before this one.
    Settled { next: u64 },
}

impl<W> Event<W> {
    pub fn map<V>(self, f: impl FnOnce(W) -> V) -> Event<V> {
        match self {
            Event::Proved { by, task } => Event::Proved { by: f(by), task },
            Event::Selected { task } => Event::Selected { task },
            Event::GivenUp { first, last } => Event::GivenUp { first, last },
            Event::Settled { next } => Event::Settled { next },
        }
    }
}

fn take_u64(b: &mut &[u8]) -> Option<u64> {
    let (n, rest) = b.split_first_chunk::<8>()?;
    *b = rest;
    Some(u64::from_le_bytes(*n))
}

fn write_task(b: &mut Vec<u8>, t: Task) {
    let mut put = |kind: u8, numbers: &[u64]| {
        b.push(kind);
        numbers.iter().for_each(|n| b.extend(n.to_le_bytes()));
    };
    match t {
        Task::Committee(n) => put(0, &[n]),
        Task::Alone(n) => put(1, &[n]),
        Task::Child(n) => put(2, &[n]),
        Task::Fold { first, mid, last } => put(3, &[first, mid, last]),
        Task::Root { first, last } => put(4, &[first, last]),
    }
}

fn take_task(b: &mut &[u8]) -> Option<Task> {
    let (kind, rest) = b.split_first()?;
    *b = rest;
    Some(match kind {
        0 => Task::Committee(take_u64(b)?),
        1 => Task::Alone(take_u64(b)?),
        2 => Task::Child(take_u64(b)?),
        3 => {
            let (first, mid, last) = (take_u64(b)?, take_u64(b)?, take_u64(b)?);
            if !(first < mid && mid <= last) {
                return None;
            }
            Task::Fold { first, mid, last }
        }
        4 => {
            let (first, last) = (take_u64(b)?, take_u64(b)?);
            if first > last {
                return None;
            }
            Task::Root { first, last }
        }
        _ => return None,
    })
}

/// One event as a journal keeps it: a byte for which, then what it names. A proof of one batch by an outside prover is 43 bytes.
impl Event<Option<Address>> {
    pub(crate) fn write_bytes(&self, b: &mut Vec<u8>) {
        match *self {
            Event::Proved { by, task } => {
                b.push(0);
                write_task(b, task);
                b.push(u8::from(by.is_some()));
                b.extend(by.iter().flatten());
            }
            Event::Selected { task } => {
                b.push(1);
                write_task(b, task);
            }
            Event::GivenUp { first, last } => {
                b.push(2);
                [first, last].iter().for_each(|n| b.extend(n.to_le_bytes()));
            }
            Event::Settled { next } => {
                b.push(3);
                b.extend(next.to_le_bytes());
            }
        }
    }

    /// The event at the beginning of `b`, which is left at what follows it.
    pub(crate) fn take(b: &mut &[u8]) -> Option<Self> {
        let (which, rest) = b.split_first()?;
        *b = rest;
        Some(match which {
            0 => {
                let task = take_task(b)?;
                let (some, rest) = b.split_first()?;
                *b = rest;
                let by = match some {
                    0 => None,
                    1 => {
                        let (who, rest) = b.split_first_chunk::<32>()?;
                        *b = rest;
                        Some(*who)
                    }
                    _ => return None,
                };
                Event::Proved { by, task }
            }
            1 => Event::Selected { task: take_task(b)? },
            2 => Event::GivenUp { first: take_u64(b)?, last: take_u64(b)? },
            3 => Event::Settled { next: take_u64(b)? },
            _ => return None,
        })
    }
}

/// Who made the proofs of the batches that L1 has not settled. `None` is a prover of the network's own, whose share the operator keeps.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Attribution {
    of: BTreeMap<Task, Option<Address>>,
    next: u64,
    selected: Option<Task>,
}

// What a node kept before it kept a journal of events ([`Attribution::changes`]) was the whole of this at once, and such a
// snapshot is still read. The oldest start with a task kind (0..=4) and carry an arrival ordinal. Later ones start with
// this tag and the frontier, and record the chosen proof.
const FRONTIER: u8 = 5;
const ENTRY: usize = 1 + 3 * 8 + 1 + 1 + 32;
const LEGACY_ENTRY: usize = ENTRY + 7;

impl Attribution {
    /// A proof reconstructed after a restart still belongs to its first prover.
    pub fn proved(&mut self, task: Task, by: Option<Address>) {
        if task.first() >= self.next {
            self.of.entry(task).or_insert(by);
        }
    }

    fn has(&self, task: Task) -> bool {
        task.first() < self.next || self.of.contains_key(&task)
    }

    pub fn selected(&mut self, task: Task) {
        if task.first() == self.next && matches!(task, Task::Root { .. } | Task::Alone(_)) && self.of.contains_key(&task) {
            self.selected = Some(task);
        }
    }

    pub fn given_up(&mut self, first: u64, last: u64) {
        let root = Task::Root { first, last };
        self.of.remove(&root);
        if self.selected == Some(root) {
            self.selected = None;
        }
    }

    /// Only whole settlements inside the newly settled interval can earn. A
    /// local choice survives a restart. Where only a frontier is known, walk
    /// from the left, taking the widest complete span at each start (root
    /// before standalone on a tie). Several settlements may arrive at once.
    pub fn settled(&mut self, next: u64) -> Vec<(Address, u64)> {
        if next <= self.next {
            return vec![];
        }
        let mut ways = BTreeMap::new();
        for &t in self.of.keys() {
            if t.last() < next && matches!(t, Task::Alone(_) | Task::Root { .. }) {
                let rank = |x: Task| (self.selected == Some(x), x.last(), matches!(x, Task::Root { .. }));
                let best = ways.entry(t.first()).or_insert(t);
                if rank(t) > rank(*best) {
                    *best = t;
                }
            }
        }
        let mut from = self.next;
        ways.retain(|&first, t| {
            if first < from {
                return false;
            }
            from = t.last() + 1;
            true
        });
        let mut due = BTreeMap::new();
        self.of.retain(|&t, by| {
            if t.first() >= next {
                return true;
            }
            // Discard crossing tasks too. Their independently recorded suffix
            // children remain available for a later tree.
            if let Some(who) = *by && t.last() < next {
                let way = ways.range(..=t.first()).next_back().map(|(_, &w)| w);
                let used = match t {
                    Task::Committee(_) => true,
                    Task::Alone(_) | Task::Root { .. } => way == Some(t),
                    Task::Child(_) | Task::Fold { .. } => {
                        matches!(way, Some(Task::Root { first, last }) if is_node(first, last + 1, t.first(), t.last() + 1))
                            && !matches!(t, Task::Fold { first, mid, last } if first >= last || mid != split_inclusive(first, last))
                    }
                };
                if used {
                    *due.entry(who).or_insert(0) += worth(&t);
                }
            }
            false
        });
        self.next = next;
        self.selected = None;
        due.into_iter().collect()
    }

    /// None means the journal already records this event.
    pub(crate) fn apply(&mut self, event: Event<Option<Address>>) -> Option<Vec<(Address, u64)>> {
        match event {
            Event::Proved { task, by } if !self.has(task) => self.proved(task, by),
            Event::Selected { task } => {
                let was = self.selected;
                self.selected(task);
                if self.selected == was {
                    return None;
                }
            }
            Event::GivenUp { first, last } if self.of.contains_key(&Task::Root { first, last }) => self.given_up(first, last),
            Event::Settled { next } if next > self.next => return Some(self.settled(next)),
            _ => return None,
        }
        Some(vec![])
    }

    /// The proofs it knows the makers of.
    pub(crate) fn len(&self) -> usize {
        self.of.len()
    }

    /// The events by which one that has heard nothing becomes this one: as many as it has proofs, and two more at most.
    pub(crate) fn changes(&self) -> impl Iterator<Item = Event<Option<Address>>> + '_ {
        let settled = (self.next > 0).then_some(Event::Settled { next: self.next });
        let proved = self.of.iter().map(|(&task, &by)| Event::Proved { by, task });
        settled.into_iter().chain(proved).chain(self.selected.map(|task| Event::Selected { task }))
    }

    /// The snapshot that a node wrote which kept no journal.
    #[cfg(test)]
    pub(crate) fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(9 + self.of.len() * ENTRY);
        b.push(FRONTIER);
        b.extend(self.next.to_le_bytes());
        for (&t, by) in &self.of {
            let (kind, mid) = match t {
                Task::Committee(_) => (0, 0),
                Task::Alone(_) => (1, 0),
                Task::Child(_) => (2, 0),
                Task::Fold { mid, .. } => (3, mid),
                Task::Root { .. } => (4, 0),
            };
            b.push(kind);
            for n in [t.first(), mid, t.last()] {
                b.extend(n.to_le_bytes());
            }
            b.push(u8::from(self.selected == Some(t)));
            b.push(u8::from(by.is_some()));
            b.extend(by.unwrap_or_default());
        }
        b
    }

    /// From such a snapshot.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut made = Self::default();
        let (size, entries) = if let Some(rest) = b.strip_prefix(&[FRONTIER]) {
            let (next, entries) = rest.split_first_chunk::<8>()?;
            made.next = u64::from_le_bytes(*next);
            (ENTRY, entries)
        } else {
            (LEGACY_ENTRY, b)
        };
        let chunks = entries.chunks_exact(size);
        if !chunks.remainder().is_empty() {
            return None;
        }
        for b in chunks {
            let n = |i: usize| u64::from_le_bytes(b[1 + 8 * i..9 + 8 * i].try_into().expect("8 bytes"));
            let (first, mid, last) = (n(0), n(1), n(2));
            let task = match b[0] {
                0 => Task::Committee(first),
                1 => Task::Alone(first),
                2 => Task::Child(first),
                3 if first < mid && mid <= last => Task::Fold { first, mid, last },
                4 if first <= last => Task::Root { first, last },
                _ => return None,
            };
            let by = match b[size - 33] {
                0 => None,
                1 => Some(b[size - 32..].try_into().ok()?),
                _ => return None,
            };
            if made.has(task) {
                return None;
            }
            made.proved(task, by);
            if size == ENTRY && b[25] != 0 {
                if b[25] != 1 || made.selected.is_some() {
                    return None;
                }
                made.selected(task);
                made.selected?;
            }
        }
        Some(made)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn depth(a: u64, b: u64) -> u32 {
        if b - a == 1 { 0 } else { 1 + depth(a, split(a, b)).max(depth(split(a, b), b)) }
    }

    /// `split` is what `SplitRangeProverMarket.split` is, by its statement `split_is_most_divided`, and the depth is within `tree_depth`.
    #[test]
    fn a_span_has_one_tree_and_it_is_shallow() {
        for a in 0..150 {
            for b in a + 2..a + 140 {
                let m = split(a, b);
                assert!(a < m && m < b);
                assert!((a + 1..b).all(|x| x == m || x.trailing_zeros() < m.trailing_zeros()), "[{a}, {b}) at {m}");
                assert!(depth(a, b) <= (b - a).next_power_of_two().ilog2() + 1);
                assert_eq!(folds(a, b - 1).len() as u64, b - a - 1);
                assert!(folds(a, b - 1).iter().all(|f| is_node(a, b, f.first(), f.last() + 1)));
            }
        }
        assert!(folds(u64::MAX, u64::MAX).is_empty());
        assert_eq!(folds(u64::MAX - 1, u64::MAX), [Task::Fold { first: u64::MAX - 1, mid: u64::MAX, last: u64::MAX }]);
        assert_eq!([(0, 8), (3, 7), (5, 7), (7, 9), (1, 3)].map(|(a, b)| split(a, b)), [4, 4, 6, 8, 2]);
    }

    /// An aligned block is in the tree of every span that has it, and no two nodes of one tree cross.
    #[test]
    fn aligned_blocks_are_in_every_tree() {
        for lo in 0..20 {
            for (hi, j) in [(33, 0), (40, 1), (64, 2), (OPEN, 3), (OPEN, 0)] {
                for k in 0..(32 >> j) {
                    let (a, b) = (k << j, (k + 1) << j);
                    assert_eq!(is_node(lo, hi, a, b), a >= lo && b <= hi, "[{a}, {b}) in [{lo}, {hi})");
                }
            }
            let nodes: Vec<(u64, u64)> = (lo..50).flat_map(|a| (a + 1..=50).map(move |b| (a, b))).filter(|n| is_node(lo, 50, n.0, n.1)).collect();
            assert_eq!(nodes.len() as u64, 2 * (50 - lo) - 1);
            assert!(nodes.iter().all(|x| nodes.iter().all(|y| x.1 <= y.0 || y.1 <= x.0 || x.0 <= y.0 && y.1 <= x.1 || y.0 <= x.0 && x.1 <= y.1)));
        }
        assert!(!is_node(0, 8, 1, 3) && is_node(1, 8, 1, 4) && !is_node(0, 8, 0, 3) && is_node(0, 3, 0, 3));
    }

    fn who(i: u64) -> Option<Address> {
        Some([i as u8 + 1; 32])
    }

    fn prove(a: &mut Attribution, first: u64, last: u64, by: impl Fn(u64) -> Option<Address>) {
        let all = (first..=last).map(Task::Child).chain(folds(first, last)).chain([Task::Root { first, last }]);
        all.enumerate().for_each(|(i, t)| a.proved(t, by(i as u64)));
    }

    /// Whoever proves, one or many, what is paid is the pool of the span, and one key gets what many of the same person's get.
    #[test]
    fn a_span_pays_its_pool_to_whoever_proved_it() {
        for (first, last) in [(0, 0), (5, 5), (0, 63), (3, 17), (7, 8), (1, 6)] {
            for keys in [1, 2, 5, 40] {
                let mut a = Attribution::default();
                prove(&mut a, first, last, |i| who(i % keys));
                let paid = a.settled(last + 1);
                assert_eq!(paid.iter().map(|p| p.1).sum::<u64>(), pool(last - first + 1), "[{first}, {last}] by {keys}");
                assert!(a.of.is_empty());
            }
            // Half of it is the network's own work.
            let mut a = Attribution::default();
            prove(&mut a, first, last, |i| who(0).filter(|_| i % 2 == 0));
            assert!(a.settled(last + 1).iter().map(|p| p.1).sum::<u64>() <= pool(last - first + 1));
        }
    }

    /// A batch is paid for once: in the way in which it settled, and by the proofs that were there when it did.
    #[test]
    fn a_batch_is_paid_for_in_the_way_it_settled() {
        let mut a = Attribution::default();
        // A root is made and L1 does not take it. Its batches settle by themselves, the first by a proof from before.
        a.proved(Task::Alone(0), who(8));
        prove(&mut a, 0, 1, |_| who(0));
        a.given_up(0, 1);
        a.proved(Task::Alone(1), who(9));
        assert_eq!(a.settled(2), [(who(8).unwrap(), 1), (who(9).unwrap(), 1)]);
        // A root that goes too short is made part of a longer one.
        prove(&mut a, 2, 3, |_| who(0));
        prove(&mut a, 2, 5, |_| who(1));
        // The first two leaves and their fold retain their first owner.
        let part = 2 * worth(&Task::Child(2)) + worth(&folds(2, 3)[0]);
        assert_eq!(a.settled(6), [(who(0).unwrap(), part), (who(1).unwrap(), pool(4) - part)]);
        // The sequencer lost a proof with its memory, and somebody made it again.
        a.proved(Task::Committee(6), who(3));
        a.proved(Task::Committee(6), who(4));
        a.proved(Task::Alone(6), None);
        a.proved(Task::Alone(7), who(5));
        let b = a.to_bytes();
        assert_eq!(Attribution::from_bytes(&b).as_ref(), Some(&a));
        assert!(Attribution::from_bytes(&b[1..]).is_none());
        assert_eq!(a.settled(7), [(who(3).unwrap(), 2)]);
        assert_eq!(a.settled(8), [(who(5).unwrap(), 1)]);
    }

    #[test]
    fn the_first_prover_keeps_the_entire_range_after_reconstruction() {
        let mut a = Attribution::default();
        prove(&mut a, 3, 6, |_| who(1));
        let before = a.to_bytes();
        let mut a = Attribution::from_bytes(&before).unwrap();
        prove(&mut a, 3, 6, |_| who(2));
        prove(&mut a, 3, 6, |_| None);
        assert_eq!(a.to_bytes(), before);
        assert_eq!(a.settled(7), [(who(1).unwrap(), pool(4))]);
    }

    #[test]
    fn the_settled_tree_is_independent_of_arrival_order() {
        for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
            let mut a = Attribution::default();
            prove(&mut a, 2, 3, |_| who(2));
            for i in order {
                match i {
                    0 => prove(&mut a, 0, 1, |_| who(0)),
                    n => a.proved(Task::Alone(n - 1), who(1)),
                }
            }
            assert_eq!(a.settled(2), [(who(0).unwrap(), pool(2))]);
            assert_eq!(a.settled(4), [(who(2).unwrap(), pool(2))]);
        }
    }

    #[test]
    fn only_the_chosen_proof_of_one_batch_is_paid() {
        let root = Task::Root { first: 0, last: 0 };
        for choice in [root, Task::Alone(0)] {
            let mut a = Attribution::default();
            prove(&mut a, 0, 0, |_| who(0));
            a.proved(Task::Alone(0), who(1));
            a.selected(choice);
            let mut a = Attribution::from_bytes(&a.to_bytes()).unwrap();
            let want = if choice == root { (who(0).unwrap(), pool(1)) } else { (who(1).unwrap(), 1) };
            assert_eq!(a.settled(1), [want]);
        }
    }

    #[test]
    fn a_split_tree_is_retired_even_across_restart() {
        let mut a = Attribution::default();
        prove(&mut a, 0, 1, |_| who(0));
        a.selected(Task::Root { first: 0, last: 1 });
        a.proved(Task::Alone(0), who(1));
        assert_eq!(a.settled(1), [(who(1).unwrap(), 1)]);
        let mut a = Attribution::from_bytes(&a.to_bytes()).unwrap();
        a.proved(Task::Alone(0), who(2));
        a.proved(Task::Root { first: 0, last: 1 }, who(2));
        assert!(a.settled(0).is_empty());
        assert_eq!(a.of, BTreeMap::from([(Task::Child(1), who(0))]));
        a.proved(Task::Alone(1), who(3));
        assert_eq!(a.settled(2), [(who(3).unwrap(), 1)]);
        assert!(a.of.is_empty());
    }

    /// What a journal has of an attribution, read again.
    fn journaled(a: &Attribution) -> Attribution {
        let mut read = Attribution::default();
        for e in a.changes() {
            let mut b = vec![];
            e.write_bytes(&mut b);
            let mut left = &b[..];
            assert_eq!((Event::take(&mut left), left), (Some(e), &[][..]));
            assert!((0..b.len()).all(|cut| Event::take(&mut &b[..cut]).is_none()), "a part of {e:?} reads as an event");
            assert!(read.apply(e).is_some(), "{e:?} says nothing new");
        }
        read
    }

    /// Whatever it has heard, the events it gives say all of it, each is new to whoever hears them in that order, and they are no more than its proofs and two.
    #[test]
    fn its_events_say_what_it_is() {
        let mut a = Attribution::default();
        assert_eq!((a.changes().count(), journaled(&a)), (0, a.clone()));
        prove(&mut a, 0, 5, who);
        a.proved(Task::Alone(0), None);
        a.proved(Task::Committee(3), who(9));
        assert_eq!((a.changes().count(), journaled(&a)), (a.len(), a.clone()));
        a.selected(Task::Root { first: 0, last: 5 });
        assert_eq!((a.changes().count(), journaled(&a)), (a.len() + 1, a.clone()));
        prove(&mut a, 6, 9, who);
        a.proved(Task::Alone(6), who(7));
        assert_eq!(a.settled(6).iter().map(|p| p.1).sum::<u64>(), pool(6) + worth(&Task::Committee(3)));
        a.selected(Task::Alone(6));
        assert_eq!((a.changes().count(), journaled(&a)), (a.len() + 2, a.clone()));
        // A fold that is not one, a root that ends before it begins, and kinds that there are not.
        let numbers = |kind: u8, ns: &[u64]| [&[0, kind][..], &ns.iter().flat_map(|n| n.to_le_bytes()).collect::<Vec<_>>(), &[0]].concat();
        for b in [numbers(3, &[4, 4, 5]), numbers(3, &[4, 6, 5]), numbers(4, &[5, 4]), numbers(5, &[1]), vec![4, 0, 0, 0, 0, 0, 0, 0, 0]] {
            assert_eq!(Event::take(&mut &b[..]), None, "{b:?}");
        }
        assert!(Event::take(&mut &numbers(3, &[4, 5, 5])[..]).is_some() && Event::take(&mut &numbers(4, &[5, 5])[..]).is_some());
    }

    #[test]
    fn legacy_arrival_numbers_do_not_select_the_settlement() {
        let mut b = vec![0; LEGACY_ENTRY];
        b[0] = 1;
        b[25..33].copy_from_slice(&u64::MAX.to_le_bytes());
        b[33] = 1;
        b[34..].fill(7);
        let mut a = Attribution::from_bytes(&b).unwrap();
        a.proved(Task::Alone(0), who(2));
        assert_eq!(a.settled(1), [([7; 32], 1)]);
    }

    /// Every task is drawn, and the most urgent at least once in as many times as there are magnitudes.
    #[test]
    fn a_draw_leaves_nothing_out() {
        assert_eq!(draw(0, 7), None);
        for n in [1usize, 2, 3, 7, 8, 100] {
            let mut had = vec![0; n];
            for seed in 0..100_000u64 {
                had[draw(n, blake3::hash(&seed.to_le_bytes()).as_bytes()[..8].try_into().map(u64::from_le_bytes).unwrap()).unwrap()] += 1;
            }
            assert!(had.iter().all(|h| *h > 0), "{had:?}");
            assert!(had[0] * (n.ilog2() as usize + 1) > 95_000, "{had:?}");
        }
    }
}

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

use std::collections::{BTreeMap, BTreeSet};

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
    /// L1 does not take the root over these batches: they settle in another way.
    GivenUp { first: u64, last: u64 },
    /// L1 has settled the batches before this one.
    Settled { next: u64 },
}

impl<W> Event<W> {
    pub fn map<V>(self, f: impl FnOnce(W) -> V) -> Event<V> {
        match self {
            Event::Proved { by, task } => Event::Proved { by: f(by), task },
            Event::GivenUp { first, last } => Event::GivenUp { first, last },
            Event::Settled { next } => Event::Settled { next },
        }
    }
}

/// Who made the proofs of the batches that L1 has not settled. `None` is a prover of the network's own, whose share the operator keeps.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Attribution {
    /// With the place of each in the order in which they came.
    of: BTreeMap<Task, (u64, Option<Address>)>,
}

/// The bytes of one entry.
const ENTRY: usize = 1 + 4 * 8 + 1 + 32;

impl Attribution {
    /// A proof that was made again, because the sequencer lost the first, is of who made it last: that is the one there is.
    pub fn proved(&mut self, task: Task, by: Option<Address>) {
        let at = self.of.values().map(|x| x.0 + 1).max().unwrap_or(0);
        self.of.insert(task, (at, by));
    }

    pub fn given_up(&mut self, first: u64, last: u64) {
        self.of.remove(&Task::Root { first, last });
    }

    /// L1 has settled what is before `next`: how much work of whose settled it. Each batch settled in one way, by itself or under one root, and that is the last for which there was a proof.
    pub fn settled(&mut self, next: u64) -> Vec<(Address, u64)> {
        let mut ways: Vec<(u64, Task)> = self.of.iter().filter(|(t, _)| t.last() < next && matches!(t, Task::Alone(_) | Task::Root { .. })).map(|(t, x)| (x.0, *t)).collect();
        ways.sort_unstable_by(|a, b| b.cmp(a));
        let (mut there, mut used) = (BTreeSet::new(), vec![]);
        for (_, t) in ways {
            if (t.first()..=t.last()).any(|n| there.contains(&n)) {
                continue;
            }
            there.extend(t.first()..=t.last());
            used.push(t);
            if let Task::Root { first, last } = t {
                used.extend((first..=last).map(Task::Child).chain(folds(first, last)));
            }
        }
        used.extend(self.of.keys().filter(|t| t.last() < next && matches!(t, Task::Committee(_))));
        let mut due = BTreeMap::new();
        for t in used {
            if let Some((_, Some(who))) = self.of.get(&t) {
                *due.entry(*who).or_insert(0) += worth(&t);
            }
        }
        self.of.retain(|t, _| t.last() >= next);
        due.into_iter().collect()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(self.of.len() * ENTRY);
        for (t, (at, by)) in &self.of {
            let (kind, mid) = match *t {
                Task::Committee(_) => (0, 0),
                Task::Alone(_) => (1, 0),
                Task::Child(_) => (2, 0),
                Task::Fold { mid, .. } => (3, mid),
                Task::Root { .. } => (4, 0),
            };
            b.push(kind);
            [t.first(), mid, t.last(), *at].iter().for_each(|n| b.extend(n.to_le_bytes()));
            b.push(u8::from(by.is_some()));
            b.extend(by.unwrap_or_default());
        }
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (all, []) = b.as_chunks::<ENTRY>() else { return None };
        let one = |b: &[u8; ENTRY]| {
            let n = |i: usize| u64::from_le_bytes(b[1 + 8 * i..9 + 8 * i].try_into().expect("8 bytes"));
            let (first, mid, last, at) = (n(0), n(1), n(2), n(3));
            let task = match b[0] {
                0 => Task::Committee(first),
                1 => Task::Alone(first),
                2 => Task::Child(first),
                3 => Task::Fold { first, mid, last },
                4 => Task::Root { first, last },
                _ => return None,
            };
            let by = (b[33] == 1).then(|| b[34..].try_into().expect("32 bytes"));
            Some((task, (at, by)))
        };
        Some(Attribution { of: all.iter().map(one).collect::<Option<_>>()? })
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
                assert_eq!(a, Attribution::default());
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
        assert_eq!(a.settled(6), [(who(1).unwrap(), pool(4))]);
        // The sequencer lost a proof with its memory, and somebody made it again.
        a.proved(Task::Committee(6), who(3));
        a.proved(Task::Committee(6), who(4));
        a.proved(Task::Alone(6), None);
        a.proved(Task::Alone(7), who(5));
        let b = a.to_bytes();
        assert_eq!(Attribution::from_bytes(&b).as_ref(), Some(&a));
        assert!(Attribution::from_bytes(&b[1..]).is_none());
        assert_eq!(a.settled(7), [(who(4).unwrap(), 2)]);
        assert_eq!(a.settled(8), [(who(5).unwrap(), 1)]);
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

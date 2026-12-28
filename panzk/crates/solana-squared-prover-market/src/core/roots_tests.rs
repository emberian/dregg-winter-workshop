// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rule on a clock of its own: L1 and provers that take as long as [`Pace`] says. The proofs are of nothing, so what a proof is checked for is not asked here.

use super::*;
use std::collections::BTreeSet;
use panzk_zkvm::solana_squared::step::fold::ROOMS;
use dsig_solana_wire::bridge_vault::MOST_AT_ONCE;
use dsig_solana_wire::ledger_run::Crossing;

fn told(seq: u64, exits: usize) -> Told {
    let root = |n: u64| [n, 9, 9, 9];
    Told { inst: [1; 4], pre: root(seq), post: root(seq + 1), acts: 1, claims: vec![], deposits: vec![], exits: vec![Crossing::value([1; 4], 1); exits] }
}

/// A proof for a place in the plan. One is made once and stands for all.
fn child() -> Child {
    static MADE: std::sync::OnceLock<Child> = std::sync::OnceLock::new();
    MADE.get_or_init(|| {
        let mut b = panzk_zkvm::solana_squared::step::Batch::new([1; 4], &Default::default());
        b.tick();
        b.prove_child(ROOMS[0], [1; 32]).unwrap().0
    })
    .clone()
}

/// The shortest lease, as a network has it.
const LEASE: u64 = 30_000;

struct World {
    roots: Roots,
    now: u64,
    made: u64,
    settled: u64,
    /// Whoever is at work: until when, and at what.
    provers: Vec<Option<(u64, Task)>>,
    alone: BTreeSet<u64>,
    /// The settlement on its way: until when, and the batch after it.
    sent: Option<(u64, u64)>,
    settlements: Vec<u64>,
    /// When each batch came, and how long it took to be settled.
    came: Vec<u64>,
    took: Vec<u64>,
    exits: usize,
    /// No prover can make a root.
    rootless: bool,
    /// L1's queue: an entry comes every so many milliseconds, and L1 takes no batch that leaves one behind which has waited for longer than so many.
    queue: Option<(u64, u64)>,
    /// How many entries were taken in by the end of each batch.
    inbox: Vec<u64>,
    /// Settlements that L1 did not take.
    refused: usize,
    /// Nobody proves then.
    dark: std::ops::Range<u64>,
}

impl World {
    fn new(provers: usize, exits: usize) -> Self {
        World { roots: Roots::new(MOST_AT_ONCE, LEASE), now: 0, made: 0, settled: 0, provers: vec![None; provers], alone: BTreeSet::new(), sent: None, settlements: vec![], came: vec![], took: vec![], exits, rootless: false, queue: None, inbox: vec![], refused: 0, dark: 0..0 }
    }

    fn come(&mut self) {
        self.roots.add(self.made, 0, told(self.made, self.exits), false);
        self.came.push(self.now);
        self.made += 1;
        // A batch has room for four.
        let there = self.queue.map_or(0, |(every, _)| self.now / every + 1);
        self.inbox.push(there.min(self.inbox.last().unwrap_or(&0) + 4));
    }

    /// How many entries L1 asks of a batch at `now`.
    fn asks(queue: Option<(u64, u64)>, now: u64) -> u64 {
        queue.map_or(0, |(every, window)| if now > window { (now - window - 1) / every + 1 } else { 0 })
    }

    /// A tenth of a second. A prover for which `gone` says so never gives anything back, and its job is another's when its lease is over.
    fn step(&mut self, gone: impl Fn(usize) -> bool) {
        self.now += 100;
        let pace = self.roots.pace;
        for i in 0..self.provers.len() {
            let Some((until, t)) = self.provers[i] else { continue };
            if self.now < until + if gone(i) { pace.lease(&t, LEASE) - pace.of(&t) } else { 0 } {
                continue;
            }
            self.provers[i] = None;
            match t {
                _ if gone(i) => {}
                Task::Root { .. } if self.rootless => {}
                Task::Alone(n) => drop(self.alone.insert(n)),
                Task::Root { .. } => self.roots.take_root(&t, vec![]),
                t => self.roots.take(&t, child()),
            }
        }
        let sent = self.sent.take_if(|s| s.0 <= self.now);
        if sent.is_some_and(|(_, next)| self.inbox[next as usize - 1] < Self::asks(self.queue, self.now)) {
            self.refused += 1;
        } else if let Some((_, next)) = sent {
            self.settlements.push(next - self.settled);
            (self.settled..next).for_each(|n| self.took.push(self.now - self.came[n as usize]));
            self.settled = next;
            self.roots.settled(next);
        }
        if self.sent.is_none() {
            let next = match self.roots.ready(self.settled) {
                Some(r) => Some(r.last + 1),
                None => (self.roots.is_alone(self.settled) && self.alone.contains(&self.settled)).then_some(self.settled + 1),
            };
            self.sent = next.map(|n| (self.now + pace.settles, n));
        }
        let l1 = match self.sent {
            Some((until, next)) => L1 { next, busy_ms: until - self.now },
            None => L1 { next: self.settled, busy_ms: 0 },
        };
        let alone = self.alone.clone();
        let busy: Vec<Task> = self.provers.iter().flatten().map(|p| p.1).collect();
        let (now, queue, inbox) = (self.now, self.queue, self.inbox.clone());
        let takes = |ms: u64| (l1.next as usize..inbox.len()).find(|n| inbox[*n] >= Self::asks(queue, now + ms)).map_or(l1.next.max(inbox.len() as u64), |n| n as u64);
        let mut tasks = self.roots.plan(self.now, l1, self.provers.len() as u64, 0, &busy, |n| alone.contains(&n), takes).into_iter();
        for i in 0..self.provers.len() {
            if self.provers[i].is_none() && !self.dark.contains(&self.now) && !(gone(i) && self.now % 7_000 != 0) {
                self.provers[i] = tasks.find(|t| !busy.contains(t)).map(|t| (self.now + pace.of(&t), t));
            }
        }
    }

    fn run(&mut self, every_ms: u64, batches: u64, gone: impl Fn(usize) -> bool + Copy) -> &mut Self {
        while self.settled < batches {
            if self.made < batches && self.now >= self.made * every_ms {
                self.come();
            }
            self.step(gone);
            assert!(self.now < 7_200_000, "batch {} of {batches} is not settled in two hours: {:?}", self.settled, self.roots.told());
        }
        self
    }

    fn worst(&self) -> u64 {
        *self.took.iter().max().unwrap()
    }
}

/// While L1 keeps up nothing is folded, and each batch is settled as soon as its proof and L1 let it.
/// One slow proof is enough for the next to be waited for, a few quick ones after it do not undo that, and however slow one was a prover that only says that it is at it has an end.
#[test]
fn a_slow_proof_is_waited_for_and_a_word_is_not_for_ever() {
    let (t, least, most) = (Task::Fold { first: 0, mid: 1, last: 1 }, 4 * LEASE, 20 * LEASE);
    let mut p = Pace::default();
    assert_eq!((p.alone(&t, least, most), p.word(&t, LEASE)), (least, LEASE));
    let slow = 187_000;
    p.proved(&t, slow);
    assert_eq!(p.alone(&t, least, most), 2 * slow);
    assert!(p.lease(&t, LEASE) > slow, "one that says nothing has it for as long as such a proof takes");
    assert!(p.word(&t, LEASE) < slow / 2, "one that went silent is not waited for as long as a proof takes");
    (0..6).for_each(|_| p.proved(&t, 10_000));
    assert!(p.alone(&t, least, most) > slow);
    p.proved(&t, 100 * most);
    assert_eq!(p.alone(&t, least, most), most);
}

#[test]
fn under_light_load_each_batch_settles_at_once() {
    let mut w = World::new(1, 1);
    w.run(5_000, 40, |_| false);
    assert_eq!(w.settlements, vec![1; 40]);
    let pace = Pace::default();
    assert!(w.worst() <= pace.of(&Task::Alone(0)) + pace.settles + 300, "{} ms", w.worst());
}

/// Four batches come in the time in which L1 takes one. With provers enough L1 stays near: the batches share settlements, and none waits for longer than some roots take. One after another the last would have
/// waited for three quarters of an hour's batches.
#[test]
fn under_heavy_load_many_settle_as_one() {
    let mut w = World::new(40, 1);
    w.run(500, 1_200, |_| false);
    let (n, pace) = (w.settlements.len(), Pace::default());
    println!("1200 batches in {n} settlements {:?}, the last {} s after the first; the longest wait {} s", w.settlements, w.now / 1_000, w.worst() / 1_000);
    assert!(n < 400 && *w.settlements.iter().max().unwrap() <= MOST_AT_ONCE as u64);
    assert!(w.worst() < 6 * pace.together(), "{} ms", w.worst());
    assert!(w.now < 1_200 * 500 + 6 * pace.together());
}

/// Whatever the depth, each batch costs a proof of the size of a fold. So two provers who make two in the time that L1 takes for two settlements settle two at a time, and no sooner if they folded more. When L1 takes four times as long, or there are
/// four times as many of them, many batches settle at once.
#[test]
fn as_many_are_under_a_root_as_provers_fold_while_l1_is_busy() {
    let of = |provers, settles| {
        let mut w = World::new(provers, 0);
        w.roots.pace = Pace { proofs: [5_000, 5_000, 6_000, 16_000, 15_000], settles, ..Pace::default() };
        w.run(5_000, 84, |_| false);
        println!("{provers} provers, {settles} ms a settlement: {:?} in {} s", w.settlements, w.now / 1_000);
        *w.settlements.iter().max().unwrap()
    };
    assert_eq!(of(2, 7_800), 2);
    assert!(of(2, 31_000) >= 4);
    assert!(of(8, 7_800) >= 4);
}

/// The prover that has a root is gone, and the other is at a fold. It gets the root when the lease is over and it is done, and has as long for it: the root is not given up in its hands. When it does not make it either, it is.
#[test]
fn a_root_is_not_given_up_while_the_next_prover_is_at_it() {
    for proofs in [Pace::default().proofs, [2_500, 2_000, 3_000, 20_000, 12_000], [500, 400, 600, 2_000, 2_000]] {
        let mut r = Roots::new(MOST_AT_ONCE, LEASE);
        r.pace.proofs = proofs;
        (0..6).for_each(|n| r.add(n, 0, told(n, 0), false));
        r.batches.values_mut().for_each(|b| b.how = How::Joined);
        (0..6).for_each(|n| r.take(&Task::Child(n), child()));
        r.take(&Task::Fold { first: 0, mid: 1, last: 1 }, child());
        // L1 is busy for as long as the root takes, so it is time to begin that.
        let (root, l1) = (Task::Root { first: 0, last: 1 }, L1 { next: 0, busy_ms: r.pace.root() });
        let mut plan = |now| r.plan(now, l1, 2, 0, &[], |_| false, |_| 0);
        assert_eq!(plan(0)[0], root);
        let pace = Pace { proofs, ..Pace::default() };
        // The first lease, the fold that the other has begun just before that is over, and the other's own.
        let last = 2 * pace.lease(&root, LEASE) + pace.fold();
        assert_eq!(plan(last)[0], root, "{proofs:?}");
        let after = last + pace.root() + 1;
        assert_eq!(plan(after), (0..6).map(Task::Alone).collect::<Vec<_>>());
        assert_eq!(r.missed, Some(Missed { first: 0, last: 1, lost_ms: after }));
    }
}

/// Once a deposit is overdue, there is no single-batch fallback. The root is still
/// wanted when a slow prover brings it after the usual deadline.
#[test]
fn an_overdue_deposit_still_needs_the_root_when_it_is_late() {
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    (0..2).for_each(|n| r.add(n, 0, told(n, 0), false));
    let plan = |r: &mut Roots, now| r.plan(now, L1 { next: 0, busy_ms: 0 }, 2, 0, &[], |_| false, |_| 1);
    assert_eq!(plan(&mut r, 0), [Task::Child(0), Task::Child(1)]);
    (0..2).for_each(|n| r.take(&Task::Child(n), child()));
    r.take(&Task::Fold { first: 0, mid: 1, last: 1 }, child());
    let root = Task::Root { first: 0, last: 1 };
    assert_eq!(plan(&mut r, 0), [root]);
    let late = r.patience(&root) + 1;
    assert_eq!(plan(&mut r, late), [root]);
    assert!(r.missed.is_none());
    r.take_root(&root, vec![7]);
    assert_eq!(r.ready(0).unwrap().last, 1);
}

/// Half of the provers take jobs and never do them. Everything settles, later.
#[test]
fn provers_that_do_nothing_stop_nobody() {
    World::new(12, 1).run(1_000, 300, |i| i % 2 == 0);
}

/// Folds can be made and no root can. L1 waits for each that was begun for a while, and the batches settle all the same, one by one, for all but a small part of the time.
#[test]
fn a_root_that_nobody_can_make_stops_nobody() {
    let mut w = World::new(12, 1);
    w.rootless = true;
    w.run(1_000, 600, |_| false);
    let pace = Pace::default();
    println!("600 batches in {} s without a root", w.now / 1_000);
    assert_eq!(w.settlements, vec![1; 600]);
    assert!(w.now < 600 * pace.settles * 5 / 4 + 5 * pace.of(&Task::Root { first: 0, last: 1 }), "{} ms", w.now);
    // And when there is somebody who can, they are made again.
    w.rootless = false;
    w.run(500, 2_400, |_| false);
    assert!(w.settlements.iter().any(|n| *n > 2), "{:?}", w.settlements);
}

/// For a quarter of an hour nobody proves, and L1's queue goes on: an entry every six seconds, each of which may wait for five minutes. When the provers are back the first batches leave entries behind that are over
/// that, and L1 would take none of them by itself, now or ever. Everything settles all the same, the first by a root that goes far enough, and L1 is not asked for what it would refuse.
#[test]
fn a_network_that_fell_behind_gets_through() {
    let mut w = World::new(12, 1);
    (w.queue, w.dark) = (Some((6_000, 300_000)), 50_000..950_000);
    w.run(20_000, 150, |_| false);
    println!("150 batches in {:?}, {} s, {} refused", w.settlements, w.now / 1_000, w.refused);
    assert!(w.settlements.iter().any(|n| *n > 30), "{:?}", w.settlements);
    assert_eq!(w.refused, 0);
    assert!(w.settlements.iter().rev().take(20).all(|n| *n == 1), "it is as before: {:?}", w.settlements);
}

/// One prover, and batches that come far faster than L1 takes them: whatever it folds is worth it, and nothing is left behind.
#[test]
fn one_prover_gets_through() {
    let mut w = World::new(1, 1);
    w.run(200, 60, |_| false);
    println!("60 batches of one prover in {} settlements, {} s", w.settlements.len(), w.now / 1_000);
}

/// A network whose vault has no key of roots settles batch after batch, however many wait.
#[test]
fn without_a_key_of_roots_each_settles_alone() {
    let mut w = World::new(8, 1);
    w.roots = Roots::new(1, LEASE);
    assert_eq!(w.run(500, 100, |_| false).settlements, vec![1; 100]);
}

/// A settlement records so many exits and no more: batches with a hundred each settle two at a time at most.
#[test]
fn a_settlement_has_room_for_what_it_pays() {
    let mut w = World::new(20, 100);
    w.run(500, 100, |_| false);
    assert!(w.settlements.iter().all(|n| *n <= 2));
}

/// What was folded with a batch that settled by itself is there again without it.
#[test]
fn a_fold_is_taken_apart() {
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    (0..4).for_each(|n| r.add(n, u64::from(n > 2), told(n, 0), false));
    r.batches.values_mut().for_each(|b| b.how = How::Joined);
    (0..4).for_each(|n| r.take(&Task::Child(n), child()));
    assert!(r.says(&Task::Fold { first: 2, mid: 3, last: 3 }).is_none(), "of two epochs");
    let f = Task::Fold { first: 0, mid: 1, last: 1 };
    r.take(&f, child());
    r.take(&Task::Fold { first: 0, mid: 2, last: 2 }, child());
    assert_eq!(r.parts.keys().copied().collect::<Vec<_>>(), [0, 3]);
    r.take(&f, child());
    assert_eq!(r.parts.len(), 2, "a proof that comes twice is nothing new");
    r.settled(1);
    assert_eq!(r.parts.keys().copied().collect::<Vec<_>>(), [1, 2, 3]);
}

/// A batch in which a ledger inside settled has a root of its own when it comes alone, and is never proved for L1 in another way, however long that takes and though L1 refuses it; its neighbours settle as they would.
#[test]
fn a_batch_with_a_ledger_inside_settles_by_a_root() {
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    let at = |next| L1 { next, busy_ms: 0 };
    r.add(0, 0, told(0, 0), true);
    let never = |r: &mut Roots, now| {
        let l = r.plan(now, at(0), 4, 0, &[], |_| false, |_| 0);
        assert!(!l.contains(&Task::Alone(0)), "{l:?}");
        l
    };
    assert_eq!(never(&mut r, 0), [Task::Child(0)]);
    r.take(&Task::Child(0), child());
    let root = Task::Root { first: 0, last: 0 };
    assert_eq!(never(&mut r, 100), [root]);
    assert_eq!(r.wants_root(0, 0), Some(root));
    r.take_root(&root, vec![7]);
    assert_eq!(r.ready(0).map(|r| (r.last, r.words.to_vec())), Some((0, vec![7])));
    // The one after it comes while L1 has the first: alone.
    r.add(1, 0, told(1, 0), false);
    assert_eq!(r.plan(200, L1 { next: 1, busy_ms: 500 }, 4, 0, &[], |_| false, |_| 0), [Task::Alone(1)]);
    // Refused, it is tried again by another root.
    r.give_up(0);
    assert_eq!(never(&mut r, 300)[0], root);
}

/// Twenty batches that wait, proved by whoever comes, each at any of the jobs that there are: in whatever order they bring the proofs, what comes of it is the tree of the batches ([`crate::prover_market::folds`]),
/// and no proof was made in vain.
#[test]
fn whatever_the_order_the_tree_is_the_same() {
    use crate::prover_market::folds;
    for first in [0, 3, 7] {
        for order in 0..40u64 {
            let mut r = Roots::new(MOST_AT_ONCE, LEASE);
            let end = first + 20;
            (first..end).for_each(|n| r.add(n, 0, told(n, 0), false));
            r.batches.values_mut().for_each(|b| b.how = How::Joined);
            r.goal = Some(end);
            let (mut left, mut made): (Vec<Task>, _) = ((first..end).map(Task::Child).collect(), BTreeSet::new());
            let mut x = order;
            while !left.is_empty() {
                x = x.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
                let t = left.swap_remove((x >> 33) as usize % left.len());
                assert!(r.says(&t).is_some(), "{t:?} is of no use any more");
                r.take(&t, child());
                made.insert(t);
                left.retain(|t| matches!(t, Task::Child(_)));
                left.extend(r.folds());
            }
            assert_eq!(made.into_iter().filter(|t| matches!(t, Task::Fold { .. })).collect::<BTreeSet<_>>(), folds(first, end - 1).into_iter().collect());
            assert_eq!(r.parts.values().map(|p| (p.first, p.last)).collect::<Vec<_>>(), [(first, end - 1)]);
        }
    }
}

/// L1 refuses batch zero after a root for its successors was made. Now it needs all
/// three at once. Keep the children of the later root for the new tree.
#[test]
fn a_refused_batch_can_join_the_root_planned_after_it() {
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    (0..3).for_each(|n| r.add(n, 0, told(n, 0), false));
    let plan = |r: &mut Roots, next| r.plan(0, L1 { next, busy_ms: 0 }, 2, 0, &[], |n| n == 0, |_| 2);
    // While batch zero is on its way, fold and prove the two that follow.
    assert_eq!(plan(&mut r, 1), [Task::Child(1), Task::Child(2)]);
    (1..3).for_each(|n| r.take(&Task::Child(n), child()));
    let fold = Task::Fold { first: 1, mid: 2, last: 2 };
    assert_eq!(plan(&mut r, 1), [fold]);
    r.take(&fold, child());
    let later = Task::Root { first: 1, last: 2 };
    assert_eq!(plan(&mut r, 1), [later]);
    r.take_root(&later, vec![1]);

    assert_eq!(plan(&mut r, 0), [Task::Child(0)]);
    r.take(&Task::Child(0), child());
    for last in 1..=2 {
        let fold = Task::Fold { first: 0, mid: last, last };
        assert_eq!(plan(&mut r, 0), [fold]);
        r.take(&fold, child());
    }
    assert_eq!(plan(&mut r, 0), [Task::Root { first: 0, last: 2 }]);
}

/// A settlement has to end inside what is folded already. That is taken apart, and no more of it than has to be.
#[test]
fn what_is_folded_across_the_end_is_taken_apart() {
    let mut r = Roots::new(8, LEASE);
    (3..16).for_each(|n| r.add(n, 0, told(n, 0), false));
    r.batches.values_mut().for_each(|b| b.how = How::Joined);
    (3..16).for_each(|n| r.take(&Task::Child(n), child()));
    while let Some(t) = r.folds().first().copied() {
        r.take(&t, child());
    }
    let has = |r: &Roots| r.parts.values().map(|p| (p.first, p.last)).collect::<Vec<_>>();
    assert_eq!(has(&r), [(3, 7), (8, 15)]);
    // One settlement takes eight batches, and L1 wants the ninth.
    let l1 = L1 { next: 3, busy_ms: 0 };
    let tasks = r.plan(0, l1, 1, 0, &[], |_| false, |_| 9);
    assert_eq!(has(&r), [(3, 7), (8, 9), (10, 10), (11, 11), (12, 15)]);
    let fold = |first, mid, last| Task::Fold { first, mid, last };
    // What is after the end is folded for the settlement after this one.
    assert_eq!(tasks, [fold(8, 10, 10), fold(11, 12, 15)]);
    r.take(&tasks[0], child());
    assert_eq!(r.plan(1, l1, 1, 0, &[], |_| false, |_| 9)[0], fold(3, 8, 10));
    r.take(&fold(3, 8, 10), child());
    assert_eq!(r.plan(2, l1, 1, 0, &[], |_| false, |_| 9)[0], Task::Root { first: 3, last: 10 });
}

/// Malformed (`mid == 0`, `first >= mid`, `last >= OPEN`) or non-canonical (`!is_node` / `split != mid`)
/// fold tasks submitted by an untrusted prover never panic and never consume child parts (`#tooth`).
#[test]
fn non_canonical_and_underflowing_folds_are_refused() {
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    (0..3).for_each(|n| r.add(n, 0, told(n, 0), false));
    r.batches.values_mut().for_each(|b| b.how = How::Joined);
    (0..3).for_each(|n| r.take(&Task::Child(n), child()));

    // Underflow / overflow bounds: mid == 0 when both parts 0 and 1 exist must not underflow `mid - 1`.
    for bad in [
        Task::Fold { first: 1, mid: 0, last: 2 },
        Task::Fold { first: 0, mid: 0, last: 0 },
        Task::Fold { first: 2, mid: 1, last: 2 },
        Task::Fold { first: 0, mid: 1, last: u64::MAX },
        Task::Fold { first: 0, mid: 1, last: OPEN },
    ] {
        assert!(r.halves(&bad).is_none(), "{bad:?}");
        assert!(r.says(&bad).is_none(), "{bad:?}");
        r.take(&bad, child());
    }

    // Non-canonical dyadic pair `[1, 3)` when batch `0` is in the same joined epoch (`split(0, 3) == 2`):
    // accepting `Fold(1, 2, 2)` would strand `Part(0..=0)` outside the dyadic tree.
    let non_canonical = Task::Fold { first: 1, mid: 2, last: 2 };
    assert!(r.halves(&non_canonical).is_none());
    assert!(r.says(&non_canonical).is_none());
    r.take(&non_canonical, child());
    assert_eq!(r.parts.keys().copied().collect::<Vec<_>>(), [0, 1, 2]);

    // Canonical fold `[0, 2)` remains available and succeeds.
    let canonical = Task::Fold { first: 0, mid: 1, last: 1 };
    assert_eq!(r.folds(), [canonical]);
    assert!(r.says(&canonical).is_some());
    r.take(&canonical, child());
    assert_eq!(r.parts.keys().copied().collect::<Vec<_>>(), [0, 2]);
}

#[test]
fn mosaic_venues_are_not_given_to_the_step_folder() {
    let mut r = Roots::new(8, LEASE);
    r.add(0, 0, told(0, 0), false);
    r.add_venues(1, 0, told(1, 0));
    r.add(2, 0, told(2, 0), true);
    for next in [0, 1] {
        let tasks = r.plan(0, L1 { next, busy_ms: 100_000 }, 3, 0, &[], |_| false, |_| 2);
        assert!(tasks.contains(&Task::Alone(1)));
        assert!(!tasks.contains(&Task::Child(1)));
        assert!(tasks.contains(&Task::Child(2)));
        r.settled(next + 1);
    }
}

/// Where one proof takes several batches, those that wait are not folded for it. A batch with a ledger inside is, wherever it is among them, and its root is begun by the time that L1 comes to it.
#[test]
fn what_one_proof_takes_is_not_folded() {
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    r.direct = 4;
    (0..40).for_each(|n| r.add(n, 0, told(n, 0), false));
    let next = |_: u64| 0;
    let tasks = r.plan(0, L1 { next: 0, busy_ms: 0 }, 2, 0, &[], |_| false, next);
    assert!(tasks.iter().all(|t| matches!(t, Task::Alone(_))), "{tasks:?}");
    // The others go by such proofs, and are not here.
    r.free(|_| false);
    assert!((0..40).all(|n| !r.has(n)));
    r.add(20, 0, told(20, 0), true);
    let at = |r: &mut Roots, next: u64| r.plan(0, L1 { next, busy_ms: 0 }, 2, 0, &[], |_| false, |_| next);
    assert_eq!(at(&mut r, 0), [Task::Child(20)]);
    r.take(&Task::Child(20), child());
    // Twenty batches are five settlements of 2 s, and a root takes 15.
    assert_eq!(at(&mut r, 0), [Task::Root { first: 20, last: 20 }]);
}

/// What an overdue queue left behind is let go when it is over, but for what is folded already.
#[test]
fn what_is_folded_is_kept() {
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    r.direct = 4;
    (0..6).for_each(|n| r.add(n, 0, told(n, 0), false));
    // L1 asks for the batch 3 at once.
    let l1 = L1 { next: 0, busy_ms: 0 };
    r.plan(0, l1, 2, 0, &[], |_| false, |_| 3);
    for t in [Task::Child(0), Task::Child(1), Task::Child(2), Task::Fold { first: 0, mid: 1, last: 1 }] {
        r.take(&t, child());
    }
    r.free(|_| false);
    assert_eq!((0..6).filter(|n| r.has(*n)).collect::<Vec<_>>(), [0, 1]);
}

/// A batch that needs a child's proof may settle by its closing only while nothing is joined with it, and once it has that proof it is under no root and nothing is asked for it.
#[test]
fn a_batch_by_itself_settles_by_its_closing() {
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    r.direct = 4;
    let plan = |r: &mut Roots, closed: bool| r.plan(0, L1 { next: 0, busy_ms: 0 }, 1, 0, &[], |n| closed && n == 0, |_| 0);
    r.add(0, 0, told(0, 0), true);
    assert!(!r.by_itself(0), "nothing is decided");
    assert_eq!(plan(&mut r, false), [Task::Child(0)]);
    assert!(r.by_itself(0) && !r.by_itself(1));
    // One that is joined after it takes the way back to a root.
    r.add(1, 0, told(1, 0), true);
    plan(&mut r, false);
    assert!(!r.by_itself(0) && !r.by_itself(1));
    // The closing that a prover began before that settles it all the same, and the later one is asked for as it was.
    assert!(r.takes_closing(0));
    r.closed(0);
    assert!(r.is_alone(0) && !r.takes_closing(0));
    assert_eq!(plan(&mut r, true), [Task::Child(1)]);
    // With its child here it goes by a root.
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    r.direct = 4;
    r.add(0, 0, told(0, 0), true);
    plan(&mut r, false);
    r.take(&Task::Child(0), child());
    assert!(!r.takes_closing(0));
    let mut r = Roots::new(MOST_AT_ONCE, LEASE);
    r.direct = 4;
    r.add(0, 0, told(0, 0), true);
    plan(&mut r, false);
    r.closed(0);
    assert!(r.is_alone(0) && !r.by_itself(0) && r.ready(0).is_none());
    assert_eq!(plan(&mut r, true), []);
}

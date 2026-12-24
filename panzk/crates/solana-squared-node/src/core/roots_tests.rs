// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rule on a clock of its own: L1 and provers that take as long as [`Pace`] says. The proofs are of nothing, so what a proof is checked for is not asked here.

use super::*;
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

/// What is copied to a machine that has no checkout ([`fold::files`]) is all that folds need, and a node that has not all of it is told so before a batch waits.
#[test]
fn a_machine_has_what_folds_need_or_is_told() {
    let rooms = super::super::rooms_dir();
    let (from, there) = (rooms.parent().unwrap(), tempfile::tempdir().unwrap());
    let files = panzk_zkvm::solana_squared::step::fold::files();
    for f in &files {
        std::fs::create_dir_all(there.path().join(f).parent().unwrap()).unwrap();
        std::fs::copy(from.join(f), there.path().join(f)).unwrap();
    }
    super::super::folding_in(there.path()).unwrap();
    for f in &files {
        let (is, was) = (there.path().join(f), there.path().join("away"));
        std::fs::rename(&is, &was).unwrap();
        let why = super::super::folding_in(there.path()).err().unwrap_or_else(|| panic!("nobody missed {}", f.display()));
        assert!(why.contains(&is.display().to_string()), "{why}");
        std::fs::rename(&was, &is).unwrap();
    }
}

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
        World { roots: Roots::new(MOST_AT_ONCE), now: 0, made: 0, settled: 0, provers: vec![None; provers], alone: BTreeSet::new(), sent: None, settlements: vec![], came: vec![], took: vec![], exits, rootless: false, queue: None, inbox: vec![], refused: 0, dark: 0..0 }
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

    /// A tenth of a second. A prover for which `gone` says so never gives anything back, and its job is another's after twice the time that it takes.
    fn step(&mut self, gone: impl Fn(usize) -> bool) {
        self.now += 100;
        let pace = self.roots.pace;
        for i in 0..self.provers.len() {
            let Some((until, t)) = self.provers[i] else { continue };
            if self.now < until + if gone(i) { pace.of(&t) } else { 0 } {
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
    w.roots = Roots::new(1);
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
    let mut r = Roots::new(MOST_AT_ONCE);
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
    let mut r = Roots::new(MOST_AT_ONCE);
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

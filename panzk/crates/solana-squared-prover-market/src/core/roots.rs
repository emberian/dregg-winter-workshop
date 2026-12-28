// SPDX-License-Identifier: AGPL-3.0-or-later
//! Which batches settle alone, and which together by one proof of their proofs (`panzk_zkvm::solana_squared::step::fold`).
//!
//! L1 takes settlements one after another, and each costs the same whatever it settles. While it keeps up, a batch settles by itself: its proof is made at once and nothing is sooner. When more batches
//! come than L1 takes, those that would wait are *joined*. Each is proved as it comes, proofs that lie beside each other are folded into one, and a *root* over the
//! first that is left when L1 comes to it settles all that is under it. Which are folded says [`crate::prover_market`]: a span of batches has one tree, whoever proves it and in whatever order.
//!
//! A batch in which a ledger inside this one settled is always joined: its proof takes in that ledger's ([`super::prove_span`]), and L1 has no other way to know of it. So a root may be of one batch.
//!
//! **The rule** ([`Roots::plan`]) has no setting. This node measures how long a settlement takes, and each kind of proof, and asks of a batch which way settles it sooner:
//! * alone, L1 comes to it after everything before it;
//! * together, it waits for its own proof, a fold and a root. One whose neighbour before it is joined, and in no root yet, comes with that one.
//!
//! A root is begun when L1 will need it by the time it is made, so that it has as much under it as could be folded until then. If L1 is about to wait for a batch that nothing is ready for, that one is
//! proved alone after all: a batch that is late, or a prover that is gone, holds up nobody else for longer than a proof.
//!
//! **How deep that goes** is for the provers and for L1 to say. `n` batches under roots of `k` are `n / k` roots and `n - n / k` folds: about `n` proofs of one size, whatever `k` is. So where provers are what is short, a deeper
//! root settles nothing sooner, and this rule takes two at a time and leaves L1 idle in between. It goes as deep as provers make proofs while L1 takes one settlement: with more of them, or an L1 that is farther away
//! (`as_many_are_under_a_root_as_provers_fold_while_l1_is_busy`).
//!
//! **How far a settlement has to go.** The vault takes no batch that leaves an entry of L1's queue behind which has waited out the vault's window, whenever that batch was made and certified. So a batch
//! that L1 comes to late may never settle by itself, and nothing after it would. But the vault asks that of the last batch of a settlement alone. So this node, which sees the queue, knows how far the
//! next settlement has to go (`takes` of [`Roots::plan`]), and what is before that is joined whatever else was decided of it. Nothing is sent that does not go so far. **So as long as the batch that took
//! what L1 asks for is among the 64 that settle at once, and of the same epoch, a network that fell behind gets through**, however long it was away
//! (`a_network_that_fell_behind_gets_through`).
//!
//! What has been folded keeps the proofs that it was made of until L1 has settled them. So a fold can be taken apart when its first batch settled by itself, or when a settlement has to end inside it.
//!
//! Every proof is of what this node knows the batches to have done ([`Told`]), and was checked before it comes here. Nothing here is on the disk: after a restart the batches that L1 waits for are proved
//! again.

use std::collections::BTreeMap;
use std::sync::Arc;

use panzk_zkvm::solana_squared::step::fold::{Child, Told};

use crate::prover_market::{OPEN, is_node, split};

/// What a prover is given to do.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Task {
    /// The proof of a batch that the committee checks before it signs.
    Committee(u64),
    /// The proof by which L1 settles a batch alone.
    Alone(u64),
    /// Consecutive tapes under the ordinary vault key, without children or folds.
    Span { first: u64, last: u64 },
    /// The proof of a batch that is folded.
    Child(u64),
    /// One proof of the batches `first` to `mid - 1` and of `mid` to `last`, whose proofs there are.
    Fold { first: u64, mid: u64, last: u64 },
    /// The proof of the batches `first` to `last`, whose proof there is, as one that L1 checks.
    Root { first: u64, last: u64 },
}

impl Task {
    pub fn first(&self) -> u64 {
        match *self {
            Task::Committee(n) | Task::Alone(n) | Task::Child(n) => n,
            Task::Span { first, .. } | Task::Fold { first, .. } | Task::Root { first, .. } => first,
        }
    }

    pub fn last(&self) -> u64 {
        match *self {
            Task::Committee(n) | Task::Alone(n) | Task::Child(n) => n,
            Task::Span { last, .. } | Task::Fold { last, .. } | Task::Root { last, .. } => last,
        }
    }

    /// For the status.
    pub fn name(&self) -> &'static str {
        if matches!(self, Task::Span { .. }) { return "span" }
        ["committee", "alone", "child", "fold", "root"][self.kind()]
    }

    fn kind(&self) -> usize {
        match self {
            Task::Committee(_) => 0,
            Task::Alone(_) | Task::Span { .. } => 1,
            Task::Child(_) => 2,
            Task::Fold { .. } => 3,
            Task::Root { .. } => 4,
        }
    }
}

/// How long things take here, in milliseconds. What it begins with was measured on eight cores that others used too; what is measured counts for a quarter each time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pace {
    /// By [`Task::kind`].
    proofs: [u64; 5],
    /// By the same, what the slowest of late took. It is there at once and is forgotten slowly: a mean says what to plan with, and this says from when on a prover is thought to bring nothing.
    slowest: [u64; 5],
    /// From when a settlement is sent until L1 has it.
    pub settles: u64,
}

impl Default for Pace {
    fn default() -> Self {
        let proofs = [2_500, 2_000, 3_000, 16_000, 15_000];
        Pace { proofs, slowest: proofs, settles: 2_000 }
    }
}

fn nearer(x: &mut u64, now: u64) {
    *x = (3 * *x + now) / 4;
}

impl Pace {
    pub fn of(&self, t: &Task) -> u64 {
        self.proofs[t.kind()]
    }

    pub fn proved(&mut self, t: &Task, ms: u64) {
        nearer(&mut self.proofs[t.kind()], ms);
        let x = &mut self.slowest[t.kind()];
        *x = ms.max((15 * *x + ms) / 16);
    }

    pub fn settled(&mut self, ms: u64) {
        nearer(&mut self.settles, ms);
    }

    fn root(&self) -> u64 {
        self.proofs[4]
    }

    fn fold(&self) -> u64 {
        self.proofs[3]
    }

    /// For how long `t` is given to a prover that says nothing more, where a lease is `least` at least. A fold takes longer than what a lease was for.
    pub fn lease(&self, t: &Task, least: u64) -> u64 {
        least.max(2 * self.of(t)).max(5 * self.slowest[t.kind()] / 4)
    }

    /// For how long the word of a prover that it is at `t` holds, where it says so every quarter of `least`. It says so after each step of the proof, and on a slow machine a step is long.
    pub fn word(&self, t: &Task, least: u64) -> u64 {
        least.max(self.slowest[t.kind()] / 4)
    }

    /// For how long a prover has `t` to itself, whatever it says: twice what the slowest of late took, but `least` at least and `most` at the most.
    pub fn alone(&self, t: &Task, least: u64, most: u64) -> u64 {
        (2 * self.slowest[t.kind()]).min(most).max(least)
    }

    /// For the status: a settlement, a fold and a root.
    pub fn told(&self) -> [u64; 3] {
        [self.settles, self.fold(), self.root()]
    }

    /// From a batch's tape to a root over it and another.
    fn together(&self) -> u64 {
        self.proofs[2] + self.fold() + self.root()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum How {
    /// Nobody has begun its proof for L1.
    Open,
    Alone,
    Joined,
}

struct Batch {
    told: Told,
    epoch: u64,
    /// Whether a ledger inside settled in it.
    inside: bool,
    venues: bool,
    how: How,
}

/// Batches after one another that have one proof.
#[derive(Clone)]
struct Part {
    first: u64,
    last: u64,
    epoch: u64,
    told: Told,
    child: Arc<Child>,
    /// What it was folded from.
    of: Option<Arc<[Part; 2]>>,
}

impl Part {
    fn batches(&self) -> u64 {
        self.last - self.first + 1
    }

    fn adjacent(&self, next: &Part, most: u64) -> bool {
        self.last + 1 == next.first && self.epoch == next.epoch && self.batches() + next.batches() <= most
    }
}

/// A root that is made, or that waits for L1.
struct Root {
    part: Part,
    since_ms: u64,
    words: Option<Arc<Vec<u64>>>,
}

/// A root that settles the batches up to `last` at once.
pub struct Ready<'a> {
    pub last: u64,
    pub told: &'a Told,
    pub words: &'a Arc<Vec<u64>>,
}

/// What a prover of [`Task::Fold`] is given: two proofs and what they say.
pub struct Halves<'a>(pub [(&'a Told, &'a Child); 2]);

pub struct Roots {
    pub pace: Pace,
    /// Batches that settle at once, at most. With one, each settles alone.
    most: u64,
    /// Batches that one ordinary proof settles where they are not here. With more than one nothing is joined for being late: such a proof is sooner made than one that is folded, and settles no fewer.
    pub direct: u64,
    batches: BTreeMap<u64, Batch>,
    /// By the number of the first of each; no two have a batch in common.
    parts: BTreeMap<u64, Part>,
    /// In order. Of the last alone the proof may still be to be made: so what comes meanwhile is folded, and is under the next.
    roots: Vec<Root>,
    /// Where the settlement that has to go some way ends, and nothing is folded across: the number after its last batch ([`Self::reach`]).
    goal: Option<u64>,
    /// Until when each batch settles alone, because nobody made the last root ([`Roots::miss`]).
    rests_until_ms: u64,
    /// The shortest lease of a prover.
    least_lease_ms: u64,
    /// The last root that nobody made, until somebody is told.
    pub missed: Option<Missed>,
}

/// A root that nobody made in `lost_ms`: its batches, and those that were joined after them, settle alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Missed {
    pub first: u64,
    pub last: u64,
    pub lost_ms: u64,
}

/// For how many times as long as was lost with a root that nobody made none is begun: so roots that cannot be made hold up L1 for a tenth of the time, and no more.
const REST: u64 = 10;
/// The longest that a root is thought to take after some that nobody made.
const SLOWEST_ROOT_MS: u64 = 150_000;

/// Where L1 is.
#[derive(Clone, Copy, Debug)]
pub struct L1 {
    /// The batch it waits for, past those of a settlement that is on its way.
    pub next: u64,
    /// Until it can begin with that one.
    pub busy_ms: u64,
}

impl Roots {
    /// Batch limit observed by the idle policy.
    pub fn most(&self) -> u64 {
        self.most
    }

    pub fn new(most: usize, least_lease_ms: u64) -> Self {
        Roots { pace: Pace::default(), most: most as u64, direct: 1, batches: BTreeMap::new(), parts: BTreeMap::new(), roots: vec![], goal: None, rests_until_ms: 0, least_lease_ms, missed: None }
    }

    /// How long a root may be to be made. The first prover that has it may be gone. Then its lease runs out, whoever is free next has a proof to finish first, and is given as long a lease. With less, one prover that is
    /// gone would have all that is joined settle alone while another is at the root.
    fn patience(&self, t: &Task) -> u64 {
        2 * self.pace.lease(t, self.least_lease_ms) + self.pace.fold().max(self.pace.root())
    }

    /// The batch `seq`, of the committee's epoch `epoch`, is to be settled. `told` is what its proof says, and `inside` whether that has taken in what a ledger inside did.
    pub fn add(&mut self, seq: u64, epoch: u64, told: Told, inside: bool) {
        self.batches.entry(seq).or_insert(Batch { told, epoch, inside, venues: false, how: How::Open });
    }

    /// A fold's child key is for a step with all its claims. It cannot consume
    /// the four fixed checkers. Keep a direct proof even when work backs up.
    pub fn add_venues(&mut self, seq: u64, epoch: u64, told: Told) {
        self.batches.entry(seq).or_insert(Batch { told, epoch, inside: false, venues: true, how: How::Alone });
    }

    /// L1 has settled the batches before `next`. What was folded of them and of others is taken apart.
    pub fn settled(&mut self, next: u64) {
        self.batches = self.batches.split_off(&next);
        while let Some(p) = self.parts.first_entry().filter(|p| *p.key() < next).map(|p| p.remove()) {
            self.apart(p, |n| n >= next);
        }
        self.roots.retain(|r| r.part.first >= next);
    }

    /// Whoever else has a proof for the batches of a root that is to be made here settles them: `others` says it of the first and the last. What was folded for it is kept, for they may not.
    pub fn yields(&mut self, others: impl Fn(u64, u64) -> bool) {
        for r in self.roots.extract_if(.., |r| r.words.is_none() && others(r.part.first, r.part.last)) {
            self.parts.insert(r.part.first, r.part);
        }
    }

    /// Put back those of the proofs under `p` whose batches are all to be kept.
    fn apart(&mut self, p: Part, keep: impl Fn(u64) -> bool + Copy) {
        if (p.first..=p.last).all(keep) {
            self.parts.insert(p.first, p);
        } else if let Some(of) = &p.of {
            of.iter().for_each(|x| self.apart(x.clone(), keep));
        }
    }

    fn part_with(&self, seq: u64) -> Option<&Part> {
        self.parts.range(..=seq).next_back().map(|p| p.1).filter(|p| p.last >= seq)
    }

    /// Whether the batch `seq` is under a root.
    fn is_under(&self, seq: u64) -> bool {
        self.roots.iter().any(|r| (r.part.first..=r.part.last).contains(&seq))
    }

    /// Prove the batch `seq` alone after all, if that is a way for it.
    fn leave(&mut self, seq: u64) {
        if let Some(b) = self.batches.get_mut(&seq) {
            if b.inside {
                return;
            }
            b.how = How::Alone;
        }
        if let Some(first) = self.part_with(seq).map(|p| p.first)
            && let Some(p) = self.parts.remove(&first)
        {
            self.apart(p, |n| n != seq);
        }
    }

    /// Decide what is still open at `now`, when `provers` ask for work and have `ahead_ms` of it before them, and say what is to be proved, the first of it first. `alone`: whether there is the proof
    /// by which a batch settles alone; `busy`: what provers have in hand; `takes`: the least batch that a settlement which L1 has in so many milliseconds goes up to, if L1 is to take it.
    pub fn plan(&mut self, now_ms: u64, l1: L1, provers: u64, ahead_ms: u64, busy: &[Task], alone: impl Fn(u64) -> bool, takes: impl Fn(u64) -> u64) -> Vec<Task> {
        let making = self.making().map(|r| Missed { first: r.part.first, last: r.part.last, lost_ms: now_ms.saturating_sub(r.since_ms) });
        // Falling back to single batches would throw away the folds that L1 still
        // requires. If even this root is too short, reach reuses them in a longer one.
        if let Some(m) = making.filter(|m| m.lost_ms > self.patience(&Task::Root { first: m.first, last: m.last }))
            && (m.first != l1.next || takes(l1.busy_ms + self.pace.settles) <= m.first)
        {
            self.miss(now_ms, m);
        }
        let far = if self.most > 1 { self.reach(l1, alone(l1.next), takes) } else { l1.next };
        let folds = self.most > 1 && self.direct == 1 && now_ms >= self.rests_until_ms;
        let (pace, provers) = (self.pace, provers.max(1));
        let (mut at, mut seq, mut tasks) = (l1.busy_ms, l1.next, vec![]);
        // When L1 comes to the first of the joined that are in no root.
        let mut front = None;
        let mut joined = false;
        let end = self.batches.last_key_value().map_or(l1.next, |b| b.0 + 1);
        while seq < end {
            if let Some(r) = self.roots.iter().find(|r| r.part.first == seq) {
                let left = if r.words.is_some() { 0 } else { pace.root().saturating_sub(now_ms.saturating_sub(r.since_ms)) };
                (at, seq, joined) = (at.max(left) + pace.settles, r.part.last + 1, false);
                continue;
            }
            // Another producer's, which sees to it, or one of several that settle at once.
            let Some(b) = self.batches.get_mut(&seq) else {
                (at, seq, joined) = (at + pace.settles / self.direct, seq + 1, false);
                continue;
            };
            if b.how == How::Open {
                b.how = if b.inside || folds && (joined || at > ahead_ms / provers + pace.together()) { How::Joined } else { How::Alone };
            }
            if b.how == How::Joined {
                if !joined {
                    front = front.or(Some((seq, at)));
                    at = at.max(pace.root()) + pace.settles;
                }
                joined = true;
            } else {
                (at, joined) = (at + pace.settles, false);
            }
            seq += 1;
        }

        if let Some((first, at)) = front.filter(|_| self.making().is_none()) {
            self.begin(now_ms, first, at, busy, far);
        }
        if let Some(r) = self.making() {
            tasks.push(Task::Root { first: r.part.first, last: r.part.last });
        }
        for seq in l1.next..end {
            match self.batches.get(&seq).map_or(How::Open, |b| b.how) {
                How::Alone if !alone(seq) => tasks.push(Task::Alone(seq)),
                How::Joined if self.part_with(seq).is_none() && !self.is_under(seq) => tasks.push(Task::Child(seq)),
                _ => {}
            }
        }
        tasks.extend(self.folds());
        tasks
    }

    /// How far the settlement from the batch L1 waits for has to go, at least; that batch itself when it may settle alone. What does not go so far is given up, and what is before that is joined.
    fn reach(&mut self, l1: L1, alone: bool, takes: impl Fn(u64) -> u64) -> u64 {
        let (next, pace) = (l1.next, self.pace);
        let lands = l1.busy_ms + pace.settles;
        if let Some(i) = self.roots.iter().position(|r| r.part.first == next) {
            if self.roots[i].part.last >= takes(lands) {
                self.goal = None;
                return next;
            }
            let p = self.roots.remove(i).part;
            self.parts.insert(p.first, p);
        } else if takes(lands + if alone { 0 } else { pace.of(&Task::Alone(next)) }) <= next {
            self.goal = None;
            return next;
        }
        // By the time that a root is there L1 asks for more, and for more yet while something is still to be folded.
        let bound = self.batches.range(next..).find(|(_, b)| b.venues).map_or(u64::MAX, |(&n, _)| n);
        if bound == next {
            self.goal = None;
            return next;
        }
        let far = takes(lands + pace.root()).max(next).min(bound - 1);
        let joined = takes(lands + 3 * pace.root()).max(far).min(bound - 1);
        self.batches.range_mut(next..=joined).for_each(|b| b.1.how = How::Joined);
        if self.goal.is_none_or(|e| e <= far) {
            self.goal = self.end(next, far, joined);
        }
        // What is folded across the end, or was folded for a span that began or ended elsewhere, is taken apart until the rest of the tree is made of it.
        if let Some(e) = self.goal {
            // L1 can refuse the preceding settlement after we have begun a later root.
            // Put its part back if the new settlement has to fold those batches in too.
            for r in self.roots.extract_if(.., |r| next < r.part.first && r.part.first < e) {
                self.parts.insert(r.part.first, r.part);
            }
            while let Some(p) = self.parts.range(next..e).map(|p| p.1).find(|p| p.of.is_some() && !is_node(next, e, p.first, p.last + 1)) {
                let (at, of) = (p.first, p.of.clone());
                self.parts.remove(&at);
                of.iter().flat_map(|of| of.iter()).for_each(|x| drop(self.parts.insert(x.first, x.clone())));
            }
        }
        far
    }

    /// Where a settlement from the batch `next` to `far` or farther ends: after `joined` and after what that is folded with, if one settlement has room for as much, and otherwise as far as it has. `None` when it has
    /// no room for what it must have.
    fn end(&self, next: u64, far: u64, joined: u64) -> Option<u64> {
        let wanted = self.part_with(joined).map_or(joined, |p| p.last) + 1;
        let first = self.batches.get(&next)?;
        let (mut told, mut e) = (first.told.plan(), next + 1);
        while e < wanted.min(next + self.most)
            && let Some(b) = self.batches.get(&e).filter(|b| b.epoch == first.epoch)
            && let Some(both) = told.then(&b.told)
        {
            (told, e) = (both, e + 1);
        }
        Some(e).filter(|e| *e > far)
    }

    /// Nobody made the root `m`. It may be that nobody can: that no prover has the memory, or that the two proofs do not fit. Whatever it is, L1 waits for that batch, so
    /// what is joined and under no other root settles alone, and so does what comes for a while. The next root is given longer, in case they are slow here.
    fn miss(&mut self, now_ms: u64, m: Missed) {
        self.give_up(m.first);
        let left: Vec<u64> = self.batches.iter().filter(|(n, b)| b.how == How::Joined && !self.is_under(**n)).map(|b| *b.0).collect();
        left.into_iter().for_each(|n| self.leave(n));
        self.pace.proofs[4] = (2 * self.pace.root()).min(SLOWEST_ROOT_MS.max(self.pace.root()));
        self.rests_until_ms = now_ms + REST * m.lost_ms;
        self.missed = Some(m);
    }

    fn making(&self) -> Option<&Root> {
        self.roots.iter().find(|r| r.words.is_none())
    }

    /// Begin the root at the batch `first`, if it is time: L1 comes to that in `at` milliseconds. Or give that batch up to be proved alone, when L1 would wait and nothing is there.
    /// `far`: how far this settlement has to go, and then there is no other way.
    fn begin(&mut self, now_ms: u64, first: u64, at: u64, busy: &[Task], far: u64) {
        let pace = self.pace;
        if at > pace.root() {
            return;
        }
        let inside = |p: &Part| self.batches.range(p.first..=p.last).any(|b| b.1.inside);
        // They are through sooner together than one after another, or have no other way.
        if let Some(p) = self.parts.get(&first)
            && p.last >= far
            && (inside(p) || far > first || p.batches() > 1 && p.batches() * pace.settles >= pace.root() - at)
        {
            let part = p.clone();
            self.parts.remove(&first);
            self.roots.push(Root { part, since_ms: now_ms, words: None });
            return;
        }
        // Whoever folds it with the next has it soon.
        let folded = busy.iter().any(|t| matches!(t, Task::Fold { first: f, .. } if *f == first) && self.says(t).is_some());
        if at <= pace.of(&Task::Alone(first)) && !folded && far <= first {
            self.leave(first);
        }
    }

    /// The first of the joined batches that lie before `seq` without a gap, in one epoch and under no root: where the settlement that has `seq` begins, as far as is known.
    fn begins(&self, mut seq: u64, prior: Option<(u64, u64)>) -> u64 {
        let epoch = self.batches.get(&seq).map(|b| b.epoch);
        while let Some(n) = seq.checked_sub(1)
            && self.batches.get(&n).is_some_and(|b| b.how == How::Joined && Some(b.epoch) == epoch)
            && !self.is_under(n)
        {
            if let Some((at, start)) = prior && at == n {
                return start;
            }
            seq = n;
        }
        seq
    }

    /// The last joined batch reached and the exclusive bound on this span. The bound may still be [`OPEN`] beyond the last joined batch.
    fn ends(&self, mut seq: u64) -> (u64, u64) {
        let epoch = self.batches.get(&seq).map(|b| b.epoch);
        let tip = self.batches.last_key_value().map_or(seq, |(&k, _)| k);
        while let Some(next) = seq.checked_add(1) {
            let Some(b) = self.batches.get(&next) else {
                return (seq, if next < tip { next } else { OPEN });
            };
            if self.is_under(next) || Some(b.epoch) != epoch || b.how == How::Alone {
                return (seq, next);
            }
            if b.how == How::Open {
                return (seq, OPEN);
            }
            seq = next;
        }
        (seq, OPEN)
    }

    fn span_bounds(&self, a: u64, start: u64, end: u64) -> (u64, u64) {
        match self.goal {
            Some(e) if a < e => (start, e.min(end)),
            Some(e) => (start.max(e), end),
            None => (start, end),
        }
    }

    /// The folds that can be made at once, the smallest first, and before the others those that a settlement with a goal is made of: those of the tree of what settles together, wherever that will end. No two of them have a batch in common, and none is ever in another's way, so it does not
    /// matter to what provers have in hand which of them others take.
    fn folds(&self) -> Vec<Task> {
        let mut prior = None;
        let mut suffix = None;
        let mut all: Vec<Task> = self
            .parts
            .values()
            .zip(self.parts.values().skip(1))
            .filter(|(p, q)| {
                let (a, mid, b) = (p.first, q.first, q.last + 1);
                let start = self.begins(a, prior);
                prior = Some((a, start));
                // Parts are disjoint and in order. Reuse a walk only through the last joined
                // batch it saw, even when an undecided batch left the bound open.
                let end = match suffix {
                    Some((through, end)) if q.last <= through => end,
                    _ => {
                        let span = self.ends(q.last);
                        suffix = Some(span);
                        span.1
                    }
                };
                let (lo, hi) = self.span_bounds(a, start, end);
                is_node(lo, hi, a, b) && split(a, b) == mid && p.adjacent(q, self.most) && p.told.plan().then(&q.told).is_some()
            })
            .map(|(p, q)| Task::Fold { first: p.first, mid: q.first, last: q.last })
            .collect();
        // L1 waits for what has to end at the goal, and for nothing after it.
        all.sort_by_key(|t| (self.goal.is_some_and(|e| t.first() >= e), t.last() - t.first(), t.first()));
        all
    }

    /// What the proof of `t` has to say, where that is a child's or a fold's or a root's that this node still wants.
    pub fn says(&self, t: &Task) -> Option<Told> {
        match *t {
            Task::Child(n) => self.batches.get(&n).filter(|b| b.how == How::Joined && self.part_with(n).is_none() && !self.is_under(n)).map(|b| b.told.clone()),
            Task::Fold { first, mid, .. } => {
                self.halves(t)?;
                let (a, b) = (&self.parts[&first], &self.parts[&mid]);
                if !a.adjacent(b, self.most) {
                    return None;
                }
                a.told.then(&b.told)
            }
            Task::Root { .. } => self.whole(t).map(|(told, _)| told.clone()),
            Task::Committee(_) | Task::Alone(_) | Task::Span { .. } => None,
        }
    }

    pub fn halves(&self, t: &Task) -> Option<Halves<'_>> {
        let Task::Fold { first, mid, last } = *t else { return None };
        if first >= mid || mid > last || last >= OPEN {
            return None;
        }
        let [a, b] = [self.parts.get(&first)?, self.parts.get(&mid)?];
        let of = |p: &'_ Part| -> (u64, u64) { (p.first, p.last) };
        if (of(a), of(b)) != ((first, mid - 1), (mid, last)) {
            return None;
        }
        let start = self.begins(first, None);
        let (lo, hi) = self.span_bounds(first, start, self.ends(last).1);
        (is_node(lo, hi, first, last + 1) && split(first, last + 1) == mid)
            .then_some(Halves([(&a.told, &a.child), (&b.told, &b.child)]))
    }

    /// What a prover of [`Task::Root`] is given: the proof under it and what that says.
    pub fn whole(&self, t: &Task) -> Option<(&Told, &Child)> {
        let Task::Root { first, last } = *t else { return None };
        self.making().filter(|r| (r.part.first, r.part.last) == (first, last)).map(|r| (&r.part.told, &*r.part.child))
    }

    /// Take the proof of `t`, a child's or a fold's, which was checked and says what [`Self::says`] says.
    pub fn take(&mut self, t: &Task, child: Child) {
        let (Some(told), Some(epoch)) = (self.says(t), self.batches.get(&t.first()).map(|b| b.epoch)) else { return };
        let of = match *t {
            Task::Fold { first, mid, .. } => {
                let (Some(a), Some(b)) = (self.parts.remove(&first), self.parts.remove(&mid)) else { return };
                Some(Arc::new([a, b]))
            }
            _ => None,
        };
        self.parts.insert(t.first(), Part { first: t.first(), last: t.last(), epoch, told, child: Arc::new(child), of });
    }

    /// Take the words of the root `t`, which L1 would settle by.
    pub fn take_root(&mut self, t: &Task, words: Vec<u64>) {
        if self.says(t).is_some()
            && let Some(r) = self.roots.last_mut()
        {
            r.words = Some(Arc::new(words));
        }
    }

    /// The root that settles from the batch `next` on, if it is made.
    pub fn ready(&self, next: u64) -> Option<Ready<'_>> {
        let r = self.roots.iter().find(|r| r.part.first == next)?;
        Some(Ready { last: r.part.last, told: &r.part.told, words: r.words.as_ref()? })
    }

    /// The root over the batches `first` to `last` that is still to be made.
    pub fn wants_root(&self, first: u64, last: u64) -> Option<Task> {
        Some(Task::Root { first, last }).filter(|t| self.whole(t).is_some())
    }

    /// L1 does not take the root at the batch `first`: what is under it settles one by one.
    pub fn give_up(&mut self, first: u64) {
        let Some(i) = self.roots.iter().position(|r| r.part.first == first) else { return };
        let p = self.roots.remove(i).part;
        let (first, last) = (p.first, p.last);
        self.parts.insert(first, p);
        // One with a ledger inside is tried again, by a root of its own.
        (first..=last).for_each(|n| self.leave(n));
    }

    /// Whether nothing is joined with the batch `seq`, whose proof is still to be made, so that it may settle by its closing with no root.
    pub fn by_itself(&self, seq: u64) -> bool {
        let joined = |n: u64| self.batches.get(&n).is_some_and(|b| b.how == How::Joined);
        joined(seq) && self.goal.is_none() && self.says(&Task::Child(seq)).is_some() && !seq.checked_sub(1).is_some_and(joined) && !joined(seq + 1)
    }

    /// Whether the closing of the batch `seq`, made while it was [by itself](Self::by_itself), may still settle it. A batch joined after it meanwhile takes nothing from that: they can be folded
    /// only when this one's child is here, and it is not.
    pub fn takes_closing(&self, seq: u64) -> bool {
        self.goal.is_none() && self.says(&Task::Child(seq)).is_some()
    }

    /// The batch `seq` has a proof for L1 of its own: nothing is folded with it, and there is no root over it.
    pub fn closed(&mut self, seq: u64) {
        if let Some(b) = self.batches.get_mut(&seq) {
            b.how = How::Alone;
        }
    }

    /// Let go of the batches that need no root any more: those that `keeps` does not name, in which no ledger inside settled, and of which nothing is folded with another.
    pub fn free(&mut self, keeps: impl Fn(u64) -> bool) {
        let folded = |n: u64| self.is_under(n) || self.part_with(n).is_some_and(|p| p.batches() > 1);
        let out: Vec<u64> = self.batches.iter().filter(|(n, b)| !b.inside && !keeps(**n) && !folded(**n)).map(|b| *b.0).collect();
        for n in out {
            self.batches.remove(&n);
            self.parts.remove(&n);
        }
    }

    pub fn has(&self, seq: u64) -> bool {
        self.batches.contains_key(&seq)
    }

    /// Whether the batch `seq` settles alone, as far as is decided. One that does not may have the proof for it all the same, and L1 would not take it.
    pub fn is_alone(&self, seq: u64) -> bool {
        self.batches.get(&seq).is_none_or(|b| b.how != How::Joined)
    }

    /// For the status: how many batches are joined, how many of those are proved, in how many proofs, and which batches the last root has, and whether that is made.
    pub fn told(&self) -> (usize, u64, usize, Option<(u64, u64, bool)>) {
        let joined = self.batches.values().filter(|b| b.how == How::Joined).count();
        (joined, self.parts.values().map(Part::batches).sum(), self.parts.len(), self.roots.last().map(|r| (r.part.first, r.part.last, r.words.is_some())))
    }
}

#[cfg(test)]
#[path = "roots_tests.rs"]
mod tests;

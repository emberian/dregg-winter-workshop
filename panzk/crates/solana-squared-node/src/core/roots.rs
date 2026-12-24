// SPDX-License-Identifier: AGPL-3.0-or-later
//! Which batches settle alone, and which together by one proof of their proofs (`panzk_zkvm::solana_squared::step::fold`).
//!
//! L1 takes settlements one after another, and each costs the same whatever it settles. While it keeps up, a batch settles by itself: its proof is made at once and nothing is sooner. When more batches
//! come than L1 takes, those that would wait are *joined*. Each is proved as it comes, a prover folds two proofs that lie beside each other into one whenever there are two, and a *root* over the
//! first two that are left when L1 comes to them settles all that is under them.
//!
//! **The rule** ([`Roots::plan`]) has no setting. This node measures how long a settlement takes, and each kind of proof, and asks of a batch which way settles it sooner:
//! * alone, L1 comes to it after everything before it;
//! * together, it waits for its own proof, a fold and a root. One whose neighbour before it is joined, and in no root yet, comes with that one.
//!
//! A root is begun when L1 will need it by the time it is made, so that it has as much under it as could be folded until then. If L1 is about to wait for a batch that nothing is ready for, that one is
//! proved alone after all: a batch that is late, or a prover that is gone, holds up nobody else for longer than a proof.
//!
//! What has been folded keeps the proofs that it was made of until L1 has settled them. So a fold can be taken apart when its first batch settled by itself, and a root needs no more than two batches.
//!
//! Every proof is of what this node knows the batches to have done ([`Told`]), and was checked before it comes here. Nothing here is on the disk: after a restart the batches that L1 waits for are proved
//! again.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use panzk_zkvm::solana_squared::step::fold::{Child, Told};

/// What a prover is given to do.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Task {
    /// The proof of a batch that the committee checks before it signs.
    Committee(u64),
    /// The proof by which L1 settles a batch alone.
    Alone(u64),
    /// The proof of a batch that is folded.
    Child(u64),
    /// One proof of the batches `first` to `mid - 1` and of `mid` to `last`, whose proofs there are.
    Fold { first: u64, mid: u64, last: u64 },
    /// The same as a proof that L1 checks.
    Root { first: u64, mid: u64, last: u64 },
}

impl Task {
    pub fn first(&self) -> u64 {
        match *self {
            Task::Committee(n) | Task::Alone(n) | Task::Child(n) => n,
            Task::Fold { first, .. } | Task::Root { first, .. } => first,
        }
    }

    pub fn last(&self) -> u64 {
        match *self {
            Task::Committee(n) | Task::Alone(n) | Task::Child(n) => n,
            Task::Fold { last, .. } | Task::Root { last, .. } => last,
        }
    }

    fn kind(&self) -> usize {
        match self {
            Task::Committee(_) => 0,
            Task::Alone(_) => 1,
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
    /// From when a settlement is sent until L1 has it.
    pub settles: u64,
}

impl Default for Pace {
    fn default() -> Self {
        Pace { proofs: [2_500, 2_000, 3_000, 16_000, 28_000], settles: 2_000 }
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
    }

    pub fn settled(&mut self, ms: u64) {
        nearer(&mut self.settles, ms);
    }

    fn root(&self) -> u64 {
        self.proofs[4]
    }

    /// From a batch's tape to a root over it and another two.
    fn together(&self) -> u64 {
        self.proofs[2] + self.proofs[3] + self.proofs[4]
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

    /// What it and `next` did, if one proof and one settlement of `most` batches can have both.
    fn with(&self, next: &Part, most: u64) -> Option<Told> {
        if self.last + 1 != next.first || self.epoch != next.epoch || self.batches() + next.batches() > most {
            return None;
        }
        self.told.then(&next.told)
    }
}

/// A root that is made, or that waits for L1.
struct Root {
    first: u64,
    last: u64,
    parts: [Part; 2],
    told: Told,
    since_ms: u64,
    words: Option<Arc<Vec<u64>>>,
}

/// A root that settles the batches up to `last` at once.
pub struct Ready<'a> {
    pub last: u64,
    pub told: &'a Told,
    pub words: &'a Arc<Vec<u64>>,
}

/// What a prover of [`Task::Fold`] or [`Task::Root`] is given: two proofs and what they say.
pub struct Halves<'a>(pub [(&'a Told, &'a Child); 2]);

pub struct Roots {
    pub pace: Pace,
    /// Batches that settle at once, at most. With one, each settles alone.
    most: u64,
    batches: BTreeMap<u64, Batch>,
    /// By the number of the first of each; no two have a batch in common.
    parts: BTreeMap<u64, Part>,
    /// In order. Of the last alone the proof may still be to be made: so what comes meanwhile is folded, and is under the next.
    roots: Vec<Root>,
    /// Until when each batch settles alone, because nobody made the last root ([`Roots::missed`]).
    rests_until_ms: u64,
}

/// How many times as long as a root takes here one may be to be made. The first prover that has it may be gone, and then its lease is twice as long as that.
const PATIENCE: u64 = 4;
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
    pub fn new(most: usize) -> Self {
        Roots { pace: Pace::default(), most: most as u64, batches: BTreeMap::new(), parts: BTreeMap::new(), roots: vec![], rests_until_ms: 0 }
    }

    /// The batch `seq`, of the committee's epoch `epoch`, is to be settled.
    pub fn add(&mut self, seq: u64, epoch: u64, told: Told) {
        self.batches.entry(seq).or_insert(Batch { told, epoch, how: How::Open });
    }

    /// L1 has settled the batches before `next`. What was folded of them and of others is taken apart.
    pub fn settled(&mut self, next: u64) {
        self.batches = self.batches.split_off(&next);
        while let Some(p) = self.parts.first_entry().filter(|p| *p.key() < next).map(|p| p.remove()) {
            self.apart(p, |n| n >= next);
        }
        self.roots.retain(|r| r.first >= next);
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
        self.roots.iter().any(|r| (r.first..=r.last).contains(&seq))
    }

    /// Prove the batch `seq` alone after all.
    fn leave(&mut self, seq: u64) {
        if let Some(b) = self.batches.get_mut(&seq) {
            b.how = How::Alone;
        }
        if let Some(first) = self.part_with(seq).map(|p| p.first)
            && let Some(p) = self.parts.remove(&first)
        {
            self.apart(p, |n| n != seq);
        }
    }

    /// Decide what is still open at `now`, when `provers` ask for work and have `ahead_ms` of it before them, and say what is to be proved, the first of it first. `alone`: whether there is the proof
    /// by which a batch settles alone; `busy`: what provers have in hand.
    pub fn plan(&mut self, now_ms: u64, l1: L1, provers: u64, ahead_ms: u64, busy: &[Task], alone: impl Fn(u64) -> bool) -> Vec<Task> {
        if let Some((first, lost)) = self.making().map(|r| (r.first, now_ms.saturating_sub(r.since_ms))).filter(|r| r.1 > PATIENCE * self.pace.root()) {
            self.missed(now_ms, first, lost);
        }
        let folds = self.most > 1 && now_ms >= self.rests_until_ms;
        let (pace, provers) = (self.pace, provers.max(1));
        let (mut at, mut seq, mut tasks) = (l1.busy_ms, l1.next, vec![]);
        // When L1 comes to the first of the joined that are in no root.
        let mut front = None;
        let mut joined = false;
        let end = self.batches.last_key_value().map_or(l1.next, |b| b.0 + 1);
        while seq < end {
            if let Some(r) = self.roots.iter().find(|r| r.first == seq) {
                let left = if r.words.is_some() { 0 } else { pace.root().saturating_sub(now_ms.saturating_sub(r.since_ms)) };
                (at, seq, joined) = (at.max(left) + pace.settles, r.last + 1, false);
                continue;
            }
            // Another producer's, which sees to it.
            let Some(b) = self.batches.get_mut(&seq) else {
                (at, seq, joined) = (at + pace.settles, seq + 1, false);
                continue;
            };
            if b.how == How::Open {
                b.how = if folds && (joined || at > ahead_ms / provers + pace.together()) { How::Joined } else { How::Alone };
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
            self.begin(now_ms, first, at);
        }
        if let Some(r) = self.making() {
            tasks.push(Task::Root { first: r.first, mid: r.parts[1].first, last: r.last });
        }
        for seq in l1.next..end {
            match self.batches.get(&seq).map_or(How::Open, |b| b.how) {
                How::Alone if !alone(seq) => tasks.push(Task::Alone(seq)),
                How::Joined if self.part_with(seq).is_none() && !self.is_under(seq) => tasks.push(Task::Child(seq)),
                _ => {}
            }
        }
        tasks.extend(self.folds(busy));
        tasks
    }

    /// Nobody made the root at the batch `first` in `lost` milliseconds. It may be that nobody can: that no prover has the memory, or that the two proofs do not fit. Whatever it is, L1 waits for that batch, so
    /// what is joined and under no other root settles alone, and so does what comes for a while. The next root is given longer, in case they are slow here.
    fn missed(&mut self, now_ms: u64, first: u64, lost: u64) {
        self.give_up(first);
        let left: Vec<u64> = self.batches.iter().filter(|(n, b)| b.how == How::Joined && !self.is_under(**n)).map(|b| *b.0).collect();
        left.into_iter().for_each(|n| self.leave(n));
        self.pace.proofs[4] = (2 * self.pace.root()).min(SLOWEST_ROOT_MS.max(self.pace.root()));
        self.rests_until_ms = now_ms + REST * lost;
    }

    fn making(&self) -> Option<&Root> {
        self.roots.iter().find(|r| r.words.is_none())
    }

    /// Begin the root at the batch `first`, if it is time: L1 comes to that in `at` milliseconds. Or give that batch up to be proved alone, when L1 would wait and nothing is there.
    fn begin(&mut self, now_ms: u64, first: u64, at: u64) {
        let pace = self.pace;
        if at > pace.root() {
            return;
        }
        let two = || -> Option<[Part; 2]> {
            let a = self.parts.get(&first)?;
            // Where the next is not there, or is too much beside this one, what this one is made of will do.
            let b = self.parts.get(&(a.last + 1)).filter(|b| a.with(b, self.most).is_some());
            b.map(|b| [a.clone(), b.clone()]).or_else(|| a.of.as_ref().map(|of| (**of).clone()))
        };
        if let Some(parts) = two()
            && let Some(told) = parts[0].with(&parts[1], self.most)
        {
            let (last, wait) = (parts[1].last, pace.root() - at);
            // They are through sooner together than one after another.
            if (last - first + 1) * pace.settles >= wait {
                parts.iter().for_each(|p| drop(self.parts.remove(&p.first)));
                self.roots.push(Root { first, last, parts, told, since_ms: now_ms, words: None });
                return;
            }
        }
        if at <= pace.of(&Task::Alone(first)) {
            self.leave(first);
        }
    }

    /// The folds that can be made at once, of neighbours that are the least together: so that a late batch keeps back nothing but itself, and provers work beside each other.
    /// Those that provers have in hand stay as they are.
    fn folds(&self, busy: &[Task]) -> Vec<Task> {
        let mut all: Vec<Task> = busy.iter().filter(|t| matches!(t, Task::Fold { .. }) && self.says(t).is_some()).copied().collect();
        let at_hand = |p: &Part| all.iter().any(|t| (t.first()..=t.last()).contains(&p.first));
        let l: Vec<&Part> = self.parts.values().filter(|p| !at_hand(p)).collect();
        let mut pairs: Vec<(u64, usize)> = l
            .windows(2)
            .enumerate()
            // Half of what a settlement takes, so that a root has room for two.
            .filter(|(_, p)| p[0].batches() + p[1].batches() <= self.most / 2 && p[0].with(p[1], self.most).is_some())
            // Two alone are what a root takes as they are.
            .filter(|(i, _)| i.checked_sub(1).is_some_and(|b| l[b].last + 1 == l[*i].first) || l.get(i + 2).is_some_and(|n| l[i + 1].last + 1 == n.first))
            .map(|(i, p)| (p[0].batches() + p[1].batches(), i))
            .collect();
        pairs.sort_unstable();
        let mut taken = BTreeSet::new();
        pairs.retain(|(_, i)| !taken.contains(i) && !taken.contains(&(i + 1)) && taken.insert(*i) && taken.insert(i + 1));
        all.extend(pairs.into_iter().map(|(_, i)| Task::Fold { first: l[i].first, mid: l[i + 1].first, last: l[i + 1].last }));
        all
    }

    /// What the proof of `t` has to say, where that is a child's or a fold's or a root's that this node still wants.
    pub fn says(&self, t: &Task) -> Option<Told> {
        match *t {
            Task::Child(n) => self.batches.get(&n).filter(|b| b.how == How::Joined && self.part_with(n).is_none() && !self.is_under(n)).map(|b| b.told.clone()),
            Task::Fold { first, mid, .. } => self.halves(t).and_then(|_| self.parts[&first].with(&self.parts[&mid], self.most)),
            Task::Root { .. } => self.halves(t).and(self.making()).map(|r| r.told.clone()),
            Task::Committee(_) | Task::Alone(_) => None,
        }
    }

    pub fn halves(&self, t: &Task) -> Option<Halves<'_>> {
        let of = |p: &'_ Part| -> (u64, u64) { (p.first, p.last) };
        let [a, b] = match *t {
            Task::Fold { first, mid, .. } => [self.parts.get(&first)?, self.parts.get(&mid)?],
            Task::Root { .. } => self.making()?.parts.each_ref(),
            _ => return None,
        };
        let (Task::Fold { first, mid, last } | Task::Root { first, mid, last }) = *t else { return None };
        ((of(a), of(b)) == ((first, mid - 1), (mid, last))).then_some(Halves([(&a.told, &a.child), (&b.told, &b.child)]))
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
        let r = self.roots.iter().find(|r| r.first == next)?;
        Some(Ready { last: r.last, told: &r.told, words: r.words.as_ref()? })
    }

    /// The root over the batches `first` to `last` that is still to be made.
    pub fn wants_root(&self, first: u64, last: u64) -> Option<Task> {
        self.making().filter(|r| (r.first, r.last) == (first, last)).map(|r| Task::Root { first, mid: r.parts[1].first, last })
    }

    /// L1 does not take the root at the batch `first`: what is under it settles one by one.
    pub fn give_up(&mut self, first: u64) {
        let Some(i) = self.roots.iter().position(|r| r.first == first) else { return };
        let r = self.roots.remove(i);
        (r.first..=r.last).for_each(|n| self.leave(n));
    }

    pub fn has(&self, seq: u64) -> bool {
        self.batches.contains_key(&seq)
    }

    /// Whether the batch `seq` settles alone, as far as is decided.
    pub fn is_alone(&self, seq: u64) -> bool {
        self.batches.get(&seq).is_none_or(|b| b.how != How::Joined)
    }

    /// For the status: how many batches are joined, how many of those are proved, in how many proofs, and which batches the last root has, and whether that is made.
    pub fn told(&self) -> (usize, u64, usize, Option<(u64, u64, bool)>) {
        let joined = self.batches.values().filter(|b| b.how == How::Joined).count();
        (joined, self.parts.values().map(Part::batches).sum(), self.parts.len(), self.roots.last().map(|r| (r.first, r.last, r.words.is_some())))
    }
}

#[cfg(test)]
#[path = "roots_tests.rs"]
mod tests;

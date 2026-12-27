// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches after one another that L1 settles by one proof of the ordinary kind, over all their tapes at once ([`Task::Span`]).
//!
//! The proof of a batch costs the same whatever is in it, for its room is as large, and so does its settlement but for the claims that L1 is shown. A room has ticks for more batches than one
//! ([`capacity`]), and most batches fill little of it. So where batches wait, as many go into one proof as it has room for: it takes no longer than the first of them alone would have, and L1 settles
//! them all at once. No folds and no roots are needed for that ([`Roots`]): those are for what one proof has no room for, a batch in which a ledger inside this one settled, and a queue entry of L1's that
//! is overdue and that a run from the first batch does not reach.
//!
//! **Nothing waits for company.** A run is chosen when its proof can begin, of what L1 would take at that moment, and a batch whose own proof is made or in hand goes by that one. The one exception is a run of
//! batches that do nothing on L1 ([`quiet`]), whose payments are good as soon as they are certified: it goes on until a batch comes that does, or its time is over.
//!
//! Everybody chooses the same run where many batches wait: the longest from the first that L1 waits for.
//!
//! The committee still checks each block. Only the job for L1 changes.

use super::{Common, L1ExecutionKind, LEAST_L1_SLOT_MS, Roots, Sequenced, Task, lease_ms, roots, standby_ms, wire};
use crate::core::{ROOMS, is_taken_in, mosaic, observer::RESCUE};
use crate::l1_shown::MOST_OF_CLAIMS;
use dsig_solana_wire::ledger_run::Crossing;
use dsig_solana_wire::samasika::{EPOCH_SLOTS, Tip};
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::evidence::Proof;
use panzk_zkvm::solana_squared::step::ProvingTape;
use std::collections::BTreeMap;

type Batches = BTreeMap<u64, Sequenced>;

#[derive(Default)]
pub(super) struct Idle {
    /// By the first batch of each: of the one that L1 waits for, and of the one after a settlement that is on its way.
    spans: BTreeMap<u64, Span>,
    /// L1 or the provers did not take this batch with others: it goes alone.
    fallback: Option<u64>,
    /// Up to this batch L1's queue asks for more than a run has room for, and [`Roots`] sees to it.
    overdue: Option<u64>,
    /// Whether the proof from the next batch on had better begin now, for L1 to have it when it is done with what is before. Until then more batches may come to go with it.
    is_time: bool,
    /// L1 does not take the first batch by itself: its queue asks for more, and a run reaches that.
    short: bool,
    /// Batches of a run, at the most.
    most: u64,
    /// The last run that was looked for: its first batch, how far it was to go, and how far there is room. A tape is run for that, and provers ask often.
    tried: Option<(u64, u64, Option<(u64, ProvingTape)>)>,
    place: (u32, u32),
}

pub(super) struct Span {
    pub first: u64,
    pub last: u64,
    pub due: u64,
    expires_ms: u64,
    pub tape: String,
    /// What all its batches took in and paid.
    pub flows: [Vec<Crossing>; 2],
    pub words: Option<Vec<u64>>,
}

// Walk around the producer list starting immediately after the maker.
// Whoever is first can take over after the existing twelve rounds. Leave
// the other standbys a separate turn, all within a second such interval.
fn backup_delay((i, n): (u32, u32), maker: u32, standby: u64) -> u64 {
    if n < 2 || maker >= n || i >= n || i == maker {
        return standby;
    }
    let rank = (u64::from(i) + u64::from(n) - u64::from(maker) - 1) % u64::from(n);
    standby + rank * (standby / u64::from(n - 1))
}

fn quiet(q: &Sequenced) -> bool {
    let a = &q.a;
    a.header.inbox == a.inbox && a.tape.deposits.is_empty() && a.tape.exits.is_empty()
        && a.tape.claims.is_empty() && a.proofs.is_empty()
}

// Absolute L1 slots. A restart, a change of producer and the next empty
// block must not restart this clock. Stop before even the lease runs out,
// without spending any of the wind period or the queue's key grace.
fn deadline(made: u64, settled: u64, lease: u64, window: u64, epoch_end: u64, queued: Option<u64>, reserve: u64) -> u64 {
    let age = RESCUE.min(lease / 2).min(window / 2);
    made.saturating_add(age)
        .min(settled.saturating_add(lease))
        .min(epoch_end)
        .min(queued.map_or(u64::MAX, |since| since.saturating_add(window)))
        .saturating_sub(reserve)
        .min(made.saturating_add(300))
}

// Return the first visible batch, or close at capacity or the time limit.
// Never let a hole or change of epoch become part of this proof.
fn close(first: u64, most: u64, due: bool, batches: impl Iterator<Item = (u64, u64, bool)>) -> Option<u64> {
    let mut epoch = None;
    let mut end = first;
    for (seq, e, empty) in batches {
        if seq != end || *epoch.get_or_insert(e) != e {
            return end.checked_sub(1);
        }
        if !empty || seq - first + 1 >= most {
            return Some(seq);
        }
        end += 1;
    }
    due.then(|| end - 1)
}

// An outage can separate two blocks of the same committee by more sub-windows
// than the later tip records. L1 must see the earlier block settle first.
fn visible_end(before: Tip, density: u32, first: u64, tips: impl Iterator<Item = (u64, Tip)>) -> u64 {
    tips.take_while(|(_, tip)| before.span(density, tip).is_some()).last().map_or(first, |(n, _)| n)
}

/// The last batch up to `last` that L1 can settle together with `first`.
fn limit(l: &crate::l1::L1VaultSnapshot, b: &Batches, first: u64, last: u64) -> u64 {
    if last <= first {
        return last;
    }
    let before = if first == l.seq { l.tip().ok() } else { first.checked_sub(1).and_then(|n| b.get(&n)).map(|q| q.a.header.tip) };
    let Some(before) = before else { return first };
    visible_end(before, l.density, first, b.range(first..=last).map(|(&n, q)| (n, q.a.header.tip)))
}

/// Whether L1 would take the batch `n` for certified.
fn settles(c: &Common, b: &Batches, n: u64) -> bool {
    b.get(&n).and_then(|q| q.cert.as_ref()).is_some_and(|x| c.warrant(n, x).is_some())
}

/// Batches that one direct proof takes at the most.
fn capacity(c: &Common, most: u64) -> u64 {
    let L1ExecutionKind::L1ZkProof { room, .. } = &c.manifest.execution;
    let name = if c.env.venues { "open" } else { crate::l1::room_name(room) };
    ROOMS.iter().find(|row| row.0 == name).map_or(1, |row| most.min(row.1.ticks as u64))
}

/// Whether L1 is shown proofs with it that it checks one after another, those of private notes.
fn is_heavy(q: &Sequenced) -> bool {
    q.a.proofs.iter().any(|p| !is_taken_in(p) && !matches!(p, Proof::Signed { .. } | Proof::Mosaic(_)))
}

/// The most of the batches after `first` that go with it. `heavy` says of each batch from `first` on that waits whether it is ([`is_heavy`]).
///
/// What L1 is shown for a heavy batch holds up all that are in its settlement. On a validator that took 3.6 s, and a settlement without 2.2 (medians of 1,529 settlements, 2026-12-27). So such a batch goes with those before
/// it only when that saves more time than it costs: the batches before it lose the time that it takes, and it and all that wait behind it are a settlement sooner.
fn company(most: u64, heavy: impl Iterator<Item = bool>) -> u64 {
    let heavy: Vec<bool> = heavy.collect();
    let n = (1..heavy.len().min(most as usize)).find(|&i| heavy[i] && 36 * i > 22 * (heavy.len() - i));
    n.unwrap_or(heavy.len().min(most as usize)) as u64
}

/// One tape of the batches `first` to `last`, if the vault's room and what it lends for claims have a place for it.
fn together(c: &Common, b: &Batches, first: u64, last: u64) -> Option<ProvingTape> {
    // The published tape includes recovery trailers and, in a venue room,
    // a claim walk. Rebuild the latter exactly once for the whole run.
    let mut tape = b.get(&first)?.a.batch.proving_tape();
    for n in first + 1..=last {
        let q = b.get(&n)?;
        if q.inside().next().is_some() {
            return None;
        }
        tape.push(q.a.batch.proving_tape()).ok()?;
    }
    if !SemTileCounts::of(&tape.run().ok()?).fits(c.env.room.as_ref()?) {
        return None;
    }
    let of = || b.range(first..=last).map(|b| &b.1.a);
    if of().filter(|a| !a.proofs.is_empty()).count() > 1 {
        let (claims, proofs): (Vec<_>, Vec<_>) = (of().flat_map(|a| a.tape.claims.iter().cloned()).collect(), of().flat_map(|a| a.proofs.iter().cloned()).collect());
        if c.shown(&claims, &proofs).ok()?.is_some_and(|s| s.space > MOST_OF_CLAIMS) {
            return None;
        }
    }
    if c.env.venues {
        mosaic::attach(&mut tape, &of().flat_map(|a| a.proofs.iter().map(Some)).collect::<Vec<_>>()).ok()?;
    }
    Some(tape)
}

/// The longest run from `first` that goes as far as `least` and not past `most`.
fn longest(c: &Common, b: &Batches, first: u64, least: u64, most: u64) -> Option<(u64, ProvingTape)> {
    (least..=most).rev().find_map(|last| Some((last, together(c, b, first, last)?)))
}

impl Idle {
    pub fn new(place: (u32, u32)) -> Self {
        Self { place, ..Self::default() }
    }

    /// How many batches one direct proof takes here. With one, or where the committee's word settles, [`Roots`] sees to every batch.
    pub fn direct(c: &Common, most: u64) -> u64 {
        if c.finals.is_none() { 1 } else { capacity(c, most) }
    }

    /// Whether the batch `seq` is for [`Roots`], where runs have room for more than one.
    pub fn leaves(&self, seq: u64, q: &Sequenced) -> bool {
        q.inside().next().is_some() || self.fallback == Some(seq) || self.overdue.is_some_and(|to| seq <= to)
    }

    /// Whether L1's queue asks for more than a run has room for.
    pub fn is_overdue(&self) -> bool {
        self.overdue.is_some()
    }

    pub fn at(&self, first: u64) -> Option<&Span> {
        self.spans.get(&first)
    }

    pub fn get(&self, first: u64, last: u64) -> Option<&Span> {
        self.at(first).filter(|s| s.last == last)
    }

    pub fn take(&mut self, first: u64, last: u64, words: Vec<u64>) {
        if let Some(s) = self.spans.get_mut(&first).filter(|s| s.last == last) {
            s.words = Some(words);
        }
    }

    pub fn give_up(&mut self, first: u64) {
        self.spans.remove(&first);
        self.fallback = Some(first);
    }

    pub fn settled(&mut self, next: u64) {
        self.spans = self.spans.split_off(&next);
        self.fallback.take_if(|f| *f < next);
        self.overdue.take_if(|to| *to < next);
    }

    /// Say which proofs L1 needs of the batches that [`Self::leaves`] does not leave to [`Roots`]. `held`: whether a prover has that job.
    pub fn plan(&mut self, c: &Common, r: &Roots, b: &Batches, at: roots::L1, held: impl Fn(&Task) -> bool, tasks: &mut Vec<Task>) {
        let Some(l) = c.l1.as_ref() else { return };
        self.most = Self::direct(c, r.most());
        // A prover may be at something else, and what it sends is checked.
        self.is_time = 2 * at.busy_ms <= 3 * r.pace.of(&Task::Alone(at.next));
        // One for a place that L1 does not come to now is no use, unless it is made or somebody is at it.
        self.spans.retain(|f, s| *f >= l.seq && (*f == at.next || s.words.is_some() || held(&Task::Span { first: s.first, last: s.last })));
        self.short = false;
        if at.next == l.seq {
            self.look(c, r, b, l);
        }
        self.choose(c, r, b, l, at.next, &held);
        for s in self.spans.values().filter(|s| s.words.is_none() && s.due <= c.now_ms) {
            tasks.push(Task::Span { first: s.first, last: s.last });
        }
        if self.at(at.next).is_none()
            && !self.short
            && let Some(q) = b.get(&at.next)
            && self.goes_alone(c, r, at.next, q)
        {
            // One that does nothing on L1 waits, behind another, for company until L1 is there, and so do those that nothing comes after.
            let first = at.next == l.seq;
            if if first { !quiet_tail(b, at.next) } else { !quiet(q) && (held(&Task::Alone(at.next)) || self.is_time) } {
                tasks.push(Task::Alone(at.next));
            }
        }
        // Whoever settles the one before does not say so here. This producer's own is proved meanwhile, and its proof is ready when L1 comes to it.
        let own = l.seq + 1;
        if at.next == l.seq
            && b.get(&l.seq).is_some_and(|q| q.until_ms.is_some_and(|t| t > c.now_ms))
            && b.get(&own).is_some_and(|q| q.until_ms.is_none() && !quiet(q) && self.goes_alone(c, r, own, q))
        {
            tasks.push(Task::Alone(own));
        }
    }

    /// Whether this producer is to have the batch `n` proved alone, if it is in no run.
    fn goes_alone(&self, c: &Common, r: &Roots, n: u64, q: &Sequenced) -> bool {
        q.until_ms.is_none_or(|t| t <= c.now_ms) && q.l1_proof.is_none() && !r.has(n) && !self.leaves(n, q)
    }

    /// Look after the run that L1 waits for, and whether its queue asks for more than a run can have.
    fn look(&mut self, c: &Common, r: &Roots, b: &Batches, l: &crate::l1::L1VaultSnapshot) {
        let first = l.seq;
        let Some(q) = b.get(&first) else { return };
        let alone = r.pace.of(&Task::Alone(first));
        // A job which no prover can finish must not hold up the
        // frontier forever, nor a last batch that nobody certifies. A finished proof
        // remains useful as long as the queue permits it, even when it arrived late.
        if self.at(first).is_some_and(|s| c.now_ms >= s.expires_ms && (s.words.is_none() || !settles(c, b, s.last))) {
            self.give_up(first);
        }
        let in_ms = r.pace.settles + if q.l1_proof.is_some() || self.at(first).is_some_and(|s| s.words.is_some()) { 0 } else { alone };
        let asks = |ms: u64| l.asks(c.l1_slot + ms / LEAST_L1_SLOT_MS);
        let now = asks(in_ms);
        if self.overdue.is_none() && q.a.header.inbox >= now {
            return;
        }
        let reaches = |n: u64| b.get(&n).is_some_and(|q| q.a.header.inbox >= now);
        if self.overdue.is_none() && self.at(first).is_some_and(|s| reaches(s.last)) {
            self.short = true;
            return;
        }
        // Whoever L1's queue waits for goes before what the claims of a batch cost the others.
        self.short = true;
        let last = self.run(c, b, first).unwrap_or(first);
        let to = b.range(first..).find(|(_, q)| q.a.header.inbox >= now).map(|q| *q.0);
        if self.overdue.is_none() && self.fallback != Some(first) {
            if reaches(last) {
                // Whatever was chosen before does not go so far.
                self.spans.remove(&first);
                return;
            }
            match to {
                // It is there and near enough, and its certificate is still to come.
                Some(n) if n - first < self.most && !settles(c, b, n) => return,
                Some(_) => {}
                // Nobody has taken in what L1 will ask for.
                None => {
                    self.short = false;
                    return;
                }
            }
        }
        self.short = false;
        // By the time that a root is there it asks for more.
        let asked = asks(in_ms + 4 * r.pace.of(&Task::Root { first, last }));
        // While L1 does not take the first by itself, whatever comes may be needed. After that a later batch is no reason to go on with this.
        let presses = q.a.header.inbox < now;
        let to = b.range(first..).find(|(_, q)| q.a.header.inbox >= asked).or_else(|| b.last_key_value().filter(|_| presses)).map(|q| *q.0);
        self.spans.remove(&first);
        self.overdue = self.overdue.max(to);
    }

    /// What L1 would take now from the batch `first` on, which is not empty: the longest run that has room.
    fn run(&mut self, c: &Common, b: &Batches, first: u64) -> Option<u64> {
        let l = c.l1.as_ref()?;
        let epoch = b.get(&first)?.a.header.epoch;
        let waits = b.range(first..).zip(first..).take_while(|((n, q), at)| *n == at && q.a.header.epoch == epoch && q.inside().next().is_none() && settles(c, b, *at));
        let n = if self.short { waits.count().min(self.most as usize) as u64 } else { company(self.most, waits.map(|((_, q), _)| is_heavy(q))) };
        let to = limit(l, b, first, first + n.max(1) - 1);
        if to == first {
            return None;
        }
        if self.tried.as_ref().is_none_or(|t| (t.0, t.1) != (first, to)) {
            self.tried = Some((first, to, longest(c, b, first, first + 1, to)));
        }
        self.tried.as_ref()?.2.as_ref().map(|r| r.0)
    }

    fn choose(&mut self, c: &Common, r: &Roots, b: &Batches, l: &crate::l1::L1VaultSnapshot, first: u64, held: &impl Fn(&Task) -> bool) {
        let Some(q) = b.get(&first) else { return };
        if self.at(first).is_some() || r.has(first) || self.leaves(first, q) || !self.short && (q.l1_proof.is_some() || held(&Task::Alone(first))) {
            return;
        }
        let lease = r.pace.lease(&Task::Alone(first), lease_ms(c));
        let (last, tape, due) = if quiet(q) {
            // Nobody on L1 waits for it, so it is seen to when L1 is there.
            if first != l.seq {
                return;
            }
            let reserve = (2 * standby_ms(c) + lease + r.pace.settles).div_ceil(LEAST_L1_SLOT_MS);
            let slot = q.a.header.tip.slot;
            let at = |n: u64| l.genesis.saturating_add(n.saturating_mul(l.slot_len));
            let epoch_end = at((slot / EPOCH_SLOTS + 1).saturating_mul(EPOCH_SLOTS));
            let queued = l.pending_deposits.iter().filter(|d| d.index >= l.inbox).map(|d| d.since).min();
            let stop = deadline(at(slot), l.last_settled_slot, l.lease_slots, l.window, epoch_end, queued, reserve);
            let batches = b.range(first..).map(|(&n, x)| (n, x.a.header.epoch, quiet(x) && x.inside().next().is_none()));
            let Some(end) = close(first, self.most, c.l1_slot >= stop || l.asks(c.l1_slot.saturating_add(reserve)) > l.inbox, batches) else { return };
            // What L1 takes already goes with it.
            let run = self.run(c, b, first).filter(|last| *last > end);
            let made = run.and_then(|_| self.tried.take()?.2).or_else(|| longest(c, b, first, first + 1, limit(l, b, first, end)));
            let Some((last, tape)) = made else {
                self.give_up(first);
                return;
            };
            // The last maker would have sent the visible batch immediately.
            // Give it first turn even if earlier makers' timers have expired.
            let due = if b[&end].until_ms.is_none_or(|t| t <= c.now_ms) {
                c.now_ms
            } else {
                let maker = c.chain.as_ref().and_then(|k| k.position(&k.block(end)?.producer));
                let delay = maker.map_or(standby_ms(c), |i| backup_delay(self.place, i as u32, standby_ms(c)));
                c.now_ms.saturating_add(delay)
            };
            (last, tape, due)
        } else {
            if q.until_ms.is_some_and(|t| t > c.now_ms) {
                return;
            }
            let Some(last) = self.run(c, b, first) else { return };
            // One that is full gains nothing by waiting.
            if first != l.seq && last - first + 1 < self.most && !self.is_time {
                return;
            }
            let Some((last, tape)) = self.tried.take().and_then(|t| t.2) else { return };
            (last, tape, c.now_ms)
        };
        let expires_ms = due.saturating_add(2 * standby_ms(c) + lease);
        let flows = [tape.deposits.clone(), tape.exits.clone()];
        self.spans.insert(first, Span { first, last, due, expires_ms, tape: hex::encode(wire::encode_proving_tape(&tape)), flows, words: None });
    }
}

/// Whether nothing from the batch `n` on has anything in it.
fn quiet_tail(b: &Batches, n: u64) -> bool {
    b.range(n..).all(|b| quiet(b.1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn idle_proofs_end_before_a_block_drops_out_of_the_tip() {
        let start = Tip::GENESIS;
        let a = start.block(1).unwrap();
        let b = a.block(2).unwrap();
        let c = b.block(EPOCH_SLOTS + 3).unwrap();
        let d = c.block(EPOCH_SLOTS + 4).unwrap();
        let tips = [(7, a), (8, b), (9, c), (10, d)];
        assert!(start.span(0, &d).is_none());
        assert_eq!(visible_end(start, 0, 7, tips.into_iter()), 8);
        assert_eq!(visible_end(b, 0, 9, tips.into_iter().skip(2)), 10);
    }

    #[test]
    fn idle_standbys_take_distinct_turns_after_the_maker() {
        for maker in 0..5 {
            let mut turns: Vec<_> = (0..5).filter(|&i| i != maker).map(|i| backup_delay((i, 5), maker, 12_000)).collect();
            turns.sort();
            assert_eq!(turns, [12_000, 15_000, 18_000, 21_000]);
            assert_eq!(backup_delay(((maker + 1) % 5, 5), maker, 12_000), 12_000);
        }
    }

    #[test]
    fn idle_reserves_time_for_every_vault_limit() {
        let stop = |last, lease, window, epoch, queue| deadline(1000, last, lease, window, epoch, queue, 50);
        assert_eq!(stop(900, 5000, 5000, 9000, None), 1300);
        assert_eq!(stop(900, 250, 5000, 9000, None), 1075);
        assert_eq!(stop(800, 260, 5000, 9000, None), 1010);
        assert_eq!(stop(900, 5000, 200, 9000, None), 1050);
        assert_eq!(stop(900, 5000, 5000, 1100, None), 1050);
        assert_eq!(stop(900, 5000, 400, 9000, Some(675)), 1025);
        assert_eq!(stop(0, 10, 10, 9000, Some(0)), 0);
    }

    /// Batches go together as far as there is room. One for which L1 is shown proofs of notes holds up those before it only when more is saved by it.
    #[test]
    fn a_heavy_batch_goes_with_others_when_enough_wait() {
        let of = |s: &str| company(4, s.chars().map(|x| x == 'h'));
        for (waiting, n) in [("", 0), ("l", 1), ("ll", 2), ("lllllll", 4), ("h", 1), ("hl", 2), ("hlll", 4), ("lh", 1), ("lhl", 3), ("lhll", 4), ("llh", 2), ("lllhlll", 3), ("lllhllll", 4), ("hhhhhhhh", 4)] {
            assert_eq!(of(waiting), n, "{waiting}");
        }
    }

    #[test]
    fn idle_never_waits_for_another_tick_after_an_exit() {
        for cap in [4, 64] {
            for n in 1..cap {
                let empty = (7..7+n).map(|i| (i, 2, true));
                assert_eq!(close(7, cap, false, empty.clone()), None);
                assert_eq!(close(7, cap, true, empty.clone()), Some(6+n));
                assert_eq!(close(7, cap, false, empty.clone().chain([(7+n, 2, false)])), Some(7+n));
                assert_eq!(close(7, cap, false, empty.chain([(7+n, 3, true)])), Some(6+n));
            }
            assert_eq!(close(7, cap, false, (7..).map(|i| (i, 2, true))), Some(6+cap));
        }
    }
}

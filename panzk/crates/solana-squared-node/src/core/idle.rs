// SPDX-License-Identifier: AGPL-3.0-or-later
//! A run with no L1 effects and, if it fits, its first occupied successor.
//! The committee still checks each block. Only the job for L1 changes.

use super::{Common, L1ExecutionKind, LEAST_L1_SLOT_MS, Roots, Sequenced, Task, lease_ms, standby_ms, wire};
use crate::core::{ROOMS, mosaic, observer::RESCUE};
use dsig_solana_wire::samasika::EPOCH_SLOTS;
use panzk_zkvm::sem_vm::SemTileCounts;
use std::collections::BTreeMap;

type Batches = BTreeMap<u64, Sequenced>;

#[derive(Default)]
pub(super) struct Idle {
    pub span: Option<Span>,
    fallback: Option<u64>,
}

pub(super) struct Span {
    pub first: u64,
    pub last: u64,
    pub due: u64,
    pub tape: String,
    pub words: Option<Vec<u64>>,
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

fn capacity(c: &Common, r: &Roots) -> u64 {
    let L1ExecutionKind::L1ZkProof { room, .. } = &c.manifest.execution else { return 1 };
    let name = if c.env.venues { "open" } else { crate::l1::room_name(room) };
    ROOMS.iter().find(|row| row.0 == name).map_or(1, |row| r.most.min(row.1.ticks as u64))
}

fn together(c: &Common, b: &Batches, first: u64, last: u64) -> Option<String> {
    // The published tape includes recovery trailers and, in a venue room,
    // a claim walk. Rebuild the latter exactly once for the whole run.
    let mut tape = b[&first].a.batch.proving_tape();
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
    if c.env.venues {
        mosaic::attach(&mut tape, &b[&last].a.proofs).ok()?;
    }
    Some(hex::encode(wire::encode_proving_tape(&tape)))
}

impl Idle {
    pub fn get(&self, first: u64, last: u64) -> Option<&Span> {
        self.span.as_ref().filter(|s| (s.first, s.last) == (first, last))
    }

    pub fn give_up(&mut self, first: u64) {
        self.span = None;
        self.fallback = Some(first);
    }

    pub fn settled(&mut self, next: u64) {
        self.span.take_if(|s| s.first < next);
        self.fallback.take_if(|f| *f < next);
    }

    /// True when this frontier is waiting for more ticks or has a direct
    /// proof in progress. False leaves it to the ordinary catch-up planner.
    pub fn plan(&mut self, c: &Common, r: &Roots, b: &Batches, next: u64, tasks: &mut Vec<Task>) -> bool {
        if c.finals.is_none() || r.most <= 1 {
            return false;
        }
        let Some(l) = &c.l1 else { return false };
        let first = l.seq;
        let Some(q) = b.get(&first) else { return false };
        if self.fallback == Some(first) || r.has(first) || !quiet(q) {
            return false;
        }
        let most = capacity(c, r);
        if most <= 1 {
            return false;
        }
        let reserve = (standby_ms(c) + lease_ms(c) + r.pace.settles).div_ceil(LEAST_L1_SLOT_MS);
        let asks = l.asks(c.l1_slot.saturating_add(reserve));
        if self.span.is_none() {
            let slot = q.a.header.tip.slot;
            let at = |n: u64| l.genesis.saturating_add(n.saturating_mul(l.slot_len));
            let epoch_end = at((slot / EPOCH_SLOTS + 1).saturating_mul(EPOCH_SLOTS));
            let queued = l.pending_deposits.iter().filter(|d| d.index >= l.inbox).map(|d| d.since).min();
            let stop = deadline(at(slot), l.last_settled_slot, l.lease_slots, l.window, epoch_end, queued, reserve);
            let batches = b.range(first..).map(|(&n, x)| (n, x.a.header.epoch, quiet(x)));
            let Some(last) = close(first, most, c.l1_slot >= stop || asks > l.inbox, batches) else { return true };
            // A full batch, recursive claim or expired queue can need the
            // regular planner. Never wait for more work in that case.
            if last == first || b[&last].a.header.inbox < asks {
                self.give_up(first);
                return false;
            }
            let Some(tape) = together(c, b, first, last) else {
                self.give_up(first);
                return false;
            };
            // The last maker would have sent the visible batch immediately.
            // Give it first turn even if earlier makers' timers have expired.
            let due = if b[&last].until_ms.is_none() { 0 } else { c.now_ms.saturating_add(standby_ms(c)) };
            self.span = Some(Span { first, last, tape, due, words: None });
        }
        let s = self.span.as_ref().expect("closed run");
        let last = s.last;
        if next == first && b[&last].a.header.inbox < asks {
            self.give_up(first);
            return false;
        }
        if c.now_ms >= s.due && s.words.is_none() {
            tasks.push(Task::Span { first, last });
        }
        // While this proof is in flight keep making ordinary proofs of
        // visible successors. A quiet suffix starts its own clock at its tip.
        for (&n, q) in b.range(last + 1..) {
            if !quiet(q) && q.l1_proof.is_none() && q.inside().next().is_none() && q.until_ms.is_none_or(|t| t <= c.now_ms) {
                tasks.push(Task::Alone(n));
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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

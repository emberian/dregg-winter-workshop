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
//!
//! **What the fees add.** Beside the operator's price, the part of a batch's fees that is for its proving ([`Event::Collected`]) is shared by the same weights over all the proofs that settled it, the committee's
//! among them: as many whole lamports a unit of work as it has. So no more is paid than was collected, and less than a lamport a unit is left over (`funded_pay_within_fees`).

use std::collections::{BTreeMap, VecDeque};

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
        Task::Alone(_) | Task::Span { .. } => 1,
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
    /// A frontier observed on a network with roots. The payment worker still has
    /// to read the individual settlements up to it, at the price then offered.
    Observed { next: u64, price: u64 },
    /// The fees of the batch `seq` have so many lamports for whoever proves it.
    Collected { seq: u64, lamports: u64 },
    /// One aggregate per batch and address for the producer, committee and
    /// excess void deposits. It matures at the same L1 frontier as the proofs.
    Credit { seq: u64, who: Address, lamports: u64 },
    /// A checkpoint omitted a locked maker script. Must precede the first
    /// observation that crosses it. No identity or amount is inferred here.
    Awaiting { seq: u64 },
    /// All aggregates from the verified script have now been recorded,
    /// including the possible empty set. Closes only an outstanding gap.
    Recovered { seq: u64 },
}

/// For batches without an input seal, the precommits in the checked lock
/// identify the earners. A lock made before a conviction can still be valid
/// under an earlier view of this same predecessor table.
pub fn lock_stakes(
    w: &panzk_zkvm::solana_squared::blind_seq::Weights,
    signed: impl IntoIterator<Item = u32>,
) -> Result<Vec<u64>, String> {
    let seats: std::collections::BTreeSet<_> = signed.into_iter().collect();
    let earned = |total, weights: &[u64]| {
        let mut paid = vec![0; weights.len()];
        let mut sum = 0u64;
        for &seat in &seats {
            let i = seat as usize;
            let stake = *weights.get(i)?;
            sum = sum.checked_add(stake)?;
            paid[i] = stake;
        }
        (2 * u128::from(total) < 3 * u128::from(sum)).then_some(paid)
    };
    // Use the earliest certifying view of this predecessor. In particular
    // the same lock on replay still pays its original signers if one was
    // convicted and the remaining signers are also a quorum without it.
    w.before.iter().find_map(|(total, of)| earned(*total, of)).or_else(|| earned(w.total, &w.of))
        .ok_or_else(|| "no stake quorum for the batch lock".into())
}

/// The L1 carrier receives the draw. The producer records the other
/// liabilities here, including refunds when several voids shared a key set.
/// An address can earn in several roles. Round the cumulative weight so the
/// last positive seat gets the remaining lamports, including division dust.
pub fn allocate<W>(
    seq: u64, fees: u64, meter: &crate::book::FeeMeter, inside: u64, seat_bps: u16,
    producer: Address, committee: &[Address], weights: Option<&[u64]>,
) -> Result<(u64, Vec<Event<W>>), String> {
    let (shares, mut credits) = before_signers(fees, meter, inside, seat_bps, producer)?;
    if weights.is_some_and(|w| w.len() != committee.len()) {
        return Err("committee weights disagree with the roster".into());
    }
    let weight = |i: usize| weights.map_or(1, |w| w[i]);
    let total = (0..committee.len()).try_fold(0u64, |s, i| s.checked_add(weight(i))).ok_or("committee stake overflow")?;
    if total == 0 && shares.committee > 0 {
        return Err("no active committee".into());
    }
    let (mut prefix, mut paid) = (0, 0);
    for (i, &who) in committee.iter().enumerate() {
        prefix += weight(i);
        let end = (u128::from(prefix) * u128::from(shares.committee) / u128::from(total.max(1))) as u64;
        *credits.entry(who).or_default() += end - paid;
        paid = end;
    }
    let mut events = Vec::new();
    if shares.prover != 0 {
        events.push(Event::Collected { seq, lamports: shares.prover });
    }
    events.extend(self::credits(seq, &credits));
    Ok((shares.settler + meter.void_cost, events))
}

/// The funded split before assigning the committee's portion. Only
/// a retained, verified signer set can identify those beneficiaries.
/// The producer can itself be a payer of a void order.
pub fn before_signers(
    fees: u64, meter: &crate::book::FeeMeter, inside: u64, seat_bps: u16, producer: Address,
) -> Result<(panzk_zkvm::solana_squared::economics::Shares, BTreeMap<Address, u64>), String> {
    use panzk_zkvm::solana_squared::economics::{Quote, split};
    let after_keys = meter.refunds.values().try_fold(fees.checked_sub(meter.void_cost).ok_or("unfunded key set")?,
        |left, refund| left.checked_sub(*refund).ok_or("unfunded void refunds"))?;
    let q = Quote { data: meter.data, proving: meter.proving.checked_add(inside).ok_or("proving quote overflow")?, margin: 0, tip: 0 };
    let shares = split(seat_bps, &q, after_keys);
    let mut credits = meter.refunds.clone();
    *credits.entry(producer).or_default() += shares.seat;
    Ok((shares, credits))
}

pub fn credits<W>(seq: u64, amounts: &BTreeMap<Address, u64>) -> Vec<Event<W>> {
    amounts.iter().filter(|p| *p.1 > 0).map(|(&who, &lamports)| Event::Credit { seq, who, lamports }).collect()
}

impl<W> Event<W> {
    pub fn map<V>(self, f: impl FnOnce(W) -> V) -> Event<V> {
        match self {
            Event::Proved { by, task } => Event::Proved { by: f(by), task },
            Event::Selected { task } => Event::Selected { task },
            Event::Awaiting { seq } => Event::Awaiting { seq },
            Event::Recovered { seq } => Event::Recovered { seq },
            Event::GivenUp { first, last } => Event::GivenUp { first, last },
            Event::Settled { next } => Event::Settled { next },
            Event::Observed { next, price } => Event::Observed { next, price },
            Event::Credit { seq, who, lamports } => Event::Credit { seq, who, lamports },
            Event::Collected { seq, lamports } => Event::Collected { seq, lamports },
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
        Task::Span { first, last } => put(5, &[first, last]),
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
        5 => {
            let (first, last) = (take_u64(b)?, take_u64(b)?);
            if first >= last { return None }
            Task::Span { first, last }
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
    pub fn write_bytes(&self, b: &mut Vec<u8>) {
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
            Event::Observed { next, price } => {
                b.push(5);
                [next, price].iter().for_each(|n| b.extend(n.to_le_bytes()));
            }
            Event::Credit { seq, who, lamports } => {
                b.push(6);
                b.extend(seq.to_le_bytes());
                b.extend(who);
                b.extend(lamports.to_le_bytes());
            }
            Event::Awaiting { seq } | Event::Recovered { seq } => {
                b.push(if matches!(self, Event::Awaiting { .. }) { 7 } else { 8 });
                b.extend(seq.to_le_bytes());
            }
            Event::Collected { seq, lamports } => {
                b.push(4);
                [seq, lamports].iter().for_each(|n| b.extend(n.to_le_bytes()));
            }
        }
    }

    /// The event at the beginning of `b`, which is left at what follows it.
    pub fn take(b: &mut &[u8]) -> Option<Self> {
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
            6 => {
                let seq = take_u64(b)?;
                let (who, rest) = b.split_first_chunk::<32>()?;
                *b = rest;
                Event::Credit { seq, who: *who, lamports: take_u64(b)? }
            }
            4 => Event::Collected { seq: take_u64(b)?, lamports: take_u64(b)? },
            5 => Event::Observed { next: take_u64(b)?, price: take_u64(b)? },
            7 => Event::Awaiting { seq: take_u64(b)? },
            8 => Event::Recovered { seq: take_u64(b)? },
            _ => return None,
        })
    }
}

/// What a settlement brings a prover: units of work at the operator's price, and lamports of the fees.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Due {
    pub work: u64,
    pub lamports: u64,
}

impl Due {
    /// In lamports, at `price` a unit. `None` where that leaves 64 bits.
    pub fn at(&self, price: u64) -> Option<u64> {
        self.work.checked_mul(price)?.checked_add(self.lamports)
    }
}

// Partial delivery stays separate, even if a confirmed settlement arrives
// between the first and the last address. No part is payable before closure.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Gap {
    fee: Option<u64>,
    credits: BTreeMap<Address, u64>,
}

/// Who made the proofs of the batches that L1 has not settled. `None` is a prover of the network's own, whose share the operator keeps.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Attribution {
    of: BTreeMap<Task, Option<Address>>,
    /// What the fees of each batch have for its provers.
    fees: BTreeMap<u64, u64>,
    credits: BTreeMap<(u64, Address), u64>,
    next: u64,
    // A later choice can arrive while the worker resolves an earlier root.
    // Keep the most recent choice per complete interval. A shorter retry
    // can be submitted before the longer interval is confirmed on L1.
    // Last in each list is the latest choice at that start.
    selected: BTreeMap<u64, Vec<Task>>,
    gaps: BTreeMap<u64, Gap>,
    // By actual settlement end. Each value contains only this interval's
    // original proofs, selections, credits and fees. Never older gaps.
    history: BTreeMap<u64, Attribution>,
    pending: VecDeque<(u64, u64)>,
}

impl Attribution {
    fn observed(&self) -> u64 {
        self.pending.back().map_or(self.next, |p| p.0)
    }

    /// A single step has only one boundary. A fresh node with no outstanding
    /// proofs can also advance immediately, however old the ledger is.
    pub fn needs_history(&self, next: u64) -> bool {
        !self.pending.is_empty() || (next.saturating_sub(self.next) > 1 && self.of.keys().any(|t| t.first() < next))
    }

    pub fn pending(&self) -> Option<(u64, u64, u64)> {
        self.pending.front().map(|&(until, price)| (self.next, until, price))
    }

    /// Check the whole settlement before removing anything from the journal.
    /// All per-address credits and all prover shares are bounded by this sum.
    pub fn settlement_budget(&self, next: u64) -> Result<u64, String> {
        self.fees.range(..next).map(|(_, &n)| n)
            .chain(self.credits.range(..(next, [0; 32])).map(|(_, &n)| n))
            .try_fold(0u64, u64::checked_add).ok_or_else(|| "settlement fees exceed the account limit".into())
    }

    /// A proof reconstructed after a restart still belongs to its first prover.
    pub fn proved(&mut self, task: Task, by: Option<Address>) {
        if task.first() >= self.observed() {
            self.of.entry(task).or_insert(by);
        }
    }

    fn has(&self, task: Task) -> bool {
        task.first() < self.observed() || self.of.contains_key(&task)
    }

    pub fn selected(&mut self, task: Task) {
        if task.first() >= self.observed() && matches!(task, Task::Root { .. } | Task::Span { .. } | Task::Alone(_)) && self.of.contains_key(&task) {
            self.choose(task);
        }
    }

    fn choose(&mut self, task: Task) {
        let choices = self.selected.entry(task.first()).or_default();
        choices.retain(|t| t.last() != task.last());
        choices.push(task);
    }

    fn last_choice(&self, first: u64) -> Option<Task> {
        self.selected.get(&first)?.last().copied()
    }

    pub fn given_up(&mut self, first: u64, last: u64) {
        for t in [Task::Root { first, last }, Task::Span { first, last }] {
            self.of.remove(&t);
        }
        if let Some(choices) = self.selected.get_mut(&first) {
            choices.retain(|t| t.last() != last || matches!(t, Task::Alone(_)));
            if choices.is_empty() { self.selected.remove(&first); }
        }
    }

    /// Only whole settlements inside the newly settled interval can earn. A
    /// local choice survives a restart. Where only a frontier is known, walk
    /// from the left, taking the widest complete span at each start (root
    /// before standalone on a tie). Several settlements may arrive at once.
    pub fn settled(&mut self, next: u64) -> Vec<(Address, Due)> {
        if next <= self.next {
            return vec![];
        }
        let mut ways = BTreeMap::new();
        // Inside a queued observation the worker supplies one confirmed boundary at a time.
        // A direct span has one ordinary proof. Otherwise keep the recursive tree,
        // even where the node only knows some of its children.
        let confirmed = !self.pending.is_empty();
        if self.gaps.range(self.next..next).next().is_some() {
            // Preserve the exact competition, including internal proofs.
            // Crossing tasks cannot have earned at this boundary.
            let of: BTreeMap<_, _> = self.of.iter().filter(|(t, _)| t.last() < next).map(|(&t, &by)| (t, by)).collect();
            let selected = self.selected.iter().filter_map(|(&n, choices)| {
                // On an unconfirmed range the ranker uses only the latest
                // submission. Filtering a crossing task must not promote an
                // earlier retry and redirect the late fee to another prover.
                let eligible = if confirmed && next - self.next > 1 { choices.as_slice() } else { &choices[choices.len().saturating_sub(1)..] };
                let tasks: Vec<_> = eligible.iter().copied().filter(|t| of.contains_key(t)).collect();
                (!tasks.is_empty()).then_some((n, tasks))
            }).collect();
            let fees = self.fees.range(..next).map(|(&n, &v)| (n, v)).collect();
            // Include prior credits in the same checked settlement budget,
            // even for a settlement with no external prover. A replay of
            // this history computes a difference, never a second payment.
            let credits = self.credits.range(..(next, [0; 32])).map(|(&k, &v)| (k, v)).collect();
            let pending = confirmed.then_some((next, 0)).into_iter().collect();
            self.history.insert(next, Self { next: self.next, of, selected, fees, credits, pending, ..Default::default() });
        }
        if self.pending.front().is_some_and(|p| p.0 == next) {
            self.pending.pop_front();
        }
        if confirmed && next - self.next > 1 {
            let (first, last) = (self.next, next - 1);
            let (span, root) = (Task::Span { first, last }, Task::Root { first, last });
            let direct = self.selected.get(&first).is_some_and(|tasks| tasks.contains(&span)) || (self.of.contains_key(&span) && !self.of.contains_key(&root));
            ways.insert(first, if direct { span } else { root });
        } else {
            for &t in self.of.keys() {
                if t.last() < next && matches!(t, Task::Alone(_) | Task::Span { .. } | Task::Root { .. }) {
                    let rank = |x: Task| (self.last_choice(x.first()) == Some(x), x.last(), matches!(x, Task::Root { .. }));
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
        }
        let later = self.fees.split_off(&next);
        let fees = std::mem::replace(&mut self.fees, later);
        // Lamports of the fees a unit of work, for the proofs of the batches `first` to `last` that settled together, and those the committee checked of each.
        // Whole units only (SplitRangeProverMarket.funded_pay_within_fees).
        // The residue stays with the carrier. No debit is due for local work.
        let unit = |first: u64, last: u64, work: u64| {
            fees.range(first..=last).fold(0u64, |s, f| s.saturating_add(*f.1)) / (work + (last - first + 1) * worth(&Task::Committee(first)))
        };
        let unit_of = |way: Task| match way {
            Task::Root { first, last } => unit(first, last, pool(last - first + 1)),
            t => unit(t.first(), t.last(), worth(&t)),
        };
        let mut due: BTreeMap<Address, Due> = BTreeMap::new();
        let later = self.credits.split_off(&(next, [0; 32]));
        for ((_, who), amount) in std::mem::replace(&mut self.credits, later) {
            let d = due.entry(who).or_default();
            d.lamports = d.lamports.saturating_add(amount);
        }
        self.of.retain(|&t, by| {
            if t.first() >= next {
                return true;
            }
            // Discard crossing tasks too. Their independently recorded suffix
            // children remain available for a later tree.
            if let Some(who) = *by && t.last() < next {
                let way = ways.range(..=t.first()).next_back().map(|(_, &w)| w).filter(|w| w.last() >= t.first());
                let used = match t {
                    Task::Committee(_) => true,
                    Task::Alone(_) | Task::Span { .. } | Task::Root { .. } => way == Some(t),
                    Task::Child(_) | Task::Fold { .. } => {
                        matches!(way, Some(Task::Root { first, last }) if is_node(first, last + 1, t.first(), t.last() + 1))
                            && !matches!(t, Task::Fold { first, mid, last } if first >= last || mid != split_inclusive(first, last))
                    }
                };
                if used {
                    let d = due.entry(who).or_default();
                    d.work += worth(&t);
                    // Where L1 settles by the committee's word, its proof is all there is.
                    d.lamports = d.lamports.saturating_add(worth(&t).saturating_mul(way.map_or_else(|| unit(t.first(), t.last(), 0), unit_of)));
                }
            }
            false
        });
        self.next = next;
        self.selected = self.selected.split_off(&next);
        due.into_iter().collect()
    }

    fn interval(&self, seq: u64) -> Option<u64> {
        self.history.range(seq.checked_add(1)?..).next().filter(|(_, span)| span.next <= seq).map(|(&end, _)| end)
    }

    /// Check before changing attribution. A supplemental fee is part of
    /// its own settlement, never of a subsequent batch or payment.
    pub fn recovery_budget(&self, seq: u64) -> Result<(), String> {
        let Some(g) = self.gaps.get(&seq) else { return Ok(()) };
        let original = match self.interval(seq) {
            Some(end) => self.history[&end].settlement_budget(end)?,
            None => 0,
        };
        g.credits.values().copied().chain(g.fee).try_fold(original, u64::checked_add)
            .ok_or("recovered fees exceed the account limit")?;
        Ok(())
    }

    fn recovered(&mut self, seq: u64) -> Option<Vec<(Address, Due)>> {
        let gap = self.gaps.remove(&seq)?;
        if seq >= self.next {
            // Even if an observation is queued, settlement is still ahead.
            if let Some(fee) = gap.fee { self.fees.insert(seq, fee); }
            self.credits.extend(gap.credits.into_iter().map(|(who, n)| ((seq, who), n)));
            return Some(vec![]);
        }
        let mut due: BTreeMap<_, _> = gap.credits.iter().map(|(&who, &lamports)| (who, Due { work: 0, lamports })).collect();
        if let Some(end) = self.interval(seq) {
            let mut span = self.history.remove(&end).expect("retained settlement");
            if let Some(fee) = gap.fee {
                // The division rounds once over the entire chosen span.
                // Reuse the ordinary splitter on exactly that span. Only
                // the additional lamports mature, never the work again.
                let before: BTreeMap<_, _> = span.clone().settled(end).into_iter().collect();
                span.fees.insert(seq, fee);
                for (who, new) in span.clone().settled(end) {
                    let old = before[&who];
                    debug_assert_eq!(old.work, new.work);
                    due.entry(who).or_default().lamports += new.lamports - old.lamports;
                }
            }
            if self.gaps.range(span.next..end).next().is_some() {
                span.credits.extend(gap.credits.into_iter().map(|(who, n)| ((seq, who), n)));
                self.history.insert(end, span);
            }
        }
        Some(due.into_iter().filter(|(_, d)| d.lamports != 0).collect())
    }

    /// Format 6 kept just one choice, at the first unresolved batch,
    /// even when a later observation was already queued. Reconstruct that
    /// state before switching to the new representation.
    pub fn replay_v6(&mut self, event: Event<Option<Address>>) -> Option<Vec<(Address, Due)>> {
        match event {
            Event::Awaiting { .. } | Event::Recovered { .. } => None,
            Event::Selected { task } => {
                if task.first() != self.next || !self.of.contains_key(&task)
                    || !matches!(task, Task::Root { .. } | Task::Span { .. } | Task::Alone(_))
                    || self.last_choice(self.next) == Some(task)
                {
                    return None;
                }
                self.selected.insert(self.next, vec![task]);
                Some(vec![])
            }
            _ => self.apply(event),
        }
    }

    /// Upgrade before retaining a second interval, even at the same start.
    pub fn needs_recovery_reader(&self, event: Event<Option<Address>>) -> bool {
        match event {
            Event::Awaiting { .. } | Event::Recovered { .. } => true,
            Event::Selected { task } => task.first() != self.next
                || self.last_choice(self.next).is_some_and(|old| old.last() != task.last()),
            _ => false,
        }
    }

    /// None means the journal already records this event.
    pub fn apply(&mut self, event: Event<Option<Address>>) -> Option<Vec<(Address, Due)>> {
        match event {
            Event::Proved { task, by } if !self.has(task) => self.proved(task, by),
            Event::Selected { task } => {
                let was = self.last_choice(task.first());
                self.selected(task);
                if self.last_choice(task.first()) == was {
                    return None;
                }
            }
            Event::GivenUp { first, last } if self.of.contains_key(&Task::Root { first, last }) || self.of.contains_key(&Task::Span { first, last }) => self.given_up(first, last),
            Event::Observed { next, price } if next > self.observed() => self.pending.push_back((next, price)),
            Event::Settled { next } if next > self.next => return Some(self.settled(next)),
            Event::Awaiting { seq } if seq >= self.observed() && !self.gaps.contains_key(&seq)
                && !self.fees.contains_key(&seq) && self.credits.range((seq, [0; 32])..=(seq, [255; 32])).next().is_none() => {
                self.gaps.insert(seq, Gap::default());
            }
            Event::Recovered { seq } => return self.recovered(seq),
            Event::Credit { seq, who, lamports } if self.gaps.contains_key(&seq) => {
                let g = self.gaps.get_mut(&seq)?;
                if lamports == 0 || g.credits.contains_key(&who) { return None; }
                g.credits.insert(who, lamports);
            }
            Event::Collected { seq, lamports } if self.gaps.contains_key(&seq) => {
                let g = self.gaps.get_mut(&seq)?;
                if lamports == 0 || g.fee.is_some() { return None; }
                g.fee = Some(lamports);
            }
            Event::Credit { seq, who, lamports } if seq >= self.observed() && lamports > 0 && !self.credits.contains_key(&(seq, who)) => {
                self.credits.insert((seq, who), lamports);
            }
            Event::Collected { seq, lamports } if seq >= self.observed() && lamports > 0 && !self.fees.contains_key(&seq) => drop(self.fees.insert(seq, lamports)),
            _ => return None,
        }
        Some(vec![])
    }

    /// Outstanding proof makers, batch fees and observations waiting for history.
    pub fn len(&self) -> usize {
        self.of.len() + self.fees.len() + self.pending.len() + self.credits.len() + self.selected.values().map(Vec::len).sum::<usize>().saturating_sub(1)
            + self.gaps.values().map(|g| 1 + g.credits.len() + usize::from(g.fee.is_some())).sum::<usize>()
            + self.history.values().map(|a| a.len() + 2 + usize::from(!a.selected.is_empty())).sum::<usize>()
    }

    fn outstanding(&self) -> impl Iterator<Item = Event<Option<Address>>> + '_ {
        let proved = self.of.iter().map(|(&task, &by)| Event::Proved { by, task });
        let fees = self.fees.iter().map(|(&seq, &lamports)| Event::Collected { seq, lamports });
        let credits = self.credits.iter().map(|(&(seq, who), &lamports)| Event::Credit { seq, who, lamports });
        let pending = self.pending.iter().map(|&(next, price)| Event::Observed { next, price });
        fees.chain(credits).chain(proved).chain(self.selected.values().flatten().map(|&task| Event::Selected { task })).chain(pending)
    }

    /// Replay explicit gaps before crossing them. These compacted settlement
    /// frames have no account updates: the cumulative balances are on disk.
    /// Only retain proof history for settlements still missing a script.
    pub fn changes(&self) -> impl Iterator<Item = Event<Option<Address>>> + '_ {
        let gaps = self.gaps.iter().flat_map(|(&seq, g)| {
            std::iter::once(Event::Awaiting { seq })
                .chain(g.fee.map(|lamports| Event::Collected { seq, lamports }))
                .chain(g.credits.iter().map(move |(&who, &lamports)| Event::Credit { seq, who, lamports }))
        });
        let mut from = 0;
        let mut history = vec![];
        for (&next, a) in &self.history {
            if from < a.next { history.push(Event::Settled { next: a.next }); }
            history.extend(a.outstanding());
            history.push(Event::Settled { next });
            from = next;
        }
        let settled = (self.next > from).then_some(Event::Settled { next: self.next });
        gaps.chain(history).chain(settled).chain(self.outstanding())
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

    fn work(due: Vec<(Address, Due)>) -> Vec<(Address, u64)> {
        due.into_iter().map(|(k, d)| (k, d.work)).collect()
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
                let paid = work(a.settled(last + 1));
                assert_eq!(paid.iter().map(|p| p.1).sum::<u64>(), pool(last - first + 1), "[{first}, {last}] by {keys}");
                assert!(a.of.is_empty());
            }
            // Half of it is the network's own work.
            let mut a = Attribution::default();
            prove(&mut a, first, last, |i| who(0).filter(|_| i % 2 == 0));
            assert!(work(a.settled(last + 1)).iter().map(|p| p.1).sum::<u64>() <= pool(last - first + 1));
        }
    }

    /// Two provers whom nobody gave a job bring the halves `[0, 2)` and `[2, 4)`, others race them and are late, and a third folds the two and makes the root. Each has the shares of its proofs, whatever
    /// order they came in, and what the fees add is within them (Lean `funded_pay_within_fees`).
    #[test]
    fn halves_of_strangers_and_a_fold_of_them_are_paid_their_shares() {
        let [ann, ben, cat, late] = [1, 2, 3, 4].map(|n| [n; 32]);
        let half = |first: u64| [Task::Child(first), Task::Child(first + 1), Task::Fold { first, mid: first + 1, last: first + 1 }];
        let of = |by: Address, l: &[Task]| l.iter().map(|&task| Event::Proved { by: Some(by), task }).collect::<Vec<_>>();
        let top = [Task::Fold { first: 0, mid: 2, last: 3 }, Task::Root { first: 0, last: 3 }];
        for (fees, unit) in [([0; 4], 0), ([12, 12, 12, 11], 0), ([12; 4], 1), ([200_000, 0, 7, 48], 4_167)] {
            for swap in [false, true] {
                let mut a = Attribution::default();
                let mut l = vec![of(ann, &half(0)), of(ben, &half(2))];
                if swap {
                    l.reverse();
                }
                l.extend([of(late, &half(0)), of(late, &half(2)), of(cat, &top), of(late, &top)]);
                // The committee's proofs are the network's own, whose share stays with the operator.
                l.push((0..4).map(|n| Event::Proved { by: None, task: Task::Committee(n) }).collect());
                l.push((0..4).map(|seq| Event::Collected { seq, lamports: fees[seq as usize] }).collect());
                for e in l.into_iter().flatten() {
                    a.apply(e);
                }
                // The fees of a batch are heard once.
                assert_eq!(a.apply(Event::Collected { seq: 0, lamports: 9 }).is_some(), fees[0] == 0);
                let mut a = if fees[0] == 0 { a } else { journaled(&a) };
                let due = a.apply(Event::Settled { next: 4 }).unwrap();
                let all: u64 = if fees[0] == 0 { 9 } else { fees.iter().sum() };
                assert_eq!(unit, all / (pool(4) + 8));
                assert_eq!(due, [(ann, 12), (ben, 12), (cat, 16)].map(|(k, work)| (k, Due { work, lamports: work * unit })));
                let paid: u64 = due.iter().map(|d| d.1.lamports).sum();
                assert!(paid + 8 * unit <= all && all < paid + 8 * unit + pool(4) + 8);
                assert!(a.fees.is_empty() && a.apply(Event::Collected { seq: 3, lamports: 5 }).is_none(), "it is settled");
            }
        }
        assert_eq!(Due { work: 12, lamports: 5 }.at(10), Some(125));
        assert_eq!(Due { work: 2, lamports: 0 }.at(u64::MAX), None);
    }

    /// Fees are for the batches they were paid in: of one that settles alone, and of one that settles by the committee's word.
    #[test]
    fn a_batch_alone_shares_its_own_fees() {
        let mut a = Attribution::default();
        a.apply(Event::Collected { seq: 0, lamports: 100 });
        a.apply(Event::Collected { seq: 1, lamports: 1_001 });
        a.proved(Task::Committee(0), who(0));
        a.proved(Task::Alone(0), who(1));
        a.proved(Task::Committee(1), who(2));
        assert_eq!(a.settled(2), [(0, 2, 66), (1, 1, 33), (2, 2, 1_000)].map(|(k, work, lamports)| (who(k).unwrap(), Due { work, lamports })));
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
        assert_eq!(work(a.settled(2)), [(who(8).unwrap(), 1), (who(9).unwrap(), 1)]);
        // A root that goes too short is made part of a longer one.
        prove(&mut a, 2, 3, |_| who(0));
        prove(&mut a, 2, 5, |_| who(1));
        // The first two leaves and their fold retain their first owner.
        let part = 2 * worth(&Task::Child(2)) + worth(&folds(2, 3)[0]);
        assert_eq!(work(a.settled(6)), [(who(0).unwrap(), part), (who(1).unwrap(), pool(4) - part)]);
        // The sequencer lost a proof with its memory, and somebody made it again.
        a.proved(Task::Committee(6), who(3));
        a.proved(Task::Committee(6), who(4));
        a.proved(Task::Alone(6), None);
        a.proved(Task::Alone(7), who(5));
        assert_eq!(journaled(&a), a);
        assert_eq!(work(a.settled(7)), [(who(3).unwrap(), 2)]);
        assert_eq!(work(a.settled(8)), [(who(5).unwrap(), 1)]);
    }

    #[test]
    fn the_first_prover_keeps_the_entire_range_after_reconstruction() {
        let mut a = Attribution::default();
        prove(&mut a, 3, 6, |_| who(1));
        let before = a.clone();
        let mut a = journaled(&before);
        prove(&mut a, 3, 6, |_| who(2));
        prove(&mut a, 3, 6, |_| None);
        assert_eq!(a, before);
        assert_eq!(work(a.settled(7)), [(who(1).unwrap(), pool(4))]);
    }

    #[test]
    fn the_settled_tree_is_independent_of_arrival_order() {
        let root = Task::Root { first: 0, last: 1 };
        let tasks = [Task::Child(0), Task::Child(1), Task::Fold { first: 0, mid: 1, last: 1 }, root, Task::Alone(0), Task::Alone(1)];
        let paid = |i, units| (who(i).unwrap(), units);
        // Choose each successive task from those left, in all 6! orders. Its maker is fixed.
        for mut rank in 0..720 {
            let mut a = Attribution::default();
            prove(&mut a, 2, 3, |_| who(6));
            let mut left = [0, 1, 2, 3, 4, 5];
            for n in (1..=left.len()).rev() {
                left.swap(rank % n, n - 1);
                rank /= n;
                let i = left[n - 1];
                a.apply(Event::Proved { task: tasks[i], by: who(i as u64) });
            }
            let tree = [paid(0, 2), paid(1, 2), paid(2, 8), paid(3, 8)];
            assert_eq!(work(a.clone().settled(2)), tree);
            a.apply(Event::Selected { task: root });
            let mut together = journaled(&a);
            assert_eq!(work(together.settled(2)), tree);
            assert_eq!(work(together.settled(4)), [paid(6, pool(2))]);

            // The frontier can also advance by two single settlements between observations.
            let mut singles = a.clone();
            singles.apply(Event::Selected { task: Task::Alone(0) });
            assert_eq!(work(journaled(&singles).settled(2)), [paid(4, 1), paid(5, 1)]);
            // The other producer can win either race. Replay the same jump in both cases.
            let mut one = singles.clone();
            one.apply(Event::Observed { next: 2, price: 1 });
            assert_eq!(work(journaled(&one).settled(2)), tree);
            let mut two = a.clone();
            two.apply(Event::Observed { next: 2, price: 1 });
            assert_eq!(work(two.settled(1)), [paid(4, 1)]);
            assert_eq!(work(journaled(&two).settled(2)), [paid(5, 1)]);
            a.apply(Event::GivenUp { first: 0, last: 1 });
            assert_eq!(work(journaled(&a).settled(2)), [paid(4, 1), paid(5, 1)]);

            // Seeing only the first settle retires the crossing root and fold, even after restart.
            assert_eq!(work(singles.settled(1)), [paid(4, 1)]);
            let mut rest = journaled(&singles);
            assert!(rest.of.keys().all(|t| t.first() >= 1));
            assert_eq!(rest.of[&Task::Child(1)], who(1));
            assert_eq!(work(rest.settled(2)), [paid(5, 1)]);
            assert_eq!(work(rest.settled(4)), [paid(6, pool(2))]);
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
            let mut a = journaled(&a);
            let want = if choice == root { (who(0).unwrap(), pool(1)) } else { (who(1).unwrap(), 1) };
            assert_eq!(work(a.settled(1)), [want]);
        }
    }

    #[test]
    fn a_split_tree_is_retired_even_across_restart() {
        let mut a = Attribution::default();
        prove(&mut a, 0, 1, |_| who(0));
        a.selected(Task::Root { first: 0, last: 1 });
        a.proved(Task::Alone(0), who(1));
        assert_eq!(work(a.settled(1)), [(who(1).unwrap(), 1)]);
        let mut a = journaled(&a);
        a.proved(Task::Alone(0), who(2));
        a.proved(Task::Root { first: 0, last: 1 }, who(2));
        assert!(work(a.settled(0)).is_empty());
        assert_eq!(a.of, BTreeMap::from([(Task::Child(1), who(0))]));
        a.proved(Task::Alone(1), who(3));
        assert_eq!(work(a.settled(2)), [(who(3).unwrap(), 1)]);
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

    /// The same ledger receipts may arrive before the confirmed root,
    /// after it, or one on each side. The winning tree and total fees
    /// must agree with the synchronous case, including the division dust.
    #[test]
    fn missing_maker_scripts_in_one_root_can_finish_in_either_order() {
        let root = Task::Root { first: 0, last: 1 };
        let payer = who(6).unwrap();
        let run = |gaps: bool, before: usize, order: [u64; 2]| {
            let mut a = Attribution::default();
            prove(&mut a, 0, 1, who);
            a.proved(Task::Span { first: 0, last: 1 }, who(5));
            a.proved(Task::Committee(0), who(4));
            a.selected(root);
            let mut paid = BTreeMap::<_, Due>::new();
            let mut record = |a: &mut Attribution, event| {
                for (who, d) in a.apply(event).unwrap() {
                    let p = paid.entry(who).or_default();
                    p.work += d.work;
                    p.lamports += d.lamports;
                }
                let compact = journaled(a);
                assert_eq!(*a, compact);
                *a = compact;
            };
            if gaps {
                for seq in order { record(&mut a, Event::Awaiting { seq }); }
            }
            let finish = |n| [
                Event::Credit { seq: n, who: payer, lamports: 964 },
                Event::Collected { seq: n, lamports: 23 + n * 3 },
            ];
            if !gaps {
                for n in order { for event in finish(n) { record(&mut a, event); } }
            }
            record(&mut a, Event::Observed { next: 2, price: 13 });
            for i in 0..=2 {
                if before == i { record(&mut a, Event::Settled { next: 2 }); }
                if i == 2 || !gaps { continue; }
                let seq = order[i];
                for e in finish(seq) {
                    record(&mut a, e);
                    assert_eq!(a.apply(e), None);
                }
                record(&mut a, Event::Recovered { seq });
                assert_eq!(a.apply(Event::Recovered { seq }), None);
                assert_eq!(a.apply(Event::Awaiting { seq }), None);
            }
            assert_eq!(a.len(), 0);
            assert_eq!(paid[&payer], Due { work: 0, lamports: 1928 });
            assert_eq!(paid.values().map(|d| d.work).sum::<u64>(), 22);
            assert_eq!(paid.values().map(|d| d.lamports).sum::<u64>(), 1928 + 22 * 2);
            assert!(!paid.contains_key(&who(5).unwrap()));
            paid
        };
        let control = run(false, 0, [0, 1]);
        for order in [[0, 1], [1, 0]] {
            for before in 0..=2 { assert_eq!(run(true, before, order), control); }
        }
    }

    #[test]
    fn idle_direct_span_pays_once_across_a_restart() {
        let mut a = Attribution::default();
        let span = Task::Span { first: 0, last: 3 };
        a.proved(span, who(0));
        a.proved(Task::Alone(0), who(1));
        prove(&mut a, 0, 3, |_| who(2));
        a.selected(span);
        assert_eq!(journaled(&a), a);
        a.apply(Event::Observed { next: 4, price: 10 });
        let mut b = journaled(&a);
        assert_eq!(work(b.settled(4)), [(who(0).unwrap(), 1)]);
        assert!(b.settled(4).is_empty());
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
        assert_eq!(work(a.settled(6)).iter().map(|p| p.1).sum::<u64>(), pool(6) + worth(&Task::Committee(3)));
        a.selected(Task::Alone(6));
        assert_eq!((a.changes().count(), journaled(&a)), (a.len() + 2, a.clone()));
        // A fold that is not one, a root that ends before it begins, and kinds that there are not.
        let numbers = |kind: u8, ns: &[u64]| [&[0, kind][..], &ns.iter().flat_map(|n| n.to_le_bytes()).collect::<Vec<_>>(), &[0]].concat();
        for b in [numbers(3, &[4, 4, 5]), numbers(3, &[4, 6, 5]), numbers(4, &[5, 4]), numbers(5, &[1]), vec![4, 0, 0, 0, 0, 0, 0, 0, 0]] {
            assert_eq!(Event::take(&mut &b[..]), None, "{b:?}");
        }
        assert!(Event::take(&mut &numbers(3, &[4, 5, 5])[..]).is_some() && Event::take(&mut &numbers(4, &[5, 5])[..]).is_some());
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

    /// `lock_stakes` uses the same strict `> 2/3` quorum threshold as `dsig_solana_wire::finality::quorum`,
    /// including exact `3s = 2t` / `3s = 2t + 1` boundaries and `u64::MAX` totals without overflow.
    #[test]
    fn lock_stakes_matches_finality_quorum_at_the_edge() {
        use dsig_solana_wire::finality::quorum;
        use panzk_zkvm::solana_squared::blind_seq::Weights;

        let check = |signed: u64, total: u64| {
            let w = Weights { total, of: vec![signed, total - signed], before: vec![] };
            let got = lock_stakes(&w, [0]);
            let want = quorum(signed, total);
            assert_eq!(got.is_ok(), want, "signed={signed} total={total}");
            if want {
                assert_eq!(got.unwrap(), vec![signed, 0]);
            }
            // Repeated seat indices must not double-count stake.
            assert_eq!(lock_stakes(&w, [0, 0]).is_ok(), want, "dup signed={signed} total={total}");
        };
        for total in 0..=24u64 {
            for signed in 0..=total {
                check(signed, total);
            }
        }
        let two_thirds_max = (u64::MAX / 3) * 2;
        for (signed, total) in [
            (2, 3),
            (3, 3),
            (66, 99),
            (67, 99),
            (two_thirds_max, u64::MAX),
            (two_thirds_max + 1, u64::MAX),
            (u64::MAX, u64::MAX),
        ] {
            check(signed, total);
        }
        // Earliest certifying predecessor view wins even when the post-conviction view also certifies.
        let w = Weights { total: 9, of: vec![5, 4, 0], before: vec![(12, vec![5, 4, 3])] };
        assert_eq!(lock_stakes(&w, [0, 1, 2]).unwrap(), vec![5, 4, 3]);
        // Only seats 0 and 1 (sum 9 of 12 -> 3*9=27 > 2*12=24) still certify under the earlier view.
        assert_eq!(lock_stakes(&w, [0, 1]).unwrap(), vec![5, 4, 0]);
        // Seats 0 and 2 (sum 8 of 12 -> 3*8 = 2*12) fail the earlier view and also fail the later view (sum 5 of 9).
        assert!(lock_stakes(&w, [0, 2]).is_err());
        // A lock formed after conviction (sum 7 of 9 -> 21 > 18, but 7 of 12 -> 21 < 24) falls through to the current view.
        let post = Weights { total: 9, of: vec![5, 2, 2, 0], before: vec![(12, vec![5, 2, 2, 3])] };
        assert_eq!(lock_stakes(&post, [0, 1]).unwrap(), vec![5, 2, 0, 0]);
    }
}

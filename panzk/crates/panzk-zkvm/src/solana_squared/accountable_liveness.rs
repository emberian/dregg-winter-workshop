// SPDX-License-Identifier: AGPL-3.0-or-later
//! Who keeps silent pays, and whoever proves goes on (Lean `PanZk.Zkvm.AccountableLiveness`).
//!
//! * [`Bonds`]: `t` of `n` seats open an entry. When its slots are over and fewer than `t` valid shares are on record, [`Bonds::audit`] takes stake from
//!   every seat with a vote that has none there, by the square of its streak. A seat whose share is there pays nothing. Up to half goes to
//!   the senders who waited, and the rest is burnt. There is one audit in an epoch at most.
//! * [`Answered`]: the seats whose shares were checked, of a flow batch ([`Answered::flow`]) or of a sealed entry's ticket ([`Answered::ticket`]). Nothing else makes one.
//! * [`Desk`]: a queue whose batches are one settler's turn until the oldest entry has waited for half the window, and then anybody's with a proof
//!   ([`Desk::settle`]). It can be frozen only when that entry has waited for the whole window.
//!
//! A share counts only when it is checked by a key of the seat's that was there before the batch: a ticket's release by the seat's column of that ticket, and a share of a flow batch by the
//! seat's key of that batch's slot, with its proof ([`super::flow_share_proof`]). A seat's signature of other numbers is no share. A flow key without such keys has no shares that count.

use std::collections::BTreeSet;

use super::flow_curve::{FlowBatchAggregate, FlowBatchShare, FlowEpochKey, Q0, Q1, flow_share_signing_message, verify_seat_signature};
use super::flow_share_proof::{FlowShareKeys, FlowShareProof, verify_flow_share};
use super::slot_encrypt::{
    Release, Setup,
    dirfree::check_release_against_u,
    ggm_envelope::{SingleUseTicketColumn, verify_single_use_column},
};

pub type Key = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// Numbers that no vault is opened with, or that leave 64 bits.
    Parameters,
    /// The answers are of another batch, or of another committee.
    OtherBatch,
    /// The seats have time until this slot, and it too.
    SlotsLeft { until: u64 },
    /// The epoch had its audit, or a later one had.
    EpochAudited { next: u64 },
    /// So many shares open the batch.
    Enough { got: usize, need: usize },
    Frozen,
    NotFrozen,
    /// A slot before the last instruction's.
    Past,
    /// It is `leader`'s turn: the oldest entry has not waited for half the window, or none waits.
    NotYourTurn { leader: Key },
    /// The batch ends before the queue's place, or beyond what is resolved.
    Range,
    /// An entry that the batch leaves behind is older than the window.
    LeavesBehind,
    /// More goes out than came in.
    Uncovered,
    Proof,
    /// Nobody freezes the vault yet.
    Early,
    NoFee,
}

/// Lean `Rule`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rule {
    /// Valid shares that open an entry.
    pub t: usize,
    /// Slots that the seats have for it.
    pub keys: u64,
    /// A seat whose streak squared is this has nothing left.
    pub quotient: u64,
    /// What a streak grows by at an audit at which the seat is silent. It falls by one at one at which it answers, and in an epoch without any.
    pub rise: u64,
    /// With less stake a seat has no vote.
    pub least: u64,
    /// The most that a sender is paid for one wait.
    pub comp: u64,
    /// Slots of an epoch.
    pub epoch: u64,
}

/// What a seat with this stake and streak pays (Lean `leak`): `stake * streak² / quotient`, rounded up, and no more than it has.
pub fn leak(quotient: u64, stake: u64, streak: u64) -> u64 {
    let square = u128::from(streak) * u128::from(streak);
    if square >= u128::from(quotient) {
        return stake;
    }
    // The square is below 2^64, so the product and the rounding stay below 2^128.
    (u128::from(stake) * square).div_ceil(u128::from(quotient)) as u64
}

/// The batch that shares are of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchId {
    Flow { venue: Key, log_seq: u64 },
    Ticket { epoch: u64, slab: u32, ticket: u32 },
}

/// The seats whose valid share of a batch is on record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Answered {
    batch: BatchId,
    need: usize,
    seats: Vec<bool>,
}

impl Answered {
    /// Of the flow batch `log_seq` whose orders sum to `sum`: each share with the proof that it is its seat's, by that seat's key in `checks`. A share that is another batch's or nobody's is
    /// passed over, and so is one that its seat signed and that its key does not prove: whoever sends one takes nothing from the seats that answered, and a seat that signs other numbers than its
    /// share has not answered. Of a batch that `checks` has no keys for nobody's share can be told, and nobody is audited.
    pub fn flow(key: &FlowEpochKey, checks: &FlowShareKeys, sum: &FlowBatchAggregate, log_seq: u64, shares: &[(FlowBatchShare, FlowShareProof)]) -> Result<Self, Refused> {
        let (n, venue) = (key.seat_pubkeys.len(), sum.venue_id);
        // Every signature is good under a key of zeros, and a key in two seats would answer for both.
        let keys: BTreeSet<_> = key.seat_pubkeys.iter().collect();
        if keys.len() != n || keys.contains(&[0; 32]) || key.seat_weights.len() != n || !(1..=n as u64).contains(&key.threshold_weight) || checks.keys.len() != n || !checks.covers(log_seq) {
            return Err(Refused::Parameters);
        }
        let mut seats = vec![false; n];
        for (s, proof) in shares {
            let Some(pubkey) = key.seat_pubkeys.get(usize::from(s.seat)) else { continue };
            if seats[usize::from(s.seat)] {
                continue;
            }
            if s.venue_id == venue
                && s.log_seq == log_seq
                && s.d_share.iter().all(|c| c[0] < Q0 && c[1] < Q1)
                && verify_seat_signature(pubkey, &flow_share_signing_message(&venue, log_seq, s.seat, &s.d_share), &s.signature)
                && verify_flow_share(checks, sum, s, proof)
            {
                seats[usize::from(s.seat)] = true;
            }
        }
        Ok(Self { batch: BatchId::Flow { venue, log_seq }, need: key.threshold_weight as usize, seats })
    }

    /// Of the ticket that an entry is sealed to: each release with the seat's column of that ticket. `roots` are the slab's, by seat, and `t` of them open it.
    pub fn ticket(
        setup: &Setup,
        t: usize,
        (epoch, slab, ticket): (u64, u32, u32),
        tickets: u32,
        roots: &[[u8; 32]],
        shares: &[(SingleUseTicketColumn, Release)],
    ) -> Result<Self, Refused> {
        if !(1..=roots.len()).contains(&t) || !tickets.is_power_of_two() || ticket >= tickets {
            return Err(Refused::Parameters);
        }
        let mut seats = vec![false; roots.len()];
        for (column, release) in shares {
            let Some(root) = roots.get(column.member).filter(|_| release.member == column.member) else { continue };
            if seats[column.member] {
                continue;
            }
            if verify_single_use_column(setup, epoch, slab, ticket, tickets, root, column).is_ok_and(|u| check_release_against_u(setup, &u, release).is_ok()) {
                seats[column.member] = true;
            }
        }
        Ok(Self { batch: BatchId::Ticket { epoch, slab, ticket }, need: t, seats })
    }

    pub fn count(&self) -> usize {
        self.seats.iter().filter(|s| **s).count()
    }

    /// A bit a seat, the lowest first.
    pub fn bitmask(&self) -> Vec<u8> {
        self.seats.chunks(8).map(|c| c.iter().enumerate().fold(0, |b, (i, s)| b | u8::from(*s) << i)).collect()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Seat {
    pub stake: u64,
    pub streak: u64,
}

/// The seats' bonds (Lean `Bonds`). What they had when the vault was opened is in them, in rebates and in what was burnt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bonds {
    rule: Rule,
    seats: Vec<Seat>,
    /// The first epoch that may still be audited.
    next: u64,
    rebated: u64,
    burnt: u64,
}

/// What L1 has of a batch that is audited, besides the shares.
#[derive(Clone, Copy, Debug)]
pub struct Record<'a> {
    pub batch: BatchId,
    /// The slot its time is counted from.
    pub posted: u64,
    pub now: u64,
    /// Who waited for it.
    pub senders: &'a [Key],
}

/// What an audit took and where it went.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Audited {
    /// By seat.
    pub debits: Vec<u64>,
    /// To each sender of the record.
    pub rebate: u64,
    pub burnt: u64,
    /// Seats that had a vote before it and have none now.
    pub ejected: Vec<usize>,
}

impl Bonds {
    pub fn open(rule: Rule, stakes: &[u64]) -> Result<Self, Refused> {
        let sum = stakes.iter().try_fold(0u64, |a, s| a.checked_add(*s));
        if sum.is_none() || !(1..=stakes.len()).contains(&rule.t) || [rule.quotient, rule.rise, rule.least, rule.epoch].contains(&0) {
            return Err(Refused::Parameters);
        }
        Ok(Self { rule, seats: stakes.iter().map(|&stake| Seat { stake, streak: 0 }).collect(), next: 0, rebated: 0, burnt: 0 })
    }

    pub fn seats(&self) -> &[Seat] {
        &self.seats
    }
    pub fn rebated(&self) -> u64 {
        self.rebated
    }
    pub fn burnt(&self) -> u64 {
        self.burnt
    }
    /// Stake, rebates and what was burnt: always what the vault was opened with.
    pub fn total(&self) -> u64 {
        self.seats.iter().map(|s| s.stake).sum::<u64>() + self.rebated + self.burnt
    }

    pub fn active(&self, seat: usize) -> bool {
        self.seats.get(seat).is_some_and(|s| s.stake >= self.rule.least)
    }

    /// The seats that a new key is dealt to, and how many of them open. What was sealed to the old key still needs `t` of the old seats.
    pub fn next_committee(&self, quorum: impl Fn(usize) -> usize) -> Option<(Vec<usize>, usize)> {
        let seats: Vec<usize> = (0..self.seats.len()).filter(|i| self.active(*i)).collect();
        let t = quorum(seats.len());
        (1..=seats.len()).contains(&t).then_some((seats, t))
    }

    /// The audit of missing shares, which anybody asks for (Lean `auditMissingShares`).
    pub fn audit(&mut self, record: &Record, answered: &Answered) -> Result<Audited, Refused> {
        let Rule { t, keys, quotient, rise, least, comp, epoch } = self.rule;
        if answered.batch != record.batch || answered.seats.len() != self.seats.len() || answered.need != t {
            return Err(Refused::OtherBatch);
        }
        let until = record.posted.checked_add(keys).ok_or(Refused::Parameters)?;
        if record.now <= until {
            return Err(Refused::SlotsLeft { until });
        }
        let at = until / epoch;
        let quiet = at.checked_sub(self.next).ok_or(Refused::EpochAudited { next: self.next })?;
        let next = at.checked_add(1).ok_or(Refused::Parameters)?;
        let got = answered.count();
        if got >= t {
            return Err(Refused::Enough { got, need: t });
        }

        let mut out = Audited { debits: vec![0; self.seats.len()], rebate: 0, burnt: 0, ejected: vec![] };
        let mut pool = 0u64;
        for (i, seat) in self.seats.iter_mut().enumerate() {
            let rested = seat.streak.saturating_sub(quiet);
            if answered.seats[i] || seat.stake < least {
                seat.streak = rested.saturating_sub(1);
                continue;
            }
            seat.streak = rested.saturating_add(rise);
            let debit = leak(quotient, seat.stake, seat.streak);
            seat.stake -= debit;
            // No more than all the stake, which `open` found to be in 64 bits.
            pool += debit;
            out.debits[i] = debit;
            if seat.stake < least {
                out.ejected.push(i);
            }
        }
        let senders = record.senders.len() as u64;
        out.rebate = (pool / 2).checked_div(senders).unwrap_or(0).min(comp);
        out.burnt = pool - out.rebate * senders;
        self.rebated += out.rebate * senders;
        self.burnt += out.burnt;
        self.next = next;
        Ok(out)
    }
}

/// How a vault's batches are timed, in slots of L1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Times {
    /// An entry waits no longer than this while batches settle. From half of it on anybody settles.
    pub window: u64,
    /// Slots between two entries' at least.
    pub gap: u64,
    /// A vault can be frozen when no batch was settled for the two together.
    pub lease: u64,
    pub wind: u64,
}

impl Times {
    pub fn takeover(&self) -> u64 {
        self.window / 2
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    pub sender: Key,
    pub lamports: u64,
    /// What it pays whoever settles it.
    pub fee: u64,
    /// The slot its waiting is counted from.
    pub from: u64,
}

/// A batch that somebody proved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProveForced<'a> {
    pub who: Key,
    pub inbox: usize,
    pub root: Key,
    /// Of the exits: their digest, and lamports.
    pub exits: Key,
    pub out: u64,
    pub proof: &'a [u8],
}

/// What a batch's proof is of. `who` is in it, so nobody else is paid for a proof they saw. Which vault it is of is the verifier's to bind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    pub who: Key,
    pub from: (Key, usize),
    pub to: (Key, usize),
    pub exits: Key,
    pub out: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Paid {
    pub who: Key,
    /// The fees of the entries it took.
    pub fees: u64,
    /// For a late batch, out of the bond of those whose turn it was.
    pub bounty: u64,
}

/// The queue with its two windows (Lean `Desk`, `Step`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Desk {
    times: Times,
    /// What a late batch earns for each entry besides its fee.
    rate: u64,
    entries: Vec<Entry>,
    inbox: usize,
    root: Key,
    settled_at: u64,
    clock: u64,
    frozen: bool,
    taken: u64,
    posted_lamports: u64,
    out: u64,
    bond: u64,
    earned: u64,
    funded: u64,
}

impl Desk {
    pub fn open(times: Times, rate: u64, root: Key, now: u64, bond: u64) -> Self {
        Self { times, rate, entries: vec![], inbox: 0, root, settled_at: now, clock: now, frozen: false, taken: 0, posted_lamports: 0, out: 0, bond, earned: 0, funded: bond }
    }

    pub fn frozen(&self) -> bool {
        self.frozen
    }
    pub fn inbox(&self) -> usize {
        self.inbox
    }
    pub fn root(&self) -> Key {
        self.root
    }
    pub fn bond(&self) -> u64 {
        self.bond
    }
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }
    /// Fees of entries that wait, the bond, and what was paid of both: always what was put in.
    pub fn purse(&self) -> (u64, u64) {
        (self.entries[self.inbox..].iter().map(|e| e.fee).sum::<u64>() + self.bond + self.earned, self.funded)
    }

    fn tick(&self, now: u64) -> Result<(), Refused> {
        if now < self.clock { Err(Refused::Past) } else { Ok(()) }
    }

    /// Whether the oldest entry that no batch took has waited for `slots`.
    fn waited(&self, now: u64, slots: u64) -> Option<bool> {
        self.entries.get(self.inbox).map(|e| now.checked_sub(e.from).is_some_and(|w| w >= slots))
    }

    /// Whether anybody may settle in this slot.
    pub fn open_to_all(&self, now: u64) -> bool {
        !self.frozen && self.waited(now, self.times.takeover()) == Some(true)
    }

    /// The slot that the new entry's waiting is counted from.
    pub fn post(&mut self, now: u64, sender: Key, lamports: u64, fee: u64) -> Result<u64, Refused> {
        self.tick(now)?;
        if self.frozen {
            return Err(Refused::Frozen);
        }
        let from = match self.entries.last() {
            Some(e) => e.from.checked_add(self.times.gap).ok_or(Refused::Parameters)?.max(now),
            None => now,
        };
        let funded = self.funded.checked_add(fee).ok_or(Refused::Parameters)?;
        // All that was ever posted is in 64 bits, so what a batch takes is.
        self.posted_lamports = self.posted_lamports.checked_add(lamports).ok_or(Refused::Parameters)?;
        self.funded = funded;
        self.entries.push(Entry { sender, lamports, fee, from });
        self.clock = now;
        Ok(from)
    }

    /// A batch of the entries up to `batch.inbox`, the first `resolved` of the queue being resolved. It is `leader`'s until the oldest entry has waited for half the window. From then on it is
    /// anybody's that takes that entry, and is paid out of the bond besides.
    pub fn settle(&mut self, now: u64, leader: Key, resolved: usize, batch: &ProveForced, verify: impl FnOnce(&Statement, &[u8]) -> bool) -> Result<Paid, Refused> {
        self.tick(now)?;
        if self.frozen {
            return Err(Refused::Frozen);
        }
        let late = self.open_to_all(now);
        if batch.who != leader && !late {
            return Err(Refused::NotYourTurn { leader });
        }
        if batch.inbox < self.inbox || batch.inbox > resolved.min(self.entries.len()) || (batch.who != leader && batch.inbox == self.inbox) {
            return Err(Refused::Range);
        }
        if self.entries.get(batch.inbox).is_some_and(|e| now.saturating_sub(e.from) > self.times.window) {
            return Err(Refused::LeavesBehind);
        }
        let took = &self.entries[self.inbox..batch.inbox];
        let taken = self.taken + took.iter().map(|e| e.lamports).sum::<u64>();
        let out = self.out.checked_add(batch.out).filter(|o| *o <= taken).ok_or(Refused::Uncovered)?;
        let statement = Statement { who: batch.who, from: (self.root, self.inbox), to: (batch.root, batch.inbox), exits: batch.exits, out: batch.out };
        if !verify(&statement, batch.proof) {
            return Err(Refused::Proof);
        }
        let fees = took.iter().map(|e| e.fee).sum();
        let bounty = if late { self.rate.saturating_mul(took.len() as u64).min(self.bond) } else { 0 };
        self.bond -= bounty;
        self.earned += fees + bounty;
        (self.inbox, self.root, self.settled_at, self.clock, self.taken, self.out) = (batch.inbox, batch.root, now, now, taken, out);
        Ok(Paid { who: batch.who, fees, bounty })
    }

    /// The end of a vault that nobody proves for: the slots since the last batch are over, and the oldest entry that waits, if one does, has waited for the whole window.
    pub fn freeze(&mut self, now: u64) -> Result<(), Refused> {
        self.tick(now)?;
        if self.frozen {
            return Err(Refused::Frozen);
        }
        let over = u128::from(self.settled_at) + u128::from(self.times.lease) + u128::from(self.times.wind) < u128::from(now);
        if !over || self.waited(now, self.times.window) == Some(false) {
            return Err(Refused::Early);
        }
        (self.frozen, self.clock) = (true, now);
        Ok(())
    }

    /// The fee of an entry that no batch of a frozen vault will take, back to its sender, once.
    pub fn refund(&mut self, i: usize) -> Result<Paid, Refused> {
        if !self.frozen {
            return Err(Refused::NotFrozen);
        }
        let e = self.entries.get_mut(i).filter(|e| i >= self.inbox && e.fee > 0).ok_or(Refused::NoFee)?;
        let fees = std::mem::take(&mut e.fee);
        self.earned += fees;
        Ok(Paid { who: e.sender, fees, bounty: 0 })
    }
}

#[cfg(test)]
mod tests {
    use super::super::flow_curve::{FLOW_DEGREE, FLOW_RANK, FlowKeyDeal, derive_seat_pubkey_and_sign};
    use super::super::slot_encrypt::ggm_envelope::GgmTicketMaster;
    use super::*;

    const RULE: Rule = Rule { t: 3, keys: 10, quotient: 64, rise: 2, least: 500, comp: 30, epoch: 100 };

    fn answers(t: usize, n: usize, who: impl Fn(usize) -> bool) -> Answered {
        Answered { batch: BatchId::Flow { venue: [1; 32], log_seq: 0 }, need: t, seats: (0..n).map(who).collect() }
    }
    fn record(posted: u64, now: u64, senders: &[Key]) -> Record<'_> {
        Record { batch: BatchId::Flow { venue: [1; 32], log_seq: 0 }, posted, now, senders }
    }

    /// The numbers of Lean `tooth_two_of_four_withhold`.
    #[test]
    fn two_of_four_withhold() {
        let mut b = Bonds::open(RULE, &[1000; 4]).unwrap();
        let two = answers(3, 4, |i| i < 2);
        let want = [([1000, 1000, 937, 937], 30, 96), ([1000, 1000, 702, 702], 60, 536), ([1000, 1000, 307, 307], 90, 1296), ([1000, 1000, 307, 307], 90, 1296)];
        for (e, (stakes, rebated, burnt)) in want.into_iter().enumerate() {
            let posted = 100 * e as u64;
            let a = b.audit(&record(posted, posted + 11, &[[9; 32]]), &two).unwrap();
            assert_eq!(b.seats().iter().map(|s| s.stake).collect::<Vec<_>>(), stakes);
            assert_eq!((b.rebated(), b.burnt(), b.total()), (rebated, burnt, 4000));
            assert_eq!(a.ejected, if e == 2 { vec![2, 3] } else { vec![] });
        }
        assert_eq!(b.next_committee(FlowKeyDeal::default_supermajority_threshold), Some((vec![0, 1], 2)));
    }

    #[test]
    fn when_an_audit_is_refused() {
        let mut b = Bonds::open(RULE, &[1000; 4]).unwrap();
        let (two, three) = (answers(3, 4, |i| i < 2), answers(3, 4, |i| i < 3));
        assert_eq!(b.audit(&record(0, 10, &[]), &two), Err(Refused::SlotsLeft { until: 10 }));
        assert_eq!(b.audit(&record(0, 11, &[]), &three), Err(Refused::Enough { got: 3, need: 3 }));
        assert_eq!(b.audit(&record(0, 11, &[]), &answers(2, 4, |_| false)), Err(Refused::OtherBatch));
        assert_eq!(b.audit(&record(0, 11, &[]), &answers(3, 5, |_| false)), Err(Refused::OtherBatch));
        let other = Record { batch: BatchId::Flow { venue: [1; 32], log_seq: 1 }, ..record(0, 11, &[]) };
        assert_eq!(b.audit(&other, &two), Err(Refused::OtherBatch));
        assert_eq!(b.total(), 4000);
        // Many entries of one epoch cost a seat what one does.
        b.audit(&record(0, 11, &[]), &two).unwrap();
        let once = b.clone();
        assert_eq!(b.audit(&record(80, 99, &[]), &two), Err(Refused::EpochAudited { next: 1 }));
        assert_eq!(b, once);
        assert_eq!(b.audit(&record(u64::MAX, u64::MAX, &[]), &two), Err(Refused::Parameters));
    }

    /// Over many committees: who answers keeps all, who withholds in a row is out in time, and nothing is lost.
    #[test]
    fn whatever_t_and_n_are() {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let mut draw = |m: u64| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x % m
        };
        for _ in 0..300 {
            let n = 1 + draw(40) as usize;
            let t = 1 + draw(n as u64) as usize;
            let rule = Rule { t, keys: draw(50), quotient: 1 + draw(5000), rise: 1 + draw(4), least: 1 + draw(1000), comp: draw(100), epoch: 1 + draw(300) };
            let stakes: Vec<u64> = (0..n).map(|_| draw(1 << 40)).collect();
            let mut b = Bonds::open(rule, &stakes).unwrap();
            // The first n - t + 1 seats withhold, and the others answer or not.
            let w = n - t + 1;
            let mut k = 0u64;
            while (k * rule.rise).pow(2) < rule.quotient {
                let honest = n - 1;
                let a = answers(t, n, |i| i >= w && (i == honest || (i as u64 + k).is_multiple_of(2)));
                let before = b.clone();
                let senders = vec![[3; 32]; draw(5) as usize];
                let posted = k * rule.epoch;
                let out = b.audit(&record(posted, posted + rule.keys + 1, &senders), &a).unwrap();
                for i in 0..n {
                    let silent = before.active(i) && !a.seats[i];
                    assert_eq!(b.seats[i].stake < before.seats[i].stake, silent);
                    assert_eq!(b.seats[i].stake + out.debits[i], before.seats[i].stake);
                }
                assert!(out.rebate <= rule.comp && out.rebate * senders.len() as u64 <= out.debits.iter().sum::<u64>() / 2);
                assert_eq!(b.total(), stakes.iter().sum::<u64>());
                k += 1;
            }
            assert!((0..w).all(|i| !b.active(i)));
            if w < n {
                assert_eq!(b.seats[n - 1].stake, stakes[n - 1]);
            }
        }
    }

    #[test]
    fn a_leak_at_the_ends_of_64_bits() {
        assert_eq!(leak(u64::MAX, u64::MAX, u64::MAX), u64::MAX);
        assert_eq!(leak(u64::MAX, u64::MAX, u64::from(u32::MAX)), u64::from(u32::MAX).pow(2));
        assert_eq!(leak(u64::MAX, 1, 1), 1);
        assert_eq!(leak(64, 0, 3), 0);
        assert_eq!(Bonds::open(RULE, &[u64::MAX, 1, 1]), Err(Refused::Parameters));
        assert_eq!(Bonds::open(RULE, &[1; 2]), Err(Refused::Parameters));
    }

    #[test]
    fn shares_of_a_flow_batch() {
        let deal = FlowKeyDeal::deal_seeded([7; 32], 4, 3, 0, 1).unwrap();
        let checks = FlowShareKeys::deal(&deal, 8, 2).unwrap();
        let provers: Vec<_> = deal.seat_secrets.iter().map(|s| s.share_prover(8, 2).unwrap()).collect();
        let venue = [5; 32];
        let agg = FlowBatchAggregate { venue_id: venue, order_count: 1, u_sum: [[[3, 4]; FLOW_DEGREE]; FLOW_RANK], w_sum: [[0; 2]; FLOW_DEGREE] };
        let made: Vec<_> = (0..4).map(|i| deal.seat_secrets[i].partial_decrypt_in_slot(&provers[i], &agg, 9).unwrap()).collect();
        let of = |i: usize| (made[i].clone(), deal.seat_secrets[i].prove_share(&provers[i], &agg, &made[i]).unwrap());
        // Seat 0 answers twice; what is said to be seat 2's is seat 1's; seat 3's was changed on the way.
        let (mut posed, mut changed) = (of(1), of(3));
        posed.0.seat = 2;
        changed.0.d_share[0][0] ^= 1;
        let mut nobody = of(1);
        nobody.0.seat = 77;
        let a = Answered::flow(&deal.epoch_key, &checks, &agg, 9, &[of(0), posed, changed, nobody, of(0), of(1)]).unwrap();
        assert_eq!((a.count(), a.bitmask()), (2, vec![0b11]));
        assert_eq!(Answered::flow(&deal.epoch_key, &checks, &agg, 8, &[of(0)]).unwrap().count(), 0);
        let mut open = deal.epoch_key.clone();
        open.seat_pubkeys[2] = [0; 32];
        assert_eq!(Answered::flow(&open, &checks, &agg, 9, &[]), Err(Refused::Parameters));
        assert_eq!(Answered::flow(&deal.epoch_key, &FlowShareKeys { keys: checks.keys[..3].to_vec(), ..checks.clone() }, &agg, 9, &[]), Err(Refused::Parameters));
        assert_eq!(Answered::flow(&deal.epoch_key, &checks, &agg, 10, &[]), Err(Refused::Parameters));

        let mut b = Bonds::open(RULE, &[1000; 4]).unwrap();
        let r = Record { batch: BatchId::Flow { venue, log_seq: 9 }, posted: 0, now: 11, senders: &[] };
        assert_eq!(b.audit(&r, &a).unwrap().debits, [0, 0, 63, 63]);
    }

    /// Two seats of four keep an opening from happening, and each puts numbers of its own on record under its own signature. That is no answer: they pay as the silent do, and the seats whose
    /// shares their keys prove pay nothing. Counted by signature alone the four would be enough, and nobody could be audited.
    #[test]
    fn a_seat_that_signs_other_numbers_has_not_answered() {
        let deal = FlowKeyDeal::deal_seeded([9; 32], 4, 3, 0, 1).unwrap();
        let checks = FlowShareKeys::deal(&deal, 4, 1).unwrap();
        let provers: Vec<_> = deal.seat_secrets.iter().map(|s| s.share_prover(4, 1).unwrap()).collect();
        let agg = FlowBatchAggregate { venue_id: [6; 32], order_count: 2, u_sum: [[[5, 9]; FLOW_DEGREE]; FLOW_RANK], w_sum: [[0; 2]; FLOW_DEGREE] };
        let made: Vec<_> = (0..4).map(|i| deal.seat_secrets[i].partial_decrypt_in_slot(&provers[i], &agg, 4).unwrap()).collect();
        let proofs: Vec<_> = (0..4).map(|i| deal.seat_secrets[i].prove_share(&provers[i], &agg, &made[i]).unwrap()).collect();
        let signs = |i: usize, change: &dyn Fn(&mut FlowBatchShare)| {
            let mut s = made[i].clone();
            change(&mut s);
            s.signature = derive_seat_pubkey_and_sign(&deal.seat_secrets[i].signing_secret, Some(&flow_share_signing_message(&s.venue_id, s.log_seq, s.seat, &s.d_share))).1;
            s
        };
        // Seat 2 signs numbers out of nothing, and seat 3 its share with one number of 512 moved by one. Each shows the proof of its true share with them.
        let noise = signs(2, &|s| s.d_share.iter_mut().enumerate().for_each(|(i, c)| *c = [i as u64 * 7 + 1, i as u64 * 11 + 2]));
        let near = signs(3, &|s| s.d_share[255][1] = (s.d_share[255][1] + 1) % Q1);
        let on_record = [(made[0].clone(), proofs[0].clone()), (made[1].clone(), proofs[1].clone()), (noise.clone(), proofs[2].clone()), (near.clone(), proofs[3].clone())];
        // Their signatures are good, and nothing opens.
        for s in [&noise, &near] {
            assert!(verify_seat_signature(&deal.epoch_key.seat_pubkeys[usize::from(s.seat)], &flow_share_signing_message(&s.venue_id, s.log_seq, s.seat, &s.d_share), &s.signature));
        }
        let shares: Vec<_> = on_record.iter().map(|x| x.0.clone()).collect();
        assert!(super::super::flow_curve::reconstruct_excess_demand(&deal.epoch_key, &agg, 4, &shares).is_err());
        let a = Answered::flow(&deal.epoch_key, &checks, &agg, 4, &on_record).unwrap();
        assert_eq!((a.count(), a.bitmask()), (2, vec![0b0011]));
        let mut b = Bonds::open(RULE, &[1000; 4]).unwrap();
        let r = Record { batch: BatchId::Flow { venue: [6; 32], log_seq: 4 }, posted: 0, now: 11, senders: &[[2; 32]] };
        let out = b.audit(&r, &a).unwrap();
        assert_eq!((out.debits, b.total()), (vec![0, 0, 63, 63], 4000));
        // With the true shares of all four on record the batch is open, and there is nothing to audit.
        let all: Vec<_> = (0..4).map(|i| (made[i].clone(), proofs[i].clone())).collect();
        let a = Answered::flow(&deal.epoch_key, &checks, &agg, 4, &all).unwrap();
        assert_eq!(Bonds::open(RULE, &[1000; 4]).unwrap().audit(&r, &a), Err(Refused::Enough { got: 4, need: 3 }));
    }

    #[test]
    fn shares_of_a_ticket() {
        let (setup, at, tickets) = (Setup::new_single_use([0x51; 32], 4).unwrap(), (7u64, 3u32, 2u32), 4);
        let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, at.0, [i as u8 + 1; 32])).collect();
        let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, at.1, tickets).unwrap()).collect();
        let roots: Vec<_> = trees.iter().map(|t| t.root()).collect();
        let mut of = |i: usize, ticket: u32| (trees[i].open_column(ticket).unwrap(), masters[i].release_and_puncture(&setup, at.1, ticket).unwrap().into_release());
        // Seat 1 releases another ticket's key, and seat 2 shows seat 3's column with its own release.
        let (zero, one, two, three) = (of(0, 2), of(1, 1), of(2, 2), of(3, 2));
        let wrong_key = (trees[1].open_column(2).unwrap(), one.1.clone());
        let mixed = (three.0.clone(), two.1.clone());
        let a = Answered::ticket(&setup, 3, at, tickets, &roots, &[zero.clone(), one, wrong_key, mixed]).unwrap();
        assert_eq!((a.count(), a.bitmask()), (1, vec![1]));
        assert_eq!(Answered::ticket(&setup, 3, at, tickets, &roots, &[zero, two, three]).unwrap().count(), 3);
        let mut b = Bonds::open(RULE, &[1000; 4]).unwrap();
        let r = Record { batch: BatchId::Ticket { epoch: 7, slab: 3, ticket: 2 }, posted: 0, now: 11, senders: &[[2; 32]] };
        assert_eq!(b.audit(&r, &a).unwrap().debits, [0, 63, 63, 63]);
    }

    const TIMES: Times = Times { window: 100, gap: 1, lease: 20, wind: 10 };
    const LEADER: Key = [1; 32];
    const OTHER: Key = [2; 32];

    fn batch(who: Key, inbox: usize) -> ProveForced<'static> {
        ProveForced { who, inbox, root: [inbox as u8; 32], exits: [0; 32], out: 0, proof: b"good" }
    }
    fn check(_: &Statement, proof: &[u8]) -> bool {
        proof == b"good"
    }
    fn three_wait() -> Desk {
        let mut d = Desk::open(TIMES, 7, [0; 32], 0, 20);
        for i in 0..3 {
            assert_eq!(d.post(10, [8; 32], 100, 5).unwrap(), 10 + i);
        }
        d
    }
    fn sums(d: &Desk) {
        let (is, was) = d.purse();
        assert_eq!(is, was);
    }

    #[test]
    fn anybody_takes_over_from_half_the_window() {
        let mut d = three_wait();
        assert_eq!(d.settle(59, LEADER, 3, &batch(OTHER, 1), check), Err(Refused::NotYourTurn { leader: LEADER }));
        // The lease is over, and still nobody freezes the vault while the oldest entry has time.
        assert_eq!(d.freeze(59), Err(Refused::Early));
        assert_eq!(d.settle(60, LEADER, 3, &batch(OTHER, 0), check), Err(Refused::Range));
        assert_eq!(d.settle(60, LEADER, 1, &batch(OTHER, 2), check), Err(Refused::Range));
        assert_eq!(d.settle(60, LEADER, 3, &ProveForced { proof: b"bad", ..batch(OTHER, 2) }, check), Err(Refused::Proof));
        assert_eq!(d.settle(60, LEADER, 3, &ProveForced { out: 201, ..batch(OTHER, 2) }, check), Err(Refused::Uncovered));
        assert_eq!(d, three_wait());
        let named = |s: &Statement, _: &[u8]| s.who == OTHER && s.from == ([0; 32], 0) && s.to == ([2; 32], 2);
        assert_eq!(d.settle(60, LEADER, 3, &batch(OTHER, 2), named), Ok(Paid { who: OTHER, fees: 10, bounty: 14 }));
        assert_eq!((d.frozen(), d.inbox(), d.root(), d.bond()), (false, 2, [2; 32], 6));
        sums(&d);
        // The last one is counted from slot 12; the bond has 6 left.
        assert_eq!(d.settle(61, LEADER, 3, &batch(OTHER, 3), check), Err(Refused::NotYourTurn { leader: LEADER }));
        assert_eq!(d.settle(62, LEADER, 3, &batch(OTHER, 3), check), Ok(Paid { who: OTHER, fees: 5, bounty: 6 }));
        assert_eq!(d.settle(500, LEADER, 3, &batch(OTHER, 3), check), Err(Refused::NotYourTurn { leader: LEADER }));
        assert_eq!(d.settle(61, LEADER, 3, &batch(LEADER, 3), check), Err(Refused::Past));
        sums(&d);
    }

    #[test]
    fn in_two_parts_or_whole_it_is_the_same() {
        let (mut whole, mut parts) = (three_wait(), three_wait());
        let all = whole.settle(70, LEADER, 3, &batch(OTHER, 3), check).unwrap();
        let a = parts.settle(70, LEADER, 3, &batch(OTHER, 1), check).unwrap();
        let b = parts.settle(70, LEADER, 3, &batch(OTHER, 3), check).unwrap();
        assert_eq!((a.fees + b.fees, a.bounty + b.bounty), (all.fees, all.bounty));
        assert_eq!(all, Paid { who: OTHER, fees: 15, bounty: 20 });
    }

    #[test]
    fn only_a_vault_that_nobody_proves_for_freezes() {
        let mut d = three_wait();
        assert_eq!(d.settle(50, LEADER, 3, &batch(LEADER, 0), check), Ok(Paid { who: LEADER, fees: 0, bounty: 0 }));
        assert_eq!(d.freeze(109), Err(Refused::Early));
        assert_eq!(d.refund(0), Err(Refused::NotFrozen));
        let mut late = d.clone();
        // Over the window a batch still settles, if it leaves nothing behind that is too old.
        assert_eq!(late.settle(112, LEADER, 3, &batch(OTHER, 1), check), Err(Refused::LeavesBehind));
        assert_eq!(late.settle(112, LEADER, 3, &batch(OTHER, 2), check), Ok(Paid { who: OTHER, fees: 10, bounty: 14 }));
        d.freeze(110).unwrap();
        assert_eq!(d.settle(110, LEADER, 3, &batch(LEADER, 3), check), Err(Refused::Frozen));
        assert_eq!(d.post(110, OTHER, 1, 1), Err(Refused::Frozen));
        assert_eq!(d.refund(2), Ok(Paid { who: [8; 32], fees: 5, bounty: 0 }));
        assert_eq!(d.refund(2), Err(Refused::NoFee));
        sums(&d);
        // With an empty queue the lease alone counts.
        let mut empty = Desk::open(TIMES, 7, [0; 32], 0, 20);
        assert_eq!(empty.freeze(30), Err(Refused::Early));
        empty.freeze(31).unwrap();
    }
}

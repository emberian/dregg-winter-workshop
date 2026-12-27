// SPDX-License-Identifier: AGPL-3.0-or-later
//! Blind sequencing: orders sealed to a round of the committee, ordered as ciphertexts, and opened by the batch the
//! committee locks. Lean `PanZk.Zkvm.BlindSequencing`.
//!
//! **Keys.** A member commits, by one Merkle root an epoch, to an ML-KEM-768 key for each ticket of each round
//! `(instance, seq, round)`, all of them from one 32-byte secret (`pqtr_sched::Master`). Members do not talk to each other
//! for it: a new roster's members each sign their root ([`Registration`]), and the roster is the hand-off's. They can do that while the epoch before still runs.
//! A member that did not in time has a vote as soon as it does ([`Committee::register`]), and no key in the epoch's tickets.
//!
//! **Orders.** A payer reserves a ticket of a sequence number in the batch before ([`Reservation`]), seals its transaction to
//! `t` of the `n` members' keys for that ticket ([`seal`]), and signs the ciphertext's digest with the message that pays for
//! it. The sequencer sees who pays, how much, and how many trace bits are asked for. It sees nothing of the transaction, and a
//! copy of the ciphertext under another payer is refused before it is ordered.
//!
//! **The lock.** The members vote twice on a [`BlindBatch`]: prevotes, then precommits of what a quorum prevoted. A member that
//! precommitted prevotes another batch only on a later quorum of prevotes for it, so one sequence number locks one batch over
//! all its rounds (Lean `one_lock_per_seq`). Where the chain grows ahead of its locks, the votes of a number are for a batch at any height from that number on, and its
//! lock is of all the batches up to that one ([`Committee::locks`]). A member signs one Merkle root for everything it votes on in a tick
//! ([`Vote`]), and a certificate carries either the quorum's 3,309-byte signatures or one proof of them ([`Seal`]).
//!
//! **The release.** Only a locked batch makes a member hand out keys ([`Member::release`]): those of its tickets, by the least
//! set of seed nodes above them. It then erases the sequence number's keys. So an order that the batch left out, and everything
//! sealed to a round that failed, stays sealed (Lean `excluded_order_stays_sealed`, `no_cross_round_share_leak`), and a seed
//! seen for anything else convicts the member that gave it ([`Committee::convicts_opening`]).
//!
//! **Orders without a reservation.** An order may be sealed by [`slot_encrypt`](super::slot_encrypt) instead: 2.6 kB to the
//! whole committee, for a round over the batch before, with no ticket asked for first. Its ticket is a function of the round and its payer
//! ([`slot_ticket`]), so a payer has one a round and chooses no place. A batch with such orders uses the members' next pair of
//! keys ([`BlindBatch::pair`]). The payer signs two fees for one nonce, and the batch takes one of them: the order's own where the order
//! opens, and that with the price of the batch's key set where nothing does ([`SealedOrder::void`]).
//!
//! **The opening.** Whoever has `t` members' releases opens an order to the same bytes or to the same nothing
//! ([`Committee::open`], Lean `opening_is_everyones`): the opener makes the ciphertext again and compares.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

use dsig_realcrypto::mldsa65::{self, CTILDE_BYTES, Signature};
use dsig_realcrypto::mldsa65_dovetail::KeyData;
use dsig_solana_wire::bridge_vault::Handoff;
use dsig_solana_wire::finality::quorum;
use dsig_solana_wire::keccak::HostKeccak256;
use pqtr_core::merkle::{Path, Tree};
use pqtr_core::sig::{self, SigningKey, VerifyKey};
use pqtr_core::{Hash, Slot, keccak, shake256};
use pqtr_sched::{Access, Commitment, Epoch, ExcludedTicket, Master, PublishedTicketKey, Tag, Ticket, TicketOpening, TicketRelease};

use super::batch::{Availability, publish};
use super::evidence::Address;
use super::flow_curve::LockedContext;
use super::operator::{roster_root, signed_by};
use super::pq_wallet::{Aggregate, record};
use super::{Digest, digest50};

mod order;
pub use order::*;

/// Rounds of a sequence number (Lean `lane`: the low eight bits).
pub const ROUNDS: u64 = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlindError {
    /// The roster's numbers, or a member's registration.
    Committee(&'static str),
    /// The order's number in the batch, and why it may not be in it.
    Order(usize, &'static str),
    Batch(&'static str),
    Certificate(&'static str),
    /// Fewer than `t` valid releases are at hand: nobody can say what the orders are.
    Short,
    Keys(pqtr_sched::Error),
}

impl From<pqtr_sched::Error> for BlindError {
    fn from(e: pqtr_sched::Error) -> Self {
        BlindError::Keys(e)
    }
}

impl Lane {
    /// The schedule's name of the round's keys. It has eight bytes of the instance: a member's secret is another for every
    /// instance ([`Member::new`]), and what is sealed names all 32 ([`context`]).
    fn tag(&self) -> Result<Tag, BlindError> {
        let lane = self.seq.checked_mul(ROUNDS).ok_or(BlindError::Batch("the sequence number"))? + u64::from(self.round);
        let chain_id = u64::from_le_bytes(self.instance[..8].try_into().expect("8 bytes"));
        Ok(Tag::round(Slot { chain_id, epoch: self.epoch, round: lane, outcome: 0 }))
    }

    fn ticket(&self, bits: u8, index: u32) -> Result<Ticket, BlindError> {
        Ok(Ticket::new(self.tag()?, bits, index)?)
    }
}

/// The number and the round of a vote. A round of votes is not a round of keys: where many producers propose, it is the slot of the block voted on, and slots do not run out.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Round {
    pub instance: [u8; 32],
    pub epoch: u64,
    /// The first number that has no lock.
    pub seq: u64,
    pub round: u64,
}

impl Round {
    pub fn bytes(&self) -> [u8; 56] {
        let mut b = [0; 56];
        b[..32].copy_from_slice(&self.instance);
        b[32..40].copy_from_slice(&self.epoch.to_le_bytes());
        b[40..48].copy_from_slice(&self.seq.to_le_bytes());
        b[48..].copy_from_slice(&self.round.to_le_bytes());
        b
    }
}

/// The vote on what was sealed to a round, in that round.
impl From<Lane> for Round {
    fn from(l: Lane) -> Self {
        Round { instance: l.instance, epoch: l.epoch, seq: l.seq, round: l.round.into() }
    }
}

// --- The committee ---

/// What a member of a roster signs of its keys, with the Ed25519 key the roster has of it.
#[derive(Clone, Debug)]
pub struct Registration {
    pub schedule: Commitment,
    /// Its ML-DSA-65 key for votes.
    pub votes: Vec<u8>,
    /// Its one-time hash keys of the epoch for the seals of batches, where the roster has too many seats for signatures that L1 checks. Empty for any other.
    pub seal: Vec<u8>,
    pub signature: [u8; 64],
}

impl Registration {
    /// The roster is named by its instance, epoch, members and numbers. What closed the epoch before is not known when the keys are made, and an instance has one entry an epoch
    /// (Lean `handoff_chain_from_anchor_unique`).
    fn message(roster: &Handoff, bits: u8, c: &Commitment, votes: &[u8], seal: &[u8]) -> Digest {
        let roster = Handoff { prev_entry: [0; 32], prev_closing_batch: [0; 32], ..*roster };
        let numbers = [&c.member.to_le_bytes()[..], &c.chain_id.to_le_bytes(), &c.epoch.to_le_bytes(), &c.count.to_le_bytes(), &[bits]].concat();
        digest50(b"solana-squared.committee-keys/v1", &[&roster.digest(&HostKeccak256), &numbers, &c.root, votes, seal])
    }
}

/// A roster with its members' keys.
pub struct Committee {
    pub roster: Handoff,
    /// Its Ed25519 keys, in order.
    members: Vec<Address>,
    /// How many members open an order. More than the corrupt ones, and no more than a quorum has honest ones.
    pub threshold: usize,
    /// A round has `2^bits` tickets.
    pub bits: u8,
    /// By place in the roster: what each member registered before the epoch began. The epoch's tickets are of these.
    schedules: Vec<Option<Commitment>>,
    /// The vote keys of all that have registered.
    votes: Vec<Option<(VerifyKey, Arc<KeyData>)>>,
    /// The keys for seals of those that registered in time.
    seals: Vec<Option<Vec<u8>>>,
    /// What a batch may have of orders under slot encryption. `None`: none.
    pub slots: Option<SlotRules>,
    /// Where the members vote for stake: by the first number that it is of, what each member's vote weighs. `None`: a vote each, and the roster's quorum.
    pub weights: Option<BTreeMap<u64, Weights>>,
}

/// What the votes of a roster's members weigh, in its order: the stake behind each, of `total`. Stake behind nobody on the roster is in the total alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Weights {
    pub total: u64,
    pub of: Vec<u64>,
    /// The same as it stood before each conviction since the table was made. Votes are gathered by what is left now. But a certificate that was gathered before stays one, also for who
    /// checks it later: two that conflict cost more than a third of the stake whenever each was counted (Lean `Finality.Table.quorums_share_without`).
    pub before: Vec<(u64, Vec<u64>)>,
}

impl Weights {
    /// Whether the stake behind `members`, each once, is more than two thirds of it (Lean `Finality.Table.Quorum`).
    pub fn reached(&self, members: &BTreeSet<u32>) -> bool {
        Self::reached_in(self.total, &self.of, members)
    }

    fn reached_in(total: u64, of: &[u64], members: &BTreeSet<u32>) -> bool {
        let signed = members.iter().try_fold(0u64, |n, m| n.checked_add(*of.get(*m as usize)?));
        signed.is_some_and(|n| quorum(n, total))
    }

    /// Whether `members` are a quorum now, or were before somebody was convicted.
    pub fn was_reached(&self, members: &BTreeSet<u32>) -> bool {
        self.reached(members) || self.before.iter().any(|(total, of)| Self::reached_in(*total, of, members))
    }
}

/// The committee's keys of slot encryption, as far as a batch is checked by them before it is opened.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotRules {
    /// Bytes of a ciphertext beside its plaintext.
    pub overhead: usize,
    /// The pairs each member registered for the epoch: so many batches may have such orders.
    pub pairs: u32,
}

/// Incremental equivalent of `Committee::reached` for a stream of distinct
/// members under one fixed committee and weight table. This is a scheduling
/// hint until the votes themselves have been checked.
#[derive(Clone, Copy, Debug)]
pub struct VoteCount(Option<u64>);

impl Default for VoteCount {
    fn default() -> Self {
        Self(Some(0))
    }
}

impl VoteCount {
    pub fn add_member(&mut self, com: &Committee, seq: u64, member: u32) {
        self.0 = self.0.and_then(|n| match &com.weights {
            None => n.checked_add(1),
            Some(w) => n.checked_add(*w.range(..=seq).next_back()?.1.of.get(member as usize)?),
        });
    }

    pub fn reached(&self, com: &Committee, seq: u64) -> bool {
        let Some(n) = self.0 else { return false };
        match &com.weights {
            None => n >= u64::from(com.roster.quorum),
            Some(w) => w.range(..=seq).next_back().is_some_and(|w| quorum(n, w.1.total)),
        }
    }
}

impl Committee {
    /// Take the members' registrations, in the roster's order.
    pub fn new(roster: Handoff, members: &[Address], bits: u8, registrations: &[Registration]) -> Result<Self, BlindError> {
        Self::staked(roster, members, &[], bits, registrations)
    }

    /// The same of a roster whose entry names the stake of each member ([`roster_root`]). What their votes weigh for a number is still for [`Self::weigh`] to say.
    pub fn staked(roster: Handoff, members: &[Address], stakes: &[u64], bits: u8, registrations: &[Registration]) -> Result<Self, BlindError> {
        let mut c = Self::bare(roster, members, stakes, bits)?;
        if registrations.len() != members.len() {
            return Err(BlindError::Committee("the roster's numbers"));
        }
        (0..).zip(registrations).try_for_each(|(i, r)| c.register(i, r, true))?;
        Ok(c)
    }

    /// A roster none of whose members has registered.
    pub fn without_keys(roster: Handoff, members: &[Address], bits: u8) -> Result<Self, BlindError> {
        Self::bare(roster, members, &[], bits)
    }

    /// A stake-weighted roster none of whose members has registered yet.
    pub fn without_keys_staked(roster: Handoff, members: &[Address], stakes: &[u64], bits: u8) -> Result<Self, BlindError> {
        Self::bare(roster, members, stakes, bits)
    }

    fn bare(roster: Handoff, members: &[Address], stakes: &[u64], bits: u8) -> Result<Self, BlindError> {
        let no = |why| Err(BlindError::Committee(why));
        let (n, f, q) = (roster.committee_size as usize, roster.fault_bound as usize, roster.quorum as usize);
        if !roster.numbers_sound() || members.len() != n || !(stakes.is_empty() || stakes.len() == n) {
            return no("the roster's numbers");
        }
        if members.iter().collect::<BTreeSet<_>>().len() != n {
            return no("a key named twice");
        }
        if roster_root(members, stakes) != roster.members_root {
            return no("the members are not the roster's");
        }
        let threshold = q.saturating_sub(f);
        if threshold <= f {
            return no("no threshold above the corrupt members and within a quorum's honest ones");
        }
        Ok(Committee { roster, members: members.to_vec(), threshold, bits, schedules: vec![None; n], votes: vec![None; n], seals: vec![None; n], slots: None, weights: None })
    }

    /// Take the registration of the member at place `index`, once. `in_time`: the epoch's tickets have its keys. Everybody who opens an order has to know the same members of them,
    /// so that is for what all agree on. Its votes count from now on.
    pub fn register(&mut self, index: u32, r: &Registration, in_time: bool) -> Result<(), BlindError> {
        let no = |why| Err(BlindError::Committee(why));
        let (i, c) = (index as usize, &r.schedule);
        let Some(k) = self.members.get(i) else { return no("no such member") };
        let chain_id = u64::from_le_bytes(self.roster.instance[..8].try_into().expect("8 bytes"));
        if (c.member, c.chain_id, c.epoch) != (index, chain_id, self.roster.epoch) {
            return no("a schedule of another member, instance or epoch");
        }
        if !signed_by(k, &Registration::message(&self.roster, self.bits, c, &r.votes, &r.seal), &r.signature) {
            return no("a registration's signature");
        }
        let key = r.votes[..].try_into().ok().and_then(VerifyKey::from_bytes).zip(KeyData::new(&r.votes)).ok_or(BlindError::Committee("a vote key"))?;
        let same = |v: &Option<(VerifyKey, Arc<KeyData>)>| v.as_ref().is_some_and(|v| v.1.pk.bytes == key.1.pk.bytes);
        if self.votes.iter().enumerate().any(|(j, v)| j != i && same(v)) {
            return no("a vote key named twice");
        }
        match &self.votes[i] {
            Some(_) if !same(&self.votes[i]) => return no("another registration of the member's is taken"),
            Some(_) => {}
            None => self.votes[i] = Some(key),
        }
        // The first one counts: whoever hears a member twice has the keys that everybody has.
        if in_time && self.schedules[i].is_none() {
            self.schedules[i] = Some(*c);
            self.seals[i] = Some(r.seal.clone()).filter(|s| !s.is_empty());
        }
        Ok(())
    }

    /// Whether the member at place `index` has registered.
    pub fn has(&self, index: u32) -> bool {
        self.voter(index).is_some()
    }

    /// The places of the members whose keys the epoch's tickets have.
    pub fn sealers(&self) -> impl Iterator<Item = u32> + '_ {
        self.schedules.iter().flatten().map(|c| c.member)
    }

    /// The one-time hash keys that the member at place `index` seals batches with in this epoch, if it registered any in time.
    pub fn seal_key(&self, index: u32) -> Option<&[u8]> {
        self.seals.get(index as usize)?.as_deref()
    }

    fn voter(&self, index: u32) -> Option<&(VerifyKey, Arc<KeyData>)> {
        self.votes.get(index as usize)?.as_ref()
    }

    fn schedule(&self, index: u32) -> Option<&Commitment> {
        self.schedules.get(index as usize)?.as_ref()
    }

    pub fn lane(&self, seq: u64, round: u8) -> Lane {
        Lane { instance: self.roster.instance, epoch: self.roster.epoch, seq, round }
    }

    /// The votes of number `seq` in round `round`.
    pub fn round(&self, seq: u64, round: u64) -> Round {
        Round { instance: self.roster.instance, epoch: self.roster.epoch, seq, round }
    }

    /// From number `seq` on the members vote with these weights: those of the stakes that the block before leaves.
    pub fn weigh(&mut self, seq: u64, w: Weights) {
        let all = self.weights.get_or_insert_with(BTreeMap::new);
        // What was said of later numbers was of another history.
        all.split_off(&seq);
        if all.last_key_value().is_none_or(|l| *l.1 != w) {
            all.insert(seq, w);
        }
    }

    /// Whether `members` are a quorum for number `seq`: by the roster, or by their stake (Lean `BlindSequencing.one_lock_per_seq`, `Finality.one_lock`).
    pub fn reached(&self, seq: u64, members: &BTreeSet<u32>) -> bool {
        match &self.weights {
            None => members.len() >= self.roster.quorum as usize,
            Some(w) => w.range(..=seq).next_back().is_some_and(|w| w.1.reached(members)),
        }
    }

    /// The policy of a ticket: `t` of the [`sealers`](Self::sealers), by the key each published for it, in their order. The keys are checked against the
    /// members' roots, so whoever serves them is not trusted.
    pub fn access(&self, lane: &Lane, ticket: u32, keys: &[PublishedTicketKey]) -> Result<Access, BlindError> {
        if keys.len() != self.sealers().count() || keys.len() < self.threshold {
            return Err(BlindError::Committee("a key of each member"));
        }
        let members: Vec<_> = self.schedules.iter().flatten().copied().zip(keys.iter().cloned()).collect();
        Ok(Access::ticket_threshold(lane.ticket(self.bits, ticket)?, self.threshold, &members)?)
    }

    /// Whether `key` is what `member` committed to for the ticket.
    pub fn key_ok(&self, lane: &Lane, ticket: u32, member: u32, key: &PublishedTicketKey) -> bool {
        let (Some(c), Ok(t)) = (self.schedule(member), lane.ticket(self.bits, ticket)) else { return false };
        key.member == member && key.verify(c, t).is_ok()
    }

    /// Whether a member's release is of the batch's tickets and of no other.
    pub fn release_ok(&self, batch: &BlindBatch, r: &TicketRelease) -> bool {
        let (Some(c), Ok(tag)) = (self.schedule(r.member), batch.lane.tag()) else { return false };
        r.verify_exact(c, tag, self.bits, &batch.tickets()).is_ok()
    }

    /// A member gave out a seed that the lock of its sequence number did not ask for: of a ticket the locked batch left out,
    /// or of another round. `true` convicts [`TicketOpening::member`].
    pub fn convicts_opening(&self, lock: &Certificate, batch: &BlindBatch, o: &TicketOpening) -> bool {
        let tag = o.ticket.tag;
        let (seq, round) = (tag.lane() / ROUNDS, (tag.lane() % ROUNDS) as u8);
        let lane = self.lane(seq, round);
        if self.locks(lock, batch, &[]).is_err() || seq != batch.lane.seq || lane.tag() != Ok(tag) {
            return false;
        }
        let included = if round == batch.lane.round { batch.tickets() } else { Vec::new() };
        let Some(c) = self.schedule(o.member) else { return false };
        o.ticket.bits == self.bits && ExcludedTicket(o.clone()).verify(c, tag, &included).is_ok()
    }

    /// The member that voted for two batches in one phase of one round.
    pub fn convicts_votes(&self, a: &Vote, b: &Vote) -> Option<u32> {
        let twice = a.signed.member == b.signed.member && (a.ballot.lane, a.ballot.phase) == (b.ballot.lane, b.ballot.phase) && a.ballot.batch != b.ballot.batch;
        (twice && self.vote_ok(a) && self.vote_ok(b)).then_some(a.signed.member)
    }

    /// Whether the vote is its member's. What instance it is of is the ballot's to say.
    fn vote_ok(&self, v: &Vote) -> bool {
        let key = self.voter(v.signed.member);
        v.signed.holds(&v.ballot, &v.path) && key.is_some_and(|k| k.0.verify(VOTE_CTX, &v.signed.digest(), &v.signature))
    }

    /// Whether `c` is a quorum's on its ballot.
    pub fn certified(&self, c: &Certificate) -> Result<(), BlindError> {
        let seq = c.ballot.lane.seq;
        self.certified_by(c, &|members| match &self.weights {
            None => self.reached(seq, members),
            Some(w) => w.range(..=seq).next_back().is_some_and(|w| w.1.was_reached(members)),
        })
    }

    /// The same where `reached` says who is a quorum: for a number of a history that the weights here are not of.
    pub fn certified_by(&self, c: &Certificate, reached: &dyn Fn(&BTreeSet<u32>) -> bool) -> Result<(), BlindError> {
        let no = |why| Err(BlindError::Certificate(why));
        let b = &c.ballot;
        if (b.lane.instance, b.lane.epoch) != (self.roster.instance, self.roster.epoch) {
            return no("of another instance or epoch");
        }
        let members: BTreeSet<u32> = c.votes.iter().map(|v| v.0.member).collect();
        if members.len() != c.votes.len() || !reached(&members) {
            return no("no quorum");
        }
        for (s, path) in &c.votes {
            if self.voter(s.member).is_none() || !s.holds(b, path) {
                return no("a root without the ballot");
            }
        }
        match &c.seal {
            Seal::Signed(sigs) => {
                let ok = |((s, _), sig): (&(Tick, Path), &Vec<u8>)| self.voter(s.member).is_some_and(|k| k.0.verify(VOTE_CTX, &s.digest(), sig));
                if sigs.len() != c.votes.len() || !c.votes.iter().zip(sigs).all(ok) {
                    return no("a signature");
                }
            }
            Seal::Proved(p) => {
                let records = p.0.iter().zip(&c.votes).filter_map(|(h, (s, _))| Some(record(&self.voter(s.member)?.1, &s.digest(), VOTE_CTX, *h)));
                let records = records.collect::<Result<Vec<_>, _>>().map_err(|_| BlindError::Certificate("a challenge hash"))?;
                if records.len() != c.votes.len() || p.1.verify_records(records).is_err() {
                    return no("the proof of the signatures");
                }
            }
        }
        Ok(())
    }

    /// `c` locks `batch`: its votes are for `batch`, or for the last of `above`, the batches that go on from it one after another. A lock is of all from its number on.
    pub fn locks(&self, c: &Certificate, batch: &BlindBatch, above: &[BlindBatch]) -> Result<(), BlindError> {
        let (b, mut at) = (&c.ballot, (batch.lane.seq, batch.root()));
        for next in above {
            if (next.lane.seq, next.prev) != (at.0 + 1, at.1) {
                return Err(BlindError::Certificate("batches that are not one after another"));
            }
            at = (next.lane.seq, next.root());
        }
        if b.phase != Phase::Precommit || b.batch != at.1 || b.lane.seq > batch.lane.seq {
            return Err(BlindError::Certificate("not a lock of this batch"));
        }
        self.certified(c)
    }

    /// The context under which what the members escrowed for `batch` opens, now that `c` locks it ([`Self::locks`]).
    pub fn locked_context(&self, c: &Certificate, batch: &BlindBatch, above: &[BlindBatch]) -> Result<LockedContext, BlindError> {
        self.locks(c, batch, above)?;
        Ok(LockedContext::of_locked(&self.roster.instance, batch.lane.seq, &batch.root()))
    }

    /// Open a locked batch's orders by ticket from its members' releases: each order's transaction, or `None` where it holds none.
    /// `keys` are the members' keys for the batch's round. Every caller with `t` valid releases gets the same.
    pub fn open(&self, batch: &BlindBatch, keys: &dyn Fn(u32) -> Result<Vec<PublishedTicketKey>, BlindError>, releases: &[TicketRelease]) -> Result<Vec<Option<Payload>>, BlindError> {
        let valid: Vec<&TicketRelease> = releases.iter().filter(|r| self.release_ok(batch, r)).collect();
        if valid.iter().map(|r| r.member).collect::<BTreeSet<_>>().len() < self.threshold && batch.ticketed().next().is_some() {
            return Err(BlindError::Short);
        }
        let one = |o: &SealedOrder| {
            use pqtr_sched::Error as E;
            let access = self.access(&batch.lane, o.ticket, &keys(o.ticket)?)?;
            match access.decrypt(&context(&batch.lane, &o.payer), &o.ciphertext, &valid) {
                Ok(bytes) => Ok(Payload::from_bytes(&bytes)),
                // A member whose seed is not its key's opens nothing, and the others are too few.
                Err(E::InsufficientReleases | E::KeyMismatch | E::WrongRoot | E::WrongMember | E::NotIncluded) => Err(BlindError::Short),
                // What the ciphertext is, whoever opens it.
                Err(_) => Ok(None),
            }
        };
        batch.ticketed().map(one).collect()
    }
}

/// What an order's ciphertext is bound to beside its keys. The payer is in it: under another it does not open, and an
/// admission check sees that without a key.
fn context(lane: &Lane, payer: &Address) -> Digest {
    digest50(b"solana-squared.sealed-to/v1", &[&lane.bytes(), payer])
}

impl SealedOrder {
    /// What anyone checks of an order under slot encryption in `lane` over the batch `prev`. Whether its ciphertext holds anything only the
    /// members' keys say.
    fn check_slot(&self, lane: &Lane, prev: &Digest, rules: &SlotRules) -> Result<(), &'static str> {
        if self.ticket != slot_ticket(lane, prev, &self.payer) {
            return Err("another ticket than the payer's");
        }
        if self.ciphertext.len() < rules.overhead {
            return Err("a ciphertext cut short");
        }
        let (void, by) = self.void.as_ref().ok_or("no fee for a void")?;
        let signed = |m: &[u8], s: &[u8; 64]| signed_by(&self.payer, m, s);
        if !signed(&self.fee, &self.fee_signature) || !signed(void, by) || !signed(&self.digest(lane), &self.signature) {
            return Err("the payer's signature");
        }
        Ok(())
    }

    fn check(&self, lane: &Lane, bits: u8, holder: Option<&Address>) -> Result<(), &'static str> {
        if self.void.is_some() {
            return Err("a fee for a void, which this order cannot be");
        }
        if holder != Some(&self.payer) {
            return Err("the ticket is another's");
        }
        let ticket = lane.ticket(bits, self.ticket).map_err(|_| "no such ticket")?;
        if pqtr_sched::sealed_to(&self.ciphertext) != Ok(vec![(ticket.tag, Some(ticket))]) {
            return Err("sealed to another ticket or round");
        }
        if pqtr_sched::sealed_under(&self.ciphertext, &context(lane, &self.payer)) != Ok(true) {
            return Err("sealed for another payer");
        }
        if !signed_by(&self.payer, &self.fee, &self.fee_signature) || !signed_by(&self.payer, &self.digest(lane), &self.signature) {
            return Err("the payer's signature");
        }
        Ok(())
    }
}

/// Seal `plaintext` for the ticket of `access` ([`Committee::access`]).
pub fn seal(access: &Access, lane: &Lane, payer: &Address, plaintext: &[u8]) -> Result<Vec<u8>, BlindError> {
    Ok(access.encrypt(&context(lane, payer), plaintext)?)
}

/// A payer asks for a ticket of a coming sequence number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reservation {
    pub payer: Address,
    pub signature: [u8; 64],
}

impl Reservation {
    pub fn message(instance: &[u8; 32], seq: u64, payer: &Address) -> Digest {
        digest50(b"solana-squared.reservation/v1", &[instance, &seq.to_le_bytes(), payer])
    }
}

// --- Batches ---

/// What the committee votes on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindBatch {
    /// The sequence number, and the round its orders are sealed to.
    pub lane: Lane,
    /// The root of the batch before.
    pub prev: Digest,
    /// By ascending ticket.
    pub orders: Vec<SealedOrder>,
    /// Which of the members' pairs its orders under slot encryption are sealed to: as many as batches before it had such orders.
    pub pair: u32,
    /// Who holds tickets 0, 1, … of the next sequence number.
    pub next: Vec<Reservation>,
    /// A digest of what the batch does in public: deposits, legs, exits.
    pub public: Digest,
    /// The commitment to the ciphertexts ([`Self::matrix`]).
    pub zoda: [u8; 144],
}

impl BlindBatch {
    /// A batch over the orders that a proposer has, and the opening of its ciphertext matrix.
    pub fn new(lane: Lane, prev: Digest, pair: u32, mut orders: Vec<SealedOrder>, next: Vec<Reservation>, public: Digest) -> Result<(Self, Availability), BlindError> {
        orders.sort_by_key(|o| o.ticket);
        let mut b = BlindBatch { lane, prev, orders, pair, next, public, zoda: [0; 144] };
        let bytes = b.matrix();
        let no = |_| BlindError::Batch("the ciphertexts' commitment");
        let (zoda, state) = publish(&bytes).map_err(no)?;
        b.zoda = zoda;
        let a = Availability::open_under(&b.root(), &bytes, &state).map_err(no)?;
        Ok((b, a))
    }

    /// The bytes under the 144-byte header.
    pub fn matrix(&self) -> Vec<u8> {
        let len = self.orders.iter().map(|o| 8 + o.ciphertext.len()).sum();
        let mut bytes = Vec::with_capacity(len);
        for order in &self.orders {
            bytes.extend_from_slice(&order.ticket.to_le_bytes());
            bytes.extend_from_slice(&(order.ciphertext.len() as u32).to_le_bytes());
            bytes.extend_from_slice(&order.ciphertext);
        }
        bytes
    }

    /// The orders that were sealed to a reserved ticket.
    pub fn ticketed(&self) -> impl Iterator<Item = &SealedOrder> {
        self.orders.iter().filter(|o| !o.slotted())
    }

    /// The orders under slot encryption.
    pub fn slotted(&self) -> impl Iterator<Item = &SealedOrder> {
        self.orders.iter().filter(|o| o.slotted())
    }

    /// The reserved tickets that have an order: those that the members release a seed each for.
    pub fn tickets(&self) -> Vec<u32> {
        self.ticketed().map(|o| o.ticket).collect()
    }

    /// The pair of the batch after this one.
    pub fn next_pair(&self) -> u32 {
        self.pair + u32::from(self.slotted().next().is_some())
    }

    pub fn root(&self) -> Digest {
        let orders: Vec<u8> = self.orders.iter().flat_map(|o| o.digest(&self.lane)).collect();
        let next: Vec<u8> = self.next.iter().flat_map(|r| r.payer).collect();
        digest50(b"solana-squared.blind-batch/v2", &[&self.lane.bytes(), &self.prev, &self.pair.to_le_bytes(), &orders, &next, &self.public, &self.zoda])
    }

    /// What a light client samples: that the ciphertexts of the batch with this root are there.
    pub fn sample_ok(root: &Digest, zoda: &[u8; 144], a: &Availability) -> bool {
        a.sample_ok_under(root, zoda)
    }

    /// What anyone can check of a batch before it is opened. `prev`, `pair` and `holders` are the batch before's [`Self::root`],
    /// [`Self::next_pair`] and the payers of its [`Self::next`].
    pub fn check(&self, com: &Committee, prev: &Digest, pair: u32, holders: &[Address], a: &Availability) -> Result<(), BlindError> {
        let no = |why| Err(BlindError::Batch(why));
        if self.lane != com.lane(self.lane.seq, self.lane.round) || self.prev != *prev || self.pair != pair {
            return no("of another instance, epoch or history");
        }
        if !self.orders.is_sorted_by(|a, b| a.ticket < b.ticket) {
            return no("the orders' tickets");
        }
        if self.slotted().count() > MOST_SLOT_ORDERS {
            return no("more orders under slot encryption than a batch takes");
        }
        for (i, o) in self.orders.iter().enumerate() {
            let checked = match com.slots.filter(|s| self.pair < s.pairs) {
                _ if !o.slotted() => o.check(&self.lane, com.bits, holders.get(o.ticket as usize)),
                Some(s) => o.check_slot(&self.lane, prev, &s),
                None => Err("the committee has no pair of keys for it"),
            };
            checked.map_err(|why| BlindError::Order(i, why))?;
        }
        let ask = |r: &Reservation| signed_by(&r.payer, &Reservation::message(&self.lane.instance, self.lane.seq + 1, &r.payer), &r.signature);
        if self.next.len() > 1 << com.bits || !self.next.iter().all(ask) {
            return no("a reservation");
        }
        if !a.binds_under(&self.root(), &self.zoda, &self.matrix()) {
            return no("the ciphertexts are not the header's");
        }
        Ok(())
    }
}

// --- Votes ---

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Phase {
    Prevote = 0,
    Precommit = 1,
}

/// A vote's content.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ballot {
    /// The round of the vote, which a batch proposed again was not sealed to.
    pub lane: Round,
    pub phase: Phase,
    pub batch: Digest,
}

impl Ballot {
    fn leaf(&self) -> Hash {
        keccak(&[b"solana-squared/ballot/v2", &self.lane.bytes(), &[self.phase as u8], &self.batch])
    }
}

/// The FIPS 204 context of a vote's signature.
const VOTE_CTX: &[u8] = b"solana-squared/votes/v1";

/// What a member signs at once: the root of all its ballots of a tick, of any instances.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tick {
    pub member: u32,
    pub count: u32,
    pub root: Hash,
}

impl Tick {
    fn digest(&self) -> Hash {
        keccak(&[b"solana-squared/tick/v1", &self.member.to_le_bytes(), &self.count.to_le_bytes(), &self.root])
    }

    fn holds(&self, b: &Ballot, path: &Path) -> bool {
        self.count != 0 && path.verify(&self.root, self.count, b.leaf())
    }
}

/// A ballot, its place under what its member signed, and the signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Vote {
    pub ballot: Ballot,
    pub signed: Tick,
    pub path: Path,
    pub signature: Vec<u8>,
}

/// How a certificate shows its votes' signatures.
#[derive(Clone, Debug)]
pub enum Seal {
    /// One 3,309-byte signature a vote.
    Signed(Vec<Vec<u8>>),
    /// The signatures' challenge hashes, and one proof of all.
    Proved(Box<(Vec<[u8; CTILDE_BYTES]>, Aggregate)>),
}

/// A quorum's votes for one ballot.
#[derive(Clone, Debug)]
pub struct Certificate {
    pub ballot: Ballot,
    /// What each member signed in the tick, and the ballot under its root.
    pub votes: Vec<(Tick, Path)>,
    pub seal: Seal,
}

impl Certificate {
    /// Gather a quorum of valid votes; the others are left out.
    pub fn gather(com: &Committee, ballot: Ballot, votes: &[Vote]) -> Result<Self, BlindError> {
        Self::gather_from(com, ballot, votes)
    }

    /// As `gather`, borrowing votes in the caller's order without copying a prefix.
    pub fn gather_from<'a>(com: &Committee, ballot: Ballot, votes: impl IntoIterator<Item = &'a Vote>) -> Result<Self, BlindError> {
        let mut good: BTreeMap<u32, &Vote> = BTreeMap::new();
        let mut count = VoteCount::default();
        for v in votes {
            if count.reached(com, ballot.lane.seq) {
                break;
            }
            if !good.contains_key(&v.signed.member) && v.ballot == ballot && com.vote_ok(v) {
                good.insert(v.signed.member, v);
                count.add_member(com, ballot.lane.seq, v.signed.member);
            }
        }
        if !count.reached(com, ballot.lane.seq) {
            return Err(BlindError::Certificate("no quorum"));
        }
        let seal = Seal::Signed(good.values().map(|v| v.signature.clone()).collect());
        Ok(Certificate { ballot, votes: good.values().map(|v| (v.signed, v.path.clone())).collect(), seal })
    }

    /// The certificate with one proof in place of its signatures. `None` where a signature is one the proof cannot take.
    pub fn proved(&self, com: &Committee, seed: [u8; 32]) -> Option<Self> {
        let Seal::Signed(sigs) = &self.seal else { return None };
        let sigs = sigs.iter().map(|s| Signature::from_bytes(s).filter(|s| mldsa65::sample_in_ball_blocks(&s.c_tilde, 2).is_some())).collect::<Option<Vec<_>>>()?;
        let hashes: Vec<_> = sigs.iter().map(|s| s.c_tilde).collect();
        let keys = self.votes.iter().map(|v| com.voter(v.0.member));
        let records = keys.zip(&self.votes).zip(&hashes).map(|((k, v), h)| record(&k?.1, &v.0.digest(), VOTE_CTX, *h).ok()).collect::<Option<Vec<_>>>()?;
        let proof = Aggregate::prove_records(records, &sigs, seed).ok()?;
        Some(Certificate { seal: Seal::Proved(Box::new((hashes, proof))), ..self.clone() })
    }

    pub fn wire_len(&self) -> usize {
        let votes: usize = self.votes.iter().map(|(_, p)| 4 + 4 + 32 + 4 + 32 * p.siblings.len()).sum();
        let seal = match &self.seal {
            Seal::Signed(s) => s.iter().map(Vec::len).sum(),
            Seal::Proved(p) => p.0.len() * CTILDE_BYTES + p.1.wire_len(),
        };
        49 + 1 + 50 + votes + seal
    }
}

// --- A member ---

/// Durable consensus and release state of a [`Member`] for one sequence number, persisted to a crash-safe WAL.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StandSnapshot {
    /// The last round it prevoted in. It votes in none before it any more.
    pub prevoted: Option<u64>,
    /// The last batch it precommitted, and the round.
    pub locked: Option<(u64, Digest)>,
    pub released: bool,
}

/// Where a member stands in a sequence number.
type Stand = StandSnapshot;

/// A member of a committee for an epoch.
pub struct Member {
    instance: [u8; 32],
    roster_epoch: u64,
    index: u32,
    bits: u8,
    rounds: u8,
    master: Master,
    /// Its schedule, which is public.
    epoch: Epoch,
    /// `None` once the epoch is over.
    key: Option<SigningKey>,
    votes: Vec<u8>,
    seal: Vec<u8>,
    stands: BTreeMap<u64, Stand>,
}

impl Member {
    /// The member at place `index` of the roster, with keys for `rounds` rounds of each of `seqs`. All of it is from `secret`,
    /// the instance and the epoch, and from nobody else.
    pub fn new(roster: &Handoff, index: u32, secret: &[u8; 32], seqs: Range<u64>, rounds: u8, bits: u8) -> Result<Self, BlindError> {
        let derive = |what: &[u8]| {
            let mut out = [0; 32];
            shake256(&[b"solana-squared/member/v1/", what, secret, &roster.instance, &roster.epoch.to_le_bytes(), &index.to_le_bytes()], &mut out);
            out
        };
        let master = Master::from_secret(derive(b"schedule").into());
        let lane = |seq, round| Lane { instance: roster.instance, epoch: roster.epoch, seq, round };
        let tags = seqs.flat_map(|s| (0..rounds).map(move |r| (s, r))).map(|(s, r)| Ok((lane(s, r).tag()?, bits))).collect::<Result<Vec<_>, BlindError>>()?;
        let epoch = master.commit_ticketed(index, &[], &tags)?;
        let (votes, key) = sig::keygen(&derive(b"votes"));
        Ok(Member {
            instance: roster.instance,
            roster_epoch: roster.epoch,
            index,
            bits,
            rounds,
            master,
            epoch,
            key: Some(key),
            votes: votes.bytes().to_vec(),
            seal: vec![],
            stands: BTreeMap::new(),
        })
    }

    /// Have the member register `seal` as its keys for the seals of batches.
    pub fn sealing_with(self, seal: Vec<u8>) -> Self {
        Member { seal, ..self }
    }

    /// Whether `com` is the member's own committee and `lane` one of the rounds it has keys for. Its stands are by sequence number
    /// alone, so it votes and releases on no other.
    fn owns(&self, com: &Committee, lane: &Lane) -> bool {
        (com.roster.instance, com.roster.epoch) == (self.instance, self.roster_epoch) && *lane == com.lane(lane.seq, lane.round) && lane.round < self.rounds
    }

    /// Whether `com` is the member's own committee and `at` one of its rounds of votes.
    fn votes_in(&self, com: &Committee, at: &Round) -> bool {
        (com.roster.instance, com.roster.epoch) == (self.instance, self.roster_epoch) && *at == com.round(at.seq, at.round)
    }

    /// The member's keys as its roster's key signs them.
    pub fn register(&self, roster: &Handoff, sign: impl FnOnce(&[u8]) -> [u8; 64]) -> Registration {
        let schedule = self.epoch.commitment();
        let signature = sign(&Registration::message(roster, self.bits, &schedule, &self.votes, &self.seal));
        Registration { schedule, votes: self.votes.clone(), seal: self.seal.clone(), signature }
    }

    /// The member's key for a ticket, for whoever seals to it or opens.
    pub fn publish(&self, lane: &Lane, ticket: u32) -> Result<PublishedTicketKey, BlindError> {
        Ok(self.epoch.publish_ticket(lane.ticket(self.bits, ticket)?)?)
    }

    /// Whether the member prevotes `batch` in the round of `lane`: once a round, and where it is locked on another batch only
    /// with a quorum's later prevotes for this one. The caller has checked the batch ([`BlindBatch::check`]).
    pub fn prevote(&mut self, com: &Committee, lane: Lane, batch: &BlindBatch, valid: Option<&Certificate>) -> Option<Ballot> {
        if !self.owns(com, &lane) || !self.owns(com, &batch.lane) || batch.lane.seq != lane.seq {
            return None;
        }
        self.prevote_from(com, lane.into(), batch.root(), batch.lane.round.into(), valid)
    }

    /// Whether the member prevotes the batch with root `root` in the round `lane`, where `first` is the round it was first proposed in. The caller has checked the batch,
    /// that it is of the number `lane.seq` or goes on from there, and that the batch before that number is locked.
    pub fn prevote_from(&mut self, com: &Committee, lane: Round, root: Digest, first: u64, valid: Option<&Certificate>) -> Option<Ballot> {
        if !self.votes_in(com, &lane) {
            return None;
        }
        let later = |from: u64| {
            valid.is_some_and(|c| {
                let b = &c.ballot;
                b.phase == Phase::Prevote && b.batch == root && b.lane.seq == lane.seq && (from..lane.round).contains(&b.lane.round) && com.certified(c).is_ok()
            })
        };
        // A batch proposed in an earlier round is one a quorum prevoted then.
        if first > lane.round || (first < lane.round && !later(first)) {
            return None;
        }
        let s = self.stands.entry(lane.seq).or_default();
        if s.prevoted.is_some_and(|r| r >= lane.round) || s.released {
            return None;
        }
        // A round up to the one it is locked in is over for it. The block it is locked on may be another than one it precommitted before, and a vote for it there would need a quorum's prevotes from before
        // that round, which nobody has shown (Lean `MemberVotes.tooth_a_round_before_the_lock`).
        if s.locked.is_some_and(|(r, v)| lane.round <= r || v != root && !later(r)) {
            return None;
        }
        s.prevoted = Some(lane.round);
        Some(Ballot { lane, phase: Phase::Prevote, batch: root })
    }

    /// The member precommits what `polka` shows a quorum prevoted, once a round, and is locked on it.
    pub fn precommit(&mut self, com: &Committee, polka: &Certificate) -> Option<Ballot> {
        let b = polka.ballot;
        if !self.votes_in(com, &b.lane) || b.phase != Phase::Prevote || com.certified(polka).is_err() {
            return None;
        }
        let s = self.stands.entry(b.lane.seq).or_default();
        // A round before the one it is locked in is over for it, and so is one before the last it prevoted in: that vote may be for another batch, and with a lock from before it
        // it would have needed a quorum's later prevotes (Lean `Follows.locked`). Without this a quorum whose prevotes come late locks one batch, and the later round another.
        let over = s.locked.is_some_and(|(r, _)| b.lane.round <= r) || s.prevoted.is_some_and(|r| b.lane.round < r);
        if s.released || over {
            return None;
        }
        s.locked = Some((b.lane.round, b.batch));
        Some(Ballot { phase: Phase::Precommit, ..b })
    }

    /// Sign everything the member votes on now, for any instances and sequence numbers, by one signature.
    pub fn sign(&self, ballots: &[Ballot]) -> Vec<Vote> {
        let (Some(tree), Some(key)) = (Tree::new(ballots.iter().map(Ballot::leaf).collect()), &self.key) else { return Vec::new() };
        let signed = Tick { member: self.index, count: ballots.len() as u32, root: tree.root() };
        let signature = key.sign(VOTE_CTX, &signed.digest());
        let vote = |(i, b): (usize, &Ballot)| Vote { ballot: *b, signed, path: tree.path(i as u32).expect("a leaf"), signature: signature.clone() };
        ballots.iter().enumerate().map(vote).collect()
    }

    /// Prepare the ticket cover for the precommit layer. The caller seals it
    /// locally before sending. Only the eventual lock punctures all the lanes.
    pub fn precommit_cover(&self, com: &Committee, batch: &BlindBatch, vote: &Ballot) -> Option<TicketRelease> {
        let s = self.stands.get(&batch.lane.seq)?;
        if s.released || vote.phase != Phase::Precommit || !self.owns(com, &batch.lane)
            || !self.votes_in(com, &vote.lane) || vote.lane.seq != batch.lane.seq
            || s.locked != Some((vote.lane.round, vote.batch)) || vote.batch != batch.root()
        {
            return None;
        }
        self.master.ticket_release(&self.epoch, batch.lane.tag().ok()?, &batch.tickets()).ok()
    }

    /// Hand out the keys of `batch`'s tickets, which `lock` locks, and erase every key of its sequence number. `None` for a
    /// batch without orders. `above` are the batches after it up to the one that was voted on, as [`Committee::locks`] has them.
    pub fn release(&mut self, com: &Committee, lock: &Certificate, batch: &BlindBatch, above: &[BlindBatch]) -> Result<Option<TicketRelease>, BlindError> {
        if !self.votes_in(com, &lock.ballot.lane) || !self.owns(com, &batch.lane) {
            return Err(BlindError::Batch("of another instance, epoch or round"));
        }
        com.locks(lock, batch, above)?;
        let s = self.stands.entry(batch.lane.seq).or_default();
        if s.released {
            return Err(BlindError::Batch("released before"));
        }
        let tickets = batch.tickets();
        let r = match &tickets[..] {
            [] => None,
            some => Some(self.master.ticket_release(&self.epoch, batch.lane.tag()?, some)?),
        };
        s.released = true;
        for round in 0..self.rounds {
            self.master.puncture_lane(Lane { round, ..batch.lane }.tag()?);
        }
        Ok(r)
    }

    /// The epoch its keys are of.
    pub fn epoch(&self) -> u64 {
        self.roster_epoch
    }

    /// The epoch is over: erase every key of it. The member votes on nothing and releases nothing after this.
    pub fn close(&mut self) {
        self.master.puncture_epoch(u64::from_le_bytes(self.instance[..8].try_into().expect("8 bytes")), self.roster_epoch);
        self.key = None;
    }

    /// The member's index in the roster.
    pub fn index(&self) -> u32 {
        self.index
    }

    /// Ticket address space exponent (`2^bits` tickets per round).
    pub fn bits(&self) -> u8 {
        self.bits
    }

    /// Maximum rounds derived in this member's schedule for each sequence number.
    pub fn rounds(&self) -> u8 {
        self.rounds
    }

    /// Snapshot of this member's consensus/release state for `seq`, for crash-safe WAL persistence.
    pub fn stand(&self, seq: u64) -> Option<StandSnapshot> {
        self.stands.get(&seq).cloned()
    }

    /// Restore durable consensus/release state for `seq` from a crash-safe WAL, puncturing `master`
    /// across all rounds of `seq` whenever `snap.released` is set.
    pub fn restore_stand(&mut self, seq: u64, snap: StandSnapshot) -> Result<(), BlindError> {
        if snap.released {
            for round in 0..self.rounds {
                let lane = Lane { instance: self.instance, epoch: self.roster_epoch, seq, round };
                self.master.puncture_lane(lane.tag()?);
            }
        }
        self.stands.insert(seq, snap);
        Ok(())
    }

    /// A corrupt member's share of whatever it likes, for the simulator and tests.
    #[cfg(any(test, feature = "deterministic-testing"))]
    pub fn leak(&self, lane: &Lane, tickets: &[u32]) -> Result<TicketRelease, BlindError> {
        Ok(self.master.ticket_release(&self.epoch, lane.tag()?, tickets)?)
    }
}

#[cfg(test)]
#[path = "blind_seq_tests.rs"]
mod tests;

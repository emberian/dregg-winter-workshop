// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tickets that are used once, and the envelopes sealed under them ([`SingleUseTicketEnvelope`]).
//!
//! The manifest names one slab of tickets ([`SlabConfig`]): for each member the root of its public keys, one key a ticket. Whoever seals an envelope asks the sequencer for a ticket
//! ([`Tickets::told`]), and checks each member's key against the root that it pinned. So a sequencer that answers with other keys gets nothing sealed to them.
//!
//! That slab is of the first epoch. Every later one is the members' own: each makes its keys of the slab from the secret that it has for the slab's epoch and signs their root ([`SlabKeys`]), and a
//! batch brings that into the state ([`crate::book::Seats`]), which says which slabs are to be made: another of this epoch when three quarters of its newest are given, and the first of the next epoch
//! in the last quarter of this one. So the tickets do not run out, within an epoch or at its end (Lean `EpochKeyReplenishment.zero_gap_ticket_replenishment`), and a member that starts again has its keys
//! from the secret of the epoch that runs. Whoever seals to a ticket of a later slab checks the members' signatures of its roots ([`told_slab`]). A ticket is of its slab's epoch: a batch of another one
//! opens nothing under it. When an epoch is over a member has none of its keys any more ([`Keys::forget`]; Lean `old_epoch_puncture_erasure`).
//!
//! A slab waits for no member that is away. When its time is over it is made of those that registered, as many as open an envelope at the least (Lean `quorum_slab_activation_survives_f_absent_seats`): a seat without keys
//! has the root [`NO_TICKET_KEYS`], no share of an envelope, and no part in opening one. As many seats open an envelope as of any other slab, so what is opened is in the logs of as many honest
//! members (Lean `quorum_slab_preserves_s2_honest_log_intersection`), and every member of such a slab may be needed. So a member that it was made without begins the next one when it is back, and tickets are
//! given of that from then on ([`Stock::wants`]).
//!
//! Whoever seals needs the public key of every seat that the envelope is for, and a member that sends none would stop every ticket. So a slab's further tickets go on without a seat that the
//! batches dropped ([`Later::without`]; Lean `only_a_silent_seat_is_dropped`): they are sealed to the seats that are left, never fewer than open an envelope. An envelope says in its header whom
//! it is sealed to. It is good when those are all seats that the slab has now, and beside them only seats that it had before: so what was sealed before a seat was dropped is opened as well,
//! with that seat's key if it gives it, and nobody who seals chooses the seats ([`Tickets::open`]).
//!
//! A ticket has an owner before any key of it is given (Lean `PanZk.Zkvm.TicketLease`). A member's key of a ticket opens every envelope that is sealed under it, so whoever gave one
//! ticket to two, or one whose keys are out, would read the first envelope by having another opened. Whoever asks for a ticket names a key that it uses for that ticket alone. Each member
//! signs that the ticket is that key's, for one key a ticket and for none whose keys it gave ([`Keys::give_to`]; its log has the owner first), and as many as open an envelope are a lease.
//! Whoever seals checks the lease to its own key before it seals ([`given`]) and signs the one envelope ([`Given::seal`]). The envelope brings both, and one that does not is nobody's
//! ([`Tickets::owned`]): no member reads a batch's inputs that have one ([`crate::inputs::Inputs`]), so none gives a key or a vote for it.
//!
//! A member gives out its key of a ticket for an envelope in the inputs that a quorum sealed ([`crate::anchor`]), and then has it no more. The log has which tickets those are, so a member that
//! starts again takes them out of its keys first ([`Keys::open`]). The keys of a ticket whose envelope is in no sealed inputs are never given.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault::{Handoff, MAX_MEMBERS};
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::operator::{Step, follow, roster_root, signed_by};
use panzk_zkvm::solana_squared::slot_encrypt::{
    self, GgmEnvelopeError, GgmTicketMaster, Hash, LeasedBy, NO_TICKET_KEYS, PreFetchedTicket, Release, Setup, SingleUseTicketColumn, SingleUseTicketEnvelope, TicketLease, TicketName, TicketSlab,
    TicketSlabTree, Vector, check_ticket_release, open_single_use_ticket, verify_all_ticket_columns, verify_single_use_column,
};
use slot_encrypt::ticket_lease::TicketPlan;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::config::{NetworkManifest, decode_hex_exact};
use crate::core::{packed_walk, unpacked_walk};
use crate::wire::{BinReader, BinWriter, WireMsg};

/// The slab that the manifest names, of the first epoch.
pub const SLAB: u32 = 0;
/// Tickets that a maker of batches takes from a slab at a time, at the most. The log has them before anybody gets one, so none is given to two after a restart.
pub(crate) const TAKES: u32 = 32;

/// How many of the last tickets of a slab of `each` a maker of batches gives while one batch is made, at the most, of `makers`. The last quarter lasts eight batches at that, in which the members register
/// the next slab (Lean `room`).
pub fn rate(each: u32, makers: u32) -> u32 {
    (each / 32 / makers.max(1)).max(1)
}

/// Whether a slab of `each` tickets of which `given` are given is to have another after it: three quarters are.
pub fn is_due(given: u32, each: u32) -> bool {
    4 * u64::from(given) >= 3 * u64::from(each)
}

/// How many tickets a maker of batches takes at a time of a slab of `each`, where there are `makers` of them: everybody has some of a small slab.
fn run_of(each: u32, makers: u32) -> u32 {
    if makers > 1 { TAKES.min(each / (4 * makers)).max(1) } else { TAKES }
}

/// Which of `makers` makers of batches gives the ticket at the place `j` of a slab of `each`: a slab is shared out among them by runs, one after another ([`Stock`]). A member signs
/// whose a ticket is for that maker alone, so none has another's tickets leased to keys that nobody seals with.
pub fn maker_of(each: u32, makers: u32, j: u32) -> u32 {
    j / run_of(each, makers) % makers.max(1)
}

/// A ticket: its slab, and its place there.
pub type Ticket = (u32, u32);

/// A ticket as one number, as a batch names those that it opens. Those of the manifest's slab are their places.
pub fn number(t: Ticket) -> u64 {
    u64::from(t.0) << 32 | u64::from(t.1)
}

/// The ticket of the number `n`.
pub fn place(n: u64) -> Ticket {
    ((n >> 32) as u32, n as u32)
}

/// The ticket that `e` is sealed to.
pub fn ticket_of(e: &SingleUseTicketEnvelope) -> Ticket {
    (e.slab_id, e.ticket_j)
}

/// Whom envelopes are sealed to, as the manifest has it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlabConfig {
    pub seed_hex: String,
    pub epoch: u64,
    /// A power of two.
    pub tickets: u32,
    /// How many members open an envelope.
    pub threshold: u32,
    /// The root of each member's keys, in the roster's order.
    pub roots_hex: Vec<String>,
}

impl SlabConfig {
    pub fn slab(&self) -> Result<TicketSlab, String> {
        let roots = self.roots_hex.iter().map(|r| decode_hex_exact("ticket_slab.roots_hex", r)).collect::<Result<_, _>>()?;
        Ok(TicketSlab { seed: decode_hex_exact("ticket_slab.seed_hex", &self.seed_hex)?, epoch: self.epoch, slab_id: SLAB, tickets: self.tickets, threshold: self.threshold, roots })
    }
}

/// A member's tree of keys for the epoch of `r`, from the one secret of its votes and tickets.
fn master(r: &Handoff, member: u32, secret: &[u8; 32]) -> GgmTicketMaster {
    let mut h = blake3::Hasher::new_derive_key("solana-squared-node single-use ggm master v1");
    h.update(secret).update(&r.instance).update(&r.epoch.to_le_bytes()).update(&member.to_le_bytes());
    GgmTicketMaster::from_seed(member as usize, r.epoch, h.finalize().into())
}

fn bad(e: GgmEnvelopeError) -> String {
    format!("tickets: {e:?}")
}

/// Whether the seats `seats` alone open an envelope of the committee `r` whoever of them lies: at the most those that may, or stakers with a third of the stake between them where the members vote for
/// `stakes`. An envelope that is locked and that nobody can open ends the chain, so a seat is dropped only where this holds of the others (Lean `SilentSeat.without_the_last_three_open`). Of stakes 30, 25, 20, 15 and
/// 10 that is the last alone, and of equal members none.
pub fn bears(r: &Handoff, stakes: &[u64], seats: &[u32]) -> bool {
    let liars = if stakes.is_empty() {
        r.fault_bound as usize
    } else {
        let mut of: Vec<u128> = seats.iter().map(|i| stakes.get(*i as usize).copied().unwrap_or(0).into()).collect();
        of.sort_unstable();
        let total: u128 = stakes.iter().map(|s| u128::from(*s)).sum();
        // The most that a third of the stake can be: the smallest first.
        of.iter().scan(0, |sum, s| { *sum += 3 * s; Some(*sum) }).take_while(|sum| *sum <= total).count()
    };
    opens(r, stakes).is_some_and(|n| seats.len() >= n as usize + liars)
}

/// What a member signs when the seat `seat` has not sent it its key of the ticket `at`, for as long as [`SILENT_MS`] and however often it asked. It is of the instance and the epoch, so it says nothing of
/// another network's seat or of whoever has that seat later.
pub fn silent_word(instance: &[u8; 32], epoch: u64, at: Ticket, seat: u32) -> [u8; 32] {
    let mut b = instance.to_vec();
    b.extend(epoch.to_le_bytes());
    [at.0, at.1, seat].iter().for_each(|n| b.extend(n.to_le_bytes()));
    blake3::derive_key("solana-squared-node: a seat sends no key of a ticket, v1", &b)
}

/// For so long a member asks a seat for its key of a ticket before it signs that the seat sends none. A node is started again in less. Whoever waits for the ticket waits a minute at the most.
pub const SILENT_MS: u64 = 20_000;

/// Whether a committee can have tickets: an envelope is sealed to four at the least, and two or more open it.
pub fn takes(r: &Handoff, stakes: &[u64]) -> bool {
    r.committee_size >= 4 && opens(r, stakes).is_some_and(|n| n >= 2)
}

/// How many members of the committee `r` open an envelope, each with one share: all but those that may lie, or, where they vote for `stakes`, as many as every quorum of the stake has
/// ([`slot_encrypt::opens`](panzk_zkvm::solana_squared::slot_encrypt::opens)). `None` where so many may lie, or have so much of the stake, that no number is right: such a committee has no tickets
/// (Lean `tooth_a_bare_majority_leases_a_ticket_twice`).
pub fn opens(r: &Handoff, stakes: &[u64]) -> Option<u32> {
    slot_encrypt::opens(r.committee_size as usize, r.fault_bound as usize, stakes).map(|n| n as u32)
}

/// [`slot_encrypt::suffice`](panzk_zkvm::solana_squared::slot_encrypt::suffice) of a slab that `threshold` members open.
pub fn suffice(threshold: u32, stakes: &[u64], seats: impl Iterator<Item = u32>) -> bool {
    slot_encrypt::suffice(threshold as usize, stakes, seats)
}

/// Make the slab of `tickets` tickets of the members whose secrets these are.
pub fn keygen(r: &Handoff, stakes: &[u64], secrets: &[[u8; 32]], seed: Hash, tickets: u32) -> Result<SlabConfig, String> {
    let threshold = opens(r, stakes).ok_or("a committee that has no tickets")?;
    let setup = Setup::new_single_use(seed, secrets.len()).map_err(|e| format!("tickets: {e:?}"))?;
    // The shared pool bounds active members by the configured thread budget and preserves roster order.
    let roots = std::panic::catch_unwind(|| {
        dsig_field::par::map_range(secrets.len(), 1, |i| master(r, i as u32, &secrets[i]).build_slab_root(&setup, SLAB, tickets))
    })
    .map_err(|_| "a member's tickets".to_string())?;
    let roots_hex = roots.into_iter().map(|root| root.map(hex::encode).map_err(bad)).collect::<Result<_, _>>()?;
    Ok(SlabConfig { seed_hex: hex::encode(seed), epoch: r.epoch, tickets, threshold, roots_hex })
}

/// A member's word of its keys of a slab after the manifest's (Lean `EpochKeyReplenishment.Registration`): their root, for the roster of the slab's epoch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabKeys {
    pub epoch: u64,
    pub slab: u32,
    pub member: u32,
    pub tickets: u32,
    pub root: Hash,
    pub signature: [u8; 64],
}

impl SlabKeys {
    /// The roster is named by its instance, epoch, members and numbers, as where a member registers its vote key: what closed the epoch before is not known when the keys are made.
    fn message(roster: &Handoff, slab: u32, member: u32, tickets: u32, root: &Hash) -> [u8; 50] {
        let named = Handoff { prev_entry: [0; 32], prev_closing_batch: [0; 32], ..*roster };
        let numbers = [slab.to_le_bytes(), member.to_le_bytes(), tickets.to_le_bytes()].concat();
        digest50_framed(b"solana-squared.ticket-slab/v1", &[&named.digest(&HostKeccak256), &numbers, root])
    }

    pub fn sign(key: &SigningKey, roster: &Handoff, slab: u32, member: u32, tickets: u32, root: Hash) -> Self {
        let signature = key.sign(&Self::message(roster, slab, member, tickets, &root)).to_bytes();
        SlabKeys { epoch: roster.epoch, slab, member, tickets, root, signature }
    }

    /// Whether `holder`, who has the seat in `roster`, signed it for that roster. A staker without the seat signs nothing that counts (Lean `unauthorized_staker_registration_rejected`), and nobody's
    /// word makes the manifest's slab, or is the root of a seat without keys.
    pub fn is_of(&self, roster: &Handoff, holder: &[u8; 32]) -> bool {
        let named = self.epoch == roster.epoch && self.member < roster.committee_size && self.slab != SLAB && self.root != NO_TICKET_KEYS;
        named && signed_by(holder, &Self::message(roster, self.slab, self.member, self.tickets, &self.root), &self.signature)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u64(self.epoch);
        w.u32(self.slab);
        w.u32(self.member);
        w.u32(self.tickets);
        w.fixed(&self.root);
        w.fixed(&self.signature);
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let k = SlabKeys { epoch: r.u64()?, slab: r.u32()?, member: r.u32()?, tickets: r.u32()?, root: r.fixed()?, signature: r.fixed()? };
        r.is_empty().then_some(k)
    }
}

/// The slab `slab` of the roster `roster` with the members' roots `roots`, in a network whose first slab is `first`: as many tickets, and as many members open an envelope as the roster's numbers and stakes say
/// ([`opens`]), whether it is made of all seats or without some ([`NO_TICKET_KEYS`]).
pub fn slab_after(first: &TicketSlab, roster: &Handoff, stakes: &[u64], slab: u32, roots: Vec<Hash>) -> TicketSlab {
    // Nobody opens an envelope of a committee that has no tickets: `u32::MAX` members are never there.
    TicketSlab { seed: first.seed, epoch: roster.epoch, slab_id: slab, tickets: first.tickets, threshold: opens(roster, stakes).unwrap_or(u32::MAX), roots }
}

/// A slab after the manifest's, with what shows whose it is: the members of its epoch, and their words, each at its seat. A seat that the slab is made without has none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Later {
    pub slab: TicketSlab,
    pub members: Vec<[u8; 32]>,
    pub words: Vec<Vec<u8>>,
    /// The seats that its further tickets are without, by the batches: they have their roots still, and what was sealed to them before is theirs to open.
    pub without: BTreeSet<u32>,
    /// Optional per-member stakes where the epoch's roster entry commits to stakes (`roster_root`).
    pub stakes: Vec<u64>,
}

impl Later {
    /// The slab `slab` of the roster `roster`, whose seats `members` have, of the words that some of them gave of their keys, by seat.
    pub fn of(first: &TicketSlab, roster: &Handoff, stakes: &[u64], members: Vec<[u8; 32]>, slab: u32, words: &BTreeMap<u32, Vec<u8>>) -> Self {
        let words: Vec<Vec<u8>> = (0..members.len() as u32).map(|i| words.get(&i).cloned().unwrap_or_default()).collect();
        let roots = words.iter().map(|w| SlabKeys::from_bytes(w).map_or(NO_TICKET_KEYS, |k| k.root)).collect();
        Later { slab: slab_after(first, roster, stakes, slab, roots), members, words, without: BTreeSet::new(), stakes: stakes.to_vec() }
    }

    /// The same without the seats `seats` from now on.
    pub fn without(self, seats: impl IntoIterator<Item = u32>) -> Self {
        Later { without: seats.into_iter().collect(), ..self }
    }
}

/// What everybody knows of the network's tickets.
pub struct Tickets {
    setup: Arc<Setup>,
    /// Cached per-committee-size `Setup`s so later slabs of resized epochs (`N_e -> N_{e+1}`) verify under their own `Setup::new_single_use(seed, N_e)`.
    setups: BTreeMap<usize, Arc<Setup>>,
    pub slab: TicketSlab,
    /// The network's instance, and who has the seats of the manifest's slab, in the roster's order: what a ticket's lease is read by ([`Self::leased`]).
    vault: Hash,
    members: Arc<[[u8; 32]]>,
    /// The stakes that the first entry names beside them, where they vote for stake. Empty: it names none.
    stakes: Arc<[u64]>,
    /// The slabs after the manifest's that the state has made, of every member or of as many as registered in time. Tickets are given from them in their order.
    later: BTreeMap<u32, Later>,
    /// The seats that the further tickets of the manifest's slab are without ([`Later::without`]).
    first_without: BTreeSet<u32>,
}

impl Tickets {
    pub fn of(m: &NetworkManifest) -> Result<Option<Self>, String> {
        let Some(c) = &m.ticket_slab else { return Ok(None) };
        Self::staked(c, &m.handoff()?, m.member_pubkeys()?, &m.stakes()).map(Some)
    }

    /// The tickets of the committee `r`, whose seats `members` have, as `c` names them.
    pub fn new(c: &SlabConfig, r: &Handoff, members: Vec<[u8; 32]>) -> Result<Self, String> {
        Self::staked(c, r, members, &[])
    }

    /// The same of a committee whose entry names the stake of each member ([`roster_root`]).
    pub fn staked(c: &SlabConfig, r: &Handoff, members: Vec<[u8; 32]>, stakes: &[u64]) -> Result<Self, String> {
        let slab = c.slab()?;
        if members.len() != r.committee_size as usize || !(stakes.is_empty() || stakes.len() == members.len()) || roster_root(&members, stakes) != r.members_root {
            return Err("ticket_slab: not of this committee's members".into());
        }
        // Whoever locks a batch opens its envelopes, and no third of the committee does.
        if opens(r, stakes) != Some(slab.threshold) {
            return Err("ticket_slab: as many members open an envelope as every quorum has and no third of the committee or of its stake. Keys that were made before that was so have to be made again".into());
        }
        // The manifest's slab is of every member: only a later one is made without a member that was away.
        if slab.roots.len() != r.committee_size as usize || slab.is_partial() || slab.epoch != r.epoch || !takes(r, stakes) || !slab.tickets.is_power_of_two() || !(2..=r.committee_size).contains(&slab.threshold) {
            return Err("ticket_slab: not of this committee".into());
        }
        let setup = Arc::new(Setup::new_single_use(slab.seed, slab.roots.len()).map_err(|e| format!("tickets: {e:?}"))?);
        let setups = BTreeMap::from([(slab.roots.len(), setup.clone())]);
        Ok(Tickets { setup, setups, slab, vault: r.instance, members: members.into(), stakes: stakes.into(), later: BTreeMap::new(), first_without: BTreeSet::new() })
    }

    fn same(&self) -> Self {
        Tickets { setup: self.setup.clone(), setups: self.setups.clone(), slab: self.slab.clone(), vault: self.vault, members: self.members.clone(), stakes: self.stakes.clone(), later: self.later.clone(), first_without: self.first_without.clone() }
    }

    /// The `Setup` for `slab`, matching that slab's own committee size `N_e`.
    pub fn setup_of(&self, slab: u32) -> Option<&Arc<Setup>> {
        let n = self.slab_of(slab)?.roots.len();
        self.setups.get(&n)
    }

    /// The same with the manifest's slab alone.
    pub fn first(&self) -> Self {
        Tickets { later: BTreeMap::new(), first_without: BTreeSet::new(), ..self.same() }
    }

    /// The same where the further tickets of the manifest's slab are without the seats `seats`. As many are left as open an envelope.
    pub fn first_without(&self, seats: BTreeSet<u32>) -> Result<Self, String> {
        if !self.leaves(&self.slab, &seats) {
            return Err("the first slab would be of fewer members than open an envelope".into());
        }
        Ok(Tickets { first_without: seats, ..self.same() })
    }

    /// The same with the slabs `later` beside the manifest's. `None`: they are the ones here.
    /// Later slabs may belong to resized committees (`4..=MAX_MEMBERS`), each verified under its own `Setup`.
    pub fn with(&self, later: Vec<Later>) -> Result<Option<Self>, String> {
        if later.len() == self.later.len() && later.iter().all(|l| self.later.get(&l.slab.slab_id) == Some(l)) {
            return Ok(None);
        }
        // As many seats as open an envelope are left, whatever was dropped.
        let left = |l: &Later| {
            let stakes = self.stakes_for_later(l);
            let remaining = l.slab.seats().filter(|i| !l.without.contains(&(*i as u32)));
            if stakes.is_empty() {
                suffice(l.slab.threshold, stakes, remaining.map(|i| i as u32))
            } else {
                TicketPlan::of(l.slab.roots.len(), l.slab.threshold as usize, stakes, remaining.collect()).is_some()
            }
        };
        let fits = |l: &Later| {
            let s = &l.slab;
            let n = s.roots.len();
            s.slab_id != SLAB
                && (s.seed, s.tickets) == (self.slab.seed, self.slab.tickets)
                && l.members.len() == n
                && (4..=MAX_MEMBERS).contains(&n)
                && (l.stakes.is_empty() || l.stakes.len() == n)
                && (2..=n as u32).contains(&s.threshold)
        };
        if let Some(l) = later.iter().find(|l| !fits(l) || !left(l)) {
            return Err(format!("slab {} is not of this network's tickets", l.slab.slab_id));
        }
        let mut setups = self.setups.clone();
        for l in &later {
            let n = l.slab.roots.len();
            if !setups.contains_key(&n) {
                let s = Arc::new(Setup::new_single_use(self.slab.seed, n).map_err(|e| format!("tickets: {e:?}"))?);
                setups.insert(n, s);
            }
        }
        Ok(Some(Tickets { setups, later: later.into_iter().map(|l| (l.slab.slab_id, l)).collect(), ..self.same() }))
    }

    /// The same with the slabs `later` beside the manifest's, whose further tickets are without the seats `first_without`. `None`: so it is here.
    pub fn knowing(&self, later: Vec<Later>, first_without: BTreeSet<u32>) -> Result<Option<Self>, String> {
        match self.with(later)? {
            Some(t) => t.first_without(first_without).map(Some),
            None if first_without == self.first_without => Ok(None),
            None => self.first_without(first_without).map(Some),
        }
    }

    /// The slab of this network with the number `slab`.
    pub fn slab_of(&self, slab: u32) -> Option<&TicketSlab> {
        if slab == SLAB { Some(&self.slab) } else { self.later.get(&slab).map(|l| &l.slab) }
    }

    /// Who has the seats of the slab `slab`, in the roster's order.
    pub fn members_of(&self, slab: u32) -> Option<&[[u8; 32]]> {
        if slab == SLAB { Some(&self.members) } else { self.later.get(&slab).map(|l| &l.members[..]) }
    }

    /// `v`, which names the seats of the slab `s`, with what else the entry of its epoch names them by: the stakes, where that epoch's entry names stakes.
    fn with_stakes(&self, s: &TicketSlab, mut v: Value) -> Value {
        let stakes = self.stakes_of(s);
        if !stakes.is_empty() {
            v["stakes"] = stakes.iter().map(u64::to_string).collect();
        }
        v
    }

    /// The ticket `at` of this network, as its lease names it. `None`: the network has no such ticket.
    pub fn name(&self, at: Ticket) -> Option<TicketName> {
        let s = self.slab_of(at.0).filter(|s| at.1 < s.tickets)?;
        Some(TicketName { vault: self.vault, epoch: s.epoch, slab_id: at.0, ticket_j: at.1 })
    }

    fn stakes_for_later<'a>(&'a self, l: &'a Later) -> &'a [u64] {
        if !l.stakes.is_empty() {
            &l.stakes
        } else if l.slab.epoch == self.slab.epoch {
            &self.stakes
        } else {
            &[]
        }
    }

    /// The stakes of the members of the slab `s`: those that its epoch's entry names.
    pub(crate) fn stakes_of(&self, s: &TicketSlab) -> &[u64] {
        if let Some(l) = self.later.get(&s.slab_id) {
            self.stakes_for_later(l)
        } else if s.epoch == self.slab.epoch {
            &self.stakes
        } else {
            &[]
        }
    }

    /// Whose signatures are a lease of a ticket of the slab `s` ([`LeasedBy::of`]).
    fn quorum(&self, s: &TicketSlab) -> LeasedBy<'_> {
        LeasedBy::of(s.threshold as usize, self.stakes_of(s))
    }

    /// Whether the slab `s` without the seats `without` has enough that open an envelope.
    fn leaves(&self, s: &TicketSlab, without: &BTreeSet<u32>) -> bool {
        let stakes = self.stakes_of(s);
        let remaining = s.seats().filter(|i| !without.contains(&(*i as u32)));
        if stakes.is_empty() {
            suffice(s.threshold, stakes, remaining.map(|i| i as u32))
        } else {
            TicketPlan::of(s.roots.len(), s.threshold as usize, stakes, remaining.collect()).is_some()
        }
    }

    pub(crate) fn active_word(&self, at: Ticket, owner: &Hash) -> Option<Hash> {
        let s = self.slab_of(at.0)?;
        if self.stakes_of(s).is_empty() || self.width(at.0) == s.roots.len() { return None; }
        Some(self.name(at)?.active_word(owner, s, self.seats(at.0)))
    }

    /// Whether `lease` says that the ticket `at` is its owner's: as many members of the slab's committee as it takes signed that, each once.
    pub fn leased(&self, at: Ticket, lease: &TicketLease) -> bool {
        let (Some(name), Some(m), Some(s)) = (self.name(at), self.members_of(at.0), self.slab_of(at.0)) else { return false };
        lease.holds(&name, m, self.quorum(s), &signed_by)
    }

    /// Whether `e` is the envelope that the owner of its ticket sealed: it brings a lease of the ticket and the word of the lease's owner on itself. Nothing else is opened under a
    /// ticket, whoever asks: the members' keys of it open every envelope under it, and whoever gave the ticket may have given it twice.
    pub fn owned(&self, e: &SingleUseTicketEnvelope) -> bool {
        let Some(s) = self.slab_of(e.slab_id).filter(|s| s.epoch == e.epoch && e.ticket_j < s.tickets) else { return false };
        let Some(m) = self.members_of(e.slab_id) else { return false };
        e.is_owned(self.vault, m, self.quorum(s), &signed_by)
    }

    /// Whether `signature` is the member's at the seat `member`, that the ticket `at` is the key `owner`'s.
    pub fn is_gift(&self, at: Ticket, owner: &[u8; 32], member: u32, signature: &[u8; 64]) -> bool {
        let (Some(name), Some(m)) = (self.name(at), self.members_of(at.0)) else { return false };
        m.get(member as usize).is_some_and(|k| signed_by(k, &name.lease_word(owner), signature))
    }

    fn slabs(&self) -> impl Iterator<Item = &TicketSlab> + '_ {
        std::iter::once(&self.slab).chain(self.later.values().map(|l| &l.slab))
    }

    /// The slabs of `epoch`, in their order.
    pub fn given(&self, epoch: u64) -> impl Iterator<Item = &TicketSlab> + '_ {
        self.slabs().filter(move |s| s.epoch == epoch)
    }

    /// The seats that the further tickets of the slab `slab` are without, by the batches.
    fn dropped(&self, slab: u32) -> Option<&BTreeSet<u32>> {
        if slab == SLAB { Some(&self.first_without) } else { self.later.get(&slab).map(|l| &l.without) }
    }

    /// The seats that a ticket of the slab `slab` is sealed to now, in their order: those that have keys of it, all or those that it was made of, without those that were dropped since.
    pub fn seats(&self, slab: u32) -> impl Iterator<Item = usize> + '_ {
        let dropped = self.dropped(slab);
        self.slab_of(slab).into_iter().flat_map(TicketSlab::seats).filter(move |i| dropped.is_none_or(|d| !d.contains(&(*i as u32))))
    }

    /// How many those are: with a key of each, a ticket of the slab is sealed to. Zero where there is no such slab.
    pub fn width(&self, slab: u32) -> usize {
        self.seats(slab).count()
    }

    /// Whether tickets of the slab `s` of this network are given: one that is without a seat, from the first or since a batch dropped it, gives them until its epoch has a later slab. Every
    /// member of such a slab may be needed to open an envelope, and the later one has the seat that began it.
    pub fn gives(&self, s: &TicketSlab) -> bool {
        (!s.is_partial() && self.dropped(s.slab_id).is_none_or(BTreeSet::is_empty)) || self.given(s.epoch).last().is_some_and(|l| l.slab_id == s.slab_id)
    }

    /// Of the slabs of `epoch` and those after it the least number: no batch from `epoch` on uses one before that. `None` where `epoch` has none here.
    pub fn first_from(&self, epoch: u64) -> Option<u32> {
        self.given(epoch).next()?;
        self.slabs().filter(|s| s.epoch >= epoch).map(|s| s.slab_id).min()
    }

    /// Whether `e` is sealed under a ticket that a batch of `epoch` opens. One of a slab of another epoch is none: the members that open it have this epoch's keys.
    pub fn names(&self, e: &SingleUseTicketEnvelope, epoch: u64) -> bool {
        e.epoch == epoch && self.slab_of(e.slab_id).is_some_and(|s| s.epoch == epoch && e.ticket_j < s.tickets)
    }

    /// Whether this is the key of `ticket` that the member's root has.
    pub fn is_key(&self, ticket: Ticket, c: &SingleUseTicketColumn) -> bool {
        let (Some(s), Some(setup)) = (self.slab_of(ticket.0), self.setup_of(ticket.0)) else { return false };
        s.roots.get(c.member).is_some_and(|root| verify_single_use_column(setup, s.epoch, s.slab_id, ticket.1, s.tickets, root, c).is_ok())
    }

    /// What is answered to whoever asks for a ticket. With a later slab comes what shows it to somebody who has the manifest alone ([`told_slab`]): `walk` leads to the entry of its epoch.
    pub fn told(&self, ticket: Ticket, columns: &[SingleUseTicketColumn], walk: &[Step]) -> Result<Value, String> {
        let hexes = |l: &[Hash]| l.iter().map(hex::encode).collect::<Vec<_>>();
        let shown = |s: &TicketSlab| json!({ "seed": hex::encode(s.seed), "epoch": s.epoch.to_string(), "slab": s.slab_id, "tickets": s.tickets, "threshold": s.threshold, "roots": hexes(&s.roots) });
        let mut v = json!({
            "slab": shown(self.slab_of(ticket.0).ok_or("no such slab of tickets in this network")?),
            "ticket": ticket.1,
            "columns": columns.iter().map(|c| json!({ "member": c.member, "key": hex::encode(&c.u_bytes), "path": hex::encode(c.path.as_flattened()) })).collect::<Vec<_>>(),
        });
        if let Some(l) = self.later.get(&ticket.0) {
            v["by"] = self.with_stakes(&l.slab, json!({
                "first": shown(&self.slab), "handoffs": hex::encode(packed_walk(walk)?), "members": hexes(&l.members),
                // A seat without keys has signed nothing: its root says so, and its place here is empty.
                "signatures": l.words.iter().map(|w| hex::encode(SlabKeys::from_bytes(w).map_or([0; 64], |k| k.signature))).collect::<Vec<_>>(),
            }));
        }
        Ok(v)
    }

    /// The same for whoever asked under the key of `lease`, with the members' word that the ticket is that key's and what it is read by ([`given`]): the entries to the committee of the
    /// slab's epoch and its members' keys, also for the manifest's slab, which has no `by`.
    pub fn told_to(&self, ticket: Ticket, columns: &[SingleUseTicketColumn], walk: &[Step], lease: &TicketLease) -> Result<Value, String> {
        let mut v = self.told(ticket, columns, walk)?;
        let (slab, members) = self.slab_of(ticket.0).zip(self.members_of(ticket.0)).ok_or("no such slab of tickets in this network")?;
        v["lease"] = self.with_stakes(slab, json!({
            "owner": hex::encode(lease.owner),
            "handoffs": hex::encode(packed_walk(walk)?),
            "members": members.iter().map(hex::encode).collect::<Vec<_>>(),
            "signatures": lease.signatures.iter().map(|(member, s)| json!({ "member": member, "signature": hex::encode(s) })).collect::<Vec<_>>(),
        }));
        Ok(v)
    }

    /// The seats that `e` is sealed to, where those are seats that an envelope of its slab may be for: every seat that the slab's tickets are sealed to now, and beside them only seats that
    /// have keys of the slab, which it was sealed to before they were dropped. `None`: it is for others, and holds nothing for anybody. Whoever seals has no choice in this, so nobody
    /// makes an envelope that waits for a member of the sender's choosing.
    pub fn sealed_to(&self, e: &SingleUseTicketEnvelope) -> Option<Vec<usize>> {
        self.opening(e).map(|(p, _)| p.columns)
    }

    pub(crate) fn opening<'a>(&self, e: &'a SingleUseTicketEnvelope) -> Option<(TicketPlan, std::borrow::Cow<'a, SingleUseTicketEnvelope>)> {
        let (s, setup) = (self.slab_of(e.slab_id)?, self.setup_of(e.slab_id)?);
        let (seats, plan, inner) = TicketPlan::read(setup, s.threshold as usize, self.stakes_of(s), e)?;
        let has_keys = |i: &usize| s.roots.get(*i).is_some_and(|r| *r != NO_TICKET_KEYS);
        (seats.iter().all(has_keys) && self.seats(e.slab_id).all(|i| seats.contains(&i))).then_some((plan, inner))
    }

    /// Open `e` with the keys of the members that it is sealed to and what they gave out for its ticket. What is not such a member's is left out. `Err`: a key is not here, or too few gave.
    /// `Ok(None)`: the envelope holds nothing, which whoever has the same finds as well.
    pub fn open(&self, e: &SingleUseTicketEnvelope, by: &Opening) -> Result<Option<Vec<u8>>, String> {
        self.open_from(e, by.columns.iter(), by.releases.iter())
    }

    /// A short or misaddressed envelope can be void even before a full
    /// threshold arrives. Leave that decision to open_from.
    pub(crate) fn needs_more<'a>(&self, e: &SingleUseTicketEnvelope, given: impl Iterator<Item = &'a Release>) -> bool {
        use panzk_zkvm::solana_squared::slot_encrypt::ggm_envelope::GGM_AEAD_TAG_BYTES;
        let Some(setup) = self.setup_of(e.slab_id) else { return false };
        self.opening(e).is_some_and(|(p, inner)| given.filter(|r| !r.bytes.is_empty() && p.columns.contains(&r.member)).count() < p.threshold
            && inner.ciphertext.len() >= SingleUseTicketEnvelope::header_bytes_for_setup(setup, p.threshold) + GGM_AEAD_TAG_BYTES)
    }

    /// Why `e` does not open with these, in words. `None`: it opens, or it holds nothing.
    pub(crate) fn shut<'a>(
        &self, e: &SingleUseTicketEnvelope, columns: impl Iterator<Item = &'a SingleUseTicketColumn>, releases: impl Iterator<Item = &'a Release>,
    ) -> Option<String> {
        let (s, setup) = (self.slab_of(e.slab_id)?, self.setup_of(e.slab_id)?);
        let (plan, _) = self.opening(e)?;
        let seats = plan.columns;
        let columns: Vec<_> = columns.filter(|c| seats.contains(&c.member)).cloned().collect();
        let releases: Vec<_> = releases.filter(|r| !r.bytes.is_empty()).collect();
        let why = self.open_from(e, columns.iter(), releases.iter().copied()).err()?;
        let keys = verify_all_ticket_columns(setup, s.epoch, s.slab_id, e.ticket_j, s.tickets, &s.roots, &columns).unwrap_or_default();
        let is_good = |r: &&&Release| keys.get(r.member).is_some_and(|k| !k.is_empty() && check_ticket_release(setup, k, r).is_ok());
        let (gave, good): (Vec<_>, Vec<_>) = (releases.iter().map(|r| r.member).collect(), releases.iter().filter(is_good).map(|r| r.member).collect());
        Some(format!("the envelope under ticket {} of slab {} is sealed to members {seats:?}, and {} of them open it: {gave:?} gave, and what {good:?} gave is good ({why})", e.ticket_j, e.slab_id, plan.threshold))
    }

    /// The producer already holds columns and releases in member order.
    /// Borrow them until selecting the columns and checking the releases.
    pub(crate) fn open_from<'a>(
        &self, e: &SingleUseTicketEnvelope, columns: impl Iterator<Item = &'a SingleUseTicketColumn>, releases: impl Iterator<Item = &'a Release>,
    ) -> Result<Option<Vec<u8>>, String> {
        let s = self.slab_of(e.slab_id).filter(|s| e.epoch == s.epoch && e.ticket_j < s.tickets).ok_or("an envelope under no ticket of this network")?;
        let setup = self.setup_of(e.slab_id).ok_or("an envelope under no ticket of this network")?;
        let Some((plan, inner)) = self.opening(e) else { return Ok(None) };
        let seats = plan.columns;
        let columns: Vec<_> = columns.filter(|c| seats.contains(&c.member)).cloned().collect();
        let keys = verify_all_ticket_columns(setup, s.epoch, s.slab_id, e.ticket_j, s.tickets, &s.roots, &columns).map_err(bad)?;
        if let Some(i) = seats.iter().find(|i| keys[**i].is_empty()) {
            return Err(format!("the key of member {i}, which the envelope is sealed to, is not here"));
        }
        let mut given: Vec<_> = releases.cloned().collect();
        loop {
            match open_single_use_ticket(setup, plan.threshold, &keys, &inner, &given) {
                Ok((_, holds)) => return Ok(Some(holds)),
                Err(GgmEnvelopeError::Ciphertext) => return Ok(None),
                Err(GgmEnvelopeError::InvalidRelease(m) | GgmEnvelopeError::DuplicateMember(m)) => {
                    let at = given.iter().rposition(|r| r.member == m).ok_or("a member that gave nothing")?;
                    given.remove(at);
                }
                Err(e) => return Err(bad(e)),
            }
        }
    }
}

/// The slab that an answer of [`Tickets::told`] names, for whoever has the manifest: its slab `first` and its committee's entry `anchor`. A later slab is of the committee that the entries lead to, each with a
/// quorum of the one before. Every seat that has a root in it signed that root, and those are as many as open an envelope at the least: whatever the sequencer says of the others, as many members as
/// the committee's numbers ask give their keys before anybody reads what is sealed.
pub fn told_slab(first: &TicketSlab, anchor: &Handoff, told: &Value) -> Result<TicketSlab, String> {
    told_roster(first, anchor, told).map(|of| of.0)
}

/// The same, with the entry of the slab's committee.
fn told_roster(first: &TicketSlab, anchor: &Handoff, told: &Value) -> Result<(TicketSlab, Handoff), String> {
    let s = &told["slab"];
    let word = |k: &str| s[k].as_str().ok_or_else(|| format!("a ticket's slab without its {k}"));
    let count = |k: &str| s[k].as_u64().and_then(|n| u32::try_from(n).ok()).ok_or_else(|| format!("a ticket's slab without its {k}"));
    let hashes = |v: &Value, what: &str| v.as_array().ok_or_else(|| format!("a ticket's slab without its {what}"))?.iter().map(|r| decode_hex_exact(what, r.as_str().unwrap_or_default())).collect::<Result<Vec<Hash>, String>>();
    let epoch = word("epoch")?.parse::<u64>().map_err(|e| format!("a slab's epoch: {e}"))?;
    let slab = TicketSlab { seed: decode_hex_exact("a slab's seed", word("seed")?)?, epoch, slab_id: count("slab")?, tickets: count("tickets")?, threshold: count("threshold")?, roots: hashes(&s["roots"], "roots")? };
    if slab.slab_id == SLAB {
        return if slab == *first && first.epoch == anchor.epoch { Ok((slab, *anchor)) } else { Err("the sequencer names another first slab than the manifest".into()) };
    }
    let by = &told["by"];
    let steps = by["handoffs"].as_str().and_then(|w| unpacked_walk(&hex::decode(w).ok()?)).ok_or("a later slab without the entries that lead to its committee")?;
    let entry = follow(anchor, &steps).filter(|e| e.epoch == epoch).ok_or("entries that do not lead from this network's committee to the slab's")?;
    let members = hashes(&by["members"], "members")?;
    let stakes = stakes_in(by, members.len())?;
    if members.len() != entry.committee_size as usize || roster_root(&members, &stakes) != entry.members_root {
        return Err("a later slab of others than the committee of its epoch".into());
    }
    if slab.roots.len() != members.len() || slab != slab_after(first, &entry, &stakes, slab.slab_id, slab.roots.clone()) {
        return Err("a slab of other tickets than this network gives".into());
    }
    let signatures = by["signatures"].as_array().filter(|l| l.len() == members.len()).ok_or("a later slab without its members' signatures")?;
    let has_plan = if stakes.is_empty() {
        suffice(slab.threshold, &stakes, slab.seats().map(|i| i as u32))
    } else {
        TicketPlan::of(slab.roots.len(), slab.threshold as usize, &stakes, slab.seats().collect()).is_some()
    };
    if !has_plan {
        return Err("a slab of fewer members than open an envelope".into());
    }
    for (((member, root), key), signature) in (0..).zip(&slab.roots).zip(&members).zip(signatures) {
        let signature = decode_hex_exact("a signature", signature.as_str().unwrap_or_default())?;
        if *root != NO_TICKET_KEYS && !(SlabKeys { epoch, slab: slab.slab_id, member, tickets: slab.tickets, root: *root, signature }).is_of(&entry, key) {
            return Err(format!("member {member} did not sign the keys that the sequencer names as its own"));
        }
    }
    Ok((slab, entry))
}

/// A ticket as whoever asked for it under a key of its own takes it, with all checked that it seals by: the slab is the network's, the keys are its members', and as many members as
/// open an envelope signed that the ticket is that key's.
pub struct Given {
    pub slab: TicketSlab,
    pub ticket: u32,
    /// The network's instance, which the ticket's name has.
    pub vault: Hash,
    pub setup: Setup,
    /// The members' keys of the ticket, by seat: the empty vector for a seat that the envelope is not sealed to.
    pub keys: Vec<Vector>,
    plan: TicketPlan,
    /// The members' word that the ticket is the key's that asked for it.
    pub lease: TicketLease,
}

/// The stakes that `v` names beside its `n` members ([`Tickets::with_stakes`]). None where it names no stakes.
fn stakes_in(v: &Value, n: usize) -> Result<Vec<u64>, String> {
    let Some(l) = v.get("stakes").and_then(Value::as_array) else { return Ok(vec![]) };
    let all = l.iter().map(|s| s.as_str()?.parse().ok()).collect::<Option<Vec<u64>>>();
    all.filter(|s| s.len() == n).ok_or_else(|| "members with other than a stake each".into())
}

/// What an answer of [`Tickets::told_to`] gives whoever asked under the key `owner`, and has the manifest ([`told_slab`]). Without the members' word that the ticket is this key's nothing
/// is sealed under it: whoever gave it may have given it to another too, or have its keys already, and would read what is sealed.
pub fn given(first: &TicketSlab, anchor: &Handoff, told: &Value, owner: &[u8; 32]) -> Result<Given, String> {
    let (slab, entry) = told_roster(first, anchor, told)?;
    let number = |v: &Value, what: &str| v.as_u64().and_then(|n| u32::try_from(n).ok()).ok_or_else(|| format!("a ticket without its {what}"));
    let list = |v: &Value, what: &str| v.as_array().cloned().ok_or_else(|| format!("a ticket without its {what}"));
    let bytes = |v: &Value, what: &str| v.as_str().and_then(|x| hex::decode(x).ok()).ok_or_else(|| format!("a ticket without its {what}"));
    let ticket = number(&told["ticket"], "place")?;
    let column = |c: &Value| {
        let path = bytes(&c["path"], "keys")?;
        let (path, rest) = path.as_chunks::<32>();
        if !rest.is_empty() {
            return Err("a path that is not of digests".to_string());
        }
        Ok(SingleUseTicketColumn { member: number(&c["member"], "keys")? as usize, slab_id: slab.slab_id, ticket_j: ticket, u_bytes: bytes(&c["key"], "keys")?, path: path.to_vec() })
    };
    let columns = list(&told["columns"], "keys")?.iter().map(column).collect::<Result<Vec<_>, String>>()?;
    let setup = Setup::new_single_use(slab.seed, slab.roots.len()).map_err(|e| format!("tickets: {e:?}"))?;
    let keys = verify_all_ticket_columns(&setup, slab.epoch, slab.slab_id, ticket, slab.tickets, &slab.roots, &columns).map_err(|e| format!("not the members' keys of the ticket: {e:?}"))?;
    // The lease is of the committee of the slab's epoch: the one that the entries lead to, which `told_roster` has checked for a later slab and which is the manifest's for the first.
    let of = &told["lease"];
    let members = list(&of["members"], "members")?.iter().map(|m| decode_hex_exact("a member", m.as_str().unwrap_or_default())).collect::<Result<Vec<[u8; 32]>, String>>()?;
    let stakes = stakes_in(of, members.len())?;
    if members.len() != entry.committee_size as usize || roster_root(&members, &stakes) != entry.members_root {
        return Err("a ticket of others than the committee of its epoch".into());
    }
    let signature = |g: &Value| Ok::<_, String>((number(&g["member"], "lease")?, decode_hex_exact("a signature", g["signature"].as_str().unwrap_or_default())?));
    let lease = TicketLease { owner: *owner, signatures: list(&of["signatures"], "lease")?.iter().map(signature).collect::<Result<_, String>>()? };
    let name = TicketName { vault: entry.instance, epoch: slab.epoch, slab_id: slab.slab_id, ticket_j: ticket };
    let quorum = opens(&entry, &stakes).filter(|n| *n == slab.threshold).map(|n| LeasedBy::of(n as usize, &stakes)).ok_or("a committee that leases no tickets")?;
    if ticket >= slab.tickets || of["owner"].as_str() != Some(&hex::encode(owner)) || !lease.holds(&name, &members, quorum, &signed_by) {
        return Err(format!("fewer members than a lease takes say that ticket {ticket} is the key's that asked for it. Whoever gave it could read what is sealed under it: nothing is sealed"));
    }
    let plan = TicketPlan::of(members.len(), slab.threshold as usize, &stakes, columns.iter().map(|c| c.member).collect())
        .ok_or("ticket columns cannot serve every stake quorum")?;
    if !stakes.is_empty() && columns.len() != members.len() {
        let word = name.active_word(owner, &slab, columns.iter().map(|c| c.member));
        let active = TicketLease { owner: *owner, signatures: list(&of["active"], "active seats")?.iter().map(signature).collect::<Result<_, String>>()? };
        if !active.attested(&word, &members, quorum, &signed_by) { return Err("unconfirmed active ticket seats".into()); }
    }
    Ok(Given { slab, ticket, vault: entry.instance, setup, keys, lease, plan })
}

impl Given {
    /// Seal `holds` under the ticket and sign the envelope as its owner: `sign` signs with the key that the ticket was asked for under. `tape`: 32 bytes that nobody else knows and nothing else
    /// is sealed with. One envelope a ticket: the members' keys of it open every other.
    pub fn seal(&self, token: Option<PreFetchedTicket>, holds: &[u8], tape: &[u8; 32], sign: impl FnOnce(&[u8]) -> [u8; 64]) -> Result<SingleUseTicketEnvelope, String> {
        let s = &self.slab;
        let e = self.plan.seal(&self.setup, s, self.ticket, &self.keys, token, holds, tape).map_err(bad)?;
        Ok(e.owned_by(self.vault, self.lease.clone(), sign))
    }
}

/// What opens the envelope of one ticket: the key of it of every member that the envelope is sealed to, and what enough of them gave out.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Opening {
    pub columns: Vec<SingleUseTicketColumn>,
    pub releases: Vec<Release>,
}

pub fn write_column(w: &mut BinWriter, c: &SingleUseTicketColumn) {
    w.u32(c.member as u32);
    w.u32(c.slab_id);
    w.u32(c.ticket_j);
    w.bytes(&c.u_bytes);
    w.bytes(c.path.as_flattened());
}

/// What shows somebody a member's key of a ticket.
pub fn column_msg(c: &SingleUseTicketColumn) -> WireMsg {
    let mut w = BinWriter::new();
    write_column(&mut w, c);
    WireMsg::TicketColumn { slab: c.slab_id, ticket: c.ticket_j, column_hex: hex::encode(w.finish()) }
}

pub fn read_column(r: &mut BinReader<'_>) -> Option<SingleUseTicketColumn> {
    let (member, slab_id, ticket_j, u_bytes) = (r.u32()? as usize, r.u32()?, r.u32()?, r.vec(1 << 14)?);
    let path = r.vec(32 * 32)?;
    let (path, rest) = path.as_chunks::<32>();
    rest.is_empty().then(|| SingleUseTicketColumn { member, slab_id, ticket_j, u_bytes, path: path.to_vec() })
}

impl Opening {
    pub fn to_bytes(&self) -> Vec<u8> {
        Self::encode(self.columns.iter(), self.releases.iter())
    }

    pub(crate) fn encode<'a>(
        columns: impl ExactSizeIterator<Item = &'a SingleUseTicketColumn>, releases: impl ExactSizeIterator<Item = &'a Release>,
    ) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u32(columns.len() as u32);
        columns.for_each(|c| write_column(&mut w, c));
        w.bytes(&release_bytes(releases));
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let n = r.u32().filter(|n| *n <= 2_048)?;
        let of = Opening { columns: (0..n).map(|_| read_column(&mut r)).collect::<Option<_>>()?, releases: decode_releases(r.slice(1 << 24)?)? };
        r.is_empty().then_some(of)
    }
}

/// What members gave out, each of one ticket.
pub fn encode_releases(all: &[Release]) -> Vec<u8> {
    release_bytes(all.iter())
}

fn release_bytes<'a>(all: impl ExactSizeIterator<Item = &'a Release>) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(all.len() as u32);
    for r in all {
        w.u32(r.member as u32);
        w.bytes(&r.bytes);
    }
    w.finish()
}

pub fn decode_releases(b: &[u8]) -> Option<Vec<Release>> {
    let mut r = BinReader::new(b);
    let n = r.u32().filter(|n| *n <= 4_096)?;
    let all = (0..n).map(|_| Some(Release { member: r.u32()? as usize, bytes: r.vec(1 << 14)? })).collect::<Option<_>>()?;
    r.is_empty().then_some(all)
}

/// The making of a member's keys of a slab, beside its state machine ([`crate::terms::KeyJob`]).
#[derive(Clone)]
pub struct SlabJob {
    setup: Arc<Setup>,
    pub slab: u32,
    tickets: u32,
}

impl std::fmt::Debug for SlabJob {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "SlabJob({}, {} tickets)", self.slab, self.tickets)
    }
}

impl SlabJob {
    pub fn new(t: &Tickets, slab: u32) -> Self {
        let setup = t.setup_of(slab).unwrap_or(&t.setup).clone();
        SlabJob { setup, slab, tickets: t.slab.tickets }
    }

    /// Build a slab job for a resized epoch of `members` seats (`N_{e+1} != N_0`).
    pub fn new_for(t: &Tickets, slab: u32, members: usize) -> Result<Self, String> {
        let setup = match t.setups.get(&members) {
            Some(s) => s.clone(),
            None => Arc::new(Setup::new_single_use(t.slab.seed, members).map_err(|e| format!("tickets: {e:?}"))?),
        };
        Ok(SlabJob { setup, slab, tickets: t.slab.tickets })
    }

    pub fn run(&self, r: &Handoff, member: u32, secret: &[u8; 32]) -> Result<TicketSlabTree, String> {
        master(r, member, secret).build_slab_tree(&self.setup, self.slab, self.tickets).map_err(bad)
    }
}

/// A member's keys of the network's slabs, of the epochs whose secrets it has.
pub struct Keys {
    member: u32,
    masters: BTreeMap<u64, GgmTicketMaster>,
    /// What it shows of a slab's keys, of all: it is made before any is taken out.
    trees: BTreeMap<u32, TicketSlabTree>,
    /// Those that it can give out no more.
    used: BTreeSet<Ticket>,
    /// The key that it signed each ticket to be the ticket of, of those whose keys it has. Its log has them.
    owners: BTreeMap<Ticket, [u8; 32]>,
    /// The epochs before this one are over: it makes none of their keys again.
    over: u64,
}

impl Keys {
    /// No keys yet, of a member whose log says that it gave out `used`.
    pub fn new(member: u32, used: &BTreeSet<Ticket>) -> Self {
        Keys { member, masters: BTreeMap::new(), trees: BTreeMap::new(), used: used.clone(), owners: BTreeMap::new(), over: 0 }
    }

    /// The same, of a member whose log says that it gave these tickets to these keys.
    pub fn with_owners(mut self, owners: &BTreeMap<Ticket, [u8; 32]>) -> Self {
        self.owners = owners.clone();
        self
    }

    /// The tickets that it signed an owner of and has the keys of still, each with its owner: what a log that is written anew keeps of them.
    pub fn owners(&self) -> Vec<(u32, u32, [u8; 32])> {
        self.owners.iter().filter(|o| !self.used.contains(o.0)).map(|(at, owner)| (at.0, at.1, *owner)).collect()
    }

    /// Sign with the seat's key `key` that the ticket `at` is the key `owner`'s, for whoever asks for a ticket under `owner` (Lean `TicketLease.SignsOnce`). It signs for one key a ticket,
    /// however often it is asked and started again: `log` writes the ticket and its owner into this member's log before anything is signed, and is called once a ticket. For a ticket whose
    /// keys it gave out it signs nothing, nor for one that it has no keys of: such a ticket is nobody's to seal under.
    pub fn give_to(&mut self, t: &Tickets, key: &SigningKey, at: Ticket, owner: [u8; 32], log: impl FnOnce() -> Result<(), String>) -> Result<[u8; 64], String> {
        let has_keys = t.slab_of(at.0).is_some_and(|s| !self.is_without(s));
        let name = t.name(at).filter(|_| has_keys).ok_or_else(|| format!("this member has no keys of a ticket {} of slab {}", at.1, at.0))?;
        self.tree_of(at.0)?;
        if self.used.contains(&at) {
            return Err(format!("the keys of ticket {} of slab {} were given out: it is nobody's any more", at.1, at.0));
        }
        match self.owners.get(&at) {
            Some(was) if *was != owner => return Err(format!("ticket {} of slab {} is another's", at.1, at.0)),
            Some(_) => {}
            None => {
                log()?;
                self.owners.insert(at, owner);
            }
        }
        Ok(key.sign(&name.lease_word(&owner)).to_bytes())
    }

    /// The keys of `member` of the slabs of the epoch of `r`, without those that the log says it gave out. They are made here and now.
    pub fn open(t: &Tickets, r: &Handoff, member: u32, secret: &[u8; 32], used: &BTreeSet<Ticket>) -> Result<Self, String> {
        let mut keys = Keys::new(member, used);
        keys.enter(r, secret);
        for s in t.given(r.epoch) {
            keys.put(SlabJob::new(t, s.slab_id).run(r, member, secret)?);
        }
        keys.differs(t).map_or(Ok(keys), Err)
    }

    /// Have the secret of the epoch of `r`.
    pub fn enter(&mut self, r: &Handoff, secret: &[u8; 32]) {
        if r.epoch >= self.over {
            let member = self.member;
            self.masters.entry(r.epoch).or_insert_with(|| master(r, member, secret));
        }
    }

    pub fn has(&self, epoch: u64) -> bool {
        self.masters.contains_key(&epoch)
    }

    /// Have its keys of a slab, which [`SlabJob`] made. What the log says is used is taken out of the secret then.
    pub fn put(&mut self, tree: TicketSlabTree) {
        let slab = tree.slab_id();
        if let Some(m) = self.masters.get_mut(&tree.epoch()) {
            for &(slab, j) in self.used.range((slab, 0)..=(slab, u32::MAX)) {
                m.puncture_excluded(slab, j);
            }
            self.trees.insert(slab, tree);
        }
    }

    /// The root of its keys of the slab `slab` of `epoch`: what it registers. `None`: they are not made. A number that no batch made a slab of may become another epoch's.
    pub fn root(&self, epoch: u64, slab: u32) -> Option<Hash> {
        self.trees.get(&slab).filter(|t| t.epoch() == epoch).map(TicketSlabTree::root)
    }

    /// Whether the slab `s` was made without this member: it has no part in what is sealed under its tickets.
    fn is_without(&self, s: &TicketSlab) -> bool {
        s.roots.get(self.member as usize) == Some(&NO_TICKET_KEYS)
    }

    /// The first slab in `t` that this member has a part in, whose epoch's secret is here and whose keys are not, with its epoch.
    pub fn lacks(&self, t: &Tickets) -> Option<(u64, u32)> {
        t.slabs().filter(|s| !self.is_without(s)).map(|s| (s.epoch, s.slab_id)).find(|s| self.has(s.0) && self.root(s.0, s.1).is_none())
    }

    /// Whether a slab in `t` names other keys as this member's than it has: none of its keys opens anything there.
    pub fn differs(&self, t: &Tickets) -> Option<String> {
        let s = t.slabs().filter(|s| !self.is_without(s)).find(|s| self.root(s.epoch, s.slab_id).is_some_and(|r| s.roots.get(self.member as usize) != Some(&r)))?;
        Some(if s.slab_id == SLAB { "the manifest names other keys of tickets than this member's".into() } else { format!("slab {} names other keys of tickets than this member's", s.slab_id) })
    }

    fn tree_of(&self, slab: u32) -> Result<&TicketSlabTree, String> {
        self.trees.get(&slab).ok_or_else(|| format!("this member has no keys of slab {slab}: its epoch is over, or they are not made yet"))
    }

    pub fn column(&self, ticket: Ticket) -> Result<SingleUseTicketColumn, String> {
        self.tree_of(ticket.0)?.open_column(ticket.1).map_err(bad)
    }

    /// Give out the keys of these tickets, in their order. After this the member has them no more: the log is to have what this returns before anybody else. For a ticket of a slab that was made
    /// without this member it gives nothing, which opens nothing ([`Tickets::open`] leaves it out).
    pub fn give(&mut self, t: &Tickets, tickets: &[Ticket]) -> Result<Vec<Release>, String> {
        let without = |k: &Self, slab: u32| t.slab_of(slab).is_some_and(|s| k.is_without(s));
        // All of them or none: what is given out cannot be made again.
        let mut seen = BTreeSet::new();
        for at in tickets.iter().filter(|at| !without(self, at.0)) {
            if self.tree_of(at.0)?.tickets_per_slab() <= at.1 {
                return Err(format!("slab {} has no ticket {}", at.0, at.1));
            }
            if self.used.contains(at) || !seen.insert(*at) {
                return Err(format!("the keys of ticket {} of slab {} were given out before", at.1, at.0));
            }
        }
        let mut one = |&(slab, j): &Ticket| {
            if without(self, slab) {
                return Ok(Release { member: self.member as usize, bytes: vec![] });
            }
            let epoch = self.tree_of(slab)?.epoch();
            let setup = t.setup_of(slab).ok_or("a slab that this network does not have")?;
            self.used.insert((slab, j));
            let m = self.masters.get_mut(&epoch).ok_or("a slab whose epoch is over")?;
            m.release_and_puncture(setup, slab, j).map(|r| r.into_release()).map_err(bad)
        };
        tickets.iter().map(&mut one).collect()
    }

    /// The epochs before `epoch` are over: nothing that makes a key of theirs stays here (Lean `EpochKeyReplenishment.Retires.erased`).
    pub fn forget(&mut self, epoch: u64) {
        self.over = self.over.max(epoch);
        // Whose the tickets of those epochs were need not be known any more: nothing is signed of a ticket without its keys. Of a slab whose keys are not made yet nothing is forgotten.
        let over: BTreeSet<u32> = self.trees.iter().filter(|s| s.1.epoch() < epoch).map(|s| *s.0).collect();
        self.owners.retain(|at, _| !over.contains(&at.0));
        self.masters.retain(|e, _| *e >= epoch);
        self.trees.retain(|_, t| t.epoch() >= epoch);
    }
}

/// The tickets that a maker of batches has to give. Where there are many producers each slab is shared out among them by runs, one after another, so no two of them give one ticket and none asks another.
pub struct Stock {
    /// Which of how many producers it is, and how many tickets a run has.
    of: (u32, u32),
    run: u32,
    /// How many of its runs of each slab the log has as taken.
    runs: BTreeMap<u32, u32>,
    /// The last run that it took: its slab, the next ticket of it, and where it ends.
    at: Option<(u32, u32, u32)>,
    /// The batch that was being made when it last gave one of a slab's last tickets, and how many it gave while that was.
    during: (u64, u32),
}

impl Stock {
    /// After a restart it goes on behind all of its own that the log says were taken.
    pub fn after(t: Option<&Tickets>, of: (u32, u32), taken: &BTreeSet<Ticket>) -> Self {
        let tickets = t.map_or(0, |t| t.slab.tickets);
        let run = run_of(tickets, of.1);
        let mut runs = BTreeMap::new();
        for &(slab, j) in taken.iter().filter(|t| t.1 / run % of.1 == of.0) {
            let n: &mut u32 = runs.entry(slab).or_default();
            *n = (*n).max(j / run / of.1 + 1);
        }
        Stock { of, run, runs, at: None, during: (0, 0) }
    }

    /// Its run `n` of a slab of `each`: from which ticket to which.
    fn run(&self, n: u32, each: u32) -> Option<(u32, u32)> {
        let first = n.saturating_mul(self.of.1).saturating_add(self.of.0).saturating_mul(self.run);
        (first < each).then(|| (first, (first + self.run).min(each) - 1))
    }

    fn taken_of(&self, slab: u32) -> u32 {
        self.runs.get(&slab).copied().unwrap_or(0)
    }

    /// What is to be in the log before [`Self::take`] gives another ticket for a batch of `epoch`: of which slab, from which to which. `None`: it has some. When a slab is used up it goes on with the next
    /// one of the epoch (Lean `a_ticket_is_left`), and it leaves a slab that was made without a seat as soon as the epoch has a later one ([`Tickets::gives`]): the rest of its run is given to nobody.
    pub fn wants(&self, t: &Tickets, epoch: u64) -> Result<Option<(u32, u32, u32)>, String> {
        self.wants_if(t, epoch, |_| true)
    }

    pub fn wants_if(&self, t: &Tickets, epoch: u64, mut usable: impl FnMut(u32) -> bool) -> Result<Option<(u32, u32, u32)>, String> {
        if self.at.is_some_and(|a| a.1 < a.2 && t.slab_of(a.0).is_some_and(|s| s.epoch == epoch && t.gives(s) && usable(a.0))) {
            return Ok(None);
        }
        let next = t.given(epoch).filter(|s| t.gives(s) && usable(s.slab_id))
            .find_map(|s| self.run(self.taken_of(s.slab_id), s.tickets).map(|r| (s.slab_id, r.0, r.1)));
        next.map(Some).ok_or_else(|| "no ticket of this epoch is left that this node could give, and too few members have registered their keys of the next ones: no envelope can be sealed until they have".into())
    }

    /// The log has the run that [`Self::wants`] named.
    pub fn has(&mut self, run: (u32, u32, u32)) {
        self.at = Some((run.0, run.1, run.2 + 1));
        *self.runs.entry(run.0).or_default() += 1;
    }

    /// A ticket for the batch `seq` of `epoch`, of the run that [`Self::wants`] is content with. The last ones of the newest slab go slowly, so that the members have the time to register another.
    pub fn take(&mut self, t: &Tickets, epoch: u64, seq: u64) -> Result<Option<Ticket>, String> {
        let Some((slab, next, end)) = self.at.filter(|a| a.1 < a.2 && t.slab_of(a.0).is_some_and(|s| t.gives(s))) else { return Ok(None) };
        if self.is_low(t, epoch) {
            if self.during.0 != seq {
                self.during = (seq, 0);
            }
            if self.during.1 >= rate(t.slab.tickets, self.of.1) {
                return Err("few tickets are left until the members have registered more, and those for this batch are given: ask again when the next is made".into());
            }
            self.during.1 += 1;
        }
        self.at = Some((slab, next + 1, end));
        Ok(Some((slab, next)))
    }

    /// The slab of `epoch` that it gives of, and how many of its tickets are given: what a batch says, so that the members make the next one in time. After a restart those that the log has as taken are.
    pub fn given(&self, t: &Tickets, epoch: u64) -> Option<Ticket> {
        let s = t.given(epoch).filter(|s| self.taken_of(s.slab_id) > 0).last()?;
        let here = self.at.filter(|a| a.0 == s.slab_id).map(|a| a.1);
        here.or_else(|| self.run(self.taken_of(s.slab_id) - 1, s.tickets).map(|r| r.1 + 1)).map(|n| (s.slab_id, n))
    }

    /// Whether `epoch` has no whole slab, or three quarters of its newest are given.
    pub fn is_low(&self, t: &Tickets, epoch: u64) -> bool {
        let newest = t.given(epoch).last();
        newest.is_none_or(|s| self.given(t, epoch).is_some_and(|g| g.0 == s.slab_id && is_due(g.1, s.tickets)))
    }

    /// The next `n` tickets that it will give in `epoch`, and the first `n` of the next epoch where its slab is made: the members' keys of them can be here before somebody asks, when a member may be away.
    pub fn ahead(&self, t: &Tickets, epoch: u64, n: usize) -> Vec<Ticket> {
        let here = self.at.filter(|a| t.slab_of(a.0).is_some_and(|s| s.epoch == epoch && t.gives(s))).into_iter().flat_map(|a| (a.1..a.2).map(move |j| (a.0, j)));
        let of = |epoch| {
            let runs = |s: &TicketSlab| {
                let (id, each) = (s.slab_id, s.tickets);
                (self.taken_of(id)..).map_while(move |r| self.run(r, each)).flat_map(move |r| (r.0..=r.1).map(move |j| (id, j)))
            };
            t.given(epoch).filter(|s| t.gives(s)).flat_map(runs)
        };
        here.chain(of(epoch)).take(n).chain(of(epoch + 1).take(n)).collect()
    }

    /// How many tickets of `epoch` it can still give, of the slabs that there are: at none it gives no more until the members have registered another.
    pub fn left(&self, t: &Tickets, epoch: u64) -> u64 {
        let here = self.at.filter(|a| t.slab_of(a.0).is_some_and(|s| s.epoch == epoch && t.gives(s))).map_or(0, |a| u64::from(a.2 - a.1));
        let runs = t.given(epoch).filter(|s| t.gives(s)).flat_map(|s| (self.taken_of(s.slab_id)..).map_while(|r| self.run(r, s.tickets)));
        here + runs.map(|r| u64::from(r.1 - r.0) + 1).sum::<u64>()
    }

    /// All that were taken, for a log that is written anew.
    pub fn taken(&self, t: &Tickets) -> Vec<(u32, u32, u32)> {
        self.runs.iter().flat_map(|(slab, n)| (0..*n).filter_map(|r| self.run(r, t.slab.tickets)).map(|r| (*slab, r.0, r.1))).collect()
    }

    /// The slabs before `first` are of epochs that no batch from here on is of.
    pub fn forget(&mut self, first: u32) {
        self.runs.retain(|slab, _| *slab >= first);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slot_encrypt::seal_single_use_ticket;
    use dsig_solana_wire::bridge_vault::members_root;
    use panzk_zkvm::solana_squared::operator::Certificate;

    const SECRETS: [[u8; 32]; 4] = [[1; 32], [2; 32], [3; 32], [4; 32]];

    fn seats(from: u8) -> Vec<SigningKey> {
        (from..from + 4).map(|i| SigningKey::from_bytes(&[i; 32])).collect()
    }

    fn names(seats: &[SigningKey]) -> Vec<[u8; 32]> {
        seats.iter().map(|k| k.verifying_key().to_bytes()).collect()
    }

    fn entry(epoch: u64, seats: &[SigningKey]) -> Handoff {
        Handoff { instance: [7; 32], epoch, prev_entry: [0; 32], prev_closing_batch: [0; 32], members_root: members_root(&HostKeccak256, names(seats).as_flattened()), committee_size: 4, fault_bound: 1, quorum: 3 }
    }

    /// Four members' slab of `tickets`, three of whom open.
    fn four(tickets: u32) -> (Handoff, Tickets) {
        let r = entry(0, &seats(1));
        (r, Tickets::new(&keygen(&r, &[], &SECRETS, [9; 32], tickets).unwrap(), &r, names(&seats(1))).unwrap())
    }

    fn keys_of(t: &Tickets, r: &Handoff, secrets: &[[u8; 32]], used: &BTreeSet<Ticket>) -> Vec<Keys> {
        (0..).zip(secrets).map(|(i, s)| Keys::open(t, r, i, s, used).unwrap()).collect()
    }

    /// The keys of `at` of the members that have one.
    fn columns(t: &Tickets, keys: &[Keys], at: Ticket) -> Vec<SingleUseTicketColumn> {
        t.seats(at.0).map(|i| keys[i].column(at).unwrap()).collect()
    }

    fn sealed(t: &Tickets, keys: &[Keys], at: Ticket, what: &[u8]) -> SingleUseTicketEnvelope {
        let (s, columns) = (t.slab_of(at.0).unwrap(), columns(t, keys, at));
        assert!(columns.iter().all(|c| t.is_key(at, c)));
        let u = verify_all_ticket_columns(&t.setup, s.epoch, at.0, at.1, s.tickets, &s.roots, &columns).unwrap();
        seal_single_use_ticket(&t.setup, s.epoch, at.0, at.1, s.threshold as usize, &u, None, what, &[at.1 as u8 + 1; 32]).unwrap().0
    }

    fn opening(t: &Tickets, keys: &mut [Keys], by: std::ops::Range<usize>, at: Ticket) -> Opening {
        Opening { columns: columns(t, keys, at), releases: keys[by].iter_mut().flat_map(|k| k.give(t, &[at]).unwrap()).collect() }
    }

    /// Against every set of liars with a third of the stake or less, for every slab that is left: `bears` says of just those that open whoever lies.
    #[test]
    fn a_slab_bears_what_every_third_of_it_leaves_open() {
        let sets = |n: usize| 0u32..1 << n;
        let of = |set: u32| (0..32u32).filter(move |i| set >> i & 1 == 1);
        for stakes in [vec![30, 25, 20, 15, 10], vec![400, 250, 200, 100, 50], vec![310, 210, 140, 120, 90, 70, 60], vec![1; 4], vec![1; 7], vec![5, 5, 5, 5, 1]] {
            let (n, total) = (stakes.len(), stakes.iter().sum::<u64>());
            let r = Handoff { committee_size: n as u32, fault_bound: (n as u32 - 1) / 3, ..entry(1, &seats(1)) };
            let weighs = |set: u32| of(set).map(|i| stakes[i as usize]).sum::<u64>();
            let Some(open) = opens(&r, &stakes) else { continue };
            for left in sets(n) {
                let worst = sets(n).filter(|l| 3 * weighs(*l) <= total).map(|l| of(left & !l).count()).min().unwrap();
                assert_eq!(bears(&r, &stakes, &of(left).collect::<Vec<_>>()), worst >= open as usize, "{stakes:?}: {:?}", of(left).collect::<Vec<_>>());
            }
        }
        let public = |left: &[u32]| bears(&Handoff { committee_size: 5, fault_bound: 1, ..entry(1, &seats(1)) }, &[30, 25, 20, 15, 10], left);
        assert!(public(&[0, 1, 2, 3]) && !public(&[0, 1, 2, 4]));
        // Four with a vote each: three open, and one of the three that are left may lie.
        assert!(!bears(&entry(1, &seats(1)), &[], &[0, 1, 2]) && bears(&entry(1, &seats(1)), &[], &[0, 1, 2, 3]));
    }

    #[test]
    fn signed_active_columns_survive_an_opening_quorum_change() {
        let stakes = [30, 25, 20, 15, 10];
        let seats: Vec<_> = (1..=5).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let secrets = [[1; 32], [2; 32], [3; 32], [4; 32], [5; 32]];
        let r = Handoff { committee_size: 5, quorum: 4, members_root: roster_root(&names(&seats), &stakes), ..entry(0, &seats) };
        let cfg = keygen(&r, &stakes, &secrets, [5; 32], 8).unwrap();
        let full = Tickets::staked(&cfg, &r, names(&seats), &stakes).unwrap();
        let mut keys = keys_of(&full, &r, &secrets, &BTreeSet::new());
        let old = sealed(&full, &keys, (0, 0), b"before");
        let t = full.first_without([0].into()).unwrap();
        let old_by = opening(&full, &mut keys, 0..3, (0, 0));
        assert_eq!(t.open(&old, &old_by).unwrap().unwrap(), b"before");

        let at = (0, 1);
        let wallet = SigningKey::from_bytes(&[80; 32]);
        let owner = wallet.verifying_key().to_bytes();
        let sign = |word: Hash| (1..5).map(|i| (i as u32, seats[i].sign(&word).to_bytes())).collect::<Vec<_>>();
        let lease = TicketLease { owner, signatures: sign(t.name(at).unwrap().lease_word(&owner)) };
        let cols = columns(&t, &keys, at);
        let mut told = t.told_to(at, &cols, &[], &lease).unwrap();
        assert!(given(&full.slab, &r, &told, &owner).is_err());
        told["lease"]["active"] = json!(sign(t.active_word(at, &owner).unwrap()).into_iter()
            .map(|(member, sig)| json!({ "member": member, "signature": hex::encode(sig) })).collect::<Vec<_>>());
        let gift = given(&full.slab, &r, &told, &owner).unwrap();
        let e = gift.seal(None, b"after", &[61; 32], |w| wallet.sign(w).to_bytes()).unwrap();
        assert!(t.owned(&e));
        assert_eq!(t.sealed_to(&e), Some(vec![1,2,3]));
        assert_eq!(full.sealed_to(&e), None);
        let mut bent = told.clone();
        bent["lease"]["active"].as_array_mut().unwrap().pop();
        assert!(given(&full.slab, &r, &bent, &owner).is_err());
        let mut by = Opening { columns: cols, releases: vec![] };
        // 10 can attest the lease, but has no wrap. After 30 returns
        // and 20+10 withhold, 30+25+15 still open the original envelope.
        for i in [1, 4] { by.releases.extend(keys[i].give(&t, &[at]).unwrap()); }
        assert!(t.needs_more(&e, by.releases.iter()) && t.open(&e, &by).is_err());
        by.releases.pop();
        for i in [0, 3] { by.releases.extend(keys[i].give(&t, &[at]).unwrap()); }
        assert!(!t.needs_more(&e, by.releases.iter()));
        assert_eq!(t.open(&e, &by).unwrap().unwrap(), b"after");
    }

    /// A stake-quorum subset is not always enough to seal/open a single-use ticket slab:
    /// `[32, 20, 16, 16, 16]` without seat `0` holds `68 > 2/3` stake and `4 >= 3` seats, yet
    /// `TicketPlan::of` has no usable top-stake prefix (`threshold = k - f > f` with `threshold >= 2`),
    /// so `first_without` and `with` must refuse it. By contrast `[30, 25, 20, 15, 10]` without seat `0`
    /// succeeds and seals/opens under `[1, 2, 3]` with `threshold = 2`.
    #[test]
    fn quorum_slab_requires_usable_ticket_plan_not_bare_stake_quorum() {
        let seats: Vec<_> = (11..=15).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let secrets = [[11; 32], [12; 32], [13; 32], [14; 32], [15; 32]];
        let build = |stakes: &[u64; 5]| {
            let r = Handoff { committee_size: 5, quorum: 4, members_root: roster_root(&names(&seats), stakes), ..entry(0, &seats) };
            let cfg = keygen(&r, stakes, &secrets, [6; 32], 8).unwrap();
            let full = Tickets::staked(&cfg, &r, names(&seats), stakes).unwrap();
            let mut keys = keys_of(&full, &r, &secrets, &BTreeSet::new());
            let words: BTreeMap<u32, Vec<u8>> = (1..5u32).map(|i| {
                keys[i as usize].put(SlabJob::new(&full, 1).run(&r, i, &secrets[i as usize]).unwrap());
                (i, SlabKeys::sign(&seats[i as usize], &r, 1, i, 8, keys[i as usize].root(0, 1).unwrap()).to_bytes())
            }).collect();
            let partial = Later::of(&full.slab, &r, stakes, names(&seats), 1, &words);
            (r, full, keys, partial)
        };

        // [32, 20, 16, 16, 16] without seat 0: bare stake quorum holds, TicketPlan does not.
        let unsealable = [32u64, 20, 16, 16, 16];
        assert!(suffice(3, &unsealable, [1, 2, 3, 4].into_iter()));
        assert_eq!(TicketPlan::of(5, 3, &unsealable, vec![1, 2, 3, 4]), None);
        let (r_bad, full_bad, mut keys_bad, partial_bad) = build(&unsealable);
        assert!(full_bad.first_without(BTreeSet::from([0])).is_err());
        assert!(full_bad.with(vec![partial_bad]).is_err());
        // A full later slab that subsequently drops seat 0 is also refused by `with`.
        keys_bad[0].put(SlabJob::new(&full_bad, 1).run(&r_bad, 0, &secrets[0]).unwrap());
        let all_words: BTreeMap<u32, Vec<u8>> = (0..5u32).map(|i| {
            (i, SlabKeys::sign(&seats[i as usize], &r_bad, 1, i, 8, keys_bad[i as usize].root(0, 1).unwrap()).to_bytes())
        }).collect();
        let dropped_bad = Later::of(&full_bad.slab, &r_bad, &unsealable, names(&seats), 1, &all_words).without([0]);
        assert!(full_bad.with(vec![dropped_bad]).is_err());

        // [30, 25, 20, 15, 10] without seat 0: succeeds on both `first_without` and `with`,
        // and seals/opens under `[1, 2, 3]` with `threshold = 2`.
        let usable = [30u64, 25, 20, 15, 10];
        let (r_ok, full_ok, mut keys_ok, partial_ok) = build(&usable);
        assert!(full_ok.first_without(BTreeSet::from([0])).is_ok());
        let t = full_ok.with(vec![partial_ok]).unwrap().unwrap();
        let at = (1, 0);
        let wallet = SigningKey::from_bytes(&[81; 32]);
        let owner = wallet.verifying_key().to_bytes();
        let sign = |word: Hash| (1..5).map(|i| (i as u32, seats[i].sign(&word).to_bytes())).collect::<Vec<_>>();
        let lease = TicketLease { owner, signatures: sign(t.name(at).unwrap().lease_word(&owner)) };
        let cols = columns(&t, &keys_ok, at);
        let mut told = t.told_to(at, &cols, &[], &lease).unwrap();
        told["lease"]["active"] = json!(sign(t.active_word(at, &owner).unwrap()).into_iter()
            .map(|(member, sig)| json!({ "member": member, "signature": hex::encode(sig) })).collect::<Vec<_>>());
        let gift = given(&full_ok.slab, &r_ok, &told, &owner).unwrap();
        let e = gift.seal(None, b"quorum-plan", &[62; 32], |w| wallet.sign(w).to_bytes()).unwrap();
        assert!(t.owned(&e));
        assert_eq!(t.opening(&e).map(|(p, _)| (p.threshold, p.columns)), Some((2, vec![1, 2, 3])));
        let mut by = Opening { columns: cols, releases: vec![] };
        for i in [1, 4] { by.releases.extend(keys_ok[i].give(&t, &[at]).unwrap()); }
        assert!(t.needs_more(&e, by.releases.iter()) && t.open(&e, &by).is_err());
        by.releases.extend(keys_ok[3].give(&t, &[at]).unwrap());
        assert!(!t.needs_more(&e, by.releases.iter()));
        assert_eq!(t.open(&e, &by).unwrap().unwrap(), b"quorum-plan");
    }

    /// A ticket's keys are given out once, also by a member that has forgotten all but its log, and those of another ticket open nothing.
    #[test]
    fn a_ticket_is_used_once_and_opens_its_own_envelope() {
        let (r, t) = four(8);
        let mut keys = keys_of(&t, &r, &SECRETS, &BTreeSet::new());
        let (one, two) = (sealed(&t, &keys, (SLAB, 3), b"one"), sealed(&t, &keys, (SLAB, 5), b"two"));
        let by = opening(&t, &mut keys, 0..3, (SLAB, 3));
        assert!(keys[..3].iter_mut().all(|k| k.give(&t, &[(SLAB, 3)]).is_err()));
        assert_eq!(Opening::from_bytes(&by.to_bytes()).unwrap(), by);
        assert_eq!(t.open(&one, &by).unwrap().unwrap(), b"one");
        let ordered: BTreeMap<_, _> = by.columns.iter().cloned().map(|k| (k.member, k)).collect();
        let releases: BTreeMap<_, _> = by.releases.iter().cloned().map(|r| (r.member, vec![r])).collect();
        let given = || releases.values().map(|r| &r[0]);
        assert!(t.needs_more(&one, given().take(2)));
        assert!(!t.needs_more(&one, given()));
        assert_eq!(t.open_from(&one, ordered.values(), given()).unwrap().unwrap(), b"one");
        let mut old = BinWriter::new();
        old.u32(by.columns.len() as u32);
        by.columns.iter().for_each(|c| write_column(&mut old, c));
        old.bytes(&encode_releases(&by.releases));
        assert_eq!(Opening::encode(ordered.values(), given()), old.finish());
        // Two members are too few, and one that gives something else counts for nothing.
        let mut few = by.clone();
        few.releases[1].bytes[0] ^= 0x11;
        assert!(t.open(&one, &few).is_err());
        // The envelope of another ticket stays shut, whichever columns come with it.
        assert!(t.open(&two, &by).is_err());
        assert!(t.open(&two, &Opening { columns: columns(&t, &keys, (SLAB, 5)), releases: by.releases.clone() }).is_err());
        // One that was bent holds nothing, and says so to everybody.
        let mut bent = one.clone();
        *bent.ciphertext.last_mut().unwrap() ^= 1;
        assert_eq!(t.open(&bent, &by), Ok(None));
        // Of tickets one of which was given before none is given: the others are still there.
        assert!(keys[0].give(&t, &[(SLAB, 6), (SLAB, 3)]).is_err() && keys[0].give(&t, &[(SLAB, 6), (SLAB, 6)]).is_err() && keys[0].give(&t, &[(SLAB, 6)]).is_ok());
        // After a restart by the log.
        let mut again = keys_of(&t, &r, &SECRETS, &BTreeSet::from([(SLAB, 3)]));
        assert!(again[0].give(&t, &[(SLAB, 3)]).is_err() && again[0].give(&t, &[(SLAB, 5)]).is_ok());
        assert_eq!(again[1].column((SLAB, 3)).unwrap(), by.columns[1]);
    }

    /// Where the members vote for stake the first entry names the stakes with them. A ticket of such a network is taken by whoever has the entry, of the manifest's slab and of one after it, and none is
    /// from a node that leaves the stakes out or says others.
    #[test]
    fn a_ticket_of_members_who_vote_for_stake_names_the_stakes() {
        let (seats, stakes, owner) = (seats(1), [30, 25, 25, 20], SigningKey::from_bytes(&[0xa1; 32]).verifying_key().to_bytes());
        let r = Handoff { members_root: roster_root(&names(&seats), &stakes), ..entry(0, &seats) };
        let c = keygen(&r, &stakes, &SECRETS, [9; 32], 8).unwrap();
        assert!(Tickets::new(&c, &r, names(&seats)).is_err() && Tickets::staked(&c, &r, names(&seats), &[1; 4]).is_err() && Tickets::staked(&c, &r, names(&seats), &stakes[..3]).is_err());
        let t0 = Tickets::staked(&c, &r, names(&seats), &stakes).unwrap();
        let mut keys = keys_of(&t0, &r, &SECRETS, &BTreeSet::new());
        let second = later(&t0, &r, &seats, &SECRETS, 1, &mut keys);
        let t = t0.with(vec![second]).unwrap().unwrap();
        for at in [(SLAB, 3), (1, 3)] {
            let signatures = (0..3).map(|i| (i as u32, keys[i].give_to(&t, &seats[i], at, owner, || Ok(())).unwrap())).collect();
            let told = t.told_to(at, &columns(&t, &keys, at), &[], &TicketLease { owner, signatures }).unwrap();
            let takes = |v: &Value| given(&t.slab, &r, v, &owner).is_ok();
            assert!(takes(&told), "{at:?}");
            for place in ["lease", "by"].into_iter().filter(|p| told.get(*p).is_some()) {
                for x in [json!([]), json!(["25", "25", "25", "25"]), json!(["30", "25", "25"]), json!([30, 25, 25, 20])] {
                    let mut bent = told.clone();
                    bent[place]["stakes"] = x;
                    assert!(!takes(&bent), "{at:?} {place}");
                }
                let mut bent = told.clone();
                bent[place].as_object_mut().unwrap().remove("stakes");
                assert!(!takes(&bent), "{at:?} {place}");
            }
        }
    }

    /// A front that lies gives Alice a ticket, seals a dummy of its own under the same one, and has the dummy opened: the members' keys of a ticket open every envelope under it, so it
    /// would read Alice's order one batch before it had to say anything of it (Lean `TicketLease.tooth_a_ticket_alone_is_read_by_its_giver`). Alice seals nothing under a ticket that too
    /// few members say is hers; the members that say so say it of nobody else, also after they start again; and the dummy, which no key signed that the ticket is leased to, is nobody's:
    /// no member reads inputs that have it, and none gives a key (`opened_holds_the_owners_envelope`, `unsealed_envelope_stays_sealed`).
    #[test]
    fn a_front_that_gives_a_ticket_to_two_reads_neither() {
        let (r, t) = four(8);
        let (seats, at) = (seats(1), (SLAB, 3));
        let (alice, front) = (SigningKey::from_bytes(&[0xa1; 32]), SigningKey::from_bytes(&[0xf0; 32]));
        let name = |k: &SigningKey| k.verifying_key().to_bytes();
        let mut keys = keys_of(&t, &r, &SECRETS, &BTreeSet::new());
        let mut logs: Vec<BTreeMap<Ticket, [u8; 32]>> = vec![BTreeMap::new(); 4];
        // The members `who` are asked to give `at` to `to`: the lease of those that do, each with its log written first.
        let ask = |keys: &mut [Keys], logs: &mut [BTreeMap<Ticket, [u8; 32]>], who: std::ops::Range<usize>, at: Ticket, to: &SigningKey| -> TicketLease {
            let owner = name(to);
            let one = |i: usize| {
                let log = &mut logs[i];
                let written = || {
                    log.insert(at, owner);
                    Ok(())
                };
                keys[i].give_to(&t, &seats[i], at, owner, written).ok().map(|s| (i as u32, s))
            };
            TicketLease { owner, signatures: who.filter_map(one).collect() }
        };
        let cols = columns(&t, &keys, at);
        let takes = |lease: &TicketLease, whose: &SigningKey| given(&t.slab, &r, &t.told_to(at, &cols, &[], lease).unwrap(), &name(whose));

        // The ticket with nobody's word that it is hers, with two members' word, or with three members' word of another ticket or for another key: Alice seals nothing.
        assert!(takes(&TicketLease { owner: name(&alice), signatures: vec![] }, &alice).is_err());
        let two = ask(&mut keys, &mut logs, 0..2, at, &alice);
        assert!(two.signatures.len() == 2 && !t.leased(at, &two) && takes(&two, &alice).is_err());
        let of_another = ask(&mut keys, &mut logs, 0..3, (SLAB, 4), &alice);
        assert!(t.leased((SLAB, 4), &of_another) && !t.leased(at, &of_another) && takes(&of_another, &alice).is_err());
        let for_another = ask(&mut keys, &mut logs, 0..3, (SLAB, 5), &front);
        assert!(takes(&for_another, &alice).is_err() && takes(&TicketLease { owner: name(&alice), ..for_another.clone() }, &alice).is_err());

        // With three members' word she does, and what she seals is the ticket's.
        let mut lease = two;
        lease.signatures.extend(ask(&mut keys, &mut logs, 2..3, at, &alice).signatures);
        assert!(t.leased(at, &lease) && lease.signatures.iter().all(|(i, s)| t.is_gift(at, &name(&alice), *i, s)));
        let mine = takes(&lease, &alice).unwrap().seal(None, b"alice's order", &[7; 32], |w| alice.sign(w).to_bytes()).unwrap();
        assert!(t.owned(&mine) && t.owned(&SingleUseTicketEnvelope::from_bytes(&mine.to_bytes()).unwrap()));
        // Asked again they say the same, and write nothing more.
        let lines = |logs: &[BTreeMap<Ticket, [u8; 32]>]| logs.iter().map(BTreeMap::len).sum::<usize>();
        let before = lines(&logs);
        assert_eq!((ask(&mut keys, &mut logs, 0..3, at, &alice), lines(&logs)), (lease.clone(), before));

        // The front asks for the same ticket under a key of its own. The three say nothing, now and after they start again with their logs alone; the fourth does, and is one.
        let theirs = ask(&mut keys, &mut logs, 0..4, at, &front);
        assert_eq!(theirs.signatures.iter().map(|s| s.0).collect::<Vec<_>>(), [3]);
        let mut keys: Vec<Keys> = keys_of(&t, &r, &SECRETS, &BTreeSet::new()).into_iter().zip(&logs).map(|(k, log)| k.with_owners(log)).collect();
        assert_eq!(ask(&mut keys, &mut logs, 0..4, at, &front), theirs);
        assert!(!t.leased(at, &theirs) && takes(&theirs, &front).is_err());

        // Its dummy is nobody's, whatever it brings: nothing, its one member, Alice's lease with its own signature, or all of Alice's part.
        let dummy = sealed(&t, &keys, at, b"a dummy");
        let tries = [
            dummy.clone(),
            dummy.clone().owned_by(r.instance, theirs.clone(), |w| front.sign(w).to_bytes()),
            dummy.clone().owned_by(r.instance, lease.clone(), |w| front.sign(w).to_bytes()),
            SingleUseTicketEnvelope { owned: mine.owned.clone(), ..dummy.clone() },
        ];
        assert!(tries.iter().all(|e| !t.owned(e) && ticket_of(e) == at));

        // So the keys of the ticket are given for Alice's envelope and no other, and open it. After that the ticket is nobody's: no member that gave its keys signs anything of it.
        let opened = opening(&t, &mut keys, 0..3, at);
        assert_eq!(t.open(&mine, &opened).unwrap().unwrap(), b"alice's order");
        let late = SigningKey::from_bytes(&[0x1a; 32]);
        assert!(ask(&mut keys, &mut logs, 0..4, at, &late).signatures.is_empty() && ask(&mut keys, &mut logs, 0..3, at, &alice).signatures.is_empty());
        let mut again: Vec<Keys> = keys_of(&t, &r, &SECRETS, &BTreeSet::from([at])).into_iter().zip(&logs).map(|(k, log)| k.with_owners(log)).collect();
        assert!(ask(&mut again, &mut logs, 0..4, at, &late).signatures.is_empty());
        // A ticket that the slab does not have, or a slab that the network does not have, is given to nobody; and when the epoch is over, none of its tickets.
        assert!(ask(&mut keys, &mut logs, 0..4, (SLAB, 8), &late).signatures.is_empty() && ask(&mut keys, &mut logs, 0..4, (5, 0), &late).signatures.is_empty());
        keys.iter_mut().for_each(|k| k.forget(1));
        assert!(ask(&mut keys, &mut logs, 0..4, (SLAB, 6), &late).signatures.is_empty());
    }

    /// A committee of which a third or more may lie leases no tickets, and has none: two keys could each have the word of as many as open an envelope.
    #[test]
    fn a_committee_that_could_lease_a_ticket_twice_has_no_tickets() {
        let r = entry(0, &seats(1));
        assert_eq!((opens(&r, &[]), takes(&r, &[])), (Some(3), true));
        let weak = Handoff { fault_bound: 2, quorum: 3, ..r };
        assert_eq!((opens(&weak, &[]), takes(&weak, &[])), (None, false));
        // A slab that fewer open than the committee's numbers say is not this committee's.
        let mut c = keygen(&r, &[], &SECRETS, [9; 32], 8).unwrap();
        c.threshold = 2;
        assert!(Tickets::new(&c, &r, names(&seats(1))).is_err());
        // Nor is one whose members are others than the roster's.
        let c = keygen(&r, &[], &SECRETS, [9; 32], 8).unwrap();
        assert!(Tickets::new(&c, &r, names(&seats(2))).is_err() && Tickets::new(&c, &r, names(&seats(1))).is_ok());
    }

    /// Whoever opens an envelope has the keys of so many that a quorum without the honest among them is none: whatever seals the envelope a second time asks somebody whose log says that it was opened.
    /// Fewer keys would let a sequencer read an envelope and seal it again beside its own trade.
    #[test]
    fn a_quorum_has_somebody_who_knows_what_was_opened() {
        for n in 4..=40 {
            for f in 0..=(n - 1) / 3 {
                let r = Handoff { committee_size: n, fault_bound: f, quorum: dsig_solana_wire::bridge_vault::two_thirds_rule(n, f), ..entry(1, &seats(1)) };
                let opens = slab_after(&TicketSlab { seed: [0; 32], epoch: 0, slab_id: SLAB, tickets: 8, threshold: 0, roots: vec![] }, &r, &[], 1, vec![]).threshold;
                assert!(n - (opens - f) < r.quorum, "{opens} of {n} open, {f} lie, {} seal", r.quorum);
            }
        }
    }

    /// No ticket is given to two, whenever the sequencer goes down, and the last ones of a slab go slowly while no other is there.
    #[test]
    fn the_sequencer_gives_each_ticket_to_one() {
        let (_, t) = four(64);
        for makers in [1, 3] {
            let (mut logs, mut given) = (vec![BTreeSet::new(); makers as usize], BTreeSet::new());
            for life in 0..2 {
                for i in 0..makers {
                    let log = &mut logs[i as usize];
                    let mut s = Stock::after(Some(&t), (i, makers), log);
                    for n in 0..3 {
                        let ahead = s.ahead(&t, 0, 1);
                        if let Some(run) = s.wants(&t, 0).unwrap() {
                            log.extend((run.1..=run.2).map(|j| (run.0, j)));
                            s.has(run);
                        }
                        let j = s.take(&t, 0, n).unwrap().unwrap();
                        assert!(given.insert(j), "maker {i} of {makers}, life {life}");
                        assert_eq!((ahead, s.given(&t, 0)), (vec![j], Some((SLAB, j.1 + 1))));
                    }
                    // A log that is written anew has the same of it, and what others gave does not count as its own.
                    let own = s.taken(&t).iter().flat_map(|r| (r.1..=r.2).map(|j| (r.0, j))).collect::<BTreeSet<_>>();
                    assert_eq!(own, *log);
                }
            }
            // Each ticket is its maker's to give, and a member is asked whose it is by that maker alone.
            assert!(logs.iter().zip(0..).all(|(log, i)| log.iter().all(|at| maker_of(t.slab.tickets, makers, at.1) == i)));
            let all = logs.iter().flatten().copied().collect();
            for (i, log) in (0..makers).zip(&logs) {
                let [mine, with] = [log, &all].map(|l| Stock::after(Some(&t), (i, makers), l).ahead(&t, 0, 64));
                assert_eq!(mine, with);
                assert_eq!(mine.is_empty(), makers == 1);
            }
        }
        let mut s = Stock::after(Some(&t), (0, 1), &BTreeSet::new());
        let mut batch = 0;
        for n in 0..64 {
            if let Some(run) = s.wants(&t, 0).unwrap() {
                s.has(run);
            }
            assert_eq!(s.is_low(&t, 0), n >= 48, "{n}");
            if n >= 48 && n % 2 == 0 {
                // Two of the last ones for a batch.
                assert!(n == 48 || s.take(&t, 0, batch).is_err());
                batch += 1;
            }
            assert_eq!(s.take(&t, 0, batch).unwrap(), Some((SLAB, n)));
        }
        assert!(s.wants(&t, 0).is_err() && s.wants(&t, 1).is_err());
    }

    /// A batch dropped a member from a slab's further tickets (Lean `an_envelope_of_the_current_seats_opens`). They are sealed to the three that are left, and those three open them. What
    /// was sealed to all four before is opened still, by any three of the four. An envelope that leaves out a seat that the slab has holds nothing, whoever looks: nobody who seals chooses
    /// which members have to be there.
    #[test]
    fn a_slabs_further_tickets_go_on_without_a_member_that_was_dropped() {
        let (r, t0) = four(8);
        let mut keys = keys_of(&t0, &r, &SECRETS, &BTreeSet::new());
        let before = sealed(&t0, &keys, (SLAB, 1), b"before");
        let t = t0.first_without(BTreeSet::from([2])).unwrap();
        assert_eq!((t.seats(SLAB).collect::<Vec<_>>(), t.width(SLAB), t0.width(SLAB)), (vec![0, 1, 3], 3, 4));
        assert!(t0.first_without(BTreeSet::from([2, 3])).is_err() && t.gives(&t.slab));
        let after = sealed(&t, &keys, (SLAB, 2), b"after");
        assert_eq!((t0.sealed_to(&before), t.sealed_to(&before), t.sealed_to(&after)), (Some(vec![0, 1, 2, 3]), Some(vec![0, 1, 2, 3]), Some(vec![0, 1, 3])));
        // Where the slab has all four seats, an envelope for three of them is for others than the slab: it holds nothing, with any keys and without.
        assert_eq!((t0.sealed_to(&after), t0.open(&after, &Opening::default())), (None, Ok(None)));

        // The three that it is sealed to open the later one. What the dropped member gives is none of it, and two are too few.
        let by = opening(&t, &mut keys, 0..4, (SLAB, 2));
        assert_eq!((by.columns.len(), by.releases.len()), (3, 4));
        assert_eq!(t.open(&after, &by).unwrap().unwrap(), b"after");
        let mut two = by.clone();
        two.releases.retain(|r| r.member != 3);
        assert!(t.open(&after, &two).is_err());

        // The earlier one is its four seats' to open: three of them do, the dropped one among them, with the keys of all four and not with those of three.
        let gave: Vec<Release> = keys[1..4].iter_mut().flat_map(|k| k.give(&t, &[(SLAB, 1)]).unwrap()).collect();
        let of_four = Opening { columns: columns(&t0, &keys, (SLAB, 1)), releases: gave.clone() };
        assert_eq!(t.open(&before, &of_four).unwrap().unwrap(), b"before");
        assert!(t.open(&before, &Opening { columns: columns(&t, &keys, (SLAB, 1)), releases: gave }).is_err());

        // A sender that leaves out a seat that the slab has, for one that it has no more, has sealed to others than the slab.
        let s = &t.slab;
        let own: Vec<_> = [1, 2, 3].iter().map(|i: &usize| keys[*i].column((SLAB, 4)).unwrap()).collect();
        let u = verify_all_ticket_columns(&t.setup, s.epoch, SLAB, 4, s.tickets, &s.roots, &own).unwrap();
        let odd = seal_single_use_ticket(&t.setup, s.epoch, SLAB, 4, 3, &u, None, b"odd", &[9; 32]).unwrap().0;
        assert_eq!((t.sealed_to(&odd), t.open(&odd, &Opening::default())), (None, Ok(None)));
        // Fewer keys than open an envelope seal none.
        assert!(seal_single_use_ticket(&t.setup, s.epoch, SLAB, 5, 3, &verify_all_ticket_columns(&t.setup, s.epoch, SLAB, 5, s.tickets, &s.roots, &own[..0]).unwrap(), None, b"", &[9; 32]).is_err());
    }

    /// A member is away while the others register a slab (Lean `quorum_slab_activation_survives_f_absent_seats`). The slab is made of the three: their keys seal and open its envelopes, as many of them as open any
    /// envelope, and whoever seals takes it by their signatures. The member that is back has no part in it, and begins the next one, of which tickets are given from then on.
    #[test]
    fn a_slab_is_made_without_a_member_that_is_away_and_left_for_the_next() {
        let (r, t0) = four(8);
        let seats = seats(1);
        let mut keys = keys_of(&t0, &r, &SECRETS, &BTreeSet::new());
        let word = |keys: &mut [Keys], slab: u32, i: u32| {
            keys[i as usize].put(SlabJob::new(&t0, slab).run(&r, i, &SECRETS[i as usize]).unwrap());
            (i, SlabKeys::sign(&seats[i as usize], &r, slab, i, 8, keys[i as usize].root(0, slab).unwrap()).to_bytes())
        };
        let words: BTreeMap<u32, Vec<u8>> = (1..4).map(|i| word(&mut keys, 1, i)).collect();
        let short = Later::of(&t0.slab, &r, &[], names(&seats), 1, &words);
        assert!(short.slab.is_partial() && short.slab.roots[0] == NO_TICKET_KEYS && short.slab.threshold == 3 && short.words[0].is_empty());
        let t = t0.with(vec![short.clone()]).unwrap().unwrap();
        assert_eq!((t.width(SLAB), t.width(1), t.width(2), t.seats(1).collect::<Vec<_>>()), (4, 3, 0, vec![1, 2, 3]));
        // Fewer members than open an envelope make no slab, and nobody's word is the root of a seat without keys.
        let two: BTreeMap<u32, Vec<u8>> = words.iter().take(2).map(|(i, w)| (*i, w.clone())).collect();
        assert!(t0.with(vec![Later::of(&t0.slab, &r, &[], names(&seats), 1, &two)]).is_err());
        assert!(!SlabKeys::sign(&seats[2], &r, 1, 2, 8, NO_TICKET_KEYS).is_of(&r, &names(&seats)[2]));

        // The member that it was made without makes no keys of it, nothing is wrong with those it has, and what it gives for a ticket of it is nothing, beside its key of another.
        assert!(keys.iter().all(|k| k.lacks(&t).is_none() && k.differs(&t).is_none()));
        let given = keys[0].give(&t, &[(SLAB, 6), (1, 2)]).unwrap();
        assert!(!given[0].bytes.is_empty() && given[1].bytes.is_empty() && keys[0].column((1, 2)).is_err());

        // Whoever seals takes it by three signatures, and by nothing less: a root that its seat did not sign, a third seat without keys, fewer who open.
        let told = t.told((1, 2), &columns(&t, &keys, (1, 2)), &[]).unwrap();
        assert_eq!(told_slab(&t.slab, &r, &told).as_ref(), Ok(&short.slab));
        assert_eq!((told["columns"].as_array().unwrap().len(), &told["by"]["signatures"][0]), (3, &json!(hex::encode([0; 64]))));
        for (at, x) in [("/slab/roots/0", json!(hex::encode([6; 32]))), ("/slab/roots/1", json!(hex::encode(NO_TICKET_KEYS))), ("/slab/threshold", json!(2)), ("/by/signatures/2", json!(hex::encode([0; 64])))] {
            let mut bent = told.clone();
            *bent.pointer_mut(at).unwrap() = x;
            assert!(told_slab(&t.slab, &r, &bent).is_err(), "{at}");
        }

        // Three open an envelope under it, and two do not, whatever the fourth gives.
        let (one, other) = (sealed(&t, &keys, (1, 2), b"of three"), sealed(&t, &keys, (1, 3), b"of two"));
        let by = opening(&t, &mut keys, 1..4, (1, 2));
        assert_eq!(by.columns.len(), 3);
        assert_eq!(t.open(&one, &by).unwrap().unwrap(), b"of three");
        let mut by = opening(&t, &mut keys, 0..3, (1, 3));
        assert!(by.releases.len() == 3 && t.open(&other, &by).is_err());
        by.releases.extend(keys[3].give(&t, &[(1, 3)]).unwrap());
        assert_eq!(t.open(&other, &by).unwrap().unwrap(), b"of two");

        // Tickets are given of it while it is the newest of its epoch.
        let mut stock = Stock::after(Some(&t), (0, 1), &BTreeSet::new());
        let next = |stock: &mut Stock, t: &Tickets, seq: u64| {
            if let Some(run) = stock.wants(t, 0).unwrap() {
                stock.has(run);
            }
            stock.take(t, 0, seq).unwrap().unwrap()
        };
        let had: Vec<_> = (0..10).map(|i| next(&mut stock, &t, i)).collect();
        assert_eq!((had[7], had[8], had[9], stock.given(&t, 0)), ((SLAB, 7), (1, 0), (1, 1), Some((1, 2))));
        assert!(t.gives(&t.slab) && t.gives(&short.slab));
        // The first member is back and begins the next, which all four register: the rest of the slab without it is given to nobody, now and after a restart.
        let whole = Later::of(&t0.slab, &r, &[], names(&seats), 2, &(0..4).map(|i| word(&mut keys, 2, i)).collect());
        assert!(!whole.slab.is_partial());
        let t = t.with(vec![short.clone(), whole]).unwrap().unwrap();
        assert!(t.gives(&t.slab) && !t.gives(&short.slab) && t.gives(t.slab_of(2).unwrap()));
        assert_eq!(stock.ahead(&t, 0, 3), [(2, 0), (2, 1), (2, 2)]);
        assert_eq!((stock.left(&t, 0), stock.left(&t, 1)), (8, 0), "what is left of the slab without a member is not counted");
        assert_eq!((next(&mut stock, &t, 10), next(&mut stock, &t, 11), stock.given(&t, 0)), ((2, 0), (2, 1), Some((2, 2))));
        assert_eq!(stock.left(&t, 0), 6);
        let log: BTreeSet<Ticket> = stock.taken(&t).into_iter().flat_map(|(slab, a, b)| (a..=b).map(move |j| (slab, j))).collect();
        let again = Stock::after(Some(&t), (0, 1), &log);
        assert_eq!(again.left(&t, 0), 0, "after a restart the run that was begun is given to nobody");
        assert!(again.wants(&t, 0).is_err() && again.given(&t, 0) == Some((2, 8)) && again.ahead(&t, 0, 3).is_empty());
        // What was sealed under the slab of three before is still theirs to open.
        let late = sealed(&t, &keys, (1, 5), b"before");
        let by = opening(&t, &mut keys, 1..4, (1, 5));
        assert_eq!(t.open(&late, &by).unwrap().unwrap(), b"before");
        let all = sealed(&t, &keys, (2, 0), b"of four");
        let by = opening(&t, &mut keys, 0..3, (2, 0));
        assert_eq!(t.open(&all, &by).unwrap().unwrap(), b"of four");
    }

    /// The members' words of the slab `slab` of the roster `r`, whose keys are here.
    fn later(t: &Tickets, r: &Handoff, seats: &[SigningKey], secrets: &[[u8; 32]], slab: u32, keys: &mut [Keys]) -> Later {
        let word = |((i, k), s): ((u32, &mut Keys), &[u8; 32])| {
            assert_eq!(k.root(r.epoch, slab), None);
            k.put(SlabJob::new(t, slab).run(r, i, s).unwrap());
            SlabKeys::sign(&seats[i as usize], r, slab, i, t.slab.tickets, k.root(r.epoch, slab).unwrap())
        };
        let words: Vec<_> = (0..).zip(keys).zip(secrets).map(word).collect();
        let stakes = if r.epoch == t.slab.epoch { t.stakes.to_vec() } else { Vec::new() };
        Later { slab: slab_after(&t.slab, r, &stakes, slab, words.iter().map(|w| w.root).collect()), members: names(seats), words: words.iter().map(SlabKeys::to_bytes).collect(), without: BTreeSet::new(), stakes }
    }

    /// What a member signs of its keys, as a wallet checks it (`wallet-wasm/tests/wallet.rs`, `a_later_slab_is_its_committees_by_their_signatures`).
    #[test]
    fn a_word_is_what_the_wallet_reads() {
        let of = Handoff { epoch: 5, prev_entry: [2; 32], prev_closing_batch: [3; 32], members_root: [1; 32], ..entry(5, &seats(1)) };
        assert_eq!(hex::encode(SlabKeys::message(&of, 6, 2, 8, &[9; 32])), "99c26d8aedbae5fdf13513dc3835a29d951a2bdde8f71233d5de6d2c0d03adce35bd5f7bedd66a1ed5a7b49595cfe00c6fbd");
    }

    /// Lean `EpochKeyReplenishment`. Two epochs, and a seat that goes to somebody else between them. There is a ticket at every step, each later slab is its members' by their signatures, whoever has only a
    /// staker's key registers nothing, a member that starts again has the keys of the epoch that runs, and when an epoch is over its members cannot make its keys again.
    #[test]
    fn slabs_roll_within_an_epoch_and_over_a_hand_over() {
        let (r0, t0) = four(8);
        let (seats0, staker) = (seats(1), SigningKey::from_bytes(&[99; 32]));
        let mut keys = keys_of(&t0, &r0, &SECRETS, &BTreeSet::new());

        // The second slab of the first epoch, of the same secrets. Nobody else's word counts: a key without the seat, the seat's for another seat, slab or roster, or for the manifest's slab.
        let second = later(&t0, &r0, &seats0, &SECRETS, 1, &mut keys);
        let word = SlabKeys::from_bytes(&second.words[2]).unwrap();
        let [one, two] = [1, 2].map(|i| seats0[i].verifying_key().to_bytes());
        assert!(word.is_of(&r0, &two) && !word.is_of(&r0, &one));
        // Even the last slab number belongs to the off-chain roster.
        let last = SlabKeys::sign(&seats0[2], &r0, u32::MAX, 2, 8, [5; 32]);
        assert!(last.is_of(&r0, &two));
        assert_eq!(place(number((last.slab, 7))), (u32::MAX, 7));
        assert!(!SlabKeys::sign(&staker, &r0, 1, 2, 8, [5; 32]).is_of(&r0, &two) && !SlabKeys::sign(&seats0[2], &r0, SLAB, 2, 8, [5; 32]).is_of(&r0, &two));
        for bent in [SlabKeys { member: 1, ..word.clone() }, SlabKeys { slab: 2, ..word.clone() }, SlabKeys { tickets: 16, ..word.clone() }, SlabKeys { root: [5; 32], ..word.clone() }] {
            assert!(!bent.is_of(&r0, &two));
        }
        let others = [&seats0[..3], &[staker.clone()]].concat();
        assert!(!word.is_of(&entry(1, &seats0), &two) && !word.is_of(&entry(0, &others), &two));

        // The first slab of the second epoch, of new secrets, while the first runs. The first member's seat is another's then.
        let seats1 = [&[SigningKey::from_bytes(&[21; 32])], &seats0[1..]].concat();
        let secrets1 = [[11; 32], [12; 32], [13; 32], [14; 32]];
        let mut r1 = Handoff { prev_entry: r0.digest(&HostKeccak256), prev_closing_batch: [3; 32], ..entry(1, &seats1) };
        keys.iter_mut().zip(&secrets1).for_each(|(k, s)| k.enter(&r1, s));
        let third = later(&t0, &r1, &seats1, &secrets1, 2, &mut keys);
        let t = t0.with(vec![second.clone(), third.clone()]).unwrap().unwrap();
        assert!(t.with(vec![second.clone(), third.clone()]).unwrap().is_none() && t0.with(vec![]).unwrap().is_none());
        assert!(t0.with(vec![Later { slab: TicketSlab { tickets: 16, ..second.slab.clone() }, ..second.clone() }]).is_err());
        assert!(keys.iter().all(|k| k.lacks(&t).is_none() && k.differs(&t).is_none()));
        // Whoever starts again lacks the later slab's until they are made, and a slab that names another root for a member is found.
        let mut first = keys_of(&t0, &r0, &SECRETS, &BTreeSet::new()).remove(0);
        assert_eq!((first.lacks(&t), first.differs(&t)), (Some((0, 1)), None));
        first.put(SlabJob::new(&t, 1).run(&r0, 0, &SECRETS[0]).unwrap());
        let mut bent = second.clone();
        bent.slab.roots[0] = [6; 32];
        assert!(first.lacks(&t).is_none() && first.differs(&t0.with(vec![bent]).unwrap().unwrap()).is_some());

        // A ticket at every step: the manifest's slab, then the second, and in the next epoch its own.
        let mut stock = Stock::after(Some(&t), (0, 1), &BTreeSet::new());
        let next = |stock: &mut Stock, epoch: u64, seq: u64| {
            if let Some(run) = stock.wants(&t, epoch).unwrap() {
                stock.has(run);
            }
            stock.take(&t, epoch, seq).unwrap().unwrap()
        };
        let given: Vec<_> = (0..12).map(|i| next(&mut stock, 0, i)).collect();
        assert_eq!((given[0], given[7], given[8], given[11], stock.given(&t, 0)), ((SLAB, 0), (SLAB, 7), (1, 0), (1, 3), Some((1, 4))));
        // Those of the next epoch are asked for before it begins.
        assert_eq!(stock.ahead(&t, 0, 6), [(1, 4), (1, 5), (1, 6), (1, 7), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5)]);
        assert_eq!((next(&mut stock, 1, 12), stock.given(&t, 1)), ((2, 0), Some((2, 1))));
        // After a restart it gives nothing that the log has as taken, of any slab.
        let log: BTreeSet<Ticket> = stock.taken(&t).into_iter().flat_map(|(slab, a, b)| (a..=b).map(move |j| (slab, j))).collect();
        let again = Stock::after(Some(&t), (0, 1), &log);
        assert!((0..3).all(|e| again.wants(&t, e).is_err()) && again.given(&t, 1) == Some((2, 8)) && again.is_low(&t, 1));

        // Whoever seals has the manifest, and goes by the entries to the committee that signed the slab.
        let cert = Certificate { members: names(&seats0), stakes: vec![], signatures: (0..3).map(|i| (i, seats0[i as usize].sign(&r1.to_bytes()).to_bytes())).collect() };
        let walk = [Step { next: r1, closing: [3; 32], cert }];
        let told = t.told((2, 1), &columns(&t, &keys, (2, 1)), &walk).unwrap();
        assert_eq!(told_slab(&t.slab, &r0, &told).as_ref(), Ok(&third.slab));
        assert_eq!(told_slab(&t.slab, &r0, &t.told((1, 1), &columns(&t, &keys, (1, 1)), &[]).unwrap()).as_ref(), Ok(&second.slab));
        assert_eq!(told_slab(&t.slab, &r0, &t.told((SLAB, 1), &columns(&t, &keys, (SLAB, 1)), &[]).unwrap()).as_ref(), Ok(&t.slab));
        for (at, x) in [
            ("/slab/roots/1", json!(hex::encode([6; 32]))), ("/slab/epoch", json!("0")), ("/slab/threshold", json!(2)), ("/slab/tickets", json!(4)), ("/slab/slab", json!(3)), ("/slab/slab", json!(0)),
            ("/by/handoffs", json!(hex::encode(packed_walk(&[]).unwrap()))), ("/by/members/0", json!(hex::encode(names(&seats0)[0]))), ("/by/signatures/3", json!(hex::encode([1; 64]))), ("/by/signatures", json!([])),
        ] {
            let mut bent = told.clone();
            *bent.pointer_mut(at).unwrap() = x;
            assert!(told_slab(&t.slab, &r0, &bent).is_err(), "{at}");
        }
        r1.members_root = [1; 32];
        assert!(told_slab(&t.slab, &r0, &t.told((2, 1), &[], &[Step { next: r1, ..walk[0].clone() }]).unwrap()).is_err());

        // An envelope opens with its own epoch's keys, in a batch of its epoch.
        let (one, kept) = (sealed(&t, &keys, (1, 2), b"second slab"), sealed(&t, &keys, (1, 5), b"left out"));
        assert!(t.names(&one, 0) && !t.names(&one, 1));
        let by = opening(&t, &mut keys, 1..4, (1, 2));
        assert_eq!(t.open(&one, &by).unwrap().unwrap(), b"second slab");

        // The first epoch is over: its members have nothing of its keys, also while the state still names its slabs and whatever secret they are given, and what it left out stays shut.
        keys.iter_mut().for_each(|k| k.forget(1));
        for (k, s) in keys.iter_mut().zip(&SECRETS) {
            k.enter(&r0, s);
            k.put(SlabJob::new(&t, 1).run(&r0, 0, s).unwrap());
            assert!(k.lacks(&t).is_none() && !k.has(0) && k.has(1) && k.give(&t, &[(1, 5)]).is_err() && k.column((SLAB, 0)).is_err());
        }
        assert!(t.open(&kept, &Opening { columns: vec![], releases: by.releases }).is_err());
        // The second goes on, with two members that start again after the hand-over and one that is away.
        let mut again = keys_of(&t, &r1, &secrets1, &BTreeSet::from([(1, 2), (2, 3)]));
        assert!(again[0].give(&t, &[(2, 3)]).is_err());
        keys.splice(0..2, again.drain(0..2));
        let two = sealed(&t, &keys, (2, 0), b"next epoch");
        assert!(t.names(&two, 1) && !t.names(&two, 0));
        let by = opening(&t, &mut keys, 0..3, (2, 0));
        assert_eq!(t.open(&two, &by).unwrap().unwrap(), b"next epoch");
    }

    /// Ticket slabs transition cleanly across changing committee sizes `4 -> 7 -> 16 -> 28 -> 7 -> 5`,
    /// each slab using its own `Setup::new_single_use(seed, N_e)` and verifiable via `told_to`/`given`.
    #[test]
    fn slabs_resize_4_to_7_to_16_to_28_and_shrink_7_to_5() {
        let make = |from: u8, n: usize| -> (Vec<SigningKey>, Vec<[u8; 32]>) {
            let ks: Vec<_> = (0..n).map(|i| SigningKey::from_bytes(&[from.wrapping_add(i as u8); 32])).collect();
            let ss: Vec<_> = (0..n).map(|i| [from.wrapping_add(i as u8).wrapping_add(100); 32]).collect();
            (ks, ss)
        };
        let (s0, sec0) = make(1, 4);
        let r0 = Handoff {
            instance: [7; 32], epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32],
            members_root: members_root(&HostKeccak256, names(&s0).as_flattened()),
            committee_size: 4, fault_bound: 1, quorum: 3,
        };
        let t0 = Tickets::new(&keygen(&r0, &[], &sec0, [9; 32], 8).unwrap(), &r0, names(&s0)).unwrap();

        let sizes = [(7usize, 2u32, 20u8), (16, 5, 50), (28, 9, 90), (7, 2, 140), (5, 1, 170)];
        let mut prev_r = r0;
        let mut prev_keys = s0;
        let mut walk: Vec<Step> = Vec::new();
        let mut later_slabs: Vec<Later> = Vec::new();
        let mut t = t0;
        let owner = SigningKey::from_bytes(&[0xEE; 32]);
        let owner_pk = owner.verifying_key().to_bytes();

        for (idx, (n, f, off)) in sizes.into_iter().enumerate() {
            let epoch = (idx + 1) as u64;
            let slab_id = (idx + 1) as u32;
            let (ks, secs) = make(off, n);
            let next_r = crate::terms::next_entry_of(&prev_r, [epoch as u8; 32], &names(&ks), f).unwrap();
            let sigs = (0..prev_r.quorum).map(|i| (i, prev_keys[i as usize].sign(&next_r.to_bytes()).to_bytes()));
            let step = crate::terms::step_of(&prev_r, &next_r, &names(&prev_keys), sigs).unwrap();
            walk.push(step);

            let job = SlabJob::new_for(&t, slab_id, n).unwrap();
            let mut mkeys: Vec<Keys> = (0..n).map(|i| {
                let mut k = Keys::new(i as u32, &BTreeSet::new());
                k.enter(&next_r, &secs[i]);
                k.put(job.run(&next_r, i as u32, &secs[i]).unwrap());
                k
            }).collect();
            let words: BTreeMap<u32, Vec<u8>> = (0..n).map(|i| {
                let root = mkeys[i].root(epoch, slab_id).unwrap();
                (i as u32, SlabKeys::sign(&ks[i], &next_r, slab_id, i as u32, 8, root).to_bytes())
            }).collect();
            let l = Later::of(&t.slab, &next_r, &[], names(&ks), slab_id, &words);
            assert_eq!((l.slab.roots.len(), l.slab.threshold), (n, n as u32 - f));
            later_slabs.push(l);
            t = t.with(later_slabs.clone()).unwrap().unwrap();
            assert_eq!(t.width(slab_id), n);

            let at = (slab_id, 2);
            let lease_sigs: Vec<_> = (0..(n - f as usize)).map(|i| {
                (i as u32, mkeys[i].give_to(&t, &ks[i], at, owner_pk, || Ok(())).unwrap())
            }).collect();
            let lease = TicketLease { owner: owner_pk, signatures: lease_sigs };
            assert!(t.leased(at, &lease));
            let cols: Vec<_> = (0..n).map(|i| mkeys[i].column(at).unwrap()).collect();
            let told = t.told_to(at, &cols, &walk, &lease).unwrap();
            let g = given(&t.slab, &r0, &told, &owner_pk).unwrap();
            let msg = format!("epoch-{epoch}-size-{n}");
            let env = g.seal(None, msg.as_bytes(), &[epoch as u8 + 7; 32], |w| owner.sign(w).to_bytes()).unwrap();
            assert!(t.owned(&env) && t.names(&env, epoch));
            let rels: Vec<_> = mkeys[..(n - f as usize)].iter_mut().flat_map(|k| k.give(&t, &[at]).unwrap()).collect();
            let opened = t.open(&env, &Opening { columns: cols, releases: rels }).unwrap().unwrap();
            assert_eq!(opened, msg.as_bytes());

            prev_r = next_r;
            prev_keys = ks;
        }
    }
}

#[cfg(test)]
mod quorum_tests {
    use super::*;

    #[test]
    fn all_public_slab_quorums_open_with_every_lock_and_no_third() {
        let stakes = [30u64, 25, 20, 15, 10];
        let seats = |mask: u32| (0..5).filter(move |i| mask >> i & 1 == 1);
        let weight = |mask| seats(mask).map(|i| stakes[i]).sum::<u64>();
        for active in 0..32 {
            let plan = TicketPlan::of(stakes.len(), 3, &stakes, seats(active).collect());
            assert_eq!(plan.is_some(), weight(active) > 66);
            if let Some(p) = plan {
                for by in 0..32 {
                    let shares = seats(by).filter(|i| p.columns.contains(i)).count();
                    if weight(by) > 66 { assert!(shares >= p.threshold, "{by} {p:?}"); }
                    if weight(by) <= 33 { assert!(shares < p.threshold, "{by} {p:?}"); }
                }
            }
        }
    }
}

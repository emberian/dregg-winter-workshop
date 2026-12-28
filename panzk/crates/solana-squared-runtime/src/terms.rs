// SPDX-License-Identifier: AGPL-3.0-or-later
//! The committees of a vault, one after another (Lean `PanZk.Zkvm.CommitteeHandover`).
//!
//! A committee has the numbers of one epoch, and the manifest says beforehand which those are ([`Shares`]). So nobody decides when a hand-over is: it is after an epoch's last number,
//! by nodes that need not talk about it.
//!
//! * **Ahead of time.** While an epoch runs, each member makes its keys of the next one from a new secret of its own ([`KeyJob`]) and registers them. The sequencer puts registrations in its
//!   batches, so that everybody who has the state has them ([`crate::book::Seats`]).
//! * **At the end.** When L1 has settled the epoch's last batch, the next entry is a function of what L1 has ([`next_entry`]). A member records that its epoch is over, loses the secret, and
//!   signs the entry ([`crate::handover`]). It sends the signature to everybody, and once it has a
//!   quorum's, which are a [`Step`], it sends that, until L1 has the entry. Whoever settles shows L1 the step.
//! * **A member that was away.** A quorum hands over without it. When it is back it asks for the steps it missed and checks them from the last entry it has. Of an epoch that it made no keys for in time it makes
//!   them then: its votes count again once a batch has brought its registration, and it has no part in that epoch's tickets. The secrets of epochs that ended without it are lost then too.
//!
//! The numbers of a committee are those of the manifest in every epoch. A seat can go to somebody else ([`crate::seats`]): then the roster of each epoch is the state's, and it is known an epoch ahead. In a network of many producers the vault has no committee, and there is no hand-over.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::Write as _;
use std::os::unix::fs::OpenOptionsExt as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use dsig_solana_wire::bridge_vault::{Handoff, MAX_L1_ANCHOR_SEATS, MAX_MEMBERS, members_root, two_thirds_rule};
use dsig_solana_wire::finality::quorum as stake_quorum;
use dsig_solana_wire::keccak::HostKeccak256;
use panzk_zkvm::solana_squared::blind_seq::Member;
use panzk_zkvm::solana_squared::operator::{Certificate, Step, follow, roster_root, signed_by};
use panzk_zkvm::solana_squared::slot_encrypt::{L1WindowSeatTree, TicketSlabTree};

use crate::anchor::{QAxEpochConfig, SeatQAxSigner};
use crate::config::load_secret_32;
use crate::durable::Records;
use crate::l1::L1VaultSnapshot;
use crate::tickets::SlabJob;
use crate::wire::{BinReader, BinWriter, read_handoff_step, write_handoff_step};

/// Steps in one message, at most.
pub const MOST_STEPS: usize = 64;

/// The numbers of the epochs (Lean `Shares`): `first` for epoch 0, and `each` for every later one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shares {
    pub first: u64,
    pub each: u64,
}

impl Shares {
    /// The first number of an epoch.
    pub fn start(&self, epoch: u64) -> u64 {
        match epoch {
            0 => 0,
            e => self.first.saturating_add((e - 1).saturating_mul(self.each)),
        }
    }

    pub fn epoch_of(&self, seq: u64) -> u64 {
        if seq < self.first { 0 } else { (seq - self.first) / self.each.max(1) + 1 }
    }

    pub fn numbers(&self, epoch: u64) -> std::ops::Range<u64> {
        self.start(epoch)..self.start(epoch + 1)
    }
}

/// The entry after `now` when `closing` is the last batch of its epoch and the next roster has the root `members_root` (Lean `nextEntry`).
pub fn next_entry(now: &Handoff, closing: [u8; 32], members_root: [u8; 32]) -> Handoff {
    Handoff { epoch: now.epoch + 1, prev_entry: now.digest(&HostKeccak256), prev_closing_batch: closing, members_root, ..*now }
}

/// The entry after `now` for a committee of other members and other numbers: `members` in their order, of whom `fault_bound` may be corrupt, and the least quorum for that. L1 takes it as it
/// takes any next entry, with a quorum's signatures of the roster that leaves (`Handoff::followed_by`; Lean `CommitteeHandover.a_quorum_hands_over`, whose numbers are any that are sound).
/// More members than the corrupt ones open a sealed order, and a quorum has as many that are honest.
pub fn next_entry_of(now: &Handoff, closing: [u8; 32], members: &[[u8; 32]], fault_bound: u32) -> Result<Handoff, String> {
    next_entry_of_staked(now, closing, members, &[], fault_bound)
}

/// Same as [`next_entry_of`], binding optional per-member raw `stakes` into `members_root` via [`roster_root`].
/// Passive keyless stake must be excluded from active voting seats (or given `0` stake weight among signers).
pub fn next_entry_of_staked(
    now: &Handoff, closing: [u8; 32], members: &[[u8; 32]], stakes: &[u64], fault_bound: u32,
) -> Result<Handoff, String> {
    let n = u32::try_from(members.len()).map_err(|_| "more members than a roster has")?;
    if n == 0 || members.len() > MAX_MEMBERS {
        return Err(format!("a committee has 1 to {MAX_MEMBERS} members, not {n}"));
    }
    if !(stakes.is_empty() || stakes.len() == members.len()) {
        return Err("as many stakes as members".into());
    }
    if members.iter().collect::<BTreeSet<_>>().len() != members.len() {
        return Err("a key named twice".into());
    }
    let quorum = two_thirds_rule(n, fault_bound);
    let root = if stakes.is_empty() {
        members_root(&HostKeccak256, members.as_flattened())
    } else {
        roster_root(members, stakes)
    };
    let next = Handoff { committee_size: n, fault_bound, quorum, ..next_entry(now, closing, root) };
    if !next.numbers_sound() || quorum <= 2 * fault_bound {
        return Err(format!("{n} members of whom {fault_bound} may be corrupt have no quorum that a quorum's honest members open orders for"));
    }
    Ok(next)
}

/// The step from `now` to `next`: the signatures of `next` by the members `leaving` of `now`, each with its signer's place. Those that are not such a member's are left out, and
/// fewer than a quorum of `now` are no step.
pub fn step_of(now: &Handoff, next: &Handoff, leaving: &[[u8; 32]], signed: impl IntoIterator<Item = (u32, [u8; 64])>) -> Result<Step, String> {
    step_of_staked(now, next, leaving, &[], signed)
}

/// Same as [`step_of`] for an outgoing stake-weighted roster (`stakes` non-empty) or equal-weight roster (`stakes` empty).
pub fn step_of_staked(
    now: &Handoff, next: &Handoff, leaving: &[[u8; 32]], stakes: &[u64], signed: impl IntoIterator<Item = (u32, [u8; 64])>,
) -> Result<Step, String> {
    step_of_staked_with_passive(now, next, leaving, stakes, 0, signed)
}

/// Same as [`step_of_staked`], additionally enforcing `3 * signed_stake > 2 * (active_stake + passive_stake)`
/// so passive keyless stake receives `0` active voting weight while still counting in the total-stake denominator.
pub fn step_of_staked_with_passive(
    now: &Handoff, next: &Handoff, leaving: &[[u8; 32]], stakes: &[u64], passive_stake: u64, signed: impl IntoIterator<Item = (u32, [u8; 64])>,
) -> Result<Step, String> {
    let bytes = next.to_bytes();
    let good: BTreeMap<u32, [u8; 64]> = signed.into_iter().filter(|(i, s)| leaving.get(*i as usize).is_some_and(|k| signed_by(k, &bytes, s))).collect();
    if !stakes.is_empty() && passive_stake > 0 {
        let active_total = stakes.iter().try_fold(0u64, |acc, &s| acc.checked_add(s)).ok_or("active stake overflow")?;
        let total = active_total.checked_add(passive_stake).ok_or("total stake overflow")?;
        let signed_stake = good.keys().try_fold(0u64, |acc, &i| acc.checked_add(*stakes.get(i as usize)?)).ok_or("signed stake overflow")?;
        if !stake_quorum(signed_stake, total) {
            return Err(format!("signed stake {signed_stake} is at most two thirds of total stake {total} (passive keyless stake {passive_stake})"));
        }
    }
    let signatures = if stakes.is_empty() {
        good.into_iter().take(now.quorum as usize).collect()
    } else {
        good.into_iter().collect()
    };
    let step = Step { next: *next, closing: next.prev_closing_batch, cert: Certificate { members: leaving.to_vec(), stakes: stakes.to_vec(), signatures } };
    follow(now, std::slice::from_ref(&step)).map(|_| step).ok_or_else(|| "not the entry after this one, or fewer than a quorum of the members that leave signed it".into())
}

/// The entries of the vault that this node knows, each with what shows it. They are on its disk.
pub struct Terms {
    kept: Records,
    anchor: Handoff,
    steps: Vec<Step>,
    /// Signatures of the entry after the last one, by the signer's place. Some come before this node has seen on L1 what they are of.
    signed: BTreeMap<u32, [u8; 64]>,
}

const STEPS: &str = "steps";
/// Where they are in a node's own directory.
pub const DIR: &str = "terms";

/// Whether the entries in `dir` go past the manifest's. It only looks.
pub fn has_steps(dir: &Path) -> bool {
    dir.join(STEPS).exists()
}

impl Terms {
    pub fn open(dir: &Path, anchor: Handoff) -> Result<Self, String> {
        let kept = Records::open(dir).map_err(|e| format!("the committees' entries: {e}"))?;
        let steps = match kept.get(STEPS).map_err(|e| e.to_string())? {
            Some(b) => read_steps(&b).ok_or("the committees' entries on this node's disk do not read")?,
            None => vec![],
        };
        let t = Terms { kept, anchor, steps, signed: BTreeMap::new() };
        if follow(&t.anchor, &t.steps).is_none() {
            return Err("the committees' entries on this node's disk do not follow the manifest's".into());
        }
        Ok(t)
    }

    /// The last entry that this node knows.
    pub fn last(&self) -> &Handoff {
        self.steps.last().map_or(&self.anchor, |s| &s.next)
    }

    /// The entry of `epoch`, if this node knows it.
    pub fn entry(&self, epoch: u64) -> Option<&Handoff> {
        match epoch.checked_sub(self.anchor.epoch)? {
            0 => Some(&self.anchor),
            n => self.steps.get(usize::try_from(n).ok()? - 1).map(|s| &s.next),
        }
    }

    /// The steps from the manifest's entry to that of `epoch`: what a light client walks.
    pub fn walk(&self, epoch: u64) -> &[Step] {
        let n = usize::try_from(epoch.saturating_sub(self.anchor.epoch)).unwrap_or(usize::MAX);
        &self.steps[..n.min(self.steps.len())]
    }

    /// The step to the entry of `epoch`.
    pub fn step(&self, epoch: u64) -> Option<&Step> {
        self.walk(epoch).last().filter(|s| s.next.epoch == epoch)
    }

    /// The steps to the entries of `epoch` and those after it, for a node that lacks them.
    pub fn from(&self, epoch: u64) -> Vec<u8> {
        let n = usize::try_from(epoch.saturating_sub(self.anchor.epoch + 1)).unwrap_or(usize::MAX).min(self.steps.len());
        write_steps(&self.steps[n..][..(self.steps.len() - n).min(MOST_STEPS)])
    }

    /// Take the steps that follow the last entry here; the others say nothing new. Whether there was one.
    /// Supports dynamic committee sizes `(N_e, f_e, q_e) -> (N_{e+1}, f_{e+1}, q_{e+1})` up to [`MAX_MEMBERS`].
    pub fn learn(&mut self, steps: &[Step]) -> Result<bool, String> {
        let new: Vec<Step> = steps.iter().filter(|s| s.next.epoch > self.last().epoch).cloned().collect();
        if new.is_empty() {
            return Ok(false);
        }
        follow(self.last(), &new).ok_or("entries that do not follow the last one here, or without its quorum")?;
        if new.iter().any(|s| s.next.committee_size == 0 || s.next.committee_size as usize > MAX_MEMBERS || !s.next.numbers_sound()) {
            return Err("the vault went to a committee with unsound numbers".into());
        }
        let all = [&self.steps[..], &new].concat();
        self.kept.put(STEPS, &write_steps(&all)).map_err(|e| format!("the committees' entries: {e}"))?;
        (self.steps, self.signed) = (all, BTreeMap::new());
        Ok(true)
    }

    /// The entry that comes next, whose roster has the root `members_root`, when L1 has settled the last batch of the last entry's epoch under it.
    pub fn due(&self, shares: &Shares, l1: &L1VaultSnapshot, members_root: [u8; 32]) -> Option<Handoff> {
        let now = self.last();
        (l1.seq == shares.start(now.epoch + 1) && l1.roster.to_handoff().ok()? == *now).then(|| next_entry(now, l1.trail, members_root))
    }

    /// The entry that comes next for a potentially resized roster `next_roster` (`(N_{e+1}, f_{e+1}, q_{e+1}, members_root)`),
    /// when L1 has settled the last batch of the last entry's epoch under `self.last()`.
    pub fn due_of(&self, shares: &Shares, l1: &L1VaultSnapshot, next_roster: &Handoff) -> Option<Handoff> {
        let now = self.last();
        let ready = l1.seq == shares.start(now.epoch + 1)
            && l1.roster.to_handoff().ok()? == *now
            && next_roster.instance == now.instance
            && next_roster.epoch == now.epoch + 1
            && next_roster.committee_size >= 1
            && next_roster.committee_size as usize <= MAX_MEMBERS
            && next_roster.numbers_sound();
        ready.then(|| Handoff {
            epoch: now.epoch + 1,
            prev_entry: now.digest(&HostKeccak256),
            prev_closing_batch: l1.trail,
            ..*next_roster
        })
    }

    /// The members whose signatures of the next entry are here. Whether they are good is seen when a quorum's are.
    pub fn signers(&self) -> Vec<u32> {
        self.signed.keys().copied().collect()
    }

    /// Hear a member's signature of the entry of `epoch`.
    pub fn hear(&mut self, epoch: u64, member: u32, signature: [u8; 64]) {
        if epoch == self.last().epoch + 1 && member < self.last().committee_size {
            self.signed.insert(member, signature);
        }
    }

    /// Take the entry `next` when a quorum's signatures of it are here, of the `members` of the last entry. Whether it was taken.
    pub fn gather(&mut self, next: &Handoff, members: &[[u8; 32]]) -> Result<bool, String> {
        self.gather_staked(next, members, &[])
    }

    /// Same as [`Self::gather`] for a stake-weighted outgoing roster (`stakes` non-empty) or equal-weight roster (`stakes` empty).
    pub fn gather_staked(&mut self, next: &Handoff, members: &[[u8; 32]], stakes: &[u64]) -> Result<bool, String> {
        self.gather_staked_with_passive(next, members, stakes, 0)
    }

    /// Same as [`Self::gather_staked`], counting `passive_stake` in the total-stake denominator while
    /// passive keyless stakers hold `0` active voting weight.
    pub fn gather_staked_with_passive(&mut self, next: &Handoff, members: &[[u8; 32]], stakes: &[u64], passive_stake: u64) -> Result<bool, String> {
        let bytes = next.to_bytes();
        // One that is of something else is dropped, and its member may send another.
        self.signed.retain(|i, s| members.get(*i as usize).is_some_and(|k| signed_by(k, &bytes, s)));
        let signatures = if stakes.is_empty() {
            let quorum = self.last().quorum as usize;
            if self.signed.len() < quorum {
                return Ok(false);
            }
            self.signed.iter().take(quorum).map(|(i, s)| (*i, *s)).collect()
        } else {
            if stakes.len() != members.len() {
                return Err("as many stakes as members".into());
            }
            let active_total = stakes.iter().try_fold(0u64, |n, s| n.checked_add(*s)).ok_or("stake sum overflow")?;
            let total = active_total.checked_add(passive_stake).ok_or("total stake overflow")?;
            let signed_stake = self.signed.keys().try_fold(0u64, |n, i| n.checked_add(*stakes.get(*i as usize)?)).ok_or("signed stake overflow")?;
            if !stake_quorum(signed_stake, total) {
                return Ok(false);
            }
            self.signed.iter().map(|(i, s)| (*i, *s)).collect()
        };
        let step = Step { next: *next, closing: next.prev_closing_batch, cert: Certificate { members: members.to_vec(), stakes: stakes.to_vec(), signatures } };
        self.learn(&[step])
    }
}

pub fn write_steps(steps: &[Step]) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(steps.len() as u32);
    steps.iter().for_each(|s| write_handoff_step(&mut w, s));
    w.finish()
}

pub fn read_steps(b: &[u8]) -> Option<Vec<Step>> {
    let mut r = BinReader::new(b);
    let steps = (0..r.u32()?).map(|_| read_handoff_step(&mut r)).collect::<Option<_>>()?;
    r.is_empty().then_some(steps)
}

// --- A member's keys ---

/// The file of the secret that a member's keys of `epoch` are made of. That of the first epoch is where the member's configuration says.
pub fn secret_file(dir: &Path, epoch: u64) -> PathBuf {
    dir.join("epoch-secrets").join(epoch.to_string())
}

/// Make a member's keys of an epoch: minutes of work for a long one, and beside the state machine.
#[derive(Clone, Debug)]
pub struct KeyJob {
    /// [`coming`], or the entry itself.
    pub roster: Handoff,
    pub index: u32,
    pub secret: PathBuf,
    pub numbers: std::ops::Range<u64>,
    pub rounds: u8,
    pub bits: u8,
    /// Whether epochs end: then a member of a large roster has one-time keys for the seals of this one's batches.
    pub seals: bool,
    /// Its keys of this slab of tickets instead, from the secret that is there: seconds of work.
    pub slab: Option<SlabJob>,
    pub(crate) window: Option<crate::slots::windows::Job>,
    /// Its keys of the epoch's forced windows instead, from this slab of them on, and of the secret of theirs that it makes first: seconds of work.
    pub forced: Option<u32>,
}

/// The keys that a [`KeyJob`] made. Whoever takes them first has them.
#[derive(Clone)]
pub struct MadeKeys {
    pub epoch: u64,
    member: Arc<Mutex<Option<(Member, Option<SeatQAxSigner>)>>>,
    /// Whether the job was a slab of tickets, and the keys of that.
    of_slab: bool,
    pub slab: Option<Arc<TicketSlabTree>>,
    pub(crate) window: Option<((u32, u32), Arc<Mutex<Option<Result<crate::slots::windows::Checked, String>>>>)>,
    /// The first slab of those windows, and the hashes over its keys of them.
    pub forced: Option<(u32, Arc<L1WindowSeatTree>)>,
}

impl fmt::Debug for MadeKeys {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "MadeKeys({}{})", self.epoch, if self.of_slab { ", a slab" } else { "" })
    }
}

impl MadeKeys {
    pub fn is_slab(&self) -> bool {
        self.of_slab
    }

    pub fn take(&self) -> Option<(Member, Option<SeatQAxSigner>)> {
        self.member.lock().ok()?.take()
    }
}

/// The keys that member `index` of `roster` has for the epoch with the batches `numbers`, all of its one `secret`. With `seals` a roster that has too many seats for signatures that L1 checks gets
/// one-time hash keys as well, a key a batch, and the registration names them ([`QAxEpochConfig::of`]).
pub fn member_keys(roster: &Handoff, index: u32, secret: &[u8; 32], numbers: std::ops::Range<u64>, rounds: u8, bits: u8, seals: bool) -> Result<(Member, Option<SeatQAxSigner>), String> {
    let of = if seals && roster.committee_size as usize > MAX_L1_ANCHOR_SEATS {
        Some(QAxEpochConfig::of_epoch(&numbers).ok_or("an epoch without batches, or with more than a member of a large committee has one-time keys for")?)
    } else {
        None
    };
    let m = Member::new(roster, index, secret, numbers, rounds, bits).map_err(|e| format!("{e:?}"))?;
    let Some((params, kinds)) = of else { return Ok((m, None)) };
    let seal = SeatQAxSigner::from_seed(params, kinds, index, secret);
    Ok((m.sealing_with(seal.pubkey.clone()), Some(seal)))
}

impl KeyJob {
    /// The secret is there first, and durable: after a stop the same keys are made again.
    pub fn run(&self) -> Result<MadeKeys, String> {
        if let Some(job) = &self.window {
            let result = Arc::new(Mutex::new(Some(job.run())));
            return Ok(MadeKeys { epoch: self.roster.epoch, member: Arc::default(), of_slab: false, slab: None, window: Some((job.at, result)), forced: None });
        }
        if let Some(s) = &self.slab {
            // An epoch that was over before this began has no secret, and nobody waits for its keys.
            let tree = if self.secret.exists() { Some(Arc::new(s.run(&self.roster, self.index, &load_secret_32(&self.secret)?)?)) } else { None };
            return Ok(MadeKeys { epoch: self.roster.epoch, member: Arc::default(), of_slab: true, slab: tree, window: None, forced: None });
        }
        // Of the windows the job names their own secret: a member that starts again makes the same keys.
        if !self.secret.exists() {
            keep_secret(&self.secret, &crate::cli::fresh_secret()?).map_err(|e| format!("{}: {e}", self.secret.display()))?;
        }
        let secret = load_secret_32(&self.secret)?;
        if let Some(first_slab) = self.forced {
            let tree = Arc::new(crate::forced_windows::tree(&self.roster, self.index, &secret, first_slab)?);
            return Ok(MadeKeys { epoch: self.roster.epoch, member: Arc::default(), of_slab: false, slab: None, window: None, forced: Some((first_slab, tree)) });
        }
        let m = member_keys(&self.roster, self.index, &secret, self.numbers.clone(), self.rounds, self.bits, self.seals).map_err(|e| format!("the keys of epoch {}: {e}", self.roster.epoch))?;
        Ok(MadeKeys { epoch: self.roster.epoch, member: Arc::new(Mutex::new(Some(m))), of_slab: false, slab: None, window: None, forced: None })
    }
}

/// Write a new secret so that it is there whole, for its owner alone, or not at all.
fn keep_secret(path: &Path, secret: &[u8; 32]) -> std::io::Result<()> {
    let dir = path.parent().unwrap_or(Path::new("."));
    fs::create_dir_all(dir)?;
    let part = path.with_extension("part");
    let mut f = OpenOptions::new().write(true).create(true).truncate(true).mode(0o600).open(&part)?;
    f.write_all(hex::encode(secret).as_bytes())?;
    f.sync_all()?;
    fs::rename(&part, path)?;
    File::open(dir)?.sync_all()
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_solana_wire::bridge_vault::members_root;
    use ed25519_dalek::{Signer as _, SigningKey};

    /// Lean `Shares.epochOf_iff`.
    #[test]
    fn every_number_is_of_one_epoch() {
        for (first, each) in [(1, 1), (3, 5), (64, 7)] {
            let s = Shares { first, each };
            for n in 0..200 {
                let e = s.epoch_of(n);
                assert!(s.numbers(e).contains(&n) && (0..=200).filter(|e| s.numbers(*e).contains(&n)).count() == 1, "{n} of {s:?}");
            }
        }
    }

    fn keys() -> Vec<SigningKey> {
        (1..=4).map(|n| SigningKey::from_bytes(&[n; 32])).collect()
    }

    /// A quorum's signatures of one entry are a step, whoever is away; signatures of another entry are none; and a node that was away learns the steps from another's bytes and has them after a restart.
    #[test]
    fn a_quorum_makes_a_step_and_who_was_away_learns_it() {
        // Seat 2 is another's from the second epoch on.
        let of = |epoch: u64| -> Vec<SigningKey> { (0..).zip(keys()).map(|(i, k)| if i == 2 && epoch >= 2 { SigningKey::from_bytes(&[9; 32]) } else { k }).collect() };
        let names = |epoch: u64| -> Vec<[u8; 32]> { of(epoch).iter().map(|k| k.verifying_key().to_bytes()).collect() };
        let members = names(0);
        let anchor = Handoff { instance: [7; 32], epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32], members_root: members_root(&HostKeccak256, members.as_flattened()), committee_size: 4, fault_bound: 1, quorum: 3 };
        let (here, away) = (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
        let mut t = Terms::open(here.path(), anchor).unwrap();
        for epoch in 1..=3u64 {
            let root = members_root(&HostKeccak256, names(epoch).as_flattened());
            let (next, other) = (next_entry(t.last(), [epoch as u8; 32], root), next_entry(t.last(), [0xEE; 32], root));
            assert!(t.last().followed_by(&HostKeccak256, &next, &[epoch as u8; 32]));
            let sign = |i: usize, e: &Handoff| of(epoch - 1)[i].sign(&e.to_bytes()).to_bytes();
            t.hear(epoch, 0, sign(0, &next));
            t.hear(epoch, 1, sign(1, &other));
            t.hear(epoch, 3, sign(3, &next));
            t.hear(epoch + 1, 2, sign(2, &next));
            let now = names(epoch - 1);
            assert!(!t.gather(&next, &now).unwrap(), "two of four, and one of another entry");
            // The signature of who has the seat in the other time.
            t.hear(epoch, 2, SigningKey::from_bytes(&[if epoch == 3 { 3 } else { 9 }; 32]).sign(&next.to_bytes()).to_bytes());
            assert!(!t.gather(&next, &now).unwrap(), "two of four, and one who has not that seat");
            t.hear(epoch, 2, sign(2, &next));
            assert!(t.gather(&next, &now).unwrap());
            assert_eq!((t.last(), t.entry(epoch), t.walk(epoch).len()), (&next, Some(&next), epoch as usize));
        }
        let mut late = Terms::open(away.path(), anchor).unwrap();
        let mut steps = read_steps(&t.from(1)).unwrap();
        steps[1].cert.signatures.pop();
        assert!(late.learn(&steps).is_err(), "a step without its quorum");
        assert!(late.learn(&read_steps(&t.from(2)).unwrap()).is_err(), "a step is missing");
        assert_eq!(late.last(), &anchor);
        assert!(late.learn(&read_steps(&t.from(1)).unwrap()).unwrap());
        assert!(!late.learn(&read_steps(&t.from(1)).unwrap()).unwrap());
        drop(late);
        let late = Terms::open(away.path(), anchor).unwrap();
        assert_eq!((late.last(), late.entry(2), late.entry(4)), (t.last(), t.entry(2), None));
    }

    /// Four members hand over to seven, and those to five: each entry has the numbers of its own roster, a quorum of the roster that leaves signs it, and whoever walks the entries from the
    /// first, as L1 and a wallet do, comes to the last. The roster that comes signs nothing that counts.
    #[test]
    fn a_committee_hands_over_to_one_of_other_numbers() {
        let roster = |from: u8, n: u8| -> Vec<SigningKey> { (from..from + n).map(|i| SigningKey::from_bytes(&[i; 32])).collect() };
        let names = |keys: &[SigningKey]| -> Vec<[u8; 32]> { keys.iter().map(|k| k.verifying_key().to_bytes()).collect() };
        let rosters = [(roster(1, 4), 1), (roster(11, 7), 2), (roster(21, 5), 1)];
        let first = names(&rosters[0].0);
        let anchor = Handoff { instance: [7; 32], epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32], members_root: members_root(&HostKeccak256, first.as_flattened()), committee_size: 4, fault_bound: 1, quorum: 3 };
        let (mut now, mut steps) = (anchor, vec![]);
        for (epoch, pair) in (1u8..).zip(rosters.windows(2)) {
            let ((leaving, _), (coming, corrupt)) = (&pair[0], &pair[1]);
            let next = next_entry_of(&now, [epoch; 32], &names(coming), *corrupt).unwrap();
            assert!(now.followed_by(&HostKeccak256, &next, &[epoch; 32]) && next.committee_size as usize == coming.len());
            let sign = |by: &[SigningKey], n: usize| -> Vec<(u32, [u8; 64])> { (0..).zip(by).take(n).map(|(i, k)| (i, k.sign(&next.to_bytes()).to_bytes())).collect() };
            let quorum = now.quorum as usize;
            assert!(step_of(&now, &next, &names(leaving), sign(leaving, quorum - 1)).is_err(), "one fewer than a quorum");
            assert!(step_of(&now, &next, &names(leaving), sign(coming, coming.len())).is_err(), "the roster that comes");
            assert!(step_of(&now, &next, &names(coming), sign(coming, coming.len())).is_err(), "under its own name");
            // A signature of another entry beside a quorum's is left out.
            let other = (quorum as u32, leaving[quorum % leaving.len()].sign(&now.to_bytes()).to_bytes());
            let step = step_of(&now, &next, &names(leaving), sign(leaving, quorum).into_iter().chain([other])).unwrap();
            assert_eq!(step.cert.signatures.len(), quorum);
            (now, steps) = (next, [steps, vec![step]].concat());
        }
        assert_eq!([(now.committee_size, now.fault_bound, now.quorum), (steps[0].next.committee_size, steps[0].next.fault_bound, steps[0].next.quorum)], [(5, 1, 4), (7, 2, 5)]);
        assert_eq!(follow(&anchor, &steps), Some(now));
        assert!(follow(&anchor, &steps[1..]).is_none() && read_steps(&write_steps(&steps)).is_some_and(|s| follow(&anchor, &s) == Some(now)));
        // Numbers that are not sound make no entry: a key twice, and more corrupt members than leave a quorum that opens orders.
        assert!(next_entry_of(&anchor, [1; 32], &[first[0], first[0], first[1], first[2]], 1).is_err());
        assert!(next_entry_of(&anchor, [1; 32], &first, 2).is_err() && next_entry_of(&anchor, [1; 32], &first, 1).is_ok());
        // A node learns and persists committees of changing sizes across restarts.
        let dir = tempfile::tempdir().unwrap();
        let mut terms = Terms::open(dir.path(), anchor).unwrap();
        assert!(terms.learn(&steps).unwrap());
        assert_eq!(*terms.last(), now);
        assert_eq!(terms.entry(1).unwrap().committee_size, 7);
        assert_eq!(terms.entry(2).unwrap().committee_size, 5);
        drop(terms);
        let reopened = Terms::open(dir.path(), anchor).unwrap();
        assert_eq!(*reopened.last(), now);
    }

    /// Grow `4 -> 7 -> 16 -> 28` (crossing the 27-seat QAx boundary where `member_keys` automatically
    /// switches from Ed25519 to `SeatQAxSigner`) and shrink `7 -> 5` with unequal stakes.
    #[test]
    fn dynamic_growth_4_to_7_to_16_to_28_qax_and_shrink_7_to_5() {
        let make = |from: u8, n: usize| -> Vec<SigningKey> {
            (0..n).map(|i| SigningKey::from_bytes(&[from.wrapping_add(i as u8); 32])).collect()
        };
        let names = |keys: &[SigningKey]| -> Vec<[u8; 32]> { keys.iter().map(|k| k.verifying_key().to_bytes()).collect() };
        let stages: Vec<(Vec<SigningKey>, u32, Vec<u64>)> = vec![
            (make(1, 4), 1, vec![40, 25, 20, 15]),
            (make(10, 7), 2, vec![30, 20, 15, 10, 10, 8, 7]),
            (make(30, 16), 5, (0..16u64).map(|i| 20 + (i % 4) * 5).collect()),
            (make(60, 28), 9, (0..28u64).map(|i| 10 + (i % 5) * 3).collect()),
            (make(110, 7), 2, vec![25, 20, 15, 15, 10, 10, 5]),
            (make(130, 5), 1, vec![35, 25, 20, 12, 8]),
        ];
        let anchor = Handoff {
            instance: [0x77; 32],
            epoch: 0,
            prev_entry: [0; 32],
            prev_closing_batch: [0; 32],
            members_root: roster_root(&names(&stages[0].0), &stages[0].2),
            committee_size: 4,
            fault_bound: 1,
            quorum: 3,
        };
        let dir = tempfile::tempdir().unwrap();
        let mut terms = Terms::open(dir.path(), anchor).unwrap();
        for (idx, pair) in stages.windows(2).enumerate() {
            let (leaving, _, leaving_stakes) = &pair[0];
            let (coming, f_next, coming_stakes) = &pair[1];
            let closing = [idx as u8 + 1; 32];
            let next = next_entry_of_staked(terms.last(), closing, &names(coming), coming_stakes, *f_next).unwrap();
            assert_eq!(next.committee_size as usize, coming.len());
            // Check QAx automatic regime switch at 27 -> 28!
            let (_, qax) = member_keys(&next, 0, &[0x33; 32], 0..4, 1, 0, true).unwrap();
            assert_eq!(qax.is_some(), coming.len() > MAX_L1_ANCHOR_SEATS, "n={}", coming.len());
            // Collect > 2/3 stake signatures from the outgoing roster via Terms::gather_staked.
            let total_out: u64 = leaving_stakes.iter().sum();
            let mut acc = 0u64;
            let mut learned = false;
            for (i, k) in leaving.iter().enumerate() {
                let sig = k.sign(&next.to_bytes()).to_bytes();
                terms.hear(next.epoch, i as u32, sig);
                acc += leaving_stakes[i];
                let took = terms.gather_staked(&next, &names(leaving), leaving_stakes).unwrap();
                assert_eq!(took, 3 * u128::from(acc) > 2 * u128::from(total_out));
                if took {
                    learned = true;
                    break;
                }
            }
            assert!(learned);
            assert_eq!(terms.last(), &next);
        }
        assert_eq!(terms.walk(5).len(), 5);
        assert_eq!(
            (0..=5).map(|e| terms.entry(e).unwrap().committee_size).collect::<Vec<_>>(),
            vec![4, 7, 16, 28, 7, 5]
        );
        // Reopen from disk and confirm full multi-size walk verifies cleanly.
        drop(terms);
        let reopened = Terms::open(dir.path(), anchor).unwrap();
        assert_eq!(reopened.last().committee_size, 5);
        assert_eq!(reopened.entry(3).unwrap().committee_size, 28);

        // Passive keyless stake is enforced in step_of_staked_with_passive: active=[1,1,1,1], passive=1 -> 3/5 <= 2/3 refused, 4/5 > 2/3 accepted!
        let four_k = make(200, 4);
        let four_n = names(&four_k);
        let four_s = vec![1, 1, 1, 1];
        let a4 = Handoff {
            instance: [0x88; 32], epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32],
            members_root: roster_root(&four_n, &four_s), committee_size: 4, fault_bound: 1, quorum: 3,
        };
        let n5 = next_entry_of_staked(&a4, [1; 32], &names(&stages[5].0), &stages[5].2, 1).unwrap();
        let sigs3 = (0..3).map(|i| (i as u32, four_k[i].sign(&n5.to_bytes()).to_bytes()));
        assert!(step_of_staked_with_passive(&a4, &n5, &four_n, &four_s, 1, sigs3).is_err());
        let sigs4 = (0..4).map(|i| (i as u32, four_k[i].sign(&n5.to_bytes()).to_bytes()));
        assert!(step_of_staked_with_passive(&a4, &n5, &four_n, &four_s, 1, sigs4).is_ok());
    }
}

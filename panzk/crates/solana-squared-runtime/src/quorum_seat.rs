// SPDX-License-Identifier: AGPL-3.0-or-later
//! A committee whose word a proof carries to the vault: a key of several of the ledger's own one-time keys (Lean `quorumKey`).
//!
//! The vault of a custody network holds 32 bytes for its committee, and the program that a batch is proved by reads the committee's word itself: so many of its places signed the
//! settlement ([`settlement_word`](panzk_zkvm::solana_squared::step::approval::settlement_word)), each with its one-time key of one number. Here are the places ([`Quorum`]), the number
//! that a settlement is signed with ([`nonce_of`]), and a member's secret with what it signed ([`SeatKeys`]).
//!
//! **The number is the batch's.** All that sign one settlement sign with the same number, so no member can choose its own next one, as the holder of an account does
//! ([`crate::holder`]). A generation of keys is one epoch of the vault. Its first three quarters are dealt to the epoch's batches in equal shares, and each batch has the first of its own: what
//! it settles as follows from the batch and the vault ([`settlement`]), so a member signs it with the batch's header, unasked.
//!
//! **Several batches in one settlement.** The slots of a prefix belong to its first batch, the current vault frontier.
//! An approval abandoned before submission cannot use up the slots of the next frontier, even when both spans end
//! together. A shorter retry goes to the next lower slot, down to the already signed singleton.
//!
//! **A one-time key signs one message.** `<file>.signed` has a line for each number with the instance before it and the message after it, durable before the signature is given to anybody. A
//! second message for a number is refused by the compiled `hc_holder_record_decide`, and the same one is signed again. The file is made with the secret. A member whose record is gone does
//! not know what it signed, and signs nothing until its next generation.

use std::collections::BTreeMap;
use std::fs::{File, OpenOptions};
use std::io::{Read as _, Seek as _, SeekFrom, Write as _};
use std::path::{Path, PathBuf};

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault::SettleStatementV3;
use dsig_solana_wire::claim_run::{bytes, dg};
use panzk_zkvm::solana_squared::batch::data_root;
use panzk_zkvm::solana_squared::step::approval::{Approval, settlement_word};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::step::closed::key_of_several;
use panzk_zkvm::solana_squared::step::{CHANGE_FROM, Keys, Root, Signature, chain};

use crate::book::{Assembled, PublicPart};
use crate::config::{NetworkManifest, load_secret_32, write_private, write_secret_0600};
use crate::holder::seed_of;
use crate::honest_cores::{HonestDecision, holder_record_decide};
use crate::l1::{L1VaultSnapshot, clean};
use crate::terms::Shares;

/// One-time keys of a generation (`ledger_run::GENERATION`).
const GENERATION: u64 = dsig_solana_wire::ledger_run::GENERATION;
/// The most batches that an epoch of a custody network has: each has a number at least once before a generation's last quarter.
pub const MOST_BATCHES: u64 = CHANGE_FROM;
/// The most places that a committee has. The program checks a signature for each that signs.
pub const MOST_PLACES: u64 = 64;

/// In place of a number and a message: the record is of all that the secret signed.
const WHOLE: &str = "whole";

/// Maximum length the custody prover can fold.
pub use panzk_zkvm::solana_squared::step::closed::custody_span::MAX_BATCHES as MAX_SPAN;

/// How many numbers each batch of an epoch of `batches` has.
pub fn numbers_each(batches: u64) -> u64 {
    CHANGE_FROM / batches.max(1)
}

/// Each starting header has its own slots. Slot zero is always reserved for that batch alone.
pub fn nonce_of(shares: &Shares, first: u64, slot: u64) -> Option<u64> {
    let epoch = shares.epoch_of(first);
    let of = shares.numbers(epoch);
    let each = numbers_each(of.end - of.start);
    (of.contains(&first) && slot < each && slot <= u64::from(MAX_SPAN.ilog2())).then_some(())?;
    epoch.checked_mul(GENERATION)?.checked_add((first - of.start) * each + slot)
}

/// A multi-batch prefix has a nonzero slot at its starting header. The
/// largest slot covers all remaining lengths when numbers are scarce.
/// Each slot may sign only one word, enforced durably by [`SeatKeys::sign`].
pub(crate) fn span_nonce(shares: &Shares, first: u64, last: u64) -> Option<u64> {
    nonce_of(shares, first, span_slot(shares, first, last)?)
}

pub(crate) fn span_slot(shares: &Shares, first: u64, last: u64) -> Option<u64> {
    let len = last.checked_sub(first)?.checked_add(1)?;
    (2..=MAX_SPAN as u64).contains(&len).then_some(())?;
    let epoch = shares.epoch_of(first);
    let of = shares.numbers(epoch);
    if !of.contains(&last) { return None }
    let slots = numbers_each(of.end - of.start);
    let slot = u64::from(len.next_power_of_two().ilog2()).min(slots.saturating_sub(1));
    (slot > 0).then_some(slot)
}

/// The members' keys of one generation, how many places each has, and how many places have to sign.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quorum {
    pub threshold: u64,
    /// Each member's key and places, in the order of the roster.
    pub members: Vec<(Root, u64)>,
}

impl Quorum {
    /// Members that count alike, of whom `quorum` sign.
    pub fn each(keys: Vec<Root>, quorum: u64) -> Result<Self, String> {
        Self::checked(Quorum { threshold: quorum, members: keys.into_iter().map(|k| (k, 1)).collect() })
    }

    /// Members that count by their stakes, of which more than two thirds sign.
    pub fn by_stake(keys: Vec<Root>, stakes: &[u64]) -> Result<Self, String> {
        if keys.len() != stakes.len() {
            return Err("as many stakes as members".into());
        }
        let one = stakes.iter().copied().fold(0, gcd).max(1);
        let all: u128 = stakes.iter().map(|s| u128::from(s / one)).sum();
        if all > u128::from(MOST_PLACES) {
            return Err(format!("stakes that are to each other as {all} places divided: a committee whose word is proved has at most {MOST_PLACES}"));
        }
        Self::checked(Quorum { threshold: 2 * all as u64 / 3 + 1, members: keys.into_iter().zip(stakes.iter().map(|s| s / one)).collect() })
    }

    /// Stake-weighted active quorum where passive keyless stake (and any member with `0` active
    /// stake) receives `0` active voting weight while still counting in the total-stake denominator.
    /// Strictly refuses rotation when key-ready stake is `<= 2/3` of total stake rather than
    /// installing a broken quorum.
    pub fn by_active_stake(ready: &[(Root, u64)], passive_stake: u64) -> Result<Self, String> {
        let active: Vec<(Root, u64)> = ready.iter().copied().filter(|&(_, s)| s > 0).collect();
        let ready_stake = active.iter().try_fold(0u64, |acc, &(_, s)| acc.checked_add(s)).ok_or("active stake overflow")?;
        let total_stake = ready_stake.checked_add(passive_stake).ok_or("total stake overflow")?;
        if total_stake == 0 || !dsig_solana_wire::finality::quorum(ready_stake, total_stake) {
            return Err(format!(
                "key-ready stake {ready_stake} is at most two thirds of total stake {total_stake}: refusing rotation rather than installing a broken quorum"
            ));
        }
        let g = active.iter().map(|&(_, s)| s).fold(passive_stake, gcd).max(1);
        let all = u128::from(total_stake / g);
        if all <= u128::from(MOST_PLACES) {
            let threshold = 2 * (all as u64) / 3 + 1;
            let members: Vec<(Root, u64)> = active.into_iter().map(|(k, s)| (k, s / g)).collect();
            let active_places: u64 = members.iter().map(|m| m.1).sum();
            if active_places < threshold {
                return Err("key-ready active places fall below the supermajority threshold".into());
            }
            return Self::checked(Quorum { threshold, members });
        }
        // Quantize onto <= MOST_PLACES proportional to total_stake while keeping passive keyless stake at 0 weight.
        // Every quantized quorum MUST guarantee strict `> 2/3` total-stake safety via exact minimum-stake DP
        // (`least[threshold] > 2/3 * total_stake`), preferring a seating that also satisfies `Seating::opens`.
        let stakes: Vec<u64> = active.iter().map(|&(_, s)| s).collect();
        let min_stake_for_places = |seats: &[u32]| -> Vec<Option<u64>> {
            let n = seats.iter().sum::<u32>() as usize;
            let mut least = vec![None; n + 1];
            least[0] = Some(0u64);
            for (&w, &st) in seats.iter().zip(&stakes) {
                let w = w as usize;
                for k in (0..=n).rev() {
                    let with = least[k.saturating_sub(w)].and_then(|s: u64| s.checked_add(st));
                    least[k] = [least[k], with].into_iter().flatten().min();
                }
            }
            least
        };
        let mut fallback: Option<(u32, Quorum)> = None;
        for cap in (active.len() as u64).max(4)..=(2 * MOST_PLACES) {
            let seats: Vec<u32> = stakes
                .iter()
                .map(|&s| dsig_solana_wire::finality::seats(cap, total_stake, s) as u32)
                .collect();
            let active_sum: u32 = seats.iter().sum();
            if active_sum == 0 || u64::from(active_sum) > MOST_PLACES {
                continue;
            }
            let least = min_stake_for_places(&seats);
            // Smallest threshold guaranteeing that EVERY signing subset holds strictly > 2/3 of total_stake.
            let Some(min_safe) = (1..=active_sum as usize)
                .find(|&t| least[t].is_some_and(|s| dsig_solana_wire::finality::quorum(s, total_stake)))
                .map(|t| t as u32)
            else {
                continue;
            };
            let members: Vec<(Root, u64)> = active
                .iter()
                .zip(&seats)
                .filter_map(|(&(k, _), &w)| (w > 0).then_some((k, u64::from(w))))
                .collect();
            // First prefer the highest threshold in `min_safe..=active_sum` that also satisfies `Seating::opens`.
            if let Some(t) = (min_safe..=active_sum).rev().find(|&t| {
                let seating = crate::slots::Seating { seats: seats.clone(), threshold: t };
                seating.opens(&stakes, total_stake) && seating.shut(&stakes, total_stake)
            }) {
                if let Ok(q) = Self::checked(Quorum { threshold: u64::from(t), members: members.clone() }) {
                    return Ok(q);
                }
            }
            // Otherwise track the highest-resolution strictly-safe quorum (`active_sum <= MOST_PLACES`, `3 * least[min_safe] > 2 * total_stake`).
            if fallback.as_ref().is_none_or(|(best_sum, _)| active_sum > *best_sum) {
                if let Ok(q) = Self::checked(Quorum { threshold: u64::from(min_safe), members }) {
                    fallback = Some((active_sum, q));
                }
            }
        }
        if let Some((_, q)) = fallback {
            return Ok(q);
        }
        Err(format!("cannot represent key-ready stake {ready_stake} of {total_stake} in at most {MOST_PLACES} active places"))
    }

    fn checked(self) -> Result<Self, String> {
        let mut keys: Vec<_> = self.members.iter().map(|m| m.0).collect();
        keys.sort_unstable();
        let places = self.members.iter().map(|m| m.1).sum::<u64>();
        if keys.windows(2).any(|k| k[0] == k[1]) || self.members.iter().any(|m| m.1 == 0) || places > MOST_PLACES || !(1..=places).contains(&self.threshold) {
            return Err("a key twice, a member without a place, or a threshold that no such committee reaches".into());
        }
        Ok(self)
    }

    fn places(&self) -> impl Iterator<Item = (usize, Root)> + '_ {
        self.members.iter().enumerate().flat_map(|(i, (k, n))| (0..*n).map(move |_| (i, *k)))
    }

    /// The committee's 32 bytes in the vault (Lean `quorumKey`).
    pub fn root(&self) -> [u8; 32] {
        let k = key_of_several(self.threshold, &self.places().map(|p| p.1).collect::<Vec<_>>()).expect("a threshold that the places reach");
        *bytes(&k)
    }

    /// What the program reads of the members' signatures `by`, each good for the word: as many places as have to sign and no more, since each costs the proof a signature. `None`: too few.
    pub fn approval(&self, by: &BTreeMap<u32, Signature>, nonce: u64) -> Option<Approval> {
        let mut left = self.threshold;
        let members = self
            .places()
            .map(|(i, k)| {
                let s = by.get(&(i as u32)).filter(|_| left > 0).cloned();
                left -= u64::from(s.is_some());
                (k, s)
            })
            .collect();
        (left == 0).then_some(Approval { threshold: self.threshold, members, nonce })
    }
}

/// A member's word of its key of the next generation, by the Ed25519 key of its seat there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NextKey {
    pub epoch: u64,
    pub member: u32,
    pub key: [u8; 32],
    pub signature: [u8; 64],
}

impl NextKey {
    const BYTES: usize = 8 + 4 + 32 + 64;

    fn message(vault: &[u8; 32], epoch: u64, member: u32, key: &[u8; 32]) -> [u8; 50] {
        digest50_framed(b"solana-squared.step-key/v1", &[vault, &epoch.to_le_bytes(), &member.to_le_bytes(), key])
    }

    pub fn sign(by: &SigningKey, vault: &[u8; 32], epoch: u64, member: u32, key: &Root) -> Self {
        let key = *bytes(key);
        NextKey { epoch, member, key, signature: by.sign(&Self::message(vault, epoch, member, &key)).to_bytes() }
    }

    pub fn is_of(&self, vault: &[u8; 32], holder: &[u8; 32]) -> bool {
        signed_by(holder, &Self::message(vault, self.epoch, self.member, &self.key), &self.signature)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.epoch.to_le_bytes()[..], &self.member.to_le_bytes(), &self.key, &self.signature].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; Self::BYTES] = b.try_into().ok()?;
        Some(NextKey {
            epoch: u64::from_le_bytes(b[..8].try_into().ok()?),
            member: u32::from_le_bytes(b[8..12].try_into().ok()?),
            key: b[12..44].try_into().ok()?,
            signature: b[44..].try_into().ok()?,
        })
    }
}

/// The committee of a vault that goes by its members' one-time keys, as every node of the network knows it from the start.
#[derive(Clone, Debug)]
pub struct Seated {
    /// Of the first epoch.
    pub first: Quorum,
    /// Which batches each epoch of the vault has.
    pub shares: Shares,
}

impl Seated {
    /// `None` where the vault goes by another committee: a roster's root, or a stake pool's.
    pub fn of(m: &NetworkManifest) -> Result<Option<Self>, String> {
        let (Some(_), Some(first)) = (&m.custody, m.step_quorum()?) else { return Ok(None) };
        Ok((m.roster_or_qax_root()? == first.root()).then(|| Seated { first, shares: m.vault_shares() }))
    }

    pub fn closes(&self, seq: u64) -> bool {
        self.shares.epoch_of(seq) != self.shares.epoch_of(seq + 1)
    }
}

/// The settlement of a batch as its members sign it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settlement {
    pub statement: SettleStatementV3,
    /// The root of the data that the batch publishes. The vault does not see it: the program that reads the signatures is given it with them.
    pub data: [u8; 32],
    /// The number of the one-time keys, and what each signs.
    pub nonce: u64,
    pub word: Root,
}

/// The settlement of the batch `a` that the committee `quorum` signs, as every node that has the batch and sees the vault makes it: nobody proposes it. `None`: L1 has settled that number.
///
/// The slot of L1 that it is of is the least that the vault takes and all agree on: where the batch's slot begins, or a later one where an entry that is taken in by then was posted, or that the
/// settlement before was of. It does not have to be a late one: the vault asks that it does not go back, and that no entry left behind has waited for too long by then.
pub fn settlement(quorum: &Quorum, shares: &Shares, inst: &Root, a: &Assembled, l1: &L1VaultSnapshot) -> Result<Option<Settlement>, String> {
    let h = &a.header;
    if l1.seq > h.seq {
        return Ok(None);
    }
    settlement_for(quorum, shares, inst, a, l1, &a.settlement_public()?)
}

pub(crate) fn settlement_for(quorum: &Quorum, shares: &Shares, inst: &Root, a: &Assembled, l1: &L1VaultSnapshot, public: &PublicPart) -> Result<Option<Settlement>, String> {
    settlement_at(quorum, shares, inst, &a.header, a.inbox, &a.exits, l1, public)
}

/// Compute the same signing word from a checked physical publication
/// before it is grouped with adjacent batches. This does not sign it.
pub(crate) fn settlement_at(
    quorum: &Quorum, shares: &Shares, inst: &Root, h: &dsig_solana_wire::bridge_vault::Header,
    inbox: u64, exits: &[panzk_zkvm::solana_squared::evidence::Exit], l1: &L1VaultSnapshot, public: &PublicPart,
) -> Result<Option<Settlement>, String> {
    if l1.seq > h.seq {
        return Ok(None);
    }
    if public.rotation.is_some() != (shares.epoch_of(h.seq) != shares.epoch_of(h.seq + 1)) {
        return Err(format!("batch {} is not signed for the vault: the last batch of an epoch hands it over to the next keys, and no other does", h.seq));
    }
    let taken = || l1.pending_deposits.iter().filter(|d| d.index < h.inbox);
    let consumed_inbox_chain = match h.inbox.checked_sub(1).filter(|_| h.inbox > inbox) {
        None => [0; 32],
        Some(last) => taken().find(|d| d.index == last).map(|d| d.chain).filter(|c| *c != [0; 32]).ok_or_else(|| format!("this node does not see entry {last} of the inbox"))?,
    };
    let exits = clean::leaves(exits)?;
    let first = |s: &[u8]| s.first_chunk::<32>().copied().ok_or("a state");
    let statement = SettleStatementV3 {
        instance_id: h.instance,
        pre_root: first(&h.prev_state)?,
        post_root: first(&h.post_state)?,
        next_committee_or_enc_update: public.rotation.map_or([0; 32], |r| r.commitment()),
        exits_merkle_root: clean::root(&h.instance, &exits)?,
        exits_count: exits.len() as u32,
        exits_sol_total: exits.iter().filter(|e| e.mint == [0; 32]).try_fold(0u64, |s, e| s.checked_add(e.amount)).ok_or("more lamports than there are")?,
        proved_committee_root: quorum.root(),
        consumed_inbox_chain,
        consumed_to: h.inbox,
        l1_ref_slot: l1.genesis.saturating_add(public.slot.saturating_mul(l1.slot_len)).max(l1.last_ref).max(taken().map(|d| d.since).max().unwrap_or(0)),
    };
    let nonce = nonce_of(shares, h.seq, 0).ok_or("an epoch with more batches than its keys sign")?;
    // Of the data that this node made the batch with, and not of what somebody says of it.
    let data = data_root(&h.zoda);
    Ok(Some(Settlement { statement, data, nonce, word: settlement_word(&statement, &data, nonce, inst) }))
}

/// What a settlement of several batches takes of each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    pub seq: u64,
    pub settlement: Settlement,
    pub exits: Vec<clean::ExitLeaf>,
}

impl Part {
    pub fn of(settlement: Settlement, a: &Assembled) -> Result<Self, String> {
        Ok(Part { seq: a.header.seq, settlement, exits: clean::leaves(&a.exits)? })
    }
}

/// Lean `SettledSpanData.spanData`. Start at zero even for a singleton.
/// This is separate from reusing a batch's already signed level-zero
/// settlement in `joined` (Lean `SettledData.settled_data_is_held`).
pub fn span_data(roots: &[[u8; 32]]) -> [u8; 32] {
    *bytes(&chain(&roots.iter().map(|r| dg(r)).collect::<Vec<_>>()))
}

/// What the batches `parts` settle as at once: from the root before the first to the root after the last, with the exits of all in their order, and with the last entry of the inbox that one of them took. A successor
/// is the last one's, since no other batch of an epoch names any. The members sign it with a number of the first batch ([`span_nonce`]).
pub fn joined(shares: &Shares, inst: &Root, parts: &[Part]) -> Result<Settlement, String> {
    let (Some(first), Some(last)) = (parts.first(), parts.last()) else { return Err("no batch".into()) };
    if parts.len() == 1 {
        // Its level-zero number has already signed the batch's own data
        // root. Never ask for a second word under that one-time key.
        return Ok(first.settlement);
    }
    let nonce = span_nonce(shares, first.seq, last.seq)
        .filter(|_| last.seq - first.seq == parts.len() as u64 - 1)
        .ok_or_else(|| format!("the batches {} to {} are no span that members sign", first.seq, last.seq))?;
    let mut statement = last.settlement.statement;
    for w in parts.windows(2) {
        let (a, b) = (&w[0].settlement.statement, &w[1].settlement.statement);
        if w[0].seq + 1 != w[1].seq
            || (a.instance_id, a.post_root, a.proved_committee_root) != (b.instance_id, b.pre_root, b.proved_committee_root)
            || a.consumed_to > b.consumed_to
            || a.next_committee_or_enc_update != [0; 32]
        {
            return Err(format!("batch {} does not go on from the one before it", w[1].seq));
        }
    }
    let each = || parts.iter().map(|p| &p.settlement.statement);
    let exits = parts.iter().flat_map(|p| &p.exits).copied().collect::<Vec<_>>();
    statement.pre_root = first.settlement.statement.pre_root;
    statement.exits_merkle_root = clean::root(&statement.instance_id, &exits)?;
    statement.exits_count = exits.len() as u32;
    statement.exits_sol_total = each().try_fold(0u64, |n, s| n.checked_add(s.exits_sol_total)).ok_or("more lamports than there are")?;
    statement.consumed_inbox_chain = each().rev().map(|s| s.consumed_inbox_chain).find(|c| *c != [0; 32]).unwrap_or([0; 32]);
    statement.l1_ref_slot = each().map(|s| s.l1_ref_slot).max().unwrap_or(0);
    let data = span_data(&parts.iter().map(|p| p.settlement.data).collect::<Vec<_>>());
    Ok(Settlement { statement, data, nonce, word: settlement_word(&statement, &data, nonce, inst) })
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn record_of(path: &Path) -> PathBuf {
    let mut p = path.as_os_str().to_owned();
    p.push(".signed");
    p.into()
}

fn hex_of(r: &Root) -> String {
    hex::encode(bytes(r))
}

/// A member's one-time keys in the ledger `inst`, and what they signed.
pub struct SeatKeys {
    seed: [u8; 32],
    inst: Root,
    path: PathBuf,
    /// The record, held by this process alone.
    file: File,
    said: Vec<(Root, u64, Root)>,
    /// A write failed. What the disk has is known when it is opened again.
    unsure: bool,
    keys: BTreeMap<u64, Keys>,
}

impl Drop for SeatKeys {
    fn drop(&mut self) {
        self.seed.fill(0);
        std::hint::black_box(&self.seed);
    }
}

impl SeatKeys {
    /// Write the secret of a new member to `path`, and beside it the record of what it signed, which is nothing.
    pub fn create(path: &Path, secret: &[u8; 32], inst: &Root) -> Result<Self, String> {
        if path.exists() || record_of(path).exists() {
            return Err(format!("{}: a secret that is there is not written over", path.display()));
        }
        write_private(&record_of(path), format!("{WHOLE}\n").as_bytes())?;
        write_secret_0600(path, secret)?;
        Self::open(path, inst)
    }

    /// The member's whose secret is in `path`.
    pub fn open(path: &Path, inst: &Root) -> Result<Self, String> {
        let (seed, path) = (seed_of(&load_secret_32(path)?, inst), record_of(path));
        let why = |e: std::io::Error| format!("{}: {e}", path.display());
        let mut file = OpenOptions::new().read(true).write(true).open(&path).map_err(|e| {
            format!("{}: {e}: without the record of what this member's one-time keys signed it signs no settlement. The record is made with the key, and goes with it", path.display())
        })?;
        file.try_lock().map_err(|e| format!("{}: another process signs with this secret: {e}", path.display()))?;
        let mut text = String::new();
        file.read_to_string(&mut text).map_err(why)?;
        // What a stop left of the last line was never durable, and its signature was given to nobody.
        let whole = text.rfind('\n').map_or(0, |n| n + 1);
        file.set_len(whole as u64).and_then(|()| file.seek(SeekFrom::End(0))).and_then(|_| file.sync_all()).map_err(why)?;
        let mut lines = text[..whole].lines();
        if lines.next() != Some(WHOLE) {
            return Err(format!("{}: not a record of all that a secret signed", path.display()));
        }
        let read = |line: &str| -> Option<(Root, u64, Root)> {
            let mut l = line.split(' ');
            let root = |s: &str| Some(dg(&<[u8; 32]>::try_from(hex::decode(s).ok()?).ok()?));
            let all = (root(l.next()?)?, l.next()?.parse().ok()?, root(l.next()?)?);
            l.next().is_none().then_some(all)
        };
        let said = lines.map(|l| read(l).ok_or_else(|| format!("{}: not a line of it: {l}", path.display()))).collect::<Result<_, _>>()?;
        Ok(SeatKeys { seed, inst: *inst, path, file, said, unsure: false, keys: BTreeMap::new() })
    }

    fn of(&mut self, generation: u64) -> &Keys {
        self.keys.entry(generation).or_insert_with(|| Keys::of_generation(self.seed, generation, 0))
    }

    /// The member's key in the epoch `generation` of the vault.
    pub fn vk(&mut self, generation: u64) -> Root {
        self.of(generation).vk()
    }

    /// Forget the trees of the epochs before `generation`.
    pub fn forget(&mut self, generation: u64) {
        self.keys = self.keys.split_off(&generation);
    }

    /// What the one-time key number `nonce` signed, signed again.
    pub fn again(&mut self, nonce: u64) -> Option<Signature> {
        let word = self.said.iter().find(|s| (s.0, s.1) == (self.inst, nonce))?.2;
        self.of(nonce / GENERATION).sign(nonce, &word)
    }

    /// Sign `word` with the one-time key number `nonce`: once it is durable that this one signed it, and never another word.
    pub fn sign(&mut self, nonce: u64, word: &Root) -> Result<Signature, String> {
        if self.unsure {
            return Err(format!("{}: a write failed, and what is there is known when it is opened again", self.path.display()));
        }
        // A number that signs nothing is not noted.
        if nonce % GENERATION >= CHANGE_FROM {
            return Err(format!("number {nonce} signs no settlement"));
        }
        match holder_record_decide(&self.inst, nonce, word, &self.said) {
            HonestDecision::Refuse => return Err(format!("the one-time key number {nonce} has signed another settlement")),
            HonestDecision::Replay => {}
            HonestDecision::WriteThenSign => {
                self.unsure = true;
                let line = format!("{} {nonce} {}\n", hex_of(&self.inst), hex_of(word));
                self.file.write_all(line.as_bytes()).and_then(|()| self.file.sync_all()).map_err(|e| format!("{}: {e}", self.path.display()))?;
                self.said.push((self.inst, nonce, *word));
                self.unsure = false;
            }
        }
        self.of(nonce / GENERATION).sign(nonce, word).ok_or_else(|| "a number of another generation".into())
    }
}

#[cfg(test)]
pub(crate) mod joint;

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::step::sig_ok;

    const INST: Root = [7; 4];

    fn seat(dir: &Path, i: u8) -> SeatKeys {
        SeatKeys::create(&dir.join(format!("committee-{i}.step.key")), &[i; 32], &INST).unwrap()
    }

    /// No two frontier slots have a number in common, none is in a generation's last quarter, and the generation is the epoch.
    #[test]
    fn a_number_is_of_one_batch() {
        for (first, each) in [(256, 256), (5, 768), (1, 1), (700, 100)] {
            let shares = Shares { first, each };
            let mut had = std::collections::BTreeSet::new();
            for seq in 0..first + 2 * each {
                assert!(nonce_of(&shares, seq, 0).is_some());
                for n in (0..).map_while(|a| nonce_of(&shares, seq, a)) {
                    assert!(had.insert(n) && n / GENERATION == shares.epoch_of(seq) && n % GENERATION < CHANGE_FROM);
                }
            }
        }
        assert_eq!(nonce_of(&Shares { first: 256, each: 256 }, 257, 2), Some(GENERATION + 5));
        assert_eq!(nonce_of(&Shares { first: MOST_BATCHES + 1, each: 1 }, 0, 0), None);
    }

    #[test]
    fn different_frontiers_have_disjoint_numbers_even_for_the_same_end() {
        for shares in [Shares { first: 256, each: 256 }, Shares { first: 100, each: 384 }] {
            let mut signed = std::collections::BTreeMap::new();
            for first in 0..shares.first + shares.each {
                let epoch = shares.epoch_of(first);
                let single = nonce_of(&shares, first, 0).unwrap();
                for len in 2..=64 {
                    let last = first + len - 1;
                    let n = span_nonce(&shares, first, last);
                    if shares.epoch_of(last) != epoch {
                        assert_eq!(n, None);
                        continue;
                    }
                    let n = n.unwrap();
                    assert_eq!(*signed.entry(n).or_insert(first), first);
                    assert_ne!(n, single);
                    assert_eq!(n / GENERATION, epoch);
                }
                assert_eq!(span_nonce(&shares, first, first + 64), None);
                assert_eq!(span_nonce(&shares, first, first), None);
            }
        }
        let shares = Shares { first: 256, each: 256 };
        assert_eq!(span_nonce(&shares, 9, 8), None);
        assert_eq!(span_nonce(&shares, 0, u64::MAX), None);
        assert_eq!(span_nonce(&Shares { first: 768, each: 768 }, 0, 1), None);
    }

    #[test]
    fn an_abandoned_approval_does_not_block_the_suffix_after_a_restart() {
        let dir = tempfile::tempdir().unwrap();
        let shares = Shares { first: 256, each: 256 };
        let mut parts = vec![];
        for seq in 0..4 { parts.push(part(seq, &parts, vec![], 1)); }
        let full = joined(&shares, &INST, &parts).unwrap();
        let suffix = joined(&shares, &INST, &parts[1..]).unwrap();
        assert_ne!(full.nonce, suffix.nonce);
        let mut signer = seat(dir.path(), 0);
        signer.sign(full.nonce, &full.word).unwrap();
        let first = &parts[0].settlement;
        let word = settlement_word(&first.statement, &first.data, first.nonce, &INST);
        signer.sign(first.nonce, &word).unwrap();
        drop(signer);
        let mut signer = SeatKeys::open(&dir.path().join("committee-0.step.key"), &INST).unwrap();
        signer.sign(suffix.nonce, &suffix.word).unwrap();
        let competing = joined(&shares, &INST, &parts[..3]).unwrap();
        assert_eq!(competing.nonce, full.nonce);
        assert!(signer.sign(competing.nonce, &competing.word).is_err());
    }

    fn part(seq: u64, of: &[Part], exits: Vec<clean::ExitLeaf>, takes: u64) -> Part {
        let was = of.last().map(|p| p.settlement.statement);
        let statement = SettleStatementV3 {
            instance_id: [1; 32],
            pre_root: was.map_or([2; 32], |s| s.post_root),
            post_root: [10 + seq as u8; 32],
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: clean::root(&[1; 32], &exits).unwrap(),
            exits_count: exits.len() as u32,
            exits_sol_total: exits.iter().map(|x| x.amount).sum(),
            proved_committee_root: [3; 32],
            consumed_inbox_chain: if takes == 0 { [0; 32] } else { [40 + seq as u8; 32] },
            consumed_to: was.map_or(0, |s| s.consumed_to) + takes,
            l1_ref_slot: 100 + seq,
        };
        Part { seq, settlement: Settlement { statement, data: [60 + seq as u8; 32], nonce: 0, word: [0; 4] }, exits }
    }

    #[test]
    fn span_data_starts_at_zero_even_for_one_root() {
        let roots = [[1; 32], [2; 32], [3; 32], [4; 32]];
        // Lean chainFrom H Dg.zero ds = ds.foldl H Dg.zero.
        let mut acc = [0u64; 4];
        assert_eq!(span_data(&[]), *bytes(&acc));
        for (i, root) in roots.iter().enumerate() {
            let [a, b, c, d] = acc;
            let [e, f, g, h] = dg(root);
            acc = panzk_zkvm::sem_vm::HashSpongeKind::TurboShake12.hash64([a, b, c, d, e, f, g, h]);
            assert_eq!(span_data(&roots[..=i]), *bytes(&acc));
        }
        assert_ne!(span_data(&roots[..1]), roots[0]);
        let shares = Shares { first: 100, each: 100 };
        let first = part(0, &[], vec![], 0);
        let second = part(1, std::slice::from_ref(&first), vec![], 0);
        let data = [first.settlement.data, second.settlement.data];
        assert_eq!(joined(&shares, &INST, std::slice::from_ref(&first)).unwrap(), first.settlement);
        assert_eq!(joined(&shares, &INST, &[first, second]).unwrap().data, span_data(&data));
    }

    /// A span settles as its batches do one after another, and nothing that one of them says is lost: not an exit, not an entry, not whose data it is.
    #[test]
    fn a_span_says_what_its_batches_say() {
        let shares = Shares { first: 100, each: 100 };
        let leaf = |n: u64| clean::ExitLeaf { mint: [0; 32], amount: n, decimals: 0, recipient: [n as u8; 32], call_hash: [0; 32] };
        let mut parts: Vec<Part> = vec![];
        for (seq, (exits, takes)) in [(vec![leaf(5)], 1), (vec![], 2), (vec![leaf(6), leaf(7)], 0), (vec![], 0)].into_iter().enumerate() {
            parts.push(part(seq as u64, &parts, exits, takes));
        }
        let all = joined(&shares, &INST, &parts).unwrap();
        let s = all.statement;
        assert_eq!((s.pre_root, s.post_root), ([2; 32], [13; 32]));
        assert_eq!((s.exits_count, s.exits_sol_total), (3, 18));
        assert_eq!(s.exits_merkle_root, clean::root(&[1; 32], &[leaf(5), leaf(6), leaf(7)]).unwrap());
        assert_eq!((s.consumed_to, s.consumed_inbox_chain, s.l1_ref_slot), (3, [41; 32], 103));
        assert_eq!((all.nonce, all.word), (nonce_of(&shares, 0, 2).unwrap(), settlement_word(&s, &all.data, all.nonce, &INST)));
        for i in 0..4 {
            let mut other = parts.clone();
            other[i].settlement.data = [9; 32];
            assert_ne!(joined(&shares, &INST, &other).unwrap().word, all.word, "the data of batch {i}");
        }
        assert_eq!(joined(&shares, &INST, &parts[..1]).unwrap(), parts[0].settlement);
        let three = joined(&shares, &INST, &parts[..3]).unwrap();
        assert_eq!(three.statement.post_root, parts[2].settlement.statement.post_root);
        // No gaps, mismatched roots or early handovers.
        let bad = |parts: &[Part]| joined(&shares, &INST, parts).unwrap_err();
        assert!(bad(&[parts[0].clone(), parts[2].clone()]).contains("no span"));
        let mut other = parts.clone();
        other[2].settlement.statement.pre_root = [9; 32];
        assert!(bad(&other).contains("batch 2 does not go on"));
        let mut other = parts.clone();
        other[1].settlement.statement.next_committee_or_enc_update = [9; 32];
        assert!(bad(&other).contains("batch 2 does not go on"));
        other[1].settlement.statement.next_committee_or_enc_update = [0; 32];
        other[3].settlement.statement.next_committee_or_enc_update = [9; 32];
        assert_eq!(joined(&shares, &INST, &other).unwrap().statement.next_committee_or_enc_update, [9; 32]);
    }

    /// A one-time key signs one word, also after a restart in the middle of a line, and the same one again.
    #[test]
    fn a_number_signs_one_word_across_restarts() {
        let dir = tempfile::tempdir().unwrap();
        let (path, a, b) = (dir.path().join("committee-1.step.key"), [1; 4], [2; 4]);
        let mut k = seat(dir.path(), 1);
        let (vk, s) = (k.vk(0), k.sign(3, &a).unwrap());
        assert!(sig_ok(&vk, 3, &a, &s));
        assert!(k.sign(3, &b).unwrap_err().contains("another settlement"));
        assert!(SeatKeys::open(&path, &INST).err().unwrap().contains("another process"));
        drop(k);
        // The machine stopped in the line of number 4.
        let record = record_of(&path);
        let was = std::fs::read(&record).unwrap();
        std::fs::write(&record, [&was[..], format!("{} 4 aa", hex_of(&INST)).as_bytes()].concat()).unwrap();
        let mut k = SeatKeys::open(&path, &INST).unwrap();
        assert_eq!(std::fs::read(&record).unwrap(), was);
        assert_eq!(k.sign(3, &a).unwrap(), s);
        assert!(k.sign(3, &b).is_err());
        k.sign(4, &b).unwrap();
        assert!(k.sign(CHANGE_FROM, &a).is_err());
        drop(k);
        assert!(SeatKeys::open(&path, &INST).unwrap().sign(4, &a).is_err());
        // A secret without its record signs nothing, and neither is written over.
        std::fs::remove_file(&record).unwrap();
        assert!(SeatKeys::open(&path, &INST).err().unwrap().contains("goes with it"));
        assert!(SeatKeys::create(&path, &[1; 32], &INST).is_err());
    }

    /// The root is the key of several of the places, and what is gathered is an approval that says so: of enough members, of the word they signed, and in the next generation of other keys.
    #[test]
    fn a_quorum_approves() {
        let dir = tempfile::tempdir().unwrap();
        let mut seats: Vec<_> = (0..4).map(|i| seat(dir.path(), i)).collect();
        let mut keys = |g| seats.iter_mut().map(|s| s.vk(g)).collect::<Vec<_>>();
        let (now, next) = (Quorum::each(keys(0), 3).unwrap(), Quorum::each(keys(1), 3).unwrap());
        assert_ne!(now.root(), next.root());
        assert_eq!(now.root(), *bytes(&key_of_several(3, &keys(0)).unwrap()));
        let word = [9; 4];
        let mut by = BTreeMap::new();
        for i in [3u32, 0] {
            by.insert(i, seats[i as usize].sign(5, &word).unwrap());
        }
        assert!(now.approval(&by, 5).is_none());
        by.insert(1, seats[1].sign(5, &word).unwrap());
        let a = now.approval(&by, 5).unwrap();
        a.check(&now.root(), &word).unwrap();
        assert!(a.check(&next.root(), &word).is_err() && a.check(&now.root(), &[8; 4]).is_err());
        // One more signature than has to be there is left out.
        by.insert(2, seats[2].sign(5, &word).unwrap());
        assert_eq!(now.approval(&by, 5).unwrap().members.iter().filter(|m| m.1.is_some()).count(), 3);
    }

    /// Stakes are places by their common measure, and more than two thirds of them sign.
    #[test]
    fn stakes_are_places() {
        let keys: Vec<Root> = (1..=5).map(|i| [i; 4]).collect();
        let q = Quorum::by_stake(keys.clone(), &[40, 25, 20, 10, 5]).unwrap();
        assert_eq!((q.threshold, q.members.iter().map(|m| m.1).collect::<Vec<_>>()), (14, vec![8, 5, 4, 2, 1]));
        assert_eq!(Quorum::by_stake(keys[..3].to_vec(), &[1, 1, 1]).unwrap().threshold, 3);
        assert!(Quorum::by_stake(keys.clone(), &[101, 25, 20, 10, 5]).is_err());
        assert!(Quorum::by_stake(keys.clone(), &[40, 25, 20, 10, 0]).is_err());
        assert!(Quorum::each(vec![keys[0]; 2], 1).is_err() && Quorum::each(keys.clone(), 6).is_err() && Quorum::each(keys, 0).is_err());
    }

    /// Passive keyless stake receives `0` active voting weight while still counting in the total-stake
    /// denominator; exact `2/3` and `< 2/3` key-ready stake strictly refuse rotation rather than
    /// installing a broken quorum.
    #[test]
    fn active_stake_quorum_zeros_passive_keyless_stake_and_refuses_two_thirds() {
        let keys: Vec<Root> = (1..=6).map(|i| [i; 4]).collect();
        // Exact 2/3 ready (60 active, 30 passive -> 60/90 = 2/3) and < 2/3 ready (59/90) MUST be refused!
        let active_60 = vec![(keys[0], 25), (keys[1], 20), (keys[2], 15)];
        assert!(Quorum::by_active_stake(&active_60, 30).unwrap_err().contains("refusing rotation"));
        assert!(Quorum::by_active_stake(&active_60, 31).is_err());
        // Strictly > 2/3 ready (65 active, 25 passive -> 65/90 > 2/3): passive gets 0 active voting weight!
        let active_65 = vec![(keys[0], 25), (keys[1], 20), (keys[2], 20), (keys[3], 0)];
        let q = Quorum::by_active_stake(&active_65, 25).unwrap();
        // Zero-stake seat excluded (0 active voting weight), passive excluded (0 active voting weight),
        // total places = 90/5 = 18, threshold = 2*18/3 + 1 = 13 (65/5 = 13 active places >= 13!).
        assert_eq!(q.members.len(), 3);
        assert_eq!((q.threshold, q.members.iter().map(|m| m.1).collect::<Vec<_>>()), (13, vec![5, 4, 4]));
        // Large unequal-stake committee (> MOST_PLACES raw sum, 28 active + passive) quantizes cleanly!
        let keys_28: Vec<Root> = (1..=28u64).map(|i| [i, 0, 0, 0]).collect();
        let active_28: Vec<(Root, u64)> = keys_28.iter().enumerate().map(|(i, &k)| (k, if i < 4 { 100 } else { 30 })).collect();
        // Active total = 400 + 24*30 = 1120. Passive = 200 (1120/1320 = 84.8% > 2/3).
        let q28 = Quorum::by_active_stake(&active_28, 200).unwrap();
        assert!(q28.members.iter().map(|m| m.1).sum::<u64>() <= MOST_PLACES);
        assert!(q28.members.iter().map(|m| m.1).sum::<u64>() >= q28.threshold);
        // Passive = 560 -> active 1120 of 1680 = exact 2/3 -> refused!
        assert!(Quorum::by_active_stake(&active_28, 560).is_err());
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The committee's keys of slot encryption ([`slot_encrypt`](panzk_zkvm::solana_squared::slot_encrypt)), and orders under them.
//!
//! Such an order asks nobody for anything first. Its sender needs what `Status` says of the next batch (`slot_orders`: the round, the root of
//! the batch before, the pair) and the members' keys for that batch, which `GetSlotColumns` gives with the paths that tie each to its member's
//! root in the manifest ([`SlotSender`]). The order is 2.5 kB at 24 seats and 3.5 kB at 128. A payer has one a round.
//!
//! Where the members vote for stake they have the keys in equal seats, more of them for more stake ([`Seating`]).
//!
//! A locked batch's part ([`SlotPart`]) has a tape for each order that opens. For those that do not it has the seats' keys or a proof of them,
//! whichever is shorter, and whoever checks it refuses a part that calls an order void which a tape makes again: the fee of a void order is
//! taken from nobody else. A member signs the keys it gives ([`Given`]), so one that is not its seat's key for the batch its lock names convicts it
//! before anybody who has the committee's keys ([`Given::signed`], [`Given::judge`]), whenever it comes and whichever seats' keys opened the batch.
//!
//! The seats' registrations are 5.4 MB each and in files beside the manifest, `slot-keys/member-<i>.reg`. The manifest has the hash of each, and
//! a node checks the hash and the proof in it before it uses one.

pub(crate) mod windows;
use windows::{window, offset};

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use dsig_solana_wire::bridge_vault::Handoff;
use dsig_solana_wire::finality::seats;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::blind_seq::{BlindBatch, Lane, Payload, SealedOrder, slot_ticket};
use panzk_zkvm::solana_squared::economics::{Prices, sealed_fees};
use panzk_zkvm::solana_squared::blind_seq::Committee;
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::slot_encrypt::blind::{SlotBlindCommittee, SlotOpening, SlotPart, batch_id};
use panzk_zkvm::solana_squared::slot_encrypt::seal::{Place, Sealers, seal};
use panzk_zkvm::solana_squared::slot_encrypt::{EPOCH_SLOTS, Epoch, Hash, Mode, ProofPolicy, Registration, Release, Secret, Setup, SilentColumn, SuccinctBlockProof, VoidProof};
use panzk_zkvm::solana_squared::step::Root;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{Unsealed, blind_fee_message};
use crate::config::{NetworkManifest, decode_hex_exact};
use crate::wire::{BinReader, BinWriter, decode_ticket_release};

/// Seats whose keys are made or checked at once.
const AT_ONCE: usize = 8;

/// A seat's keys in the manifest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlotMember {
    /// Of its registration's file.
    pub blake3_hex: String,
    /// The root of its public keys for the epoch.
    pub root_hex: String,
}

/// The committee's keys of slot encryption for its epoch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlotKeysConfig {
    /// New clusters can erase the genesis window without losing the
    /// voting key. Older deployments used the voting seed for both.
    #[serde(default)]
    pub separate_seed: bool,
    pub seed_hex: String,
    pub seating: Seating,
    pub members: Vec<SlotMember>,
}

/// Who holds the keys, in equal seats: a member with more stake has more of them (Lean `Finality.seats`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Seating {
    /// Seats of each member of the roster, in its order. They are numbered through.
    pub seats: Vec<u32>,
    /// How many seats' keys open an order.
    pub threshold: u32,
}

impl Seating {
    /// A seat each, and all but the corrupt ones open an order. Every honest member releases for a locked batch, so they come; and the more it
    /// takes, the more keys of another batch leave an order shut ([`SlotBlindCommittee::seals_twins`]).
    pub fn each(r: &Handoff) -> Self {
        Seating { seats: vec![1; r.committee_size as usize], threshold: r.committee_size - r.fault_bound }
    }

    /// `of` seats by stake, rounded down, and the most of them that every quorum of the stake has. `None` where a third of the stake would have as many too: the
    /// stake is in too few hands for so few seats.
    pub fn by_stake(of: u32, stakes: &[u64]) -> Option<Self> {
        let total = stakes.iter().try_fold(0u64, |n, s| n.checked_add(*s))?;
        let seats: Vec<u32> = stakes.iter().map(|s| seats(of.into(), total, *s) as u32).collect();
        let n: u32 = seats.iter().sum();
        let all = (1..=n).rev().map(|threshold| Seating { seats: seats.clone(), threshold });
        all.into_iter().find(|s| s.opens(stakes, total)).filter(|s| s.shut(stakes, total))
    }

    /// The least stake of members that have `k` seats together, by the number of seats: `None` where nobody has so many.
    fn least(&self, stakes: &[u64]) -> Vec<Option<u64>> {
        let n = self.seats.iter().sum::<u32>() as usize;
        let mut least = vec![None; n + 1];
        least[0] = Some(0u64);
        for (seats, stake) in self.seats.iter().zip(stakes) {
            for k in (0..=n).rev() {
                let with = least[k.saturating_sub(*seats as usize)].map(|s: u64| s.saturating_add(*stake));
                least[k] = [least[k], with].into_iter().flatten().min();
            }
        }
        least
    }

    /// Whether every quorum of `stakes`, of `total`, has the seats to open an order: those that are left out of one have less than a third.
    pub fn opens(&self, stakes: &[u64], total: u64) -> bool {
        let n: u32 = self.seats.iter().sum();
        let Some(out) = n.checked_sub(self.threshold) else { return false };
        // Without `out + 1` seats too few are left. Who has those has a third, or the others are no quorum. Stake that is not on the roster signs nothing.
        let away = total.saturating_sub(stakes.iter().sum());
        self.least(stakes).get(out as usize + 1).copied().flatten().is_none_or(|s| 3 * (u128::from(s) + u128::from(away)) >= u128::from(total))
    }

    /// Whether no third of the stake has the seats to open an order.
    pub fn shut(&self, stakes: &[u64], total: u64) -> bool {
        self.least(stakes).get(self.threshold as usize).copied().flatten().is_none_or(|s| 3 * u128::from(s) > u128::from(total))
    }

    /// Both directions matter. A coalition holding enough shares must
    /// account for strictly over two thirds of all stake, and every voting
    /// quorum must be able to open. Include stake outside the roster.
    pub fn strict_quorum(&self, stakes: &[u64], total: u64) -> bool {
        let Some(n) = self.seats.iter().try_fold(0u32, |a, b| a.checked_add(*b)) else { return false };
        if n >= 2048 || self.threshold < 2 || self.threshold > n || 3 * (n - self.threshold) >= n
            || self.seats.contains(&0) || self.seats.len() != stakes.len() || total == 0
            || stakes.iter().try_fold(0u64, |a,b| a.checked_add(*b)).is_none_or(|x| x > total)
        { return false; }
        self.opens(stakes, total) && self.least(stakes)[self.threshold as usize]
            .is_some_and(|w| 3 * u128::from(w) > 2 * u128::from(total))
    }

    /// The seats of `member`.
    pub fn of(&self, member: u32) -> std::ops::Range<u32> {
        let first = self.seats.iter().take(member as usize).sum();
        first..first + self.seats.get(member as usize).unwrap_or(&0)
    }

    pub fn holder(&self, seat: u32) -> Option<u32> {
        (0..self.seats.len() as u32).find(|m| self.of(*m).contains(&seat))
    }

    /// Seats that a third of the stake may have: not enough to open an order.
    fn corrupt(&self) -> usize {
        (self.seats.iter().sum::<u32>() - self.threshold) as usize
    }

    fn how(&self) -> (usize, Mode) {
        (self.threshold as usize, Sealers::mode(self.threshold))
    }
}

impl SlotKeysConfig {
    /// Whom orders are sealed to: what a wallet pins the digest of.
    pub fn sealers(&self) -> Result<Sealers, String> {
        let roots = self.members.iter().map(|m| decode_hex_exact("slot_keys.root_hex", &m.root_hex)).collect::<Result<_, _>>()?;
        Ok(Sealers { seed: decode_hex_exact("slot_keys.seed_hex", &self.seed_hex)?, roots, threshold: self.seating.threshold })
    }
}

pub fn epoch(r: &Handoff) -> Epoch {
    window_epoch(r, 0)
}

pub fn window_epoch(r: &Handoff, id: u32) -> Epoch {
    Epoch { number: r.epoch, first_slot: u64::from(id) * EPOCH_SLOTS as u64, slots: EPOCH_SLOTS }
}

/// Each seat derives a distinct seed. Setup also binds every sample to
/// epoch.first_slot + offset, and the proof to the complete window.
fn member_seed(r: &Handoff, seat: u32, secret: &[u8; 32]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("solana-squared-node slot encryption keys v1");
    h.update(secret).update(&r.instance).update(&r.epoch.to_le_bytes()).update(&seat.to_le_bytes());
    h.finalize().into()
}

pub(crate) fn file(dir: &Path, member: usize) -> PathBuf {
    dir.join(format!("member-{member}.reg"))
}

fn to_file(r: &Registration) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(r.pairs.len() as u32);
    r.pairs.iter().for_each(|p| w.bytes(p));
    w.bytes(&r.proof);
    w.finish()
}

fn from_file(b: &[u8]) -> Option<Registration> {
    let mut r = BinReader::new(b);
    let n = r.u32()? as usize;
    let pairs = (0..n.min(EPOCH_SLOTS + 1)).map(|_| r.vec(1 << 16)).collect::<Option<_>>()?;
    let of = Registration { pairs, proof: r.vec(64 << 20)? };
    r.is_empty().then_some(of)
}

/// Make the keys of every seat and their registrations in `dir`, from the secrets of the roster's members in its order.
pub fn keygen(roster: &Handoff, seating: &Seating, secrets: &[[u8; 32]], seed: Hash, dir: &Path) -> Result<SlotKeysConfig, String> {
    let secrets: Vec<[u8; 32]> = secrets.iter().zip(&seating.seats).flat_map(|(s, n)| std::iter::repeat_n(*s, *n as usize)).collect();
    let setup = Arc::new(Setup::new(seed, secrets.len()).map_err(|e| format!("slot encryption: {e:?}"))?);
    let epoch = epoch(roster);
    let made: Vec<Registration> = std::thread::scope(|s| {
        let (setup, epoch) = (&setup, &epoch);
        let one = |(i, x): (usize, &[u8; 32])| {
            let seed = member_seed(roster, i as u32, x);
            s.spawn(move || setup.register_seeded(epoch, i, seed).map(|r| r.0).map_err(|e| format!("seat {i}'s keys: {e:?}")))
        };
        let mut all = vec![];
        for some in secrets.iter().enumerate().collect::<Vec<_>>().chunks(AT_ONCE) {
            let work: Vec<_> = some.iter().copied().map(one).collect();
            all.extend(work.into_iter().map(|w| w.join().map_err(|_| "a seat's keys".to_string())?).collect::<Result<Vec<_>, String>>()?);
        }
        Ok::<_, String>(all)
    })?;
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut hashes = vec![];
    for (i, r) in made.iter().enumerate() {
        let b = to_file(r);
        std::fs::write(file(dir, i), &b).map_err(|e| format!("{}: {e}", file(dir, i).display()))?;
        hashes.push(blake3::hash(&b).to_hex().to_string());
    }
    let com = admit(&setup, roster, seating, &made, None)?;
    let members = hashes.into_iter().zip(com.roots()).map(|(blake3_hex, r)| SlotMember { blake3_hex, root_hex: hex::encode(r) }).collect();
    Ok(SlotKeysConfig { separate_seed: false, seed_hex: hex::encode(seed), seating: seating.clone(), members })
}

/// Check the seats' registrations, each on a thread of its own. `roots`: the seats' roots as the manifest has them beside the hashes of these
/// registrations, for a node that makes no column.
fn admit(setup: &Arc<Setup>, roster: &Handoff, seating: &Seating, all: &[Registration], roots: Option<Vec<Hash>>) -> Result<SlotBlindCommittee, String> {
    let epoch = epoch(roster);
    let admitted = std::thread::scope(|s| {
        let mut done = vec![];
        for some in all.iter().enumerate().collect::<Vec<_>>().chunks(AT_ONCE) {
            let work: Vec<_> = some.iter().map(|&(i, r)| s.spawn(move || setup.admit(&epoch, i, r))).collect();
            done.extend(work.into_iter().map(|w| w.join().map_err(|_| "a registration".to_string())?.map_err(|e| format!("a registration of slot encryption: {e:?}"))).collect::<Result<Vec<_>, _>>()?);
        }
        Ok::<_, String>(done)
    })?;
    let com = SlotBlindCommittee::from_admitted(setup.clone(), seating.how().0, seating.how().1, admitted);
    let named = |c: SlotBlindCommittee| if let Some(r) = roots { c.with_roots(r) } else { Ok(c) };
    com.and_then(named).map_err(|e| format!("slot encryption: {e:?}"))
}

/// The committee's keys as the manifest has them, from the files in `dir`. The nodes of one process share them.
pub fn load(m: &NetworkManifest, dir: &Path) -> Result<Option<Arc<SlotKeys>>, String> {
    static LOADED: Mutex<BTreeMap<[u8; 32], Arc<SlotKeys>>> = Mutex::new(BTreeMap::new());
    let Some(c) = &m.slot_keys else { return Ok(None) };
    let roster = m.handoff()?;
    let mut h = blake3::Hasher::new();
    serde_json::to_writer(&mut h, c).map_err(|e| e.to_string())?;
    h.update(&roster.to_bytes());
    let id = *h.finalize().as_bytes();
    let mut loaded = LOADED.lock().map_err(|e| e.to_string())?;
    if let Some(k) = loaded.get(&id) {
        return Ok(Some(k.clone()));
    }
    let seats: u32 = c.seating.seats.iter().sum();
    if c.seating.seats.len() != roster.committee_size as usize || c.members.len() != seats as usize || !(1..=seats).contains(&c.seating.threshold) {
        return Err("slot_keys: a registration of each seat".into());
    }
    let (mut all, mut roots) = (vec![], vec![]);
    for (i, s) in c.members.iter().enumerate() {
        roots.push(decode_hex_exact::<32>("slot_keys.root_hex", &s.root_hex)?);
        let (path, want) = (file(dir, i), decode_hex_exact::<32>("slot_keys.blake3_hex", &s.blake3_hex)?);
        let b = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if *blake3::hash(&b).as_bytes() != want {
            return Err(format!("{} is not the file the manifest names", path.display()));
        }
        all.push(from_file(&b).ok_or_else(|| format!("{} does not read", path.display()))?);
    }
    let setup = Arc::new(Setup::new(decode_hex_exact("slot_keys.seed_hex", &c.seed_hex)?, all.len()).map_err(|e| format!("slot encryption: {e:?}"))?);
    let of = Arc::new(SlotKeys { id: 0, com: admit(&setup, &roster, &c.seating, &all, Some(roots))?, setup, roster, seating: c.seating.clone(), sealers: c.sealers()? });
    loaded.insert(id, of.clone());
    Ok(Some(of))
}

pub struct SlotKeys {
    pub id: u32,
    pub com: SlotBlindCommittee,
    setup: Arc<Setup>,
    roster: Handoff,
    pub seating: Seating,
    sealers: Sealers,
}

/// The pair of a seat's key and the key.
pub type SlotKey = (u32, Release);

impl SlotKeys {
    /// Bytes of a batch's key set, which an order that does not open pays for.
    pub fn key_set(&self) -> usize {
        self.setup.key_set_len(self.seating.how().0)
    }

    /// The basket pads to every good independently of direction or range.
    /// The envelope adds its binding and a zero inner-signature count.
    pub fn hall_bytes(&self, goods: usize) -> usize {
        self.setup.ciphertext_overhead(self.seating.how().1) + 32 + 1 + panzk_unimodular_clearing::ticket::sealed_len(goods)
    }

    /// Whether what the honest members release for the batch they lock is too little, with the corrupt members' keys, to open what was sealed to
    /// another. It is from 85 seats on.
    pub fn seals_twins(&self) -> bool {
        self.com.seals_twins(self.seating.corrupt())
    }

    /// The secrets of `member`: for each pair, those of its seats.
    pub fn secrets(&self, member: u32, secret: &[u8; 32]) -> Result<Vec<Vec<Secret>>, String> {
        let mut by_pair: Vec<Vec<Secret>> = vec![];
        for seat in self.seating.of(member) {
            if self.sealers.roots[seat as usize] == panzk_zkvm::solana_squared::slot_encrypt::seal::ABSENT {
                continue;
            }
            let all = self.setup.secrets(&window_epoch(&self.roster, self.id), seat as usize, member_seed(&self.roster, seat, secret)).map_err(|e| format!("slot encryption: {e:?}"))?;
            by_pair.resize_with(all.len(), Vec::new);
            all.into_iter().zip(&mut by_pair).for_each(|(s, of)| of.push(s));
        }
        Ok(by_pair)
    }

    pub fn release_ok(&self, b: &BlindBatch, k: &SlotKey) -> bool {
        self.id == window(b.pair) && k.0 == b.pair && self.com.release_ok(&b.lane, &b.prev, offset(b.pair), &k.1)
    }

    /// The part of a locked batch, once enough seats' keys are there: the tapes of its orders that open, and for the others the keys or a proof of
    /// them, whichever is shorter.
    pub fn part(&self, b: &BlindBatch, keys: &[Release]) -> Result<Option<SlotPart>, String> {
        if self.id != window(b.pair) {
            return Err("keys of another slot window".into());
        }
        let orders: Vec<&SealedOrder> = b.slotted().collect();
        if orders.is_empty() || keys.len() < self.com.threshold() {
            return Ok(None);
        }
        self.com.key_part(&b.lane, &b.prev, offset(b.pair), &orders, keys, ProofPolicy::Smallest).map(Some).map_err(|e| format!("{e:?}"))
    }

    /// What the orders under slot encryption of a locked batch hold, by its part. An order is void here only where no tape makes its ciphertext.
    pub fn read(&self, b: &BlindBatch, part: &SlotPart) -> Result<Vec<Unsealed>, String> {
        if self.id != window(b.pair) {
            return Err("keys of another slot window".into());
        }
        let orders: Vec<&SealedOrder> = b.slotted().collect();
        let read = self.com.read(&b.lane, &b.prev, offset(b.pair), &orders, part).map_err(|e| format!("not the orders' key part: {e:?}"))?;
        let one = |(o, r): (&&SealedOrder, SlotOpening)| Unsealed {
            order: (*o).clone(),
            void: r == SlotOpening::Void,
            holds: if let SlotOpening::Order(p) = r { Payload::from_bytes(&p) } else { None },
        };
        Ok(orders.iter().zip(read).map(one).collect())
    }

    /// The members' keys for one batch, for a [`SlotSender`].
    pub fn columns(&self, lane: &Lane, prev: &Digest, pair: u32) -> Result<Value, String> {
        if self.id != window(pair) || (lane.instance, lane.epoch) != (self.roster.instance, self.roster.epoch) {
            return Err("keys of another slot window".into());
        }
        let c = self.com.columns(lane, prev, offset(pair)).map_err(|e| format!("{e:?}"))?;
        let one = |c: &SilentColumn| json!({ "member": c.member, "key_hex": hex::encode(&c.u_bytes), "path_hex": hex::encode(c.path.as_flattened()) });
        let of = &self.sealers;
        Ok(json!({
            "lane_hex": hex::encode(lane.bytes()), "anchor_hex": hex::encode(prev), "pair": pair, "window": self.id, "columns": c.iter().map(one).collect::<Vec<_>>(),
            // A wallet compares them with the digest it pinned.
            "sealers": { "seed": hex::encode(of.seed), "roots": of.roots.iter().map(hex::encode).collect::<Vec<_>>(), "threshold": of.threshold },
        }))
    }
}

/// Every order of a locked batch opened, in its order: those by ticket, which come first, and then those under slot encryption.
pub fn unsealed(b: &BlindBatch, ticketed: Vec<Option<Payload>>, slotted: Vec<Unsealed>) -> Vec<Unsealed> {
    b.ticketed().cloned().zip(ticketed).map(|(order, holds)| Unsealed { order, holds, void: false }).chain(slotted).collect()
}

/// A member's keys for the batch, by the wire.
pub fn encode_slot_keys(all: &Vec<SlotKey>) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(all.len() as u32);
    for k in all {
        w.u32(k.0);
        w.u32(k.1.member as u32);
        w.bytes(&k.1.bytes);
    }
    w.finish()
}

pub fn decode_slot_keys(b: &[u8]) -> Option<Vec<SlotKey>> {
    let mut r = BinReader::new(b);
    let n = r.u32().filter(|n| *n <= 1 << 10)?;
    let all = (0..n).map(|_| Some((r.u32()?, Release { member: r.u32()? as usize, bytes: r.vec(1 << 16)? }))).collect::<Option<_>>()?;
    r.is_empty().then_some(all)
}

/// The keys a member releases for the locked batch `b`: of each of its seats. `None` where it has none to give.
pub fn release(secrets: &mut [Vec<Secret>], b: &BlindBatch) -> Option<Vec<SlotKey>> {
    b.slotted().next()?;
    let of = std::mem::take(secrets.get_mut(b.pair as usize)?);
    let all: Vec<SlotKey> = of.into_iter().map(|s| (b.pair, s.release(&batch_id(&b.lane, &b.prev)))).collect();
    Some(all).filter(|a| !a.is_empty())
}

/// A batch's part by the wire: a tape or nothing for each order, then 0, or 1 and the seats' keys, or 2 and the proof of them.
pub fn encode_part(p: &SlotPart) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(p.tapes.len() as u32);
    for t in &p.tapes {
        w.opt(t.as_ref(), |w, t| w.bytes(t));
    }
    match &p.proof {
        VoidProof::None => w.u8(0),
        VoidProof::KeySet(k) => {
            w.u8(1);
            w.u32(k.len() as u32);
            for r in k {
                w.u32(r.member as u32);
                w.bytes(&r.bytes);
            }
        }
        VoidProof::Succinct(p) => {
            w.u8(2);
            w.bytes(&p.encode());
        }
    }
    w.finish()
}

pub fn decode_part(b: &[u8]) -> Option<SlotPart> {
    const MOST: u32 = 4_096;
    let mut r = BinReader::new(b);
    let n = r.u32().filter(|n| *n <= MOST)?;
    let tapes = (0..n).map(|_| r.opt(|r| r.vec(1 << 16))).collect::<Option<_>>()?;
    let proof = match r.u8()? {
        0 => VoidProof::None,
        1 => {
            let n = r.u32().filter(|n| *n <= MOST)?;
            VoidProof::KeySet((0..n).map(|_| Some(Release { member: r.u32()? as usize, bytes: r.vec(1 << 16)? })).collect::<Option<_>>()?)
        }
        // No longer than the keys it stands for, which are under a megabyte at the most seats there are.
        2 => VoidProof::Succinct(Box::new(SuccinctBlockProof::decode(r.slice(1 << 20)?)?)),
        _ => return None,
    };
    r.is_empty().then_some(SlotPart { tapes, proof })
}

// --- What a member gives ---

/// A member's answer to a lock: the seeds of the batch's tickets and the keys of its seats, as they go by the wire, and its signature of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Given {
    pub member: u32,
    /// `wire::encode_ticket_release`.
    pub release: Option<Vec<u8>>,
    /// [`encode_slot_keys`].
    pub slot_keys: Option<Vec<u8>>,
    /// What it gives of the batch's sum of orders and of its envelopes, which the lock opens: [`encode_opens`]. Its signature is of the batch's root, so a share that it gave for one batch is its share
    /// of no other.
    pub opens: Option<Vec<u8>>,
    pub signature: [u8; 64],
}

/// A member's share of a locked batch's sum (`FlowBatchShare::to_bytes`) and its keys of the tickets of the batch's envelopes (`tickets::encode_releases`), as it signs them. `None` when it gives neither.
pub fn encode_opens(share: Option<&[u8]>, tickets: Option<&[u8]>) -> Option<Vec<u8>> {
    if share.is_none() && tickets.is_none() {
        return None;
    }
    let mut w = BinWriter::new();
    for part in [share, tickets] {
        match part {
            None => w.u8(0),
            Some(x) => {
                w.u8(1);
                w.bytes(x);
            }
        }
    }
    Some(w.finish())
}

impl Given {
    /// What the member signs with its key in the roster: the batch, and all that it gives for it.
    pub fn message(b: &BlindBatch, member: u32, release: Option<&[u8]>, slot_keys: Option<&[u8]>, opens: Option<&[u8]>) -> Digest {
        let part = |x: Option<&[u8]>| x.map_or(vec![0], |x| [&[1][..], &(x.len() as u64).to_le_bytes(), x].concat());
        let (lane, root) = (b.lane.bytes(), b.root());
        let (member, release, slot_keys, opens) = (member.to_le_bytes(), part(release), part(slot_keys), opens.map(|x| part(Some(x))));
        let mut all: Vec<&[u8]> = vec![&lane[..], &root[..], &member[..], &release[..], &slot_keys[..]];
        // An answer that opens nothing of a sum or an envelope is signed as it was before there were such answers.
        all.extend(opens.as_deref());
        dsig_field::keccak::digest50_framed(b"solana-squared.release/v1", &all)
    }

    /// The member's answer for the locked batch `b`, signed.
    pub fn sign(key: &SigningKey, b: &BlindBatch, member: u32, release: Option<Vec<u8>>, slot_keys: Option<Vec<u8>>, opens: Option<Vec<u8>>) -> Self {
        #[cfg(feature = "liars")]
        let [release, slot_keys, opens] = [release, slot_keys, opens].map(|g| crate::liar::bent(crate::liar::of_this_process(), g));
        let signature = key.sign(&Self::message(b, member, release.as_deref(), slot_keys.as_deref(), opens.as_deref())).to_bytes();
        Given { member, release, slot_keys, opens, signature }
    }

    /// Whether the member of `roster` signed this for `b`.
    pub fn signed(&self, roster: &[[u8; 32]], b: &BlindBatch) -> bool {
        let m = Self::message(b, self.member, self.release.as_deref(), self.slot_keys.as_deref(), self.opens.as_deref());
        roster.get(self.member as usize).is_some_and(|k| signed_by(k, &m, &self.signature))
    }

    /// What it gives for the locked batch `b`, where all of it is what the lock asks of the member: its seeds of the batch's tickets, and of
    /// each of its seats that it names the key. Every seed and key is judged, however many the batch still needs.
    pub fn judge(&self, com: &Committee, slots: Option<&SlotKeys>, b: &BlindBatch) -> Result<(Option<pqtr_sched::TicketRelease>, Vec<SlotKey>), String> {
        let release = self.release.as_ref().map(|r| decode_ticket_release(r).filter(|r| r.member == self.member && com.release_ok(b, r)).ok_or("not the release the lock asks for"));
        let keys = match (&self.slot_keys, slots) {
            (None, _) => vec![],
            (Some(_), None) => return Err("this network takes no orders under slot encryption".into()),
            (Some(k), Some(s)) => {
                let all = decode_slot_keys(k).ok_or("not keys of slot encryption")?;
                let own = |k: &SlotKey| s.seating.holder(k.1.member as u32) == Some(self.member) && s.release_ok(b, k);
                if !all.iter().all(own) {
                    return Err("not the keys the lock asks for".into());
                }
                all
            }
        };
        Ok((release.transpose()?, keys))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u32(self.member);
        w.opt(self.release.as_ref(), |w, r| w.bytes(r));
        w.opt(self.slot_keys.as_ref(), |w, k| w.bytes(k));
        w.fixed(&self.signature);
        // After the rest, so that an answer without it reads as it did.
        if let Some(o) = &self.opens {
            w.bytes(o);
        }
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let mut of = Given { member: r.u32()?, release: r.opt(|r| r.vec(1 << 20))?, slot_keys: r.opt(|r| r.vec(1 << 22))?, opens: None, signature: r.fixed()? };
        if !r.is_empty() {
            of.opens = Some(r.vec(1 << 24)?);
        }
        r.is_empty().then_some(of)
    }
}

// --- Senders ---

/// What a wallet seals with: the manifest's roots, and no key of a member.
pub struct SlotSender {
    setup: Setup,
    sealers: Sealers,
    roster: Handoff,
}

/// The account that pays for an order, as the ledger has it when the order's batch runs.
#[derive(Clone, Copy, Debug)]
pub struct Payer<'k> {
    pub key: &'k SigningKey,
    /// Its address in the ledger ([`crate::book::account_of`]).
    pub account: Root,
    pub commitment: Root,
    pub nonce: u64,
    pub slot: u64,
}

/// What an order asks for beside what it holds.
#[derive(Clone, Copy, Debug)]
pub struct Asks {
    pub bits: u64,
    pub tip: u64,
    pub prices: Prices,
}

impl SlotSender {
    pub fn new(m: &NetworkManifest) -> Result<Self, String> {
        let sealers = m.slot_keys.as_ref().ok_or("this network takes no orders under slot encryption")?.sealers()?;
        let setup = Setup::new(sealers.seed, sealers.roots.len()).map_err(|e| format!("{e:?}"))?;
        Ok(SlotSender { setup, sealers, roster: m.handoff()? })
    }

    /// The ciphertext of an order of `payer` that holds `plaintext`, for the batch that `columns` (the answer to `GetSlotColumns`) is of.
    pub fn seal(&self, columns: &Value, payer: &[u8; 32], plaintext: &[u8]) -> Result<(Lane, u32, Vec<u8>), String> {
        let text = |v: &Value, k: &str| v[k].as_str().map(str::to_string).ok_or_else(|| format!("{k} in the columns"));
        let raw = decode_hex_exact::<49>("lane_hex", &text(columns, "lane_hex")?)?;
        let lane = crate::wire::read_lane(&mut BinReader::new(&raw)).ok_or("a lane")?;
        if (lane.instance, lane.epoch) != (self.roster.instance, self.roster.epoch) {
            return Err("keys of another instance or epoch".into());
        }
        let anchor = decode_hex_exact::<50>("anchor_hex", &text(columns, "anchor_hex")?)?;
        let pair = columns["pair"].as_u64().and_then(|p| u32::try_from(p).ok()).ok_or("a pair")?;
        let one = |c: &Value| {
            let path = crate::book::unhex("a path", &text(c, "path_hex")?)?;
            if path.len() % 32 != 0 { return Err("a partial slot path".to_string()); }
            let member = c["member"].as_u64().ok_or("a member")? as usize;
            Ok(SilentColumn { member, u_bytes: crate::book::unhex("a key", &text(c, "key_hex")?)?, path: path.as_chunks::<32>().0.to_vec() })
        };
        let list = columns["columns"].as_array().ok_or("columns")?.iter().map(one).collect::<Result<Vec<_>, String>>()?;
        let ticket = slot_ticket(&lane, &anchor, payer);
        let tape = crate::cli::fresh_secret()?;
        let at = Place { lane: &lane.bytes(), seq: lane.seq, anchor: &anchor, pair: offset(pair), ticket, payer };
        let later;
        let sealers = if window(pair) == 0 {
            &self.sealers
        } else {
            let of = &columns["sealers"];
            let roots = of["roots"].as_array().ok_or("missing slot roots")?.iter()
                .map(|r| decode_hex_exact("slot root", r.as_str().ok_or("a slot root")?)).collect::<Result<Vec<_>, String>>()?;
            later = Sealers { seed: self.sealers.seed, roots, threshold: self.sealers.threshold };
            let bytes = crate::book::unhex("slot window certificate", &text(of, "certificate")?)?;
            let mut r = BinReader::new(&bytes);
            let cert = crate::core::unpacked(&mut r).filter(|_| r.is_empty()).ok_or("invalid slot window certificate")?;
            let word = windows::word(&self.roster, &self.sealers, window(pair), &later);
            if later.roots.len() != self.sealers.roots.len() || !panzk_zkvm::solana_squared::operator::certified(&self.roster, &word, &cert) {
                return Err("uncertified slot window".into());
            }
            &later
        };
        let ct = seal(&self.setup, sealers, EPOCH_SLOTS, &at, &list, plaintext, &tape);
        Ok((lane, ticket, ct.map_err(|e| format!("the members' keys: {e:?}"))?))
    }

    /// The whole order, with both its fees and the payer's signatures.
    pub fn order(&self, inst: &Root, by: &Payer<'_>, asks: &Asks, (lane, ticket, ciphertext): (Lane, u32, Vec<u8>)) -> Result<SealedOrder, String> {
        let payer = by.key.verifying_key().to_bytes();
        let key_set = self.setup.key_set_len(self.sealers.threshold as usize) as u64;
        let fees = slot_fees(&asks.prices, key_set, ciphertext.len(), asks.bits, asks.tip).ok_or("an amount")?;
        let [fee, void] = fees.map(|n| blind_fee_message(inst, by.account, &payer, &by.commitment, by.nonce, by.slot, &ciphertext, n));
        let sign = |m: &[u8]| by.key.sign(m).to_bytes();
        let (fee_signature, void_signature) = (sign(&fee), sign(&void));
        let mut o = SealedOrder { ticket, payer, ciphertext, bits: asks.bits, tip: asks.tip, fee, fee_signature, void: Some((void, void_signature)), signature: [0; 64] };
        o.signature = sign(&o.digest(&lane));
        Ok(o)
    }
}

/// What an order under slot encryption pays when it opens, and when it does not: then the batch's key set of `key_set` bytes too.
pub fn slot_fees(prices: &Prices, key_set: u64, ciphertext: usize, bits: u64, tip: u64) -> Option<[u64; 2]> {
    sealed_fees(prices, key_set, ciphertext, bits, tip).filter(|f| f[1] < panzk_zkvm::solana_squared::step::LIMIT)
}

#[cfg(test)]
mod tests {
    use super::{Given, Seating, encode_opens};
    use ed25519_dalek::SigningKey;
    use panzk_zkvm::solana_squared::blind_seq::{BlindBatch, Lane};

    /// What a member gives is its own by its signature, for the batch it names and with every byte of it.
    #[test]
    fn a_member_signs_what_it_gives_for_one_batch() {
        let keys: Vec<SigningKey> = (1..4u8).map(|n| SigningKey::from_bytes(&[n; 32])).collect();
        let roster: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let batch = |round| BlindBatch::new(Lane { instance: [9; 32], epoch: 0, seq: 4, round }, [3; 50], 0, vec![], vec![], [4; 50]).unwrap().0;
        let (b, other) = (batch(0), batch(1));
        let g = Given::sign(&keys[1], &b, 1, Some(vec![7; 90]), Some(vec![8; 700]), None);
        assert!(g.signed(&roster, &b) && !g.signed(&roster, &other));
        assert_eq!(Given::from_bytes(&g.to_bytes()), Some(g.clone()));
        // What it gives of a locked batch's sum and envelopes is under the same signature: of this batch, and of these bytes.
        let opens = encode_opens(Some(&[5; 40]), Some(&[6; 30]));
        let o = Given::sign(&keys[1], &b, 1, g.release.clone(), g.slot_keys.clone(), opens.clone());
        assert!(opens.is_some() && encode_opens(None, None).is_none() && encode_opens(Some(&[5; 40]), None) != encode_opens(None, Some(&[5; 40])));
        assert!(o.signed(&roster, &b) && !o.signed(&roster, &other) && o.signature != g.signature);
        assert_eq!(Given::from_bytes(&o.to_bytes()), Some(o.clone()));
        assert!(!Given { opens: None, ..o.clone() }.signed(&roster, &b) && !Given { opens: encode_opens(Some(&[5; 40]), None), ..o.clone() }.signed(&roster, &b) && !Given { opens, ..g.clone() }.signed(&roster, &b));
        for bent in [Given { member: 2, ..g.clone() }, Given { release: None, ..g.clone() }, Given { slot_keys: Some(vec![8; 701]), ..g.clone() }, Given { release: g.slot_keys.clone(), slot_keys: g.release.clone(), ..g.clone() }] {
            assert!(!bent.signed(&roster, &b));
        }
        assert!(!Given { member: 9, ..g }.signed(&roster, &b));
    }

    /// Every quorum opens and no third does, for stakes drawn at random, by trying all sets of members.
    #[test]
    fn seats_open_for_a_quorum_and_for_no_third() {
        let mut x = 5u64;
        let mut draw = |n: u64| {
            x = x.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
            (x >> 33) % n
        };
        let (mut made, mut refused) = (0, 0);
        for _ in 0..400 {
            let stakes: Vec<u64> = (0..2 + draw(6)).map(|_| 1 + draw(1_000)).collect();
            let total: u64 = stakes.iter().sum();
            let Some(s) = Seating::by_stake(1 + draw(40) as u32, &stakes) else {
                refused += 1;
                continue;
            };
            made += 1;
            // The stakes move, and some leave the roster: `opens` and `shut` say what all sets say.
            let later: Vec<u64> = stakes.iter().map(|n| if draw(3) == 0 { draw(1_500) } else { *n }).collect();
            for (stakes, total) in [(&stakes, total), (&later, later.iter().sum::<u64>() + draw(300))] {
                let (mut opens, mut shut) = (true, true);
                for set in 0u32..1 << stakes.len() {
                    let of = |l: &mut dyn Iterator<Item = u64>| l.enumerate().filter(|i| set >> i.0 & 1 == 1).map(|i| i.1).sum::<u64>();
                    let (stake, seats) = (of(&mut stakes.iter().copied()), of(&mut s.seats.iter().map(|n| u64::from(*n))));
                    opens &= !(3 * stake > 2 * total) || seats >= s.threshold.into();
                    shut &= !(3 * stake <= total) || seats < s.threshold.into();
                }
                assert_eq!((s.opens(stakes, total), s.shut(stakes, total)), (opens, shut), "{s:?} {stakes:?} of {total}");
            }
            assert!(s.opens(&stakes, total) && s.shut(&stakes, total));
        }
        assert!(made > 100 && refused > 10, "{made} {refused}");
    }

    #[test]
    fn a_seat_has_one_holder() {
        let s = Seating::by_stake(20, &[400, 250, 200, 100, 50]).unwrap();
        assert_eq!((&s.seats[..], s.threshold), (&[8, 5, 4, 2, 1][..], 14));
        assert_eq!((0..20).map(|i| s.holder(i).unwrap()).collect::<Vec<_>>(), [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4]);
        assert_eq!((s.of(3), s.holder(20)), (17..19, None));
    }
}

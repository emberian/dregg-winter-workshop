// SPDX-License-Identifier: AGPL-3.0-or-later
//! The committee's keys of slot encryption ([`slot_encrypt`](panzk_zkvm::solana_squared::slot_encrypt)), and orders under them.
//!
//! Such an order asks nobody for anything first. Its sender needs what `Status` says of the next batch (`slot_orders`: the round, the root of
//! the batch before, the pair) and the members' keys for that batch, which `GetSlotColumns` gives with the paths that tie each to its member's
//! root in the manifest ([`SlotSender`]). The order is 2.6 kB. A payer has one a round.
//!
//! The members' registrations are 5.4 MB each and in files beside the manifest, `slot-keys/member-<i>.reg`. The manifest has the hash of each, and
//! a node checks the hash and the proof in it before it uses one.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use dsig_solana_wire::bridge_vault::Handoff;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::blind_seq::{BlindBatch, Lane, Payload, SealedOrder, slot_ticket};
use panzk_zkvm::solana_squared::economics::Prices;
use panzk_zkvm::solana_squared::slot_encrypt::blind::{SlotBlindCommittee, SlotOpening, batch_id, seal_by_columns};
use panzk_zkvm::solana_squared::slot_encrypt::{EPOCH_SLOTS, Entry, Epoch, Hash, KeyPart, Mode, Registration, Release, Secret, Setup, SilentColumn};
use panzk_zkvm::solana_squared::step::Root;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{Unsealed, blind_fee, blind_fee_message};
use crate::config::{NetworkManifest, decode_hex_exact};
use crate::wire::{BinReader, BinWriter};

/// A member's keys in the manifest.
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
    pub seed_hex: String,
    pub members: Vec<SlotMember>,
}

/// How many members' keys open an order: all but the corrupt ones. Every honest member releases for a locked batch, so they come; and the more it
/// takes, the more keys of another batch leave an order shut ([`SlotBlindCommittee::seals_twins`]).
pub fn threshold(r: &Handoff) -> usize {
    (r.committee_size - r.fault_bound) as usize
}

/// The mode with the shortest ciphertext that a committee's threshold allows: the packed one takes 16 members.
pub fn mode(r: &Handoff) -> Mode {
    if threshold(r) >= 16 { Mode::Ramp } else { Mode::Rom48 }
}

pub fn epoch(r: &Handoff) -> Epoch {
    Epoch { number: r.epoch, first_slot: 0, slots: EPOCH_SLOTS }
}

/// The seed of a member's keys of slot encryption, from the one secret of its votes and tickets.
fn member_seed(r: &Handoff, member: u32, secret: &[u8; 32]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("solana-squared-node slot encryption keys v1");
    h.update(secret).update(&r.instance).update(&r.epoch.to_le_bytes()).update(&member.to_le_bytes());
    h.finalize().into()
}

fn file(dir: &Path, member: usize) -> PathBuf {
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

/// Make the members' keys and their registrations in `dir`, from the secrets of the roster's members in its order.
pub fn keygen(roster: &Handoff, secrets: &[[u8; 32]], seed: Hash, dir: &Path) -> Result<SlotKeysConfig, String> {
    let setup = Arc::new(Setup::new(seed, secrets.len()).map_err(|e| format!("slot encryption: {e:?}"))?);
    let epoch = epoch(roster);
    let made: Vec<Registration> = std::thread::scope(|s| {
        let (setup, epoch) = (&setup, &epoch);
        let one = |(i, x): (usize, &[u8; 32])| {
            let seed = member_seed(roster, i as u32, x);
            s.spawn(move || setup.register_seeded(epoch, i, seed).map(|r| r.0).map_err(|e| format!("member {i}'s keys: {e:?}")))
        };
        let work: Vec<_> = secrets.iter().enumerate().map(one).collect();
        work.into_iter().map(|w| w.join().map_err(|_| "a member's keys".to_string())?).collect::<Result<_, String>>()
    })?;
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut hashes = vec![];
    for (i, r) in made.iter().enumerate() {
        let b = to_file(r);
        std::fs::write(file(dir, i), &b).map_err(|e| format!("{}: {e}", file(dir, i).display()))?;
        hashes.push(blake3::hash(&b).to_hex().to_string());
    }
    let com = admit(&setup, roster, &made)?;
    let members = hashes.into_iter().zip(com.roots()).map(|(blake3_hex, r)| SlotMember { blake3_hex, root_hex: hex::encode(r) }).collect();
    Ok(SlotKeysConfig { seed_hex: hex::encode(seed), members })
}

/// Check the members' registrations, each on a thread of its own.
fn admit(setup: &Arc<Setup>, roster: &Handoff, all: &[Registration]) -> Result<SlotBlindCommittee, String> {
    let epoch = epoch(roster);
    let admitted = std::thread::scope(|s| {
        let work: Vec<_> = all.iter().enumerate().map(|(i, r)| s.spawn(move || setup.admit(&epoch, i, r))).collect();
        work.into_iter().map(|w| w.join().map_err(|_| "a registration".to_string())?.map_err(|e| format!("a registration of slot encryption: {e:?}"))).collect::<Result<_, _>>()
    })?;
    SlotBlindCommittee::from_admitted(setup.clone(), threshold(roster), mode(roster), admitted).map_err(|e| format!("slot encryption: {e:?}"))
}

/// The committee's keys as the manifest has them, from the files in `dir`. The nodes of one process share them.
pub fn load(m: &NetworkManifest, dir: &Path) -> Result<Option<Arc<SlotKeys>>, String> {
    static LOADED: Mutex<BTreeMap<[u8; 32], Arc<SlotKeys>>> = Mutex::new(BTreeMap::new());
    let Some(c) = &m.slot_keys else { return Ok(None) };
    let roster = m.handoff()?;
    let id = *blake3::hash(&[&serde_json::to_vec(c).map_err(|e| e.to_string())?[..], &roster.to_bytes()].concat()).as_bytes();
    let mut loaded = LOADED.lock().map_err(|e| e.to_string())?;
    if let Some(k) = loaded.get(&id) {
        return Ok(Some(k.clone()));
    }
    if c.members.len() != roster.committee_size as usize {
        return Err("slot_keys: a registration of each member".into());
    }
    let mut all = vec![];
    for (i, s) in c.members.iter().enumerate() {
        let (path, want) = (file(dir, i), decode_hex_exact::<32>("slot_keys.blake3_hex", &s.blake3_hex)?);
        let b = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if *blake3::hash(&b).as_bytes() != want {
            return Err(format!("{} is not the file the manifest names", path.display()));
        }
        all.push(from_file(&b).ok_or_else(|| format!("{} does not read", path.display()))?);
    }
    let setup = Arc::new(Setup::new(decode_hex_exact("slot_keys.seed_hex", &c.seed_hex)?, all.len()).map_err(|e| format!("slot encryption: {e:?}"))?);
    let of = Arc::new(SlotKeys { com: admit(&setup, &roster, &all)?, setup, roster });
    loaded.insert(id, of.clone());
    Ok(Some(of))
}

pub struct SlotKeys {
    pub com: SlotBlindCommittee,
    setup: Arc<Setup>,
    roster: Handoff,
}

/// The pair of a member's key and the key.
pub type SlotKey = (u32, Release);

impl SlotKeys {
    /// Bytes of a batch's key set, which an order that does not open pays for.
    pub fn key_set(&self) -> usize {
        self.setup.key_set_len(threshold(&self.roster))
    }

    /// Whether what the honest members release for the batch they lock is too little, with the corrupt members' keys, to open what was sealed to
    /// another. It is from 85 members on.
    pub fn seals_twins(&self) -> bool {
        self.com.seals_twins(self.roster.fault_bound as usize)
    }

    /// The secrets of `member`, without those before `pair`.
    pub fn secrets(&self, member: u32, secret: &[u8; 32]) -> Result<Vec<Option<Secret>>, String> {
        let all = self.setup.secrets(&epoch(&self.roster), member as usize, member_seed(&self.roster, member, secret));
        Ok(all.map_err(|e| format!("slot encryption: {e:?}"))?.into_iter().map(Some).collect())
    }

    pub fn release_ok(&self, b: &BlindBatch, k: &SlotKey) -> bool {
        k.0 == b.pair && self.com.release_ok(&b.lane, &b.prev, b.pair, &k.1)
    }

    /// The key part of a locked batch, once enough members' keys are there.
    pub fn part(&self, b: &BlindBatch, keys: &[Release]) -> Result<Option<KeyPart>, String> {
        let orders: Vec<&SealedOrder> = b.slotted().collect();
        if orders.is_empty() || keys.len() < self.com.threshold() {
            return Ok(None);
        }
        self.com.key_part(&b.lane, &b.prev, b.pair, &orders, keys).map(Some).map_err(|e| format!("{e:?}"))
    }

    /// What the orders under slot encryption of a locked batch hold, by its key part.
    pub fn read(&self, b: &BlindBatch, part: &KeyPart) -> Result<Vec<Unsealed>, String> {
        let orders: Vec<&SealedOrder> = b.slotted().collect();
        let read = self.com.read(&b.lane, &b.prev, b.pair, &orders, part).map_err(|e| format!("not the orders' key part: {e:?}"))?;
        let one = |(o, r): (&&SealedOrder, SlotOpening)| Unsealed {
            order: (*o).clone(),
            void: r == SlotOpening::Void,
            holds: if let SlotOpening::Order(p) = r { Payload::from_bytes(&p) } else { None },
        };
        Ok(orders.iter().zip(read).map(one).collect())
    }

    /// The members' keys for one batch, for a [`SlotSender`].
    pub fn columns(&self, lane: &Lane, prev: &Digest, pair: u32) -> Result<Value, String> {
        let c = self.com.columns(lane, prev, pair).map_err(|e| format!("{e:?}"))?;
        let one = |c: &SilentColumn| json!({ "member": c.member, "key_hex": hex::encode(&c.u_bytes), "path_hex": hex::encode(c.path.as_flattened()) });
        Ok(json!({ "lane_hex": hex::encode(lane.bytes()), "anchor_hex": hex::encode(prev), "pair": pair, "columns": c.iter().map(one).collect::<Vec<_>>() }))
    }
}

/// Every order of a locked batch opened, in its order: those by ticket, which come first, and then those under slot encryption.
pub fn unsealed(b: &BlindBatch, ticketed: Vec<Option<Payload>>, slotted: Vec<Unsealed>) -> Vec<Unsealed> {
    b.ticketed().cloned().zip(ticketed).map(|(order, holds)| Unsealed { order, holds, void: false }).chain(slotted).collect()
}

/// A member's key for the batch, by the wire.
pub fn encode_slot_key(k: &SlotKey) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(k.0);
    w.u32(k.1.member as u32);
    w.bytes(&k.1.bytes);
    w.finish()
}

pub fn decode_slot_key(b: &[u8]) -> Option<SlotKey> {
    let mut r = BinReader::new(b);
    let k = (r.u32()?, Release { member: r.u32()? as usize, bytes: r.vec(1 << 16)? });
    r.is_empty().then_some(k)
}

/// The key a member releases for the locked batch `b`.
pub fn release(secrets: &mut [Option<Secret>], b: &BlindBatch) -> Option<SlotKey> {
    b.slotted().next()?;
    let s = secrets.get_mut(b.pair as usize)?.take()?;
    Some((b.pair, s.release(&batch_id(&b.lane, &b.prev))))
}

pub fn encode_key_part(p: &KeyPart) -> Vec<u8> {
    let mut w = BinWriter::new();
    w.u32(p.entries.len() as u32);
    for e in &p.entries {
        w.u32(e.ticket());
        w.opt(if let Entry::Opened { tape, .. } = e { Some(tape) } else { None }, |w, t| w.bytes(t));
    }
    w.opt(p.keys.as_ref(), |w, k| {
        w.u32(k.len() as u32);
        for r in k {
            w.u32(r.member as u32);
            w.bytes(&r.bytes);
        }
    });
    w.finish()
}

pub fn decode_key_part(b: &[u8]) -> Option<KeyPart> {
    const MOST: u32 = 4_096;
    let mut r = BinReader::new(b);
    let n = r.u32().filter(|n| *n <= MOST)?;
    let entries = (0..n)
        .map(|_| {
            let ticket = r.u32()?;
            Some(r.opt(|r| r.vec(1 << 16))?.map_or(Entry::Void { ticket }, |tape| Entry::Opened { ticket, tape }))
        })
        .collect::<Option<_>>()?;
    let keys = r.opt(|r| {
        let n = r.u32().filter(|n| *n <= MOST)?;
        (0..n).map(|_| Some(Release { member: r.u32()? as usize, bytes: r.vec(1 << 16)? })).collect::<Option<Vec<_>>>()
    })?;
    r.is_empty().then_some(KeyPart { entries, keys })
}

// --- Senders ---

/// What a wallet seals with: the manifest's roots, and no key of a member.
pub struct SlotSender {
    setup: Setup,
    roots: Vec<Hash>,
    roster: Handoff,
}

/// The account that pays for an order, as the ledger has it when the order's batch runs.
#[derive(Clone, Copy, Debug)]
pub struct Payer<'k> {
    pub key: &'k SigningKey,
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
        let c = m.slot_keys.as_ref().ok_or("this network takes no orders under slot encryption")?;
        let roots = c.members.iter().map(|m| decode_hex_exact("slot_keys.root_hex", &m.root_hex)).collect::<Result<Vec<_>, _>>()?;
        let setup = Setup::new(decode_hex_exact("slot_keys.seed_hex", &c.seed_hex)?, roots.len()).map_err(|e| format!("{e:?}"))?;
        Ok(SlotSender { setup, roots, roster: m.handoff()? })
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
            let member = c["member"].as_u64().ok_or("a member")? as usize;
            Ok(SilentColumn { member, u_bytes: crate::book::unhex("a key", &text(c, "key_hex")?)?, path: path.as_chunks::<32>().0.to_vec() })
        };
        let list = columns["columns"].as_array().ok_or("columns")?.iter().map(one).collect::<Result<Vec<_>, String>>()?;
        let ticket = slot_ticket(&lane, &anchor, payer);
        let how = (threshold(&self.roster), mode(&self.roster));
        let ct = seal_by_columns(&self.setup, &self.roots, EPOCH_SLOTS, how, &lane, &anchor, pair, &list, ticket, payer, plaintext);
        Ok((lane, ticket, ct.map_err(|e| format!("the members' keys: {e:?}"))?))
    }

    /// The whole order, with both its fees and the payer's signatures.
    pub fn order(&self, inst: &Root, by: &Payer<'_>, asks: &Asks, (lane, ticket, ciphertext): (Lane, u32, Vec<u8>)) -> Result<SealedOrder, String> {
        let payer = by.key.verifying_key().to_bytes();
        let key_set = self.setup.key_set_len(threshold(&self.roster)) as u64;
        let fees = slot_fees(&asks.prices, key_set, ciphertext.len(), asks.bits, asks.tip).ok_or("an amount")?;
        let [fee, void] = fees.map(|n| blind_fee_message(inst, &payer, &by.commitment, by.nonce, by.slot, &ciphertext, n));
        let sign = |m: &[u8]| by.key.sign(m).to_bytes();
        let (fee_signature, void_signature) = (sign(&fee), sign(&void));
        let mut o = SealedOrder { ticket, payer, ciphertext, bits: asks.bits, tip: asks.tip, fee, fee_signature, void: Some((void, void_signature)), signature: [0; 64] };
        o.signature = sign(&o.digest(&lane));
        Ok(o)
    }
}

/// What an order under slot encryption pays when it opens, and when it does not: then the batch's key set of `key_set` bytes too.
pub fn slot_fees(prices: &Prices, key_set: u64, ciphertext: usize, bits: u64, tip: u64) -> Option<[u64; 2]> {
    let fee = blind_fee(prices, ciphertext, bits, tip)?;
    let void = fee.checked_add(key_set.checked_mul(prices.byte)?)?;
    (void < panzk_zkvm::solana_squared::step::LIMIT).then_some([fee, void])
}

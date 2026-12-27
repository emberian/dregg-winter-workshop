// SPDX-License-Identifier: AGPL-3.0-or-later
//! The public history of the account of private notes, and how a note leaves a frozen vault by it.
//!
//! The settled state has one digest for the whole of that account. To spend a note one has to know what the digest is of: every note's commitment, every nullifier with the epoch it was spent in, and
//! the roots that the account keeps, the reserve and the still unclaimed orders. Spends and commitments only grow. Every reply replaces the other lists in full. [`History::account`] makes the account and compares its commitment
//! with the ledger's. The payments by which an owner finds a note are kept beside it. They are in no digest; one that is missing or changed finds nothing, and the note's owner can ask another server.
//!
//! The network's light client serves it (`GET /light/notes`), and so does whoever follows the network ([`crate::follow`]), which keeps the history of the last batches ([`Kept`]): the vault ends in the
//! state of one of them. So an owner needs their recovery code, a follower and Solana, and nobody of the network (Lean `PanZk.Zkvm.ShieldedFrozenExit`).

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::sync::Arc;
use panzk_zkvm::solana_squared::flow_keeper::FlowClear;
use std::io::{self, Write};

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::shielded_amm::{NoteRecord, Owned, Shielded, note_asset, scope};
use panzk_zkvm::solana_squared::step::Root;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{NoteLog, PoolEnv};
use crate::wire::{BinReader, ShieldedRecordWire};

type Hash = [u8; 32];

/// The batches of which a follower can still make the account.
const LAST: usize = 64;

// Only the low bits are needed for at most 256 anchors. Old checkpoints
// have no flag. Keep writing exactly those bytes for empty flow state.
const HAS_FLOW: u32 = 1 << 31;

/// The two reserve amounts, then the same sorted (escrow, clearing) pairs
/// as the account and the frozen path. A snapshot never contains a cap.
fn flow_bytes(s: &Shielded) -> Vec<u8> {
    encode_flow(s.reserve(), s.pending())
}

fn encode_flow(reserve: [u64; 2], pending: &BTreeMap<Hash, FlowClear>) -> Vec<u8> {
    if pending.is_empty() && reserve == [0; 2] {
        return Vec::new();
    }
    let mut b = reserve.map(u64::to_le_bytes).as_flattened().to_vec();
    for (cm, clear) in pending {
        b.extend(cm);
        b.extend(clear.to_bytes());
    }
    b
}

fn flow_state(b: &[u8]) -> Option<([u64; 2], BTreeMap<Hash, FlowClear>)> {
    let mut pending = BTreeMap::new();
    if b.is_empty() {
        return Some(([0; 2], pending));
    }
    let mut r = BinReader::new(b);
    let reserve = [r.u64()?, r.u64()?];
    // Zero is the padding slot. View::add_pending refuses it.
    let mut last = [0; 32];
    while !r.is_empty() {
        let cm = r.fixed::<32>()?;
        if cm <= last {
            return None;
        }
        pending.insert(cm, FlowClear::from_bytes(&r.fixed()?)?);
        last = cm;
    }
    (reserve != [0; 2] || !pending.is_empty()).then_some((reserve, pending))
}

/// The account after the first `seq` batches: how much of the lists it has, and what does not only grow.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Point {
    seq: u64,
    leaves: usize,
    spent: usize,
    epoch: u64,
    anchors: Vec<Hash>,
    flow: Arc<[u8]>,
}

/// What a server answers: the account after `seq` batches, without that much of the beginning of each list as the asker said it has.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Told {
    pub seq: u64,
    pub epoch: u64,
    pub anchors: Vec<String>,
    pub leaves: Vec<String>,
    /// Each with the epoch it was spent in.
    pub spent: Vec<(String, u64)>,
    pub records: Vec<ShieldedRecordWire>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub(crate) flow: String,
}

/// The whole of it after one batch.
#[derive(Clone, Debug, Default)]
pub struct History {
    pub seq: u64,
    flow: Arc<[u8]>,
    epoch: u64,
    anchors: Vec<Hash>,
    leaves: Vec<Hash>,
    spent: Vec<(Hash, u64)>,
    records: Vec<ShieldedRecordWire>,
}

fn hash(s: &str) -> Result<Hash, String> {
    crate::config::decode_hex_exact("the notes' history", s)
}

fn hashes(l: &[String]) -> Result<Vec<Hash>, String> {
    l.iter().map(|s| hash(s)).collect()
}

impl Told {
    /// Of the account `s` after `seq` batches, without the first `had` of its notes, nullifiers and payments.
    pub fn of<'a>(seq: u64, s: &Shielded, leaves: &NoteLog<Hash>, spent: &NoteLog<(Hash, u64)>, records: impl Iterator<Item = &'a ShieldedRecordWire>, had: [usize; 3]) -> Self {
        Told {
            seq,
            epoch: s.nullifiers().epoch(),
            anchors: s.anchors().iter().map(hex::encode).collect(),
            leaves: leaves.iter().skip(had[0]).map(hex::encode).collect(),
            spent: spent.iter().skip(had[1]).map(|(n, e)| (hex::encode(n), *e)).collect(),
            records: records.skip(had[2]).cloned().collect(),
            flow: String::new(),
        }
    }

    /// Light clients need this on every reply, even with no new notes.
    /// Coded recovery writes both fields separately after the old JSON.
    pub(crate) fn with_flow(mut self, s: &Shielded) -> Self {
        self.flow = hex::encode(flow_bytes(s));
        self
    }

    /// The same with the reserve and the pending table, which a coded batch carries beside its history.
    pub(crate) fn with_coded_flow(mut self, reserve: [u64; 2], pending: &BTreeMap<Hash, FlowClear>) -> Self {
        self.flow = hex::encode(encode_flow(reserve, pending));
        self
    }

    /// Of an account in which nothing has happened, after `seq` batches.
    pub(crate) fn first(seq: u64, s: &Shielded) -> Self {
        Told { seq, epoch: s.nullifiers().epoch(), anchors: s.anchors().iter().map(hex::encode).collect(), leaves: vec![], spent: vec![], records: vec![], flow: String::new() }.with_flow(s)
    }

    /// This and then `next`, which begins where it ends.
    pub(crate) fn then(&mut self, mut next: Told) {
        self.leaves.append(&mut next.leaves);
        self.spent.append(&mut next.spent);
        self.records.append(&mut next.records);
        (self.seq, self.epoch, self.anchors, self.flow) = (next.seq, next.epoch, next.anchors, next.flow);
    }

    pub fn json(&self) -> Value {
        json!(self)
    }
}

impl History {
    /// All of it, from a server that was asked for everything.
    pub fn of(t: &Told) -> Result<Self, String> {
        let mut h = History::default();
        h.go_on(t)?;
        Ok(h)
    }

    /// Coded batches carry the reserve and pending table after the
    /// history JSON. Keep them when returning that history to the owner.
    pub(crate) fn from_coded(t: &Told, reserve: [u64; 2], pending: &BTreeMap<Hash, FlowClear>) -> Result<Self, String> {
        if !t.flow.is_empty() {
            return Err("duplicate flow state in coded recovery".into());
        }
        let mut h = Self::of(t)?;
        h.flow = encode_flow(reserve, pending).into();
        Ok(h)
    }

    fn go_on(&mut self, t: &Told) -> Result<(), String> {
        let spent = t.spent.iter().map(|(n, e)| Ok((hash(n)?, *e))).collect::<Result<Vec<_>, String>>()?;
        self.flow = hex::decode(&t.flow).map_err(|_| "invalid flow history")?.into();
        (self.seq, self.epoch, self.anchors) = (t.seq, t.epoch, hashes(&t.anchors)?);
        self.leaves.extend(hashes(&t.leaves)?);
        self.spent.extend(spent);
        self.records.extend(t.records.iter().cloned());
        Ok(())
    }

    /// The account that this is the history of, in the ledger of instance `inst`. An error where that has another commitment than `commitment`, the ledger's.
    pub fn account(&self, pool: &PoolEnv, inst: Root, commitment: &Root) -> Result<Shielded, String> {
        self.replay(Shielded::new(pool.shielded, inst, pool.notes, 0), [0, 0], commitment)
    }

    fn replay(&self, prefix: Shielded, [l, s]: [usize; 2], commitment: &Root) -> Result<Shielded, String> {
        let (leaves, spent) = (&self.leaves[l..], &self.spent[s..]);
        #[cfg(test)]
        tests::REPLAYED.with(|count| {
            let (a, b) = count.get();
            count.set((a + leaves.len(), b + spent.len()));
        });
        let (reserve, pending) = flow_state(&self.flow).ok_or("invalid flow history")?;
        let mut s = prefix.extend_history(leaves, self.anchors.clone(), spent, self.epoch)?;
        s.restore_reserve(reserve);
        s.restore_pending(pending);
        if s.commitment() == *commitment { Ok(s) } else { Err("it is not the history of the account that the ledger has".into()) }
    }

    /// The notes of lamports of whoever has the keys `by`, which nobody has spent, with the place of each in the tree.
    pub fn unspent(&self, by: &Keys, s: &Shielded, asset: u64) -> Vec<Owned> {
        // Shielded::nullifier uses the restored account's first position for each
        // commitment. Keep the first eligible record in payment order, even if
        // the server repeats records or supplies different leaf indices.
        let spent: HashSet<_> = self.spent.iter().map(|(n, _)| *n).collect();
        let mut seen = HashSet::new();
        let native = note_asset(NATIVE);
        self.records.iter()
            .flat_map(|r| by.opens(r, asset))
            .filter(|o| o.note.asset_id == native && o.note.amount != 0)
            .filter(|o| s.nullifier(o).is_some_and(|n| !spent.contains(&n)))
            .filter(|o| seen.insert(o.note.commitment()))
            .collect()
    }

    /// Unspent notes that can leave a frozen vault: always native SOL notes, plus notes of
    /// `asset` when `asset` is a registered bridged L1 token (`is_l1_asset`).
    pub fn unspent_for_escape(&self, by: &Keys, s: &Shielded, asset: u64) -> Vec<Owned> {
        let spent: HashSet<_> = self.spent.iter().map(|(n, _)| *n).collect();
        let mut seen = HashSet::new();
        let native = note_asset(NATIVE);
        let bridged = panzk_zkvm::solana_squared::step::is_l1_asset(asset).then(|| note_asset(asset));
        self.records.iter()
            .flat_map(|r| by.opens(r, asset))
            .filter(|o| o.note.amount != 0 && (o.note.asset_id == native || bridged.is_some_and(|b| o.note.asset_id == b)))
            .filter(|o| s.nullifier(o).is_some_and(|n| !spent.contains(&n)))
            .filter(|o| seen.insert(o.note.commitment()))
            .collect()
    }
}

/// The keys of somebody's notes.
pub struct Keys {
    spend: Hash,
    view: Wallet,
}

impl Keys {
    /// Of the two secrets that a wallet of the web app has for them (`wallet-wasm/src/keys.rs`).
    pub fn new(spend: Hash, view: &Hash) -> Self {
        Keys { view: Wallet::from_seed(view, &pool5_pk_prf(&spend)), spend }
    }

    pub(crate) fn opens(&self, r: &ShieldedRecordWire, asset: u64) -> Vec<Owned> {
        let read = || {
            let bytes = |s: &str| hex::decode(s).ok();
            Some(NoteRecord { kem: Box::new(*panzk_zkvm::solana_squared::shielded_note::sync::kem(&bytes(&r.ciphertext_hex)?)?), body: bytes(&r.body_hex)?.try_into().ok()?, cm: hash(&r.commitment_hex).ok()? })
        };
        let Some(n) = read() else { return vec![] };
        match r.sealed_hex.as_ref() {
            None => n.open(&self.view, &self.spend).into_iter().collect(),
            Some(s) => {
                hex::decode(s).map_or_else(|_| Vec::new(), |memo| n.open_payout(&self.view, &self.spend, &memo, [NATIVE, asset]))
            }
        }
    }
}

/// What a follower keeps: the history after each of the last batches of which it had it.
#[derive(Clone, Debug, Default)]
pub struct Kept {
    leaves: Vec<Hash>,
    spent: Vec<(Hash, u64)>,
    records: Vec<ShieldedRecordWire>,
    // Compact JSON bytes between the brackets, so a checkpoint only has to count the delta.
    record_bytes: u64,
    points: VecDeque<Point>,
    // Only the last verified prefix, rebuilt from the logs after restart.
    // This is disposable and never part of a checkpoint.
    verified: Option<Shielded>,
}

fn record_bytes(records: &[ShieldedRecordWire]) -> u64 {
    struct Count(u64);
    impl Write for Count {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.0 += bytes.len() as u64;
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut count = Count(0);
    serde_json::to_writer(&mut count, records).expect("records are JSON");
    count.0 - 2
}

impl Kept {
    /// The number of batches that it is of last.
    pub fn seq(&self) -> Option<u64> {
        self.points.back().map(|p| p.seq)
    }

    /// How much of each list is here: what a server need not tell again.
    pub fn had(&self) -> [usize; 3] {
        [self.leaves.len(), self.spent.len(), self.records.len()]
    }

    /// The history after `seq` batches.
    pub fn at(&self, seq: u64) -> Option<History> {
        let p = self.points.iter().find(|p| p.seq == seq)?;
        Some(History { seq, flow: p.flow.clone(), epoch: p.epoch, anchors: p.anchors.clone(), leaves: self.leaves[..p.leaves].to_vec(), spent: self.spent[..p.spent].to_vec(), records: self.records.clone() })
    }

    /// Go on by what a server told after [`Self::had`], if that makes the account with this commitment. Otherwise everything is as it was.
    pub fn take(&mut self, t: &Told, pool: &PoolEnv, inst: Root, commitment: &Root) -> Result<(), String> {
        self.take_and_save(t.clone(), pool, inst, commitment, false, |_| Ok(()))
    }

    /// Append in place. Until the checkpoint is durable, retain the old points and remember
    /// where each list ended. A replacement history starts separately and only swaps in on success.
    pub(crate) fn take_and_save(
        &mut self, mut t: Told, pool: &PoolEnv, inst: Root, commitment: &Root, reset: bool,
        save: impl FnOnce(&Self) -> Result<(), String>,
    ) -> Result<(), String> {
        if reset {
            let mut fresh = Self::default();
            fresh.take_and_save(t, pool, inst, commitment, false, save)?;
            *self = fresh;
            return Ok(());
        }

        let [l, s, r] = self.had();
        let records = std::mem::take(&mut t.records);
        let mut h = History {
            leaves: std::mem::take(&mut self.leaves),
            spent: std::mem::take(&mut self.spent),
            ..History::default()
        };
        let checked = h.go_on(&t).and_then(|()| {
            // Move the trees so updating a spend need not copy open nullifier blocks.
            // A prefix rolled past a new spend cannot be extended by that spend.
            let Some(prefix) = self.verified.take().filter(|a| {
                let epoch = a.nullifiers().epoch();
                a.key == pool.shielded && a.scope() == scope(&inst, &pool.notes)
                    && a.notes() as usize == l && h.epoch >= epoch && h.spent[s..].iter().all(|(_, at)| *at >= epoch)
            }) else {
                return h.account(pool, inst, commitment);
            };
            h.replay(prefix, [l, s], commitment)
        });
        (self.leaves, self.spent) = (h.leaves, h.spent);
        let old_bytes = self.record_bytes;
        let old_points = self.points.clone();
        let result = checked.and_then(|account| {
            self.record_bytes += record_bytes(&records) + u64::from(r != 0 && !records.is_empty());
            self.records.extend(records);
            self.points.retain(|p| p.seq < t.seq);
            let flow = match self.points.back() {
                Some(last) if last.flow == h.flow => last.flow.clone(),
                _ => h.flow,
            };
            self.points.push_back(Point { seq: t.seq, leaves: self.leaves.len(), spent: self.spent.len(), epoch: h.epoch, anchors: h.anchors, flow });
            while self.points.len() > LAST {
                self.points.pop_front();
            }
            save(self)?;
            self.verified = Some(account);
            Ok(())
        });
        if result.is_err() {
            self.leaves.truncate(l);
            self.spent.truncate(s);
            self.records.truncate(r);
            self.record_bytes = old_bytes;
            self.points = old_points;
        }
        result
    }

    /// Let go of what came after the first `seq` batches: others are in their place. The payments stay, for one that is in no batch finds nothing.
    pub(crate) fn forget_after(&mut self, seq: u64) {
        if self.seq().is_none_or(|last| last <= seq) {
            return;
        }
        self.points.retain(|p| p.seq <= seq);
        let (leaves, spent) = self.points.back().map_or((0, 0), |p| (p.leaves, p.spent));
        self.leaves.truncate(leaves);
        self.spent.truncate(spent);
        self.verified = None;
    }

    /// The last of the batches up to `seq` after which the history is here.
    pub(crate) fn before(&self, seq: u64) -> Option<u64> {
        self.points.iter().rev().map(|p| p.seq).find(|s| *s <= seq)
    }

    /// What whoever asks this follower is told of the account after `seq` batches.
    pub fn told(&self, seq: u64, had: [usize; 3]) -> Option<Told> {
        let p = self.points.iter().find(|p| p.seq == seq)?;
        Some(Told {
            seq,
            epoch: p.epoch,
            flow: hex::encode(&p.flow),
            anchors: p.anchors.iter().map(hex::encode).collect(),
            leaves: self.leaves[..p.leaves].iter().skip(had[0]).map(hex::encode).collect(),
            spent: self.spent[..p.spent].iter().skip(had[1]).map(|(n, e)| (hex::encode(n), *e)).collect(),
            // Payment records, unlike commitments and spends, have no per-point cutoff.
            records: self.records.iter().skip(had[2]).cloned().collect(),
        })
    }

    fn write_to(&self, mut w: impl Write) -> io::Result<()> {
        let count = |n: u64| u32::try_from(n).map(u32::to_le_bytes).map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "notes history exceeds its wire length"));
        w.write_all(&count(self.leaves.len() as u64)?)?;
        w.write_all(self.leaves.as_flattened())?;
        w.write_all(&count(self.spent.len() as u64)?)?;
        for (n, e) in &self.spent {
            w.write_all(n)?;
            w.write_all(&e.to_le_bytes())?;
        }
        w.write_all(&count(self.record_bytes + 2)?)?;
        serde_json::to_writer(&mut w, &self.records).map_err(io::Error::other)?;
        w.write_all(&count(self.points.len() as u64)?)?;
        for p in &self.points {
            for n in [p.seq, p.leaves as u64, p.spent as u64, p.epoch] {
                w.write_all(&n.to_le_bytes())?;
            }
            let flag = if p.flow.is_empty() { 0 } else { HAS_FLOW };
            w.write_all(&((p.anchors.len() as u32) | flag).to_le_bytes())?;
            w.write_all(p.anchors.as_flattened())?;
            if !p.flow.is_empty() {
                w.write_all(&count(p.flow.len() as u64)?)?;
                w.write_all(&p.flow)?;
            }
        }
        Ok(())
    }

    pub(crate) fn save(&self, marks: &mut crate::durable::Records, name: &str) -> io::Result<()> {
        // Four u32 lengths, two JSON brackets, and four u64 fields plus an anchor count per point.
        let points = self.points.iter().map(|p| 36 + 32 * p.anchors.len() as u64 + if p.flow.is_empty() { 0 } else { 4 + p.flow.len() as u64 }).sum::<u64>();
        let len = 18 + 32 * self.leaves.len() as u64 + 40 * self.spent.len() as u64 + self.record_bytes + points;
        marks.put_stream(name, len, |w| self.write_to(w))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        self.write_to(&mut bytes).expect("notes fit the checkpoint format");
        bytes
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let leaves = (0..r.u32()?).map(|_| r.fixed()).collect::<Option<Vec<Hash>>>()?;
        let spent = (0..r.u32()?).map(|_| Some((r.fixed()?, r.u64()?))).collect::<Option<Vec<_>>>()?;
        let records: Vec<ShieldedRecordWire> = serde_json::from_slice(r.slice(b.len())?).ok()?;
        let point = |r: &mut BinReader<'_>| {
            let [seq, l, s, epoch] = [r.u64()?, r.u64()?, r.u64()?, r.u64()?];
            let n = r.u32()?;
            let anchors = (0..(n & !HAS_FLOW)).map(|_| r.fixed()).collect::<Option<_>>()?;
            let flow = if n & HAS_FLOW == 0 {
                Arc::default()
            } else {
                let bytes = r.slice(b.len())?;
                if bytes.is_empty() { return None; }
                flow_state(bytes)?;
                Arc::from(bytes)
            };
            Some(Point { seq, leaves: usize::try_from(l).ok().filter(|n| *n <= leaves.len())?, spent: usize::try_from(s).ok().filter(|n| *n <= spent.len())?, epoch, anchors, flow })
        };
        let points = (0..r.u32()?).map(|_| point(&mut r)).collect::<Option<_>>()?;
        r.is_empty().then(|| Kept { leaves, spent, record_bytes: record_bytes(&records), records, points, verified: None })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    thread_local! {
        pub(super) static REPLAYED: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
    }

    #[test]
    fn recovery_keeps_first_live_payments_in_record_order() {
        use panzk_zkvm::solana_squared::shielded_amm::{ShieldedKey, pay_to};
        let key = ShieldedKey { asset: 7, pool: [0; 50], slack: [0; 2], floor: 1, epoch_slots: 2, out: None };
        let by = Keys::new([9; 32], &[8; 32]);
        let to = by.view.address(&by.view.index(&[3; 8]));
        let pay = |asset, amount, seed| {
            let (_, r) = pay_to(&to, asset, amount, &[seed; 32]).unwrap();
            ShieldedRecordWire {
                commitment_hex: hex::encode(r.cm),
                leaf_index: u64::MAX, // The record cannot choose a position in the account.
                ciphertext_hex: hex::encode(r.kem.as_slice()),
                body_hex: hex::encode(r.body),
                sealed_hex: None,
            }
        };
        let [a, b, c, missing] = [1, 2, 3, 4].map(|i| pay(NATIVE, u64::from(i), i));
        let (zero, other) = (pay(NATIVE, 0, 5), pay(key.asset, 6, 6));
        let leaves = [&a, &b, &c, &b, &zero, &other].map(|r| hash(&r.commitment_hex).unwrap());
        let restore = |spent: &[(Hash, u64)]| Shielded::restore(key, [1; 4], [2; 4], 0, &leaves, vec![], spent, 0).unwrap();
        let s = restore(&[]);
        assert_eq!(s.find(&leaves[1]), Some(1));
        let spent = vec![(s.nullifier(&by.opens(&b, key.asset)[0]).unwrap(), 0)];
        let s = restore(&spent);
        let h = History {
            spent,
            records: vec![b.clone(), c.clone(), zero, missing, c, a.clone(), other, b, a],
            ..History::default()
        };
        let got = h.unspent(&by, &s, key.asset);
        assert_eq!(got.iter().map(|o| o.note.commitment()).collect::<Vec<_>>(), [leaves[2], leaves[0]]);
    }

    // The original length-prefixed checkpoint, independent of the stream encoder.
    fn original(k: &Kept) -> Vec<u8> {
        let mut w = crate::wire::BinWriter::new();
        w.u32(k.leaves.len() as u32);
        k.leaves.iter().for_each(|l| w.fixed(l));
        w.u32(k.spent.len() as u32);
        for (n, e) in &k.spent {
            w.fixed(n);
            w.u64(*e);
        }
        w.bytes(&serde_json::to_vec(&k.records).unwrap());
        w.u32(k.points.len() as u32);
        for p in &k.points {
            [p.seq, p.leaves as u64, p.spent as u64, p.epoch].into_iter().for_each(|n| w.u64(n));
            w.u32(p.anchors.len() as u32);
            p.anchors.iter().for_each(|a| w.fixed(a));
        }
        w.finish()
    }

    fn record(i: u64) -> ShieldedRecordWire {
        ShieldedRecordWire {
            commitment_hex: "ac".repeat(32),
            leaf_index: i,
            ciphertext_hex: "42".repeat(1584),
            body_hex: "7e".repeat(40),
            sealed_hex: (i == 2).then(|| "a\"b\\c".into()),
        }
    }

    #[test]
    fn historical_offsets_and_checkpoint_bytes() {
        let records: Vec<_> = (0..25).map(record).collect();
        let k = Kept {
            leaves: vec![[7; 32], [8; 32], [9; 32]],
            spent: vec![([1; 32], 1), ([2; 32], 2)],
            record_bytes: record_bytes(&records),
            records,
            verified: None,
            points: VecDeque::from([
                Point { flow: Arc::default(), seq: 10, leaves: 1, spent: 1, epoch: 1, anchors: vec![[3; 32]] },
                Point { flow: Arc::default(), seq: 11, leaves: 3, spent: 2, epoch: 2, anchors: vec![[4; 32], [5; 32]] },
            ]),
        };
        let bytes = original(&k);
        assert_eq!(k.to_bytes(), bytes);
        assert_eq!(Kept::from_bytes(&bytes).unwrap().to_bytes(), bytes);
        assert_eq!(k.told(9, [0; 3]), None);
        for seq in [10, 11] {
            let h = k.at(seq).unwrap();
            for had in [[0; 3], [1, 0, 22], [2, 1, 24], k.had(), [usize::MAX; 3]] {
                let expected = Told {
                    flow: String::new(),
                    seq,
                    epoch: h.epoch,
                    anchors: h.anchors.iter().map(hex::encode).collect(),
                    leaves: h.leaves.iter().skip(had[0]).map(hex::encode).collect(),
                    spent: h.spent.iter().skip(had[1]).map(|(n, e)| (hex::encode(n), *e)).collect(),
                    records: h.records.iter().skip(had[2]).cloned().collect(),
                };
                assert_eq!(k.told(seq, had), Some(expected));
            }
        }
    }

    #[test]
    fn verified_prefix_replays_only_the_delta_until_restart_or_failure() {
        use crate::cli::{KeygenOptions, generate_cluster_configs};
        let dir = tempfile::tempdir().unwrap();
        let opts = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
        let pool = PoolEnv::of(&generate_cluster_configs(&opts).unwrap().manifest).unwrap().unwrap();
        let inst = [1; 4];
        let (mut k, mut leaves, mut spent) = (Kept::default(), Vec::new(), Vec::new());
        REPLAYED.set((0, 0));
        for i in 1..=10u8 {
            let epoch = u64::from(i / 3);
            let (cm, nf, anchor) = ([i; 32], [i + 10; 32], [i + 20; 32]);
            leaves.push(cm);
            spent.push((nf, epoch));
            let want = Shielded::restore(pool.shielded, inst, pool.notes, 0, &leaves, vec![anchor], &spent, epoch).unwrap();
            let delta = Told {
                flow: String::new(),
                seq: i.into(), epoch, anchors: vec![hex::encode(anchor)], leaves: vec![hex::encode(cm)],
                spent: vec![(hex::encode(nf), epoch)], records: vec![],
            };
            if i == 9 {
                assert_eq!(REPLAYED.replace((0, 0)), (8, 8));
                k = Kept::from_bytes(&k.to_bytes()).unwrap();
                assert!(k.verified.is_none());
            }
            if i == 10 {
                assert_eq!(REPLAYED.replace((0, 0)), (9, 9));
                let old = k.to_bytes();
                assert!(k.take(&delta, &pool, inst, &[0; 4]).is_err());
                assert_eq!(k.to_bytes(), old);
                assert!(k.verified.is_none());
                assert_eq!(REPLAYED.replace((0, 0)), (1, 1));
            }
            k.take(&delta, &pool, inst, &want.commitment()).unwrap();
            let got = k.verified.as_ref().unwrap();
            assert_eq!(got.shown(), want.shown());
            assert_eq!(got.find(&cm), want.find(&cm));
            assert_eq!(k.to_bytes(), original(&k));
        }
        assert_eq!(REPLAYED.replace((0, 0)), (10, 10));
        // A turn can close epochs without adding any commitments or spends.
        let empty = Told { flow: String::new(), seq: 11, epoch: 5, anchors: vec![], leaves: vec![], spent: vec![], records: vec![] };
        let want = Shielded::restore(pool.shielded, inst, pool.notes, 0, &leaves, vec![], &spent, 5).unwrap();
        k.take(&empty, &pool, inst, &want.commitment()).unwrap();
        assert_eq!(REPLAYED.get(), (0, 0));
        assert_eq!(k.verified.as_ref().unwrap().shown(), want.shown());
        // A replacement can describe an earlier epoch. The old prefix has already rolled past it.
        let earlier = Told { seq: 10, epoch: 3, ..empty };
        let want = Shielded::restore(pool.shielded, inst, pool.notes, 0, &leaves, vec![], &spent, 3).unwrap();
        k.take(&earlier, &pool, inst, &want.commitment()).unwrap();
        assert_eq!(REPLAYED.get(), (10, 10));
        assert_eq!(k.verified.as_ref().unwrap().shown(), want.shown());
    }

    #[test]
    fn append_and_reset_keep_the_old_history_on_failure() {
        use crate::cli::{KeygenOptions, generate_cluster_configs};
        use crate::durable::{Records, Step};
        let dir = tempfile::tempdir().unwrap();
        let opts = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
        let pool = PoolEnv::of(&generate_cluster_configs(&opts).unwrap().manifest).unwrap().unwrap();
        let inst = [1; 4];
        let batch = |i: u8| Told {
            flow: String::new(),
            seq: i.into(), epoch: 0, anchors: vec![hex::encode([i; 32])],
            leaves: vec![hex::encode([i; 32])], spent: vec![], records: vec![record(i.into())],
        };
        let digest = |leaves: &[Hash], i| {
            Shielded::restore(pool.shielded, inst, pool.notes, 0, leaves, vec![[i; 32]], &[], 0).unwrap().commitment()
        };
        let first = digest(&[[1; 32]], 1);
        let mut k = Kept::default();
        k.take(&batch(1), &pool, inst, &first).unwrap();
        let before = original(&k);
        let start = k.records[0].ciphertext_hex.as_ptr();
        let mut bad = batch(2);
        bad.leaves.push("not a hash".into());
        assert!(k.take(&bad, &pool, inst, &first).is_err());
        assert!(k.take(&batch(2), &pool, inst, &first).is_err());
        assert_eq!(k.to_bytes(), before);

        for reset in [false, true] {
            let root = if reset { digest(&[[2; 32]], 2) } else { digest(&[[1; 32], [2; 32]], 2) };
            let mut next = if reset { Kept::default() } else { k.clone() };
            next.take(&batch(2), &pool, inst, &root).unwrap();
            let after = original(&next);
            for step in Step::ALL {
                let at = dir.path().join("state");
                let mut marks = Records::open(&at).unwrap();
                marks.put("notes", &before).unwrap();
                marks.stop_after(step);
                assert!(k.take_and_save(batch(2), &pool, inst, &root, reset, |state| {
                    state.save(&mut marks, "notes").map_err(|e| e.to_string())
                }).is_err());
                assert_eq!(k.to_bytes(), before);
                assert_eq!(k.records[0].ciphertext_hex.as_ptr(), start);
                drop(marks);
                let mut reopened = Records::open(&at).unwrap();
                let disk = reopened.get("notes").unwrap().unwrap();
                assert_eq!(&disk, if matches!(step, Step::Written | Step::Linked) { &before } else { &after });
                next.save(&mut reopened, "notes").unwrap();
                assert_eq!(reopened.get("notes").unwrap().as_ref(), Some(&after));
            }
        }
        k.take(&batch(2), &pool, inst, &digest(&[[1; 32], [2; 32]], 2)).unwrap();
        assert_eq!(k.records[0].ciphertext_hex.as_ptr(), start);
        assert_eq!(k.had(), [2, 0, 2]);
        assert_eq!(k.to_bytes(), original(&k));
    }

    #[test]
    fn waiting_orders_survive_follower_restart_and_disappear_on_collection() {
        use crate::cli::{KeygenOptions, generate_cluster_configs};
        let dir = tempfile::tempdir().unwrap();
        let opts = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
        let pool = PoolEnv::of(&generate_cluster_configs(&opts).unwrap().manifest).unwrap().unwrap();
        let inst = [1; 4];
        let mut s = Shielded::new(pool.shielded, inst, pool.notes, 0);
        let c = FlowClear { tick: 3, price: 13, size: 2, k_buy: 19, k_sell: 256 };
        let (a, b) = ([31; 32], [99; 32]);
        s.restore_pending(BTreeMap::from([(b, c), (a, c)]));
        let full = s.commitment();
        let mut kept = Kept::default();
        let snapshot = |seq, s: &Shielded| Told::of(seq, s, &NoteLog::from(vec![]), &NoteLog::from(vec![]), std::iter::empty(), [0; 3]);
        assert!(snapshot(1, &s).json().get("flow").is_none(), "coded recovery carries these fields separately");
        let told = |seq, s: &Shielded| {
            let v = snapshot(seq, s).with_flow(s).json();
            serde_json::from_value::<Told>(v).unwrap()
        };
        let coded = History::from_coded(&snapshot(1, &s), s.reserve(), s.pending()).unwrap();
        assert_eq!(coded.account(&pool, inst, &full).unwrap().shown(), s.shown());
        assert!(History::from_coded(&told(1, &s), s.reserve(), s.pending()).is_err());
        let mut changed = told(1, &s);
        changed.flow = hex::encode(&flow_bytes(&s)[..16 + 65]);
        assert!(kept.take(&changed, &pool, inst, &full).is_err());
        let mut twice = flow_bytes(&s);
        twice.extend_from_within(16 + 65..);
        assert!(flow_state(&twice).is_none());
        kept.take(&told(1, &s), &pool, inst, &full).unwrap();
        let before = kept.to_bytes();
        let mut other = flow_bytes(&s);
        other[16 + 32 + 1] ^= 1; // Another well-formed price.
        assert!(flow_state(&other).is_some());
        changed.flow = hex::encode(other);
        assert!(kept.take(&changed, &pool, inst, &full).is_err());
        assert_eq!(kept.to_bytes(), before);
        // A collection replaces the table. An unchanged leaf now has another path.
        s.restore_pending(BTreeMap::from([(b, c)]));
        let one = s.commitment();
        assert_ne!(full, one);
        kept.take(&told(2, &s), &pool, inst, &one).unwrap();
        let raw = kept.to_bytes();
        assert!(Kept::from_bytes(&raw[..raw.len() - 1]).is_none());
        let mut kept = Kept::from_bytes(&raw).unwrap();
        assert_eq!(kept.to_bytes(), raw);
        let before = kept.at(1).unwrap().account(&pool, inst, &full).unwrap();
        let history = History::of(&kept.told(2, [0; 3]).unwrap()).unwrap();
        let after = history.account(&pool, inst, &one).unwrap();
        assert!(before.shown_pending(&a).is_some() && after.shown_pending(&a).is_none());
        assert_ne!(before.shown_pending(&b).unwrap().1[1], after.shown_pending(&b).unwrap().1[1]);
        assert_eq!(after.shown(), s.shown());
        s.restore_pending(BTreeMap::new());
        s.restore_reserve([7, 5]);
        let reserve = s.commitment();
        kept.take(&told(3, &s), &pool, inst, &reserve).unwrap();
        assert_eq!(kept.at(3).unwrap().account(&pool, inst, &reserve).unwrap().reserve(), [7, 5]);
        s.restore_reserve([0, 0]);
        kept.take(&told(4, &s), &pool, inst, &s.commitment()).unwrap();
        assert_eq!(kept.verified.unwrap().shown(), s.shown());
    }
}

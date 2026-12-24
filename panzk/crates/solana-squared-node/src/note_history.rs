// SPDX-License-Identifier: AGPL-3.0-or-later
//! The public history of the account of private notes, and how a note leaves a frozen vault by it.
//!
//! The settled state has one digest for the whole of that account. To spend a note one has to know what the digest is of: every note's commitment, every nullifier with the epoch it was spent in, and
//! the roots that the account keeps ([`Shielded::restore`]). All of it is public and only grows, and nobody is believed about it: [`History::account`] makes the account and compares its commitment
//! with the ledger's. The payments by which an owner finds a note are kept beside it. They are in no digest; one that is missing or changed finds nothing, and the note's owner can ask another server.
//!
//! The network's light client serves it (`GET /light/notes`), and so does whoever follows the network ([`crate::follow`]), which keeps the history of the last batches ([`Kept`]): the vault ends in the
//! state of one of them. So an owner needs their recovery code, a follower and Solana, and nobody of the network (Lean `PanZk.Zkvm.ShieldedFrozenExit`).

use std::collections::VecDeque;

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::shielded_amm::{NoteRecord, Owned, Shielded, note_asset};
use panzk_zkvm::solana_squared::step::Root;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::PoolEnv;
use crate::wire::{BinReader, BinWriter, ShieldedRecordWire};

type Hash = [u8; 32];

/// The batches of which a follower can still make the account.
const LAST: usize = 64;

/// The account after the first `seq` batches: how much of the lists it has, and what does not only grow.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Point {
    seq: u64,
    leaves: usize,
    spent: usize,
    epoch: u64,
    anchors: Vec<Hash>,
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
}

/// The whole of it after one batch.
#[derive(Clone, Debug, Default)]
pub struct History {
    pub seq: u64,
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
    pub fn of<'a>(seq: u64, s: &Shielded, leaves: &[Hash], spent: &[(Hash, u64)], records: impl Iterator<Item = &'a ShieldedRecordWire>, had: [usize; 3]) -> Self {
        Told {
            seq,
            epoch: s.nullifiers().epoch(),
            anchors: s.anchors().iter().map(hex::encode).collect(),
            leaves: leaves.iter().skip(had[0]).map(hex::encode).collect(),
            spent: spent.iter().skip(had[1]).map(|(n, e)| (hex::encode(n), *e)).collect(),
            records: records.skip(had[2]).cloned().collect(),
        }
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

    fn go_on(&mut self, t: &Told) -> Result<(), String> {
        let spent = t.spent.iter().map(|(n, e)| Ok((hash(n)?, *e))).collect::<Result<Vec<_>, String>>()?;
        (self.seq, self.epoch, self.anchors) = (t.seq, t.epoch, hashes(&t.anchors)?);
        self.leaves.extend(hashes(&t.leaves)?);
        self.spent.extend(spent);
        self.records.extend(t.records.iter().cloned());
        Ok(())
    }

    /// The account that this is the history of, in the ledger of instance `inst`. An error where that has another commitment than `commitment`, the ledger's.
    pub fn account(&self, pool: &PoolEnv, inst: Root, commitment: &Root) -> Result<Shielded, String> {
        let s = Shielded::restore(pool.shielded, inst, pool.notes, 0, &self.leaves, self.anchors.clone(), &self.spent, self.epoch)?;
        if s.commitment() == *commitment { Ok(s) } else { Err("it is not the history of the account that the ledger has".into()) }
    }

    /// The notes of lamports of whoever has the keys `by`, which nobody has spent, with the place of each in the tree.
    pub fn unspent(&self, by: &Keys, s: &Shielded, asset: u64) -> Vec<Owned> {
        let mine = self.records.iter().flat_map(|r| by.opens(r, asset));
        let mut all: Vec<Owned> = vec![];
        for o in mine.filter(|o| o.note.asset_id == note_asset(NATIVE) && o.note.amount != 0) {
            // One that is in no tree has no nullifier.
            if s.nullifier(&o).is_some_and(|n| self.spent.iter().all(|x| x.0 != n)) && all.iter().all(|x| x.note.commitment() != o.note.commitment()) {
                all.push(o);
            }
        }
        all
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

    fn opens(&self, r: &ShieldedRecordWire, asset: u64) -> Vec<Owned> {
        let read = || {
            let bytes = |s: &str| hex::decode(s).ok();
            Some(NoteRecord { kem: Box::new(bytes(&r.ciphertext_hex)?.try_into().ok()?), body: bytes(&r.body_hex)?.try_into().ok()?, cm: hash(&r.commitment_hex).ok()? })
        };
        let Some(n) = read() else { return vec![] };
        match r.sealed_hex.as_ref() {
            None => n.open(&self.view, &self.spend).into_iter().collect(),
            Some(s) => {
                let both = hex::decode(s).ok().and_then(|s| s.try_into().ok()).and_then(|s| n.open_swap(&self.view, &self.spend, &s, [NATIVE, asset]));
                both.into_iter().flat_map(|(paid, back)| [Some(paid), back]).flatten().collect()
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
    points: VecDeque<Point>,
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
        Some(History { seq, epoch: p.epoch, anchors: p.anchors.clone(), leaves: self.leaves[..p.leaves].to_vec(), spent: self.spent[..p.spent].to_vec(), records: self.records.clone() })
    }

    /// Go on by what a server told after [`Self::had`], if that makes the account with this commitment. Otherwise everything is as it was.
    pub fn take(&mut self, t: &Told, pool: &PoolEnv, inst: Root, commitment: &Root) -> Result<(), String> {
        let mut h = History { leaves: self.leaves.clone(), spent: self.spent.clone(), records: self.records.clone(), ..History::default() };
        h.go_on(t)?;
        h.account(pool, inst, commitment)?;
        self.points.retain(|p| p.seq < t.seq);
        self.points.push_back(Point { seq: t.seq, leaves: h.leaves.len(), spent: h.spent.len(), epoch: h.epoch, anchors: h.anchors });
        while self.points.len() > LAST {
            self.points.pop_front();
        }
        (self.leaves, self.spent, self.records) = (h.leaves, h.spent, h.records);
        Ok(())
    }

    /// What whoever asks this follower is told of the account after `seq` batches.
    pub fn told(&self, seq: u64, had: [usize; 3]) -> Option<Told> {
        let h = self.at(seq)?;
        Some(Told {
            seq,
            epoch: h.epoch,
            anchors: h.anchors.iter().map(hex::encode).collect(),
            leaves: h.leaves.iter().skip(had[0]).map(hex::encode).collect(),
            spent: h.spent.iter().skip(had[1]).map(|(n, e)| (hex::encode(n), *e)).collect(),
            records: h.records.into_iter().skip(had[2]).collect(),
        })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u32(self.leaves.len() as u32);
        self.leaves.iter().for_each(|l| w.fixed(l));
        w.u32(self.spent.len() as u32);
        for (n, e) in &self.spent {
            w.fixed(n);
            w.u64(*e);
        }
        w.bytes(&serde_json::to_vec(&self.records).expect("records are JSON"));
        w.u32(self.points.len() as u32);
        for p in &self.points {
            [p.seq, p.leaves as u64, p.spent as u64, p.epoch].into_iter().for_each(|n| w.u64(n));
            w.u32(p.anchors.len() as u32);
            p.anchors.iter().for_each(|a| w.fixed(a));
        }
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let leaves = (0..r.u32()?).map(|_| r.fixed()).collect::<Option<Vec<Hash>>>()?;
        let spent = (0..r.u32()?).map(|_| Some((r.fixed()?, r.u64()?))).collect::<Option<Vec<_>>>()?;
        let records = serde_json::from_slice(r.slice(b.len())?).ok()?;
        let point = |r: &mut BinReader<'_>| {
            let [seq, l, s, epoch] = [r.u64()?, r.u64()?, r.u64()?, r.u64()?];
            let anchors = (0..r.u32()?).map(|_| r.fixed()).collect::<Option<_>>()?;
            Some(Point { seq, leaves: usize::try_from(l).ok().filter(|n| *n <= leaves.len())?, spent: usize::try_from(s).ok().filter(|n| *n <= spent.len())?, epoch, anchors })
        };
        let points = (0..r.u32()?).map(|_| point(&mut r)).collect::<Option<_>>()?;
        r.is_empty().then_some(Kept { leaves, spent, records, points })
    }
}

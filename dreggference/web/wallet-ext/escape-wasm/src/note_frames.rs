// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a coded batch published of the private notes, for whoever leaves without a node: the reading half of
//! `solana_squared_runtime::da::recovery`. A test there runs this file on the frames that its own writer makes.
//!
//! `SSQEXIT1` has the whole window of roots and every waiting escrow each time. `SSQEXIT2` has what a batch changed, so a
//! reader begins with the account that a network begins with, which has one root before there is any note.
//!
//! The batch's header commits to every byte here, and the proof of a note holds the whole history against the settled account. So
//! the digest at the end of an `SSQEXIT2` frame is not made again, and the ledgers inside this one are passed over.

use std::collections::{BTreeMap, BTreeSet};

use dsig_solana_wire::ledger_run::{ACCOUNT, EMPTY_DATA};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

const MOST: usize = 64 << 20;
/// Bytes of an envelope for a wallet that has its 24 words alone. This one goes by the records.
const ENVELOPE: usize = 248;

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct ToldWire {
    pub seq: u64,
    pub epoch: u64,
    pub anchors: Vec<String>,
    pub leaves: Vec<String>,
    pub spent: Vec<(String, u64)>,
    pub records: Vec<Value>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub flow: String,
}

pub enum Frame<'a> {
    V1(&'a [u8]),
    V2(&'a [u8]),
}

fn end(b: &[u8]) -> Option<usize> {
    usize::try_from(u64::from_le_bytes(*b.last_chunk::<8>()?)).ok()
}

/// The frame that `b` ends with, `Ok(None)` where it ends with none.
fn last(b: &[u8]) -> Result<Option<Frame<'_>>, String> {
    let Some(tail) = b.last_chunk::<16>() else { return Ok(None) };
    let v2 = match &tail[..8] {
        b"SSQEXIT1" => false,
        b"SSQEXIT2" => true,
        _ => return Ok(None),
    };
    let cut = || {
        let len = end(b).filter(|n| *n <= MOST)?;
        let start = b.len().checked_sub((len + 16).next_multiple_of(32))?;
        let (bytes, pad) = b[start..b.len() - 16].split_at(len);
        (!v2 || pad.iter().all(|x| *x == 0)).then_some(bytes)
    };
    let bytes = cut().ok_or("a batch's account of its notes is cut off")?;
    Ok(Some(if v2 { Frame::V2(bytes) } else { Frame::V1(bytes) }))
}

/// What a batch's data has after its notes, by the batch's own tape: the images of Solana accounts, and then the files of the programs that somebody deployed in it. Strangers write
/// both, so an end that looks like a frame of notes says nothing (`book::told_of` and `book::without_programs` of the runtime). `None` for what is no tape.
fn beside(data: &[u8]) -> Option<(bool, bool)> {
    let words: Vec<u64> = data.as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
    // The header's cells, then each item's tag in a block of four words, and its own words.
    let mut t = words.get(20..)?;
    let deployed = dsig_solana_wire::deployed::vk();
    let (mut there, mut gone, mut programs) = (BTreeSet::new(), false, false);
    loop {
        let (tag, w) = (*t.first()?, t.get(4..)?);
        let root = |at: usize| -> Option<[u64; 4]> { w.get(at..at + 4)?.try_into().ok() };
        let len = match tag {
            3 => return Some((gone || !there.is_empty(), programs)),
            4 => 0,
            5 | 16 => 32,
            6 => 12,
            7 => {
                let (key, was, is) = (root(0)?, root(4)?, root(12)?);
                if is == EMPTY_DATA {
                    there.remove(&key);
                } else if is != was {
                    there.insert(key);
                }
                24
            }
            8 | 19 => 36,
            9 => {
                gone |= *w.get(13)? == ACCOUNT;
                16
            }
            10 | 21 => 4,
            11 => {
                programs |= root(24)? == deployed;
                36
            }
            12 => 20,
            13 => {
                there.insert(root(0)?);
                16
            }
            14 => {
                programs |= root(0)? == deployed;
                20
            }
            15 => 8,
            17 | 20 => 16,
            18 => 44,
            _ => return None,
        };
        t = w.get(len..)?;
    }
}

/// The frame in a batch's data. After it come the names' directory, the images and the programs, where the batch has them. The last word of each counts its words before that one.
pub fn frame(data: &[u8]) -> Result<Option<Frame<'_>>, String> {
    let less = |b: &'_ [u8], words: usize| end(b)?.checked_add(words)?.checked_mul(8).and_then(|n| b.len().checked_sub(n));
    let notes = || {
        let ((images, programs), mut b) = (beside(data)?, data);
        for _ in 0..usize::from(images) + usize::from(programs) {
            b = &b[..less(b, 1)?];
        }
        if b.last_chunk::<16>().is_some_and(|t| &t[..8] == b"ssq-dir2") {
            b = &b[..less(b, 2)?];
        }
        Some(b)
    };
    last(notes().ok_or("its data does not read")?)
}

struct Bytes<'a>(&'a [u8]);

impl<'a> Bytes<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(a)
    }
    fn fixed<const N: usize>(&mut self) -> Option<[u8; N]> {
        self.take(N)?.try_into().ok()
    }
    fn u8(&mut self) -> Option<u8> {
        self.fixed::<1>().map(|b| b[0])
    }
    fn u16(&mut self) -> Option<usize> {
        self.fixed().map(|b| u16::from_le_bytes(b).into())
    }
    fn u32(&mut self) -> Option<usize> {
        self.fixed().map(|b| u32::from_le_bytes(b) as usize)
    }
    fn u64(&mut self) -> Option<u64> {
        self.fixed().map(u64::from_le_bytes)
    }
    /// Bytes behind their length.
    fn slice(&mut self) -> Option<&'a [u8]> {
        let n = self.u32()?;
        self.take(n)
    }
    /// Hex that was written as its `N` bytes, or as text where it was none.
    fn hex<const N: usize>(&mut self) -> Option<String> {
        match self.u8()? {
            0 => Some(hex::encode(self.fixed::<N>()?)),
            1 => self.text(),
            _ => None,
        }
    }
    fn text(&mut self) -> Option<String> {
        String::from_utf8(self.slice()?.to_vec()).ok()
    }
    fn record(&mut self) -> Option<Value> {
        let commitment = self.hex::<32>()?;
        let leaf = self.u64()?;
        let ciphertext = match self.u8()? {
            0 => hex::encode(self.slice()?),
            1 => self.text()?,
            _ => return None,
        };
        let body = self.hex::<40>()?;
        let sealed = match self.u8()? {
            0 => None,
            1 => Some(hex::encode(self.slice()?)),
            2 => Some(self.text()?),
            _ => return None,
        };
        Some(json!({ "commitment_hex": commitment, "leaf_index": leaf, "ciphertext_hex": ciphertext, "body_hex": body, "sealed_hex": sealed }))
    }
}

/// The history of the private notes, batch after batch.
pub struct NoteFrames {
    told: Option<ToldWire>,
    anchors: Vec<String>,
    reserve: [u64; 2],
    pending: BTreeMap<[u8; 32], [u8; 33]>,
}

impl NoteFrames {
    /// Before the first batch, where `empty` is the root of a tree without a note.
    pub fn new(empty: &[u8; 32]) -> Self {
        NoteFrames { told: None, anchors: vec![hex::encode(empty)], reserve: [0; 2], pending: BTreeMap::new() }
    }

    /// Batch `seq`, by all the data that it published.
    pub fn batch(&mut self, seq: u64, data: &[u8]) -> Result<(), String> {
        match frame(data).map_err(|e| format!("batch {seq}: {e}"))? {
            None | Some(Frame::V1([])) => Some(()),
            Some(Frame::V1(b)) => self.whole(seq, Bytes(b)),
            Some(Frame::V2(b)) => self.change(seq, Bytes(b)),
        }
        .ok_or_else(|| format!("batch {seq} published no account of its notes that reads"))
    }

    fn whole(&mut self, seq: u64, mut r: Bytes<'_>) -> Option<()> {
        if r.u8()? != 1 {
            return Some(());
        }
        let next: ToldWire = serde_json::from_slice(r.slice()?).ok()?;
        self.reserve = [r.u64()?, r.u64()?];
        self.pending = (0..r.u32()?).map(|_| Some((r.fixed()?, r.fixed()?))).collect::<Option<_>>()?;
        self.anchors.clone_from(&next.anchors);
        self.then(seq, next)
    }

    fn change(&mut self, seq: u64, mut r: Bytes<'_>) -> Option<()> {
        // The two differ in what follows the notes: the ledgers inside, whole or by what was done to them.
        if !matches!(r.u8()?, 2 | 3) {
            return None;
        }
        if r.u8()? == 0 {
            return Some(());
        }
        let (at, epoch) = (r.u64()?, r.u64()?);
        // The account's commitment and its nullifiers' root, before and after.
        r.take(4 * 32)?;
        self.reserve = [r.u64()?, r.u64()?];
        let (gone, came) = (r.u16()?, r.u16()?);
        if gone > self.anchors.len() {
            return None;
        }
        self.anchors.drain(..gone);
        for _ in 0..came {
            self.anchors.push(hex::encode(r.fixed::<32>()?));
        }
        let leaves = (0..r.u32()?).map(|_| Some(hex::encode(r.fixed::<32>()?))).collect::<Option<_>>()?;
        let spent = (0..r.u32()?).map(|_| Some((hex::encode(r.fixed::<32>()?), r.u64()?))).collect::<Option<_>>()?;
        for _ in 0..r.u32()? {
            let cm = r.fixed()?;
            match r.u8()? {
                0 => drop(self.pending.remove(&cm)),
                1 => drop(self.pending.insert(cm, r.fixed()?)),
                _ => return None,
            }
        }
        let records = (0..r.u32()?).map(|_| r.record()).collect::<Option<_>>()?;
        let envelopes = r.u32()?;
        r.take(envelopes.checked_mul(ENVELOPE)?.checked_add(32)?)?;
        self.then(seq, ToldWire { seq: at, epoch, anchors: self.anchors.clone(), leaves, spent, records, flow: String::new() })
    }

    fn then(&mut self, seq: u64, mut next: ToldWire) -> Option<()> {
        if next.seq != seq + 1 {
            return None;
        }
        if let Some(mut old) = self.told.take() {
            old.leaves.append(&mut next.leaves);
            old.spent.append(&mut next.spent);
            old.records.append(&mut next.records);
            (next.leaves, next.spent, next.records) = (old.leaves, old.spent, old.records);
        }
        self.told = Some(next);
        Some(())
    }

    /// All of it, with the reserve and the waiting escrows where there are any. `None` where no batch said anything of notes.
    pub fn finish(self) -> Option<ToldWire> {
        let mut told = self.told?;
        if !self.pending.is_empty() || self.reserve != [0; 2] {
            let mut flow = self.reserve.map(u64::to_le_bytes).concat();
            for (cm, clear) in &self.pending {
                flow.extend_from_slice(cm);
                flow.extend_from_slice(clear);
            }
            told.flow = hex::encode(flow);
        }
        Some(told)
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The batches of blocks, for the nodes that vote on them or follow them. An empty block's is a function of the chain ([`super::producers::empty`]), so only the others are kept and sent.
//!
//! A batch is on the disk before its block is on the chain that a node holds. Blocks may stand on it for days before a quorum locks them, and without the batch nobody could go on after that.
//! It has up to 16 MB and a node keeps [`super::KEPT`] of them, so only the last ones, which are voted on and sent, stay in memory too.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::path::PathBuf;

use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::batch::Availability;
use panzk_zkvm::solana_squared::blind_seq::BlindBatch;

use crate::book::unhex;
use crate::durable::replace;
use crate::inputs::Shows;
use crate::wire::{BinReader, BinWriter, BodyWire, PayloadBytes, packed, decode_availability, decode_blind_batch, encode_availability, encode_blind_batch};

/// A blind batch with the opening of its ciphertexts and its public part, and what shows the members what that opened.
#[derive(Clone)]
pub struct Body {
    pub blind: BlindBatch,
    pub availability: Availability,
    pub public: PayloadBytes,
    pub shows: Shows,
}

impl Body {
    pub fn to_wire(&self) -> BodyWire {
        BodyWire {
            batch_wire_hex: hex::encode(encode_blind_batch(&self.blind)),
            availability_wire_hex: encode_availability(&self.availability).into(),
            public_hex: self.public.clone(),
            shows: self.shows.clone(),
        }
    }

    pub fn from_wire(w: &BodyWire) -> Result<Self, String> {
        Ok(Body {
            blind: decode_blind_batch(&unhex("a batch", &w.batch_wire_hex)?).ok_or("not a batch")?,
            availability: decode_availability(w.availability_wire_hex.as_slice()).ok_or("not an opening")?,
            public: w.public_hex.clone(),
            shows: w.shows.clone(),
        })
    }

    pub(super) fn from_owned_wire(mut w: BodyWire) -> Result<Self, String> {
        let shows = std::mem::take(&mut w.shows);
        Ok(Body { shows, ..Self::from_wire(&w)? })
    }

    fn to_bytes(&self) -> Vec<u8> {
        let batch = encode_blind_batch(&self.blind);
        let opening = encode_availability(&self.availability);
        let shows = serde_json::to_vec(&self.shows).expect("hex and numbers");
        let mut w = BinWriter::with_capacity(4 * 4 + batch.len() + opening.len() + self.public.len() + shows.len());
        w.bytes(&batch);
        w.bytes(&opening);
        packed::write(&mut w.0, &self.public);
        w.bytes(&shows);
        w.finish()
    }

    fn from_bytes(b: &[u8]) -> Option<Self> {
        const MOST: usize = 32 << 20;
        let mut r = BinReader::new(b);
        let body = Body { blind: decode_blind_batch(r.slice(MOST)?)?, availability: decode_availability(r.slice(MOST)?)?, public: packed::read(&mut r, MOST)?.into(), shows: serde_json::from_slice(r.slice(MOST)?).ok()? };
        r.is_empty().then_some(body)
    }
}

/// The numbers, back from the highest, whose bodies stay in memory.
const NEAR: u64 = 4;

/// The bodies in a directory, one a file, by their batches' roots: their numbers, and those of the last numbers themselves.
pub struct Bodies {
    dir: PathBuf,
    of: BTreeMap<Digest, (u64, Option<Body>)>,
    /// Why the last body is not on the disk.
    pub(super) trouble: Option<String>,
}

impl Bodies {
    pub fn open(dir: PathBuf) -> Result<Self, String> {
        let bad = |e: std::io::Error| format!("{}: {e}", dir.display());
        std::fs::create_dir_all(&dir).map_err(bad)?;
        let mut all = Bodies { dir: dir.clone(), of: BTreeMap::new(), trouble: None };
        for e in std::fs::read_dir(&dir).map_err(bad)? {
            let at = e.map_err(bad)?.path();
            // One that does not read was being written when the node went down. The others have it.
            match std::fs::read(&at).ok().and_then(|b| Body::from_bytes(&b)) {
                Some(b) => all.hold(b.blind.root(), b),
                None => std::fs::remove_file(&at).map_err(bad)?,
            }
        }
        Ok(all)
    }

    /// Have `b`, which is on the disk, and let go of the memory of those that are not near the highest number any more.
    fn hold(&mut self, root: Digest, b: Body) {
        self.of.insert(root, (b.blind.lane.seq, Some(b)));
        let last = self.of.values().map(|b| b.0).max().unwrap_or(0);
        self.of.values_mut().filter(|b| b.0 + NEAR <= last).for_each(|b| b.1 = None);
    }

    fn file(&self, root: &Digest) -> PathBuf {
        self.dir.join(hex::encode(root))
    }

    /// One whose file went bad is as one that is missing.
    pub fn get(&self, root: &Digest) -> Option<Cow<'_, Body>> {
        match &self.of.get(root)?.1 {
            Some(b) => Some(Cow::Borrowed(b)),
            None => Body::from_bytes(&std::fs::read(self.file(root)).ok()?).filter(|b| b.blind.root() == *root).map(Cow::Owned),
        }
    }

    pub fn put(&mut self, b: Body) -> Result<(), String> {
        let root = b.blind.root();
        if self.get(&root).is_some() {
            return Ok(());
        }
        let (new, to) = (self.dir.join("new"), self.file(&root));
        let r = replace(&to, &new, &b.to_bytes()).map_err(|e| format!("{}: {e}", to.display()));
        self.trouble = r.as_ref().err().cloned();
        r?;
        self.hold(root, b);
        Ok(())
    }

    /// Let go of all but those that `keep` says of, by number and root.
    pub fn retain(&mut self, keep: impl Fn(u64, &Digest) -> bool) {
        let dir = &self.dir;
        self.of.retain(|root, b| {
            let keep = keep(b.0, root);
            if !keep {
                // One that stays is a file more.
                let _ = std::fs::remove_file(dir.join(hex::encode(root)));
            }
            keep
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use panzk_zkvm::solana_squared::blind_seq::Lane;

    /// Only the last bodies are in memory, also after a restart, and each is read as it was put. One whose file went bad is missing, and is taken again from whoever has it.
    #[test]
    fn old_bodies_are_on_the_disk_alone() {
        let body = |seq: u64| {
            let (blind, _) = super::super::producers::empty(Lane { instance: [1; 32], epoch: 0, seq, round: 0 }, [0; 50], 0, &[3; 32], 11);
            let availability = super::super::opening_of(&blind).unwrap();
            Body { blind, availability, public: vec![seq as u8; 1024].into(), shows: Shows::default() }
        };
        let near = |b: &Bodies| {
            let mut n: Vec<u64> = b.of.values().filter(|b| b.1.is_some()).map(|b| b.0).collect();
            n.sort();
            n
        };
        let dir = tempfile::tempdir().unwrap();
        let mut store = Bodies::open(dir.path().to_owned()).unwrap();
        (0..10).for_each(|seq| store.put(body(seq)).unwrap());
        assert_eq!(near(&store), [6, 7, 8, 9]);
        // One of an old number does not come before the last ones.
        store.retain(|seq, _| seq != 2);
        store.put(body(2)).unwrap();
        assert_eq!(near(&store), [6, 7, 8, 9]);
        drop(store);
        let mut store = Bodies::open(dir.path().to_owned()).unwrap();
        assert_eq!(near(&store), [6, 7, 8, 9]);
        for seq in 0..10 {
            let b = body(seq);
            assert_eq!(store.get(&b.blind.root()).unwrap().to_bytes(), b.to_bytes());
        }
        let (one, other) = (body(1), body(3));
        std::fs::write(store.file(&one.blind.root()), [0; 9]).unwrap();
        std::fs::write(store.file(&other.blind.root()), body(5).to_bytes()).unwrap();
        for b in [one, other] {
            let root = b.blind.root();
            assert!(store.get(&root).is_none());
            store.put(b.clone()).unwrap();
            assert_eq!(store.get(&root).unwrap().to_bytes(), b.to_bytes());
        }
    }

    #[test]
    fn body_moves_into_storage_and_preserves_both_encodings() {
        let lane = Lane { instance: [1; 32], epoch: 0, seq: 7, round: 0 };
        let (blind, _) = super::super::producers::empty(lane, [0; 50], 0, &[3; 32], 11);
        let availability = super::super::opening_of(&blind).unwrap();
        let body = Body { blind, availability, public: vec![7; 65536].into(), shows: Shows { tickets_hex: vec!["af".repeat(128)], ..Shows::default() } };
        let mut old = BinWriter::new();
        old.bytes(&encode_blind_batch(&body.blind));
        old.bytes(&encode_availability(&body.availability));
        old.bytes(&body.public);
        old.bytes(&serde_json::to_vec(&body.shows).unwrap());
        let bytes = old.finish();
        assert_eq!(body.to_bytes(), bytes);
        let mut legacy = BinWriter::new();
        legacy.bytes(&encode_blind_batch(&body.blind));
        legacy.bytes(&encode_availability(&body.availability));
        legacy.bytes(&vec![b'a'; 65536]);
        legacy.bytes(&serde_json::to_vec(&body.shows).unwrap());
        let legacy = legacy.finish();
        let decoded = Body::from_bytes(&legacy).unwrap();
        let packed = decoded.to_bytes();
        assert!(packed.len() + 32000 < legacy.len());
        let unpacked = Body::from_bytes(&packed).unwrap();
        assert_eq!(unpacked.public.as_slice(), vec![b'a'; 65536]);
        assert_eq!(unpacked.shows, body.shows);
        let wire = body.to_wire();
        let ticket = wire.shows.tickets_hex[0].as_ptr();
        let read = Body::from_owned_wire(wire).unwrap();
        assert_eq!(read.shows.tickets_hex[0].as_ptr(), ticket);
        assert_eq!(read.to_bytes(), bytes);
        let root = body.blind.root();
        let public = body.public.as_ptr();
        let dir = tempfile::tempdir().unwrap();
        let mut store = Bodies::open(dir.path().to_owned()).unwrap();
        store.put(body).unwrap();
        assert_eq!(store.get(&root).unwrap().public.as_ptr(), public);
        let restored = Bodies::open(dir.path().to_owned()).unwrap();
        assert_eq!(restored.get(&root).unwrap().to_bytes(), bytes);
    }
}

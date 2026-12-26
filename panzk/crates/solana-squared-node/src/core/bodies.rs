// SPDX-License-Identifier: AGPL-3.0-or-later
//! The batches of blocks, for the nodes that vote on them or follow them. An empty block's is a function of the chain ([`super::producers::empty`]), so only the others are kept and sent.
//!
//! A batch is on the disk before its block is on the chain that a node holds. Blocks may stand on it for days before a quorum locks them, and without the batch nobody could go on after that.

use std::collections::BTreeMap;
use std::path::PathBuf;

use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::batch::Availability;
use panzk_zkvm::solana_squared::blind_seq::BlindBatch;

use crate::book::unhex;
use crate::durable::replace;
use crate::inputs::Shows;
use crate::wire::{BinReader, BinWriter, BodyWire, decode_availability, decode_blind_batch, encode_availability, encode_blind_batch};

/// A blind batch with the opening of its ciphertexts and its public part, and what shows the members what that opened.
#[derive(Clone)]
pub struct Body {
    pub blind: BlindBatch,
    pub availability: Availability,
    pub public: Vec<u8>,
    pub shows: Shows,
}

impl Body {
    pub fn to_wire(&self) -> BodyWire {
        BodyWire {
            batch_wire_hex: hex::encode(encode_blind_batch(&self.blind)),
            availability_wire_hex: hex::encode(encode_availability(&self.availability)),
            public_hex: hex::encode(&self.public),
            shows: self.shows.clone(),
        }
    }

    pub fn from_wire(w: &BodyWire) -> Result<Self, String> {
        Ok(Body {
            blind: decode_blind_batch(&unhex("a batch", &w.batch_wire_hex)?).ok_or("not a batch")?,
            availability: decode_availability(&unhex("an opening", &w.availability_wire_hex)?).ok_or("not an opening")?,
            public: unhex("a public part", &w.public_hex)?,
            shows: w.shows.clone(),
        })
    }

    fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.bytes(&encode_blind_batch(&self.blind));
        w.bytes(&encode_availability(&self.availability));
        w.bytes(&self.public);
        w.bytes(&serde_json::to_vec(&self.shows).expect("hex and numbers"));
        w.finish()
    }

    fn from_bytes(b: &[u8]) -> Option<Self> {
        const MOST: usize = 32 << 20;
        let mut r = BinReader::new(b);
        let body = Body { blind: decode_blind_batch(r.slice(MOST)?)?, availability: decode_availability(r.slice(MOST)?)?, public: r.vec(MOST)?, shows: serde_json::from_slice(r.slice(MOST)?).ok()? };
        r.is_empty().then_some(body)
    }
}

/// The bodies in a directory, one a file, by their batches' roots.
pub struct Bodies {
    dir: PathBuf,
    of: BTreeMap<Digest, Body>,
}

impl Bodies {
    pub fn open(dir: PathBuf) -> Result<Self, String> {
        let bad = |e: std::io::Error| format!("{}: {e}", dir.display());
        std::fs::create_dir_all(&dir).map_err(bad)?;
        let mut of = BTreeMap::new();
        for e in std::fs::read_dir(&dir).map_err(bad)? {
            let at = e.map_err(bad)?.path();
            // One that does not read was being written when the node went down. The others have it.
            match std::fs::read(&at).ok().and_then(|b| Body::from_bytes(&b)) {
                Some(b) => drop(of.insert(b.blind.root(), b)),
                None => std::fs::remove_file(&at).map_err(bad)?,
            }
        }
        Ok(Bodies { dir, of })
    }

    fn file(&self, root: &Digest) -> PathBuf {
        self.dir.join(hex::encode(root))
    }

    pub fn get(&self, root: &Digest) -> Option<&Body> {
        self.of.get(root)
    }

    pub fn put(&mut self, b: Body) -> Result<(), String> {
        let root = b.blind.root();
        if self.of.contains_key(&root) {
            return Ok(());
        }
        let (new, to) = (self.dir.join("new"), self.file(&root));
        replace(&to, &new, &b.to_bytes()).map_err(|e| format!("{}: {e}", to.display()))?;
        self.of.insert(root, b);
        Ok(())
    }

    /// Let go of all but those that `keep` says of, by number and root.
    pub fn retain(&mut self, keep: impl Fn(u64, &Digest) -> bool) {
        let dir = &self.dir;
        self.of.retain(|root, b| {
            let keep = keep(b.blind.lane.seq, root);
            if !keep {
                // One that stays is a file more.
                let _ = std::fs::remove_file(dir.join(hex::encode(root)));
            }
            keep
        });
    }
}

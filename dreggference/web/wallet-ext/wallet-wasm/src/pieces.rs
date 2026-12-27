// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generative pieces of the ledger's studio (`panzk_zkvm::solana_squared::collection`): which of them this wallet holds, and handing one on.
//!
//! Only the holder's wallet opens what a piece came with: the key of its picture and its traits, which go to the page that shows them. What moves the piece, the spend
//! key, stays: the wallet reads a move and shows it, and what the proof is made from goes to `art-wasm` when the user has approved.

use dsig_field::keccak::digest50_framed as digest50;

use crate::engine::Digest;
use crate::engine::held::{ENVELOPE_BYTES, Envelope, MoveJob, RECORD_BYTES, Record, bytes4};
use crate::intent::{Effect, Pins, info, pinned, warn};
use crate::json::{Bytes, Hex, Num, hex};
use crate::keys::Keys;
use crate::notes::{NoteKeys, address};

record! {
    /// A piece as everybody sees it: `collection::Record` and `collection::Envelope` in bytes.
    #[derive(Clone, Debug)]
    pub told struct Seen {
        pub number: Num,
        pub record: Bytes,
        pub envelope: Bytes,
    }
}

record! {
    /// What its holder has of it.
    #[derive(Debug)]
    pub struct Mine {
        pub number: Num,
        pub content_key: Hex<32>,
        pub trait_word: Num,
        pub trait_salt: Hex<32>,
    }
}

record! {
    /// A piece of this wallet for the holder of the payment address `to`.
    #[derive(Clone, Debug)]
    pub struct Handing {
        pub piece: Seen,
        pub to: Bytes,
        /// Zero for proofs of 80 bits, one for 128: the ledger's.
        pub level: Num,
    }
}

/// As `oblivious_naming::kept::studio`.
fn studio(instance: &[u8; 32]) -> Digest {
    digest50(b"solana-squared.studio/v1", &[instance])
}

impl Seen {
    fn read(&self) -> Option<(Record, Envelope)> {
        let (r, e) = (<&[u8; RECORD_BYTES]>::try_from(&self.record.0[..]).ok()?, <&[u8; ENVELOPE_BYTES]>::try_from(&self.envelope.0[..]).ok()?);
        Some((Record::from_bytes(r)?, Envelope::from_bytes(e)))
    }
}

/// The pieces among `all` that this wallet holds.
pub fn held(keys: &NoteKeys, all: &[Seen]) -> Vec<Mine> {
    let mine = |s: &Seen| {
        let (record, envelope) = s.read()?;
        let h = keys.holds(&envelope, &record)?;
        Some(Mine { number: s.number, content_key: Hex(bytes4(&h.content_key)), trait_word: Num(h.trait_word), trait_salt: Hex(bytes4(&h.trait_salt)) })
    };
    all.iter().filter_map(mine).collect()
}

impl Handing {
    pub fn shown(&self, pins: &Pins) -> Digest {
        let of = pins.instance.map_or([0; 32], |i| i.0);
        digest50(b"solana2-wallet.piece/v1", &[&of, &self.piece.number.0.to_le_bytes(), &self.piece.record.0, &self.piece.envelope.0, &self.to.0, &self.level.0.to_le_bytes()])
    }

    pub fn read(&self, pins: &Pins, keys: &NoteKeys) -> Result<(&'static str, Vec<Effect>), String> {
        pinned(pins.instance, "instance name")?;
        let (record, envelope) = self.piece.read().ok_or("not a piece")?;
        keys.holds(&envelope, &record).ok_or("this wallet does not hold the piece")?;
        let to = address(&self.to.0)?;
        if self.level.0 > 1 {
            return Err("a level of proofs that this wallet does not know".into());
        }
        let mark = digest50(b"solana2-wallet.payment-address/v1", &[&to.0]);
        Ok(("Give a piece away", vec![
            info("Piece", format!("number {}", self.piece.number.0)),
            info("To", format!("the payment address {}…", hex(&mark[..8]))),
            warn("What it does", "the piece is theirs, and they alone can pass it on. Its picture and traits stay known to you"),
        ]))
    }

    /// What the move is proved from.
    pub fn job(&self, pins: &Pins, keys: &Keys, random: &[u8; 32]) -> Result<MoveJob, String> {
        let instance = pinned(pins.instance, "instance name")?.0;
        let (before, envelope) = self.piece.read().ok_or("not a piece")?;
        let notes = keys.notes();
        let held = notes.holds(&envelope, &before).ok_or("This wallet does not hold the piece. Nothing was signed.")?;
        let fresh = |of: &[u8]| notes.secret(of, &[random, &self.shown(pins)]);
        Ok(notes.moves(MoveJob {
            account: studio(&instance),
            number: self.piece.number.0,
            before,
            held,
            sk: [0; 32],
            to: address(&self.to.0)?,
            level: self.level.0 as u8,
            m: fresh(b"piece-envelope"),
            seed: fresh(b"piece-proof"),
        }))
    }
}

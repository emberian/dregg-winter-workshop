// SPDX-License-Identifier: AGPL-3.0-or-later
//! The studio as a node shows it: its pieces (`GET /studio`, `/studio/whole`), and the proofs of the mints that were handed in here
//! (`GET /studio/proof/<process>`), for whoever wants to check a piece without the committee's word.
//!
//! A proof is half a megabyte and the ledger's state goes to every member with every batch, so no proof is in the state. A gateway keeps those of the mints that went
//! through it. One that it does not have is for the piece's artist to show.

use std::fs;
use std::path::PathBuf;

use panzk_zkvm::solana_squared::collection::Given;

use crate::wire::MempoolAction;

pub struct Proofs {
    dir: PathBuf,
}

/// Whether `text` can name a process: its digest in hex.
pub fn is_process(text: &str) -> bool {
    text.len() == 100 && text.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

impl Proofs {
    pub fn new(dir: PathBuf) -> Self {
        Proofs { dir }
    }

    /// The process of a mint and its bytes; `None` for any other action.
    pub fn of(action: &MempoolAction) -> Option<(String, Vec<u8>)> {
        let MempoolAction::Piece { given_hex } = action else { return None };
        let b = hex::decode(given_hex).ok()?;
        let Given::New(p) = Given::from_bytes(&b)? else { return None };
        Some((hex::encode(p.process()), b))
    }

    /// Keep a mint that the sequencer took. A file is there whole or not at all.
    pub fn keep(&self, (process, bytes): &(String, Vec<u8>)) -> Result<(), String> {
        let (at, new) = (self.dir.join(process), self.dir.join(format!("{process}.new")));
        let put = || {
            fs::create_dir_all(&self.dir)?;
            fs::write(&new, bytes)?;
            fs::rename(&new, &at)
        };
        put().map_err(|e: std::io::Error| format!("{}: {e}", at.display()))
    }

    pub fn get(&self, process: &str) -> Option<Vec<u8>> {
        is_process(process).then(|| fs::read(self.dir.join(process)).ok()).flatten()
    }
}

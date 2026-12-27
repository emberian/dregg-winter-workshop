// SPDX-License-Identifier: AGPL-3.0-or-later
//! The end of a network in one file: the ledger that Solana settled last and the history of its private notes. With it and Solana alone anybody takes out what is theirs, in the browser too
//! (`#/you/escape`, `escape-wasm`'s `zoda::replay_zoda`), when every node is gone. It is the same for everybody and has no secret, so whoever has a follower can hand it to all the others.
//!
//! Nobody has to believe it. A reader compares the ledger's root with the vault's on Solana, and the notes' history with the account that the ledger has of them.

use std::io;
use std::path::Path;

use panzk_zkvm::solana_squared::step::Ledger;

use crate::note_history::Told;

pub const MAGIC: &[u8; 8] = b"SSQEND01";
/// What a follower calls it, in its directory.
pub const NAME: &str = "exit.ssq";

/// [`MAGIC`], how many batches were settled, then the ledger after them and the notes' history as a light client tells it (no bytes where the network has none), each after its length in eight bytes.
pub fn bytes(settled: u64, ledger: &Ledger, notes: Option<&Told>) -> Vec<u8> {
    let (ledger, notes) = (ledger.to_snapshot_bytes(), notes.map(|t| t.json().to_string()).unwrap_or_default());
    let mut out = [&MAGIC[..], &settled.to_le_bytes()].concat();
    for part in [&ledger[..], notes.as_bytes()] {
        out.extend((part.len() as u64).to_le_bytes());
        out.extend(part);
    }
    out
}

/// Put it in `dir`, whole or not at all.
pub fn keep(dir: &Path, bytes: &[u8]) -> io::Result<()> {
    crate::durable::replace(&dir.join(NAME), &dir.join("exit.ssq.new"), bytes)
}

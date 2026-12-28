// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain the exact joint opening of each raw settlement on a local host.
//!
//! The caller supplies an authenticated starting cut, an independently finalized
//! end position and a durable source of accepted joint digests by (vault, batch).
//! The current vault does not supply these digests. Never compute them from the
//! submitted bytes or the store. A state root alone cannot authenticate a trail.
//!
//! Provision a private, durable directory on a local filesystem supporting
//! atomic hard links and directory sync. Its namespace must be stable and
//! controlled by the caller. Treat file contents as untrusted. Only openings
//! are stored here, without header bodies, receipts, account records or keys.

use dsig_solana_wire::keccak::{Digest, HostKeccak256};
use dsig_solana_wire::kept::joint::{
    INPUT, Opening,
    cuts::{self, Cut, Position},
};
use std::fs::{self, File, OpenOptions};
use std::io::{self, ErrorKind, Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// A directory of untrusted openings and a separate lookup for accepted J.
/// The lookup receives only the vault and raw number, even on redelivery.
pub struct CutStore<'a, F> {
    dir: &'a Path,
    accepted: F,
}

impl<'a, F: FnMut(&Digest, u64) -> io::Result<Digest>> CutStore<'a, F> {
    pub fn new(dir: &'a Path, accepted: F) -> Self {
        Self { dir, accepted }
    }

    fn authenticated(&mut self, vault: &Digest, batch: u64, bytes: &[u8]) -> io::Result<[u8; INPUT]> {
        let digest = (self.accepted)(vault, batch)?;
        cuts::open_digest(&HostKeccak256, &digest, bytes)
            .ok_or_else(|| invalid("opening does not match the accepted joint digest"))
    }

    fn load(&mut self, vault: &Digest, batch: u64) -> io::Result<[u8; INPUT]> {
        let (row, _) = read_row(&destination(self.dir, vault, batch))?;
        self.authenticated(vault, batch, &row)
    }

    /// Save an already accepted settlement at the authenticated predecessor.
    /// Return the next cut only after sync. After an I/O error the row may
    /// already be visible. Retry the identical request with the same prior cut.
    /// A different or damaged row is never replaced.
    pub fn retain(&mut self, prior: Cut, bytes: &[u8]) -> io::Result<Cut> {
        let p = prior.position;
        let row = self.authenticated(&p.vault, p.batch, bytes)?;
        let next = advance(prior, &row)?;
        install(self.dir, &destination(self.dir, &p.vault, p.batch), &row)?;
        Ok(next)
    }

    /// Read one accepted opening at the authenticated predecessor and derive
    /// its successor without needing the next checkpoint. To check an entire
    /// interval against a finalized vault position, use [`Self::recover`].
    pub fn read_next(&mut self, prior: Cut) -> io::Result<(Cut, [u8; INPUT])> {
        let row = self.load(&prior.position.vault, prior.position.batch)?;
        Ok((advance(prior, &row)?, row))
    }

    /// Reopen exactly `[start.position.batch, end.batch)` in raw order. Require every
    /// original digest and its opening, even for a span with no exits.
    /// A missing or invalid row fails the entire read and leaves all files alone.
    pub fn recover(&mut self, start: Cut, end: Position) -> io::Result<Cut> {
        let mut failure = None;
        let cut = cuts::recover(start, end, |vault, batch| {
            self.load(vault, batch).map_err(|e| failure = Some(e)).ok()
        });
        cut.ok_or_else(|| failure.unwrap_or_else(|| invalid("invalid cut sequence or final position")))
    }
}

fn advance(prior: Cut, row: &[u8; INPUT]) -> io::Result<Cut> {
    Opening::read(row)
        .and_then(|opening| prior.advance(&opening))
        .ok_or_else(|| invalid("invalid joint opening or predecessor"))
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(ErrorKind::InvalidData, message)
}

fn destination(dir: &Path, vault: &Digest, batch: u64) -> PathBuf {
    let name: String = vault.iter().map(|b| format!("{b:02x}")).collect();
    dir.join(format!("{name}-{batch}.joint"))
}

fn read_row(path: &Path) -> io::Result<([u8; INPUT], File)> {
    let meta = fs::symlink_metadata(path)?;
    if !meta.is_file() || meta.len() != INPUT as u64 {
        return Err(invalid("expected one regular file of joint opening size"));
    }
    let mut file = File::open(path)?;
    let mut row = [0; INPUT];
    file.read_exact(&mut row)?;
    if file.read(&mut [0])? != 0 {
        return Err(invalid("extra bytes after joint opening"));
    }
    Ok((row, file))
}

// Only clean up a temporary name we created. Even a complete file left
// here by a crash is never consulted or promoted by a later writer.
struct Pending(PathBuf);

impl Pending {
    fn create(dir: &Path) -> io::Result<(Self, File)> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = dir.join(format!(".joint-{}-{n}", std::process::id()));
            match OpenOptions::new().write(true).create_new(true).mode(0o600).open(&path) {
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Ok(file) => return Ok((Self(path), file)),
                Err(e) => return Err(e),
            }
        }
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn install(dir: &Path, path: &Path, row: &[u8; INPUT]) -> io::Result<()> {
    let directory = File::open(dir)?;
    let replay = || {
        let (present, file) = read_row(path)?;
        if present != *row {
            return Err(io::Error::new(ErrorKind::AlreadyExists, "conflicting settlement opening"));
        }
        // The name may also have been restored from a backup.
        file.sync_all()?;
        directory.sync_all()
    };
    // A duplicate delivery needs no spare file or space for another copy.
    match replay() {
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        result => return result,
    }
    let (pending, mut file) = Pending::create(dir)?;
    file.write_all(row)?;
    file.sync_all()?;
    // Publish without replacement. A racing writer may already have
    // linked its file and stopped before syncing the directory.
    let linked = fs::hard_link(&pending.0, path);
    drop(pending);
    match linked {
        Ok(()) => directory.sync_all(),
        Err(e) if e.kind() == ErrorKind::AlreadyExists => replay(),
        Err(e) => Err(e),
    }
}

#[cfg(test)]
#[path = "on_solana_store_tests.rs"]
mod tests;

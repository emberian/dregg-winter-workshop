// SPDX-License-Identifier: AGPL-3.0-or-later
//! The file a [`BeltLatchState`] survives a crash in.

use std::cell::Cell;
use std::io;
use std::path::PathBuf;

use dsig_mldsa::ct::ct_eq_bytes;
use dsig_mldsa::keccak::init_cshake256;
use dsig_mldsa::wipe::SecretBytes;

use crate::locked_record::LockedRecord;
use crate::{BELT_LATCH_LATCHED_BYTES, BeltLatchState, finish};

const TAG_WAL_MAC: &[u8] = b"QSAG.BELT.LATCH.WAL.MAC/v3";
/// `generation (8, BE)`, then 64 zero bytes the MAC covers.
const HEADER_LEN: usize = 8 + 64;
const MAX_RECORD_BYTES: usize = HEADER_LEN + BELT_LATCH_LATCHED_BYTES + 32;

/// One write of a log: its count from genesis (`1`) and its MAC. Kept outside the log's disk, it is
/// the floor [`FsBeltWal::open_existing_at_least`] refuses to reopen below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LedgerCheckpoint {
    pub generation: u64,
    pub tag: [u8; 32],
}

/// Storage failure of an [`FsBeltWal`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalError {
    /// The write or its sync did not complete.
    Io,
    /// The stored record does not authenticate, or is not the one this handle wrote.
    Corrupt,
}

/// A log holding one [`BeltLatchState`]: exclusive process lock, write to a temporary file,
/// `fsync`, atomic rename, directory `fsync`.
///
/// The stored record is `generation (8, BE) || 0 (64) || state || tag`, with `tag` a `cSHAKE256`
/// MAC over `(wal_key, lock seal, generation, state)` under a secret `wal_key` kept apart from the
/// log. Genesis and recovery are separate entry points: nothing here falls back to an empty state,
/// so a deleted log is an error and never a new one. After any failure the handle refuses every
/// further use, since what reached the disk is unknown; reopen from disk.
pub struct FsBeltWal {
    record: LockedRecord,
    wal_key: SecretBytes<32>,
    checkpoint: LedgerCheckpoint,
    failed: Cell<Option<WalError>>,
}

impl std::fmt::Debug for FsBeltWal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FsBeltWal").finish_non_exhaustive()
    }
}

/// `leb128(fields) || (leb128(len) || field)*`; every field here is shorter than 128 bytes or, for
/// the state, at most two length bytes.
fn mac(wal_key: &[u8; 32], lock_seal: &[u8; 8], generation: u64, state: &[u8]) -> [u8; 32] {
    let mut sponge = init_cshake256(b"", TAG_WAL_MAC);
    sponge.absorb(&[6]);
    for field in [&wal_key[..], lock_seal, &generation.to_be_bytes(), &[0; 32], &[0; 32], state] {
        let mut len = field.len();
        while len >= 128 {
            sponge.absorb(&[0x80 | (len & 0x7F) as u8]);
            len >>= 7;
        }
        sponge.absorb(&[len as u8]);
        sponge.absorb(field);
    }
    finish(sponge)
}

fn invalid(what: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, what)
}

impl FsBeltWal {
    /// The checkpoint of the last write. Keep it outside this disk before releasing what it bound
    /// **and before the next write**: then no epoch releases two messages, whatever snapshot is put
    /// back (Lean `Dsig.Crypto.BeltLatch.one_message_per_epoch`). Kept only at releases, it does not
    /// say that (`tooth_floor_kept_only_at_release`).
    pub const fn checkpoint(&self) -> LedgerCheckpoint {
        self.checkpoint
    }

    fn unseal(&self, raw: &[u8]) -> Option<(LedgerCheckpoint, BeltLatchState)> {
        let (body, tag) = raw.split_at_checked(raw.len().checked_sub(32)?)?;
        let (header, state) = body.split_at_checked(HEADER_LEN)?;
        let generation = u64::from_be_bytes(header[..8].try_into().ok()?);
        if generation == 0 || header[8..].iter().any(|&b| b != 0) {
            return None;
        }
        let want = mac(&self.wal_key, &self.record.lock_seal(), generation, state);
        if !ct_eq_bytes(&want, tag) {
            return None;
        }
        Some((LedgerCheckpoint { generation, tag: want }, BeltLatchState::from_bytes(state)?))
    }

    fn write(&self, generation: u64, state: &BeltLatchState) -> io::Result<LedgerCheckpoint> {
        let state = state.to_bytes();
        let tag = mac(&self.wal_key, &self.record.lock_seal(), generation, &state);
        let mut out = Vec::with_capacity(MAX_RECORD_BYTES);
        out.extend_from_slice(&generation.to_be_bytes());
        out.extend_from_slice(&[0; 64]);
        out.extend_from_slice(&state);
        out.extend_from_slice(&tag);
        self.record.replace(&out)?;
        Ok(LedgerCheckpoint { generation, tag })
    }

    fn over(record: LockedRecord, wal_key: [u8; 32]) -> Self {
        Self {
            record,
            wal_key: SecretBytes::new(wal_key),
            checkpoint: LedgerCheckpoint { generation: 0, tag: [0; 32] },
            failed: Cell::new(None),
        }
    }

    /// Provision the log of a new key at `path` with an empty state. Fails if a log or its lock
    /// file is already there.
    pub fn provision_genesis(path: impl Into<PathBuf>, wal_key: [u8; 32]) -> io::Result<Self> {
        let mut wal = Self::over(LockedRecord::create_new(path)?, wal_key);
        wal.checkpoint = wal.write(1, &BeltLatchState::new_empty())?;
        Ok(wal)
    }

    /// Open (and lock) a provisioned log, refusing a record older than `floor` or a different
    /// record of the same generation.
    pub fn open_existing_at_least(
        path: impl Into<PathBuf>,
        wal_key: [u8; 32],
        floor: LedgerCheckpoint,
    ) -> io::Result<Self> {
        let mut wal = Self::over(LockedRecord::open_existing(path)?, wal_key);
        let raw = wal.record.read(MAX_RECORD_BYTES)?;
        let (found, _) = wal.unseal(&raw).ok_or_else(|| invalid("belt latch log failed authentication"))?;
        if found.generation < floor.generation
            || (found.generation == floor.generation && !ct_eq_bytes(&found.tag, &floor.tag))
        {
            return Err(invalid("belt latch log rolled back below checkpoint"));
        }
        wal.checkpoint = found;
        Ok(wal)
    }

    /// [`Self::open_existing_at_least`] with no floor: a missing log or lock file, or a record that
    /// fails the MAC, is still an error, but an older genuine snapshot is not noticed.
    pub fn open_existing(path: impl Into<PathBuf>, wal_key: [u8; 32]) -> io::Result<Self> {
        Self::open_existing_at_least(path, wal_key, LedgerCheckpoint { generation: 0, tag: [0; 32] })
    }

    pub(crate) fn fail(&self, error: WalError) -> WalError {
        self.failed.set(Some(error));
        error
    }

    /// The stored state, checked to be the one this handle opened or last wrote.
    pub fn load(&self) -> Result<BeltLatchState, WalError> {
        if let Some(error) = self.failed.get() {
            return Err(error);
        }
        let raw = self.record.read(MAX_RECORD_BYTES).map_err(|e| {
            self.fail(match e.kind() {
                io::ErrorKind::NotFound | io::ErrorKind::InvalidData => WalError::Corrupt,
                _ => WalError::Io,
            })
        })?;
        match self.unseal(&raw) {
            Some((found, state)) if found == self.checkpoint => Ok(state),
            _ => Err(self.fail(WalError::Corrupt)),
        }
    }

    /// Store `state` as the next generation and return only once it would survive a power loss.
    pub fn sync_persist(&mut self, state: &BeltLatchState) -> Result<(), WalError> {
        self.load()?;
        let next = self.checkpoint.generation.checked_add(1).ok_or(WalError::Corrupt)?;
        self.checkpoint = self.write(next, state).map_err(|_| self.fail(WalError::Io))?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BeltLatchRecord;
    use std::fs;

    const KEY: [u8; 32] = [0x5a; 32];

    fn scratch() -> (tempfile::TempDir, PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("belt.wal");
        (dir, path)
    }

    fn bound(epoch: u64) -> BeltLatchState {
        BeltLatchState::latched(BeltLatchRecord { epoch, msg_digest: [7; 32], retry_salt: [9; 32] }).unwrap()
    }

    fn kind<T: std::fmt::Debug>(r: io::Result<T>) -> io::ErrorKind {
        r.unwrap_err().kind()
    }

    #[test]
    fn genesis_is_once_only_and_reopening_keeps_the_state() {
        let (_dir, path) = scratch();
        assert_eq!(kind(FsBeltWal::open_existing(&path, KEY)), io::ErrorKind::NotFound);
        let mut wal = FsBeltWal::provision_genesis(&path, KEY).unwrap();
        assert_eq!(wal.load(), Ok(BeltLatchState::new_empty()));
        assert!(FsBeltWal::open_existing(&path, KEY).is_err(), "the log is locked while held");
        wal.sync_persist(&bound(5)).unwrap();
        assert_eq!(wal.checkpoint().generation, 2);
        drop(wal);
        assert_eq!(kind(FsBeltWal::provision_genesis(&path, KEY)), io::ErrorKind::AlreadyExists);
        assert_eq!(FsBeltWal::open_existing(&path, KEY).unwrap().load(), Ok(bound(5)));
    }

    #[test]
    fn a_deleted_log_is_an_error_and_never_a_new_one() {
        let (_dir, path) = scratch();
        let mut wal = FsBeltWal::provision_genesis(&path, KEY).unwrap();
        fs::remove_file(&path).unwrap();
        assert_eq!(wal.load(), Err(WalError::Corrupt));
        assert_eq!(wal.sync_persist(&bound(5)), Err(WalError::Corrupt), "a failed handle stays failed");
        drop(wal);
        assert_eq!(kind(FsBeltWal::open_existing(&path, KEY)), io::ErrorKind::NotFound);
        assert_eq!(kind(FsBeltWal::provision_genesis(&path, KEY)), io::ErrorKind::AlreadyExists);
    }

    #[test]
    fn the_record_is_bound_to_the_key_and_to_every_byte() {
        let (_dir, path) = scratch();
        drop(FsBeltWal::provision_genesis(&path, KEY).unwrap());
        assert_eq!(kind(FsBeltWal::open_existing(&path, [0x5b; 32])), io::ErrorKind::InvalidData);
        let raw = fs::read(&path).unwrap();
        for i in 0..raw.len() {
            let mut bad = raw.clone();
            bad[i] ^= 1;
            fs::write(&path, &bad).unwrap();
            assert_eq!(kind(FsBeltWal::open_existing(&path, KEY)), io::ErrorKind::InvalidData, "byte {i}");
        }
    }

    #[test]
    fn a_restored_snapshot_is_refused_at_the_floor_and_under_a_live_handle() {
        let (_dir, path) = scratch();
        let mut wal = FsBeltWal::provision_genesis(&path, KEY).unwrap();
        let genesis = fs::read(&path).unwrap();
        wal.sync_persist(&bound(5)).unwrap();
        let floor = wal.checkpoint();
        let latest = fs::read(&path).unwrap();
        fs::write(&path, &genesis).unwrap();
        assert_eq!(wal.sync_persist(&bound(6)), Err(WalError::Corrupt));
        drop(wal);
        assert_eq!(
            kind(FsBeltWal::open_existing_at_least(&path, KEY, floor)),
            io::ErrorKind::InvalidData
        );
        fs::write(&path, &latest).unwrap();
        assert_eq!(FsBeltWal::open_existing_at_least(&path, KEY, floor).unwrap().load(), Ok(bound(5)));
        let other = LedgerCheckpoint { tag: [1; 32], ..floor };
        assert!(FsBeltWal::open_existing_at_least(&path, KEY, other).is_err());
    }
}

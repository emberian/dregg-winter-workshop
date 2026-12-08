//! `DRGSPNS1` companion snapshots: atomic, hash-checked host state at a journal frame.

use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

use dsig_field::keccak::digest50_framed;

use super::{Dec, Digest50, SNAPSHOT_MAGIC, SpinedError, SpinedHost};

pub(super) struct LoadedSnapshot {
    pub(super) frame_idx: u64,
    pub(super) host: SpinedHost,
}

pub(super) fn path_for(journal: &Path) -> PathBuf {
    let mut path = journal.as_os_str().to_os_string();
    path.push(".snap");
    PathBuf::from(path)
}

fn temporary_path(snapshot: &Path) -> PathBuf {
    let mut path = snapshot.as_os_str().to_os_string();
    path.push(".tmp");
    PathBuf::from(path)
}

/// Read and authenticate a snapshot against the computed journal tag at its frame index.
/// Malformation is returned separately from I/O so the caller can fall back to full replay.
pub(super) fn read(
    journal: &Path,
    base: &SpinedHost,
    journal_heads: &[Digest50],
) -> Result<Option<LoadedSnapshot>, SpinedError> {
    let path = path_for(journal);
    let bytes = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    let minimum = SNAPSHOT_MAGIC.len() + 8 + 50 + 8 + 50;
    if bytes.len() < minimum || &bytes[..SNAPSHOT_MAGIC.len()] != SNAPSHOT_MAGIC {
        return Err(SpinedError::Malformed("snapshot magic or length"));
    }
    let checksum_at = bytes.len() - 50;
    let expected = digest50_framed(b"panzk-spined/snapshot/v1", &[&bytes[..checksum_at]]);
    if bytes[checksum_at..] != expected {
        return Err(SpinedError::Malformed("snapshot checksum"));
    }
    let mut d = Dec(&bytes[SNAPSHOT_MAGIC.len()..checksum_at]);
    let frame_idx = d.u64()?;
    let journal_head: Digest50 = d.arr()?;
    let index =
        usize::try_from(frame_idx).map_err(|_| SpinedError::Malformed("snapshot frame index"))?;
    if journal_heads.get(index) != Some(&journal_head) {
        return Err(SpinedError::Malformed(
            "snapshot frame index or journal chain head",
        ));
    }
    let state_len =
        usize::try_from(d.u64()?).map_err(|_| SpinedError::Malformed("snapshot state length"))?;
    let state = d.take(state_len)?;
    d.end()?;
    // A malformed snapshot is not a reason to panic during daemon startup. The caller discards
    // this error and performs a complete authenticated journal replay instead.
    let host = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        SpinedHost::from_snapshot_bytes(base, state)
    }))
    .map_err(|_| SpinedError::Malformed("snapshot host decoder panicked"))??;
    Ok(Some(LoadedSnapshot { frame_idx, host }))
}

/// Write `<journal>.snap` without ever exposing a partially written companion file.
pub(super) fn write(
    journal: &Path,
    frame_idx: u64,
    head: &Digest50,
    host: &SpinedHost,
) -> Result<(), SpinedError> {
    let state = host.snapshot_bytes()?;
    let mut bytes = SNAPSHOT_MAGIC.to_vec();
    bytes.extend_from_slice(&frame_idx.to_le_bytes());
    bytes.extend_from_slice(head);
    bytes.extend_from_slice(&(state.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&state);
    let checksum = digest50_framed(b"panzk-spined/snapshot/v1", &[&bytes]);
    bytes.extend_from_slice(&checksum);

    let snapshot = path_for(journal);
    let temporary = temporary_path(&snapshot);
    let mut file = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .open(&temporary)?;
    file.write_all(&bytes)?;
    file.sync_data()?;
    drop(file);
    std::fs::rename(&temporary, &snapshot)?;
    if let Some(parent) = snapshot
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
    {
        File::open(parent)?.sync_all()?;
    }
    Ok(())
}

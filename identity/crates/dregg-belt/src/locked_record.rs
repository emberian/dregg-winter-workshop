// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private file replaced atomically under an exclusive lock.
//!
//! The lock is a permanent `<path>.lock` beside the record, holding a random seal and its own
//! device and inode; the record repeats the seal. Every operation checks that the locked
//! descriptor is still what the name points at, so a copied or swapped lock file, a symlink, or a
//! file others may read is refused. The containing directory must be trusted. A crash between the
//! two creations of [`LockedRecord::create_new`] leaves a lock without a record, which neither
//! constructor accepts: a deleted record can never pass for a new one.

use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{self, Read, Write};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

const LOCK_MAGIC: &[u8; 8] = b"QSAGLCK1";
const RECORD_MAGIC: &[u8; 8] = b"QSAGREC1";
/// `magic (8) || seal (8)`.
const RECORD_HEADER: usize = 16;

pub(crate) struct LockedRecord {
    path: PathBuf,
    lock: File,
    /// `magic (8) || seal (8) || device (8, LE) || inode (8, LE)`.
    lock_header: [u8; 32],
    poisoned: AtomicBool,
}

fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid durable record or lock file")
}

fn beside(path: &Path, suffix: &str) -> PathBuf {
    let mut name = path.as_os_str().to_os_string();
    name.push(suffix);
    name.into()
}

/// The metadata of a private regular file at `path`, not following a link; `None` when absent.
fn private_metadata(path: &Path) -> io::Result<Option<Metadata>> {
    match fs::symlink_metadata(path) {
        Ok(meta) if !meta.is_file() => Err(invalid()),
        Ok(meta) if meta.mode() & 0o077 != 0 => Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "durable record and lock files must have private permissions",
        )),
        Ok(meta) => Ok(Some(meta)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

fn options() -> OpenOptions {
    let mut options = OpenOptions::new();
    options.mode(0o600).custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    options
}

/// `file` is the private regular file `path` names now.
fn check_named(file: &File, path: &Path) -> io::Result<Metadata> {
    let held = file.metadata()?;
    let named = private_metadata(path)?.ok_or_else(invalid)?;
    if (held.dev(), held.ino()) != (named.dev(), named.ino()) {
        return Err(invalid());
    }
    Ok(held)
}

fn sync_parent(path: &Path) -> io::Result<()> {
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    File::open(parent)?.sync_all()
}

impl LockedRecord {
    /// Create the lock of a record that does not exist yet. The record appears at the first
    /// [`Self::replace`].
    pub(crate) fn create_new(path: impl Into<PathBuf>) -> io::Result<Self> {
        let path = path.into();
        match fs::symlink_metadata(&path) {
            Ok(_) => return Err(io::Error::new(io::ErrorKind::AlreadyExists, "record already provisioned")),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        let name = beside(&path, ".lock");
        let mut lock = options().read(true).write(true).create_new(true).open(&name)?;
        lock.try_lock()?;
        let meta = check_named(&lock, &name)?;
        let mut lock_header = [0; 32];
        lock_header[..8].copy_from_slice(LOCK_MAGIC);
        getrandom::getrandom(&mut lock_header[8..16]).map_err(|e| io::Error::other(e.to_string()))?;
        lock_header[16..24].copy_from_slice(&meta.dev().to_le_bytes());
        lock_header[24..].copy_from_slice(&meta.ino().to_le_bytes());
        lock.write_all(&lock_header)?;
        lock.sync_all()?;
        sync_parent(&path)?;
        let record = Self { path, lock, lock_header, poisoned: AtomicBool::new(false) };
        record.check_lock()?;
        Ok(record)
    }

    /// Lock an existing record; creates nothing. `NotFound` means the record itself is absent; a
    /// record without its lock file is `InvalidData`.
    pub(crate) fn open_existing(path: impl Into<PathBuf>) -> io::Result<Self> {
        let path = path.into();
        private_metadata(&path)?.ok_or(io::ErrorKind::NotFound)?;
        let name = beside(&path, ".lock");
        private_metadata(&name)?.ok_or_else(invalid)?;
        let lock = options().read(true).write(true).open(&name)?;
        lock.try_lock()?;
        let meta = check_named(&lock, &name)?;
        let mut lock_header = [0; 32];
        lock.read_exact_at(&mut lock_header, 0).map_err(|_| invalid())?;
        if &lock_header[..8] != LOCK_MAGIC
            || lock_header[16..24] != meta.dev().to_le_bytes()
            || lock_header[24..] != meta.ino().to_le_bytes()
        {
            return Err(invalid());
        }
        let record = Self { path, lock, lock_header, poisoned: AtomicBool::new(false) };
        record.check_lock()?;
        Ok(record)
    }

    pub(crate) fn lock_seal(&self) -> [u8; 8] {
        self.lock_header[8..16].try_into().expect("eight bytes")
    }

    fn record_header(&self) -> [u8; RECORD_HEADER] {
        let mut header = [0; RECORD_HEADER];
        header[..8].copy_from_slice(RECORD_MAGIC);
        header[8..].copy_from_slice(&self.lock_seal());
        header
    }

    fn check_lock(&self) -> io::Result<()> {
        if self.poisoned.load(Ordering::SeqCst) {
            return Err(io::Error::other("durable record handle is poisoned"));
        }
        let mut header = [0; 32];
        self.lock.read_exact_at(&mut header, 0)?;
        let len = check_named(&self.lock, &beside(&self.path, ".lock"))?.len();
        if len != 32 || header != self.lock_header {
            return Err(invalid());
        }
        Ok(())
    }

    /// The payload, refused before it is read when longer than `max_bytes`.
    pub(crate) fn read(&self, max_bytes: usize) -> io::Result<Vec<u8>> {
        self.check_lock()?;
        private_metadata(&self.path)?;
        let mut file = options().read(true).open(&self.path)?;
        let len = check_named(&file, &self.path)?.len();
        let payload = len.checked_sub(RECORD_HEADER as u64).ok_or_else(invalid)?;
        if payload > max_bytes as u64 {
            return Err(invalid());
        }
        let mut header = [0; RECORD_HEADER];
        file.read_exact(&mut header)?;
        if header != self.record_header() {
            return Err(invalid());
        }
        let mut bytes = vec![0; payload as usize];
        file.read_exact(&mut bytes)?;
        if check_named(&file, &self.path)?.len() != len {
            return Err(invalid());
        }
        self.check_lock()?;
        Ok(bytes)
    }

    /// Replace the payload atomically and sync it. Any failure poisons this handle for good.
    pub(crate) fn replace(&self, bytes: &[u8]) -> io::Result<()> {
        let result = self.try_replace(bytes);
        if result.is_err() {
            self.poisoned.store(true, Ordering::SeqCst);
        }
        result
    }

    fn try_replace(&self, bytes: &[u8]) -> io::Result<()> {
        self.check_lock()?;
        private_metadata(&self.path)?;
        let name = beside(&self.path, ".tmp");
        if private_metadata(&name)?.is_some() {
            fs::remove_file(&name)?;
        }
        let mut file = options().write(true).create_new(true).open(&name)?;
        file.write_all(&self.record_header())?;
        file.write_all(bytes)?;
        file.sync_all()?;
        check_named(&file, &name)?;
        self.check_lock()?;
        fs::rename(&name, &self.path)?;
        check_named(&file, &self.path)?;
        sync_parent(&self.path)?;
        self.check_lock()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{PermissionsExt, symlink};

    fn scratch() -> (tempfile::TempDir, PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("record");
        (dir, path)
    }

    #[test]
    fn a_stale_temporary_is_replaced_and_a_copied_lock_is_refused() {
        let (_dir, path) = scratch();
        let first = LockedRecord::create_new(&path).unwrap();
        first.replace(b"first").unwrap();
        assert!(LockedRecord::open_existing(&path).is_err(), "held");
        let seal = first.lock_seal();
        drop(first);
        let second = LockedRecord::open_existing(&path).unwrap();
        assert_eq!(second.lock_seal(), seal);
        options().write(true).create_new(true).open(beside(&path, ".tmp")).unwrap().write_all(b"stale").unwrap();
        second.replace(b"second").unwrap();
        assert_eq!(second.read(6).unwrap(), b"second");
        assert_eq!(second.read(5).unwrap_err().kind(), io::ErrorKind::InvalidData);
        let lock = beside(&path, ".lock");
        let old = beside(&path, ".old-lock");
        fs::rename(&lock, &old).unwrap();
        fs::copy(&old, &lock).unwrap();
        assert!(second.read(6).is_err(), "the held descriptor is no longer the named lock");
        drop(second);
        assert!(LockedRecord::open_existing(&path).is_err());
        fs::remove_file(&lock).unwrap();
        assert_eq!(LockedRecord::open_existing(&path).err().unwrap().kind(), io::ErrorKind::InvalidData);
    }

    #[test]
    fn links_and_shared_permissions_are_refused_without_touching_targets() {
        for suffix in [".lock", ".tmp", ""] {
            let (dir, path) = scratch();
            let target = dir.path().join("target");
            fs::write(&target, b"untouched").unwrap();
            if suffix == ".lock" {
                symlink(&target, beside(&path, suffix)).unwrap();
                assert!(LockedRecord::create_new(&path).is_err());
            } else {
                let record = LockedRecord::create_new(&path).unwrap();
                symlink(&target, beside(&path, suffix)).unwrap();
                assert!(record.replace(b"bad").is_err());
            }
            assert_eq!(fs::read(&target).unwrap(), b"untouched");
        }
        let (_dir, path) = scratch();
        let record = LockedRecord::create_new(&path).unwrap();
        record.replace(b"x").unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o644)).unwrap();
        assert_eq!(record.read(1).unwrap_err().kind(), io::ErrorKind::PermissionDenied);
    }

    #[test]
    fn a_failed_replace_poisons_the_handle_and_keeps_the_committed_record() {
        let (_dir, path) = scratch();
        let record = LockedRecord::create_new(&path).unwrap();
        record.replace(b"committed").unwrap();
        let tmp = beside(&path, ".tmp");
        fs::create_dir(&tmp).unwrap();
        assert!(record.replace(b"lost").is_err());
        fs::remove_dir(&tmp).unwrap();
        assert!(record.read(16).is_err() && record.replace(b"retry").is_err());
        drop(record);
        assert_eq!(LockedRecord::open_existing(&path).unwrap().read(16).unwrap(), b"committed");
    }
}

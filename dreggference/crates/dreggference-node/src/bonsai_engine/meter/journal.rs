//! One snapshot per lease and role in a private local directory. The lock
//! stays on a separate inode across atomic replacement. A checksum detects
//! torn or misrouted files. The directory must be trusted against rollback.
use super::{engine_err, InferenceError};
use std::{
    fs::{File, OpenOptions},
    io::{self, Write},
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;

pub(super) struct Journal {
    path: PathBuf,
    directory: File,
    _lock: File,
    binding: [u8; 32],
}

fn error(e: impl std::fmt::Display) -> InferenceError {
    engine_err(format!("meter journal: {e}"))
}

impl Journal {
    pub fn lock(
        path: &Path,
        role: &[u8],
        scope: &[u8; 32],
        tag: &[u8; 32],
    ) -> Result<Self, InferenceError> {
        let mut lock_path = path.as_os_str().to_owned();
        lock_path.push(".lock");
        let lock = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(lock_path)
            .map_err(error)?;
        lock.try_lock().map_err(error)?;
        let mut h = blake3::Hasher::new_derive_key("DRGPAYW/inference-journal/v1");
        h.update(role).update(scope).update(tag);
        Ok(Self {
            path: path.into(),
            _lock: lock,
            binding: h.finalize().into(),
            directory: File::open(parent(path)).map_err(error)?,
        })
    }

    pub fn read(&self) -> Result<Vec<u8>, InferenceError> {
        let mut data = std::fs::read(&self.path).map_err(error)?;
        let len = data
            .len()
            .checked_sub(32)
            .ok_or_else(|| error("truncated snapshot"))?;
        if blake3::keyed_hash(&self.binding, &data[..len]).as_bytes() != &data[len..] {
            return Err(error("wrong channel, role or damaged snapshot"));
        }
        data.truncate(len);
        Ok(data)
    }

    pub fn save(&self, parts: &[&[u8]], create: bool) -> Result<(), InferenceError> {
        self.replace(parts, create).map_err(error)
    }

    fn replace(&self, parts: &[&[u8]], create: bool) -> io::Result<()> {
        let mut tmp = NamedTempFile::new_in(parent(&self.path))?;
        let mut h = blake3::Hasher::new_keyed(&self.binding);
        for part in parts {
            h.update(part);
            tmp.write_all(part)?;
        }
        tmp.write_all(h.finalize().as_bytes())?;
        tmp.as_file().sync_all()?;
        if create {
            tmp.persist_noclobber(&self.path)?;
        } else {
            tmp.persist(&self.path)?;
        }
        self.directory.sync_all()
    }
}

fn parent(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

// Persist the signed evidence before the corresponding payment word can
// leave the buyer. An interrupted publication can only repeat identical bytes.
impl Journal {
    pub(super) fn retain_receipt(&self, step: u64, bytes: &[u8]) -> Result<(), InferenceError> {
        let mut name = self.path.as_os_str().to_owned();
        name.push(format!(".step-{step}.receipt"));
        let path = PathBuf::from(name);
        if path.try_exists().map_err(error)? {
            let meta = path.symlink_metadata().map_err(error)?;
            if !meta.is_file()
                || meta.len() != bytes.len() as u64
                || std::fs::read(&path).map_err(error)? != bytes
            {
                return Err(engine_err("retained worker receipt changed"));
            }
        } else {
            let mut file = NamedTempFile::new_in(parent(&path)).map_err(error)?;
            file.write_all(bytes).map_err(error)?;
            file.as_file().sync_all().map_err(error)?;
            file.persist_noclobber(path).map_err(error)?;
        }
        self.directory.sync_all().map_err(error)
    }
}

//! The only mutable commit point is a small head in the independent trust root.
//! The lock is on that stable directory, never on the file replaced by rename.
//! A crash before the rename leaves unreachable immutable blobs. A retry can
//! read the previous head and safely replay local work with no external effect.
use super::{hex, pin, read, Host, Record, Result, Word};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File},
    io::{ErrorKind, Read, Write},
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::Path,
};
use tempfile::NamedTempFile;
use zeroize::Zeroizing;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Head {
    form: String,
    checkpoint: String,
    record: String,
}

pub(super) struct Store<'a> {
    pub state: &'a Path,
    trust: &'a Path,
    _lock: File,
}

fn bounded(path: &Path, limit: u64) -> Result<Vec<u8>> {
    if !path.symlink_metadata()?.is_file() {
        return Err("expected regular record".into());
    }
    let mut bytes = Vec::new();
    File::open(path)?.take(limit + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > limit {
        return Err("record too large".into());
    }
    Ok(bytes)
}

fn durable(dir: &Path, data: &[u8]) -> Result<NamedTempFile> {
    let mut file = NamedTempFile::new_in(dir)?;
    file.write_all(data)?;
    file.as_file().sync_all()?;
    Ok(file)
}

impl<'a> Store<'a> {
    pub fn open(state: &'a Path, trust: &'a Path, read_only: bool) -> Result<Self> {
        let private = |path: &Path| -> Result<_> {
            let meta = path.symlink_metadata()?;
            if !meta.is_dir() || meta.mode() & 0o077 != 0 {
                return Err("private directory required".into());
            }
            Ok((meta.dev(), meta.ino()))
        };
        if private(state)? == private(trust)? {
            return Err("head and backup must be separate".into());
        }
        let lock = File::open(trust)?;
        if read_only {
            lock.lock_shared()?;
        } else {
            lock.lock()?;
        }
        Ok(Self {
            state,
            trust,
            _lock: lock,
        })
    }

    pub fn seed(&self, create: bool) -> Result<Zeroizing<Word>> {
        use rand_core::{OsRng, RngCore};
        let path = self.trust.join("checker.seed");
        if create && !path.try_exists()? {
            let mut seed = Zeroizing::new([0u8; 32]);
            OsRng.fill_bytes(seed.as_mut());
            durable(self.trust, seed.as_ref())?.persist_noclobber(&path)?;
            File::open(self.trust)?.sync_all()?;
        }
        let meta = path.symlink_metadata()?;
        if !meta.is_file() || meta.mode() & 0o077 != 0 || meta.len() != 32 {
            return Err("wrong checker secret file".into());
        }
        let mut seed = Zeroizing::new([0u8; 32]);
        File::open(path)?.read_exact(seed.as_mut())?;
        Ok(seed)
    }

    pub fn put(&self, data: &[u8]) -> Result<String> {
        let hash = hex(&Sha256::digest(data));
        self.persist(&hash, data)?;
        Ok(hash)
    }

    fn persist(&self, name: &str, data: &[u8]) -> Result<()> {
        let path = self.state.join(name);
        match durable(self.state, data)?.persist_noclobber(&path) {
            Ok(_) => (),
            Err(e) if e.error.kind() == ErrorKind::AlreadyExists => {
                if bounded(&path, data.len() as u64)? != data {
                    return Err("conflicting immutable record".into());
                }
            }
            Err(e) => return Err(e.into()),
        }
        File::open(self.state)?.sync_all()?;
        Ok(())
    }

    pub fn blob(&self, hash: &str) -> Result<Vec<u8>> {
        let _ = pin::<32>(hash)?;
        let data = bounded(&self.state.join(hash), 16 << 20)?;
        if hex(&Sha256::digest(&data)) != hash {
            return Err("changed record under pinned digest".into());
        }
        Ok(data)
    }

    pub fn host(&self, base: &Host, checkpoint: &str) -> Result<Host> {
        let pin = pin::<50>(checkpoint)?;
        let image = bounded(&self.state.join(checkpoint), 8 << 20)?;
        Ok(Host::restore_checkpoint(base, &image, &pin)
            .map_err(|e| format!("cannot restore Bushel: {e:?}"))?)
    }

    pub fn load(&self) -> Result<Option<Record>> {
        let path = self.trust.join("head.json");
        if !path.try_exists()? {
            return Ok(None);
        }
        let head: Head = read(&path, 1024)?;
        let record: Record = serde_json::from_slice(&self.blob(&head.record)?)?;
        if record.form != head.form || record.checkpoint != head.checkpoint {
            return Err("head mismatch".into());
        }
        Ok(Some(record))
    }

    /// A receipt reader needs the authenticated current and parked images.
    /// Supply the head independently. Never pack the trust root, raw query,
    /// membrane fill proof or checker material with this archive.
    pub fn export(&self, record: &Record, dest: &Path) -> Result<()> {
        let parked = record.parked.as_deref().ok_or("charge is still pending")?;
        let parent = dest
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        if dest.try_exists()? {
            return Err("export requires a new directory".into());
        }
        let stage = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(parent)?;
        let archive = Store {
            state: stage.path(),
            trust: self.trust,
            _lock: self._lock.try_clone()?,
        };
        archive.put(&serde_json::to_vec(record)?)?;
        for name in [parked, &record.checkpoint] {
            archive.persist(name, &bounded(&self.state.join(name), 8 << 20)?)?;
        }
        archive.load()?.ok_or("missing head")?.report(&archive)?;
        fs::rename(stage.path(), dest)?;
        File::open(parent)?.sync_all()?;
        Ok(())
    }

    pub fn publish(&self, host: &Host, record: &mut Record) -> Result<()> {
        let (bytes, checkpoint) = host
            .export_checkpoint()
            .map_err(|e| format!("cannot encode Bushel: {e:?}"))?;
        record.checkpoint = hex(&checkpoint);
        self.persist(&record.checkpoint, &bytes)?;
        let head = Head {
            form: record.form.clone(),
            checkpoint: record.checkpoint.clone(),
            record: self.put(&serde_json::to_vec(&record)?)?,
        };
        durable(self.trust, &serde_json::to_vec(&head)?)?.persist(self.trust.join("head.json"))?;
        File::open(self.trust)?.sync_all()?;
        Ok(())
    }
}

//! Private paired checkpoint. One exclusive local writer in a trusted
//! directory. The current and preceding snapshots occupy alternating files.
//! Publish each pin independently before exposing the corresponding effect.
//! Only the caller can establish pin freshness and verify sealed contents,
//! authority and funding. Possession of these files grants no authority.
use dreggference_wire::receipt::sha256;
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;
use zeroize::Zeroizing;

type Word = [u8; 32];
const MAGIC: &[u8; 8] = b"DRGCP001";
const DOMAIN: &[u8] = b"dreggference/paid-service/checkpoint/v1";
const HEADER: usize = 8 + 3 * 32 + 2 * 4;
const FRONTIER: usize = 4096;
const CONTROLLER: usize = 2 << 20;
const LIMIT: usize = HEADER + FRONTIER + CONTROLLER;

pub struct Checkpoint {
    pub frontier: Vec<u8>,
    pub controller: Vec<u8>,
}
pub struct CheckpointStore {
    paths: [PathBuf; 2],
    directory: File,
    lock: File,
    scope: Word,
    lease: Word,
    heads: [Option<Word>; 2],
    current: Option<usize>,
}

fn sibling(path: &Path, suffix: &str) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(suffix);
    name.into()
}

fn private(path: &Path, lock: bool) -> Result<Option<File>, String> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(lock).create(lock).truncate(false);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    let f = match opts.open(path) {
        Ok(f) => f,
        Err(e) if !lock && e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(_) => return Err("cannot open checkpoint or lock".into()),
    };
    let meta = f.metadata().map_err(|_| "cannot inspect checkpoint")?;
    if !meta.is_file() {
        return Err("expected regular checkpoint file".into());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if meta.mode() & 0o077 != 0 || meta.nlink() != 1 {
            return Err("expected unshared owner-only file".into());
        }
    }
    Ok(Some(f))
}

type Image = Zeroizing<Vec<u8>>;
fn read(path: &Path) -> Result<Option<Image>, String> {
    let Some(f) = private(path, false)? else {
        return Ok(None);
    };
    let n = f.metadata().map_err(|_| "cannot inspect checkpoint")?.len();
    if !(HEADER as u64..=LIMIT as u64).contains(&n) {
        return Err("invalid checkpoint length".into());
    }
    let mut bytes = Zeroizing::new(Vec::with_capacity(n as usize));
    f.take(LIMIT as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|_| "cannot read checkpoint")?;
    if bytes.len() as u64 != n {
        return Err("checkpoint changed while reading".into());
    }
    Ok(Some(bytes))
}
fn digest(bytes: &Image) -> Word {
    sha256(&[DOMAIN, bytes.as_slice()])
}

fn decode(bytes: &[u8], scope: Word, lease: Word) -> Result<(&[u8], &[u8]), String> {
    if bytes.len() < HEADER
        || &bytes[..8] != MAGIC
        || bytes[8..40] != scope
        || bytes[40..72] != lease
    {
        return Err("wrong checkpoint format, scope or lease".into());
    }
    let a = u32::from_le_bytes(bytes[104..108].try_into().unwrap()) as usize;
    let b = u32::from_le_bytes(bytes[108..HEADER].try_into().unwrap()) as usize;
    if !(1..=FRONTIER).contains(&a)
        || !(1..=CONTROLLER).contains(&b)
        || HEADER + a + b != bytes.len()
    {
        return Err("invalid checkpoint payload lengths".into());
    }
    Ok(bytes[HEADER..].split_at(a))
}

impl CheckpointStore {
    fn locked(path: &Path, scope: Word, lease: Word) -> Result<Self, String> {
        if scope == [0; 32] || lease == [0; 32] {
            return Err("missing checkpoint scope or lease".into());
        }
        let name = path.file_name().ok_or("missing checkpoint name")?;
        if name.as_encoded_bytes().ends_with(b".lock")
            || name.as_encoded_bytes().ends_with(b".previous")
        {
            return Err("reserved checkpoint suffix".into());
        }
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."))
            .canonicalize()
            .map_err(|_| "missing checkpoint directory")?;
        let directory = File::open(&parent).map_err(|_| "cannot open checkpoint directory")?;
        let primary = parent.join(name);
        let lock = private(&sibling(&primary, ".lock"), true)?.ok_or("missing lock")?;
        lock.try_lock().map_err(|_| "checkpoint already in use")?;
        let alternate = sibling(&primary, ".previous");
        Ok(Self {
            paths: [primary, alternate],
            directory,
            lock,
            scope,
            lease,
            heads: [None; 2],
            current: None,
        })
    }

    pub fn create(path: &Path, scope: Word, lease: Word) -> Result<Self, String> {
        let store = Self::locked(path, scope, lease)?;
        for file in &store.paths {
            if !matches!(fs::symlink_metadata(file),Err(e) if e.kind()==std::io::ErrorKind::NotFound)
            {
                return Err("checkpoint already exists or inaccessible".into());
            }
        }
        Ok(store)
    }

    /// Select exactly the independently authenticated pin. Never choose a
    /// snapshot by modification time, local file order, or embedded counter.
    pub fn resume(
        path: &Path,
        scope: Word,
        lease: Word,
        pin: Word,
    ) -> Result<(Self, Checkpoint), String> {
        if pin == [0; 32] {
            return Err("missing independent checkpoint pin".into());
        }
        let mut store = Self::locked(path, scope, lease)?;
        let mut selected = None;
        let mut prior = [[0u8; 32]; 2];
        for i in 0..2 {
            if let Some(bytes) = read(&store.paths[i])? {
                let (frontier, controller) = decode(&bytes, scope, lease)?;
                prior[i].copy_from_slice(&bytes[72..104]);
                let hash = digest(&bytes);
                store.heads[i] = Some(hash);
                if hash == pin {
                    if selected.is_some() {
                        return Err("ambiguous checkpoint slots".into());
                    }
                    selected = Some(Checkpoint {
                        frontier: frontier.to_vec(),
                        controller: controller.to_vec(),
                    });
                    store.current = Some(i);
                }
            }
        }
        // A stale file from another branch must never become our overwrite target.
        if let [Some(a), Some(b)] = store.heads {
            if prior[0] != b && prior[1] != a {
                return Err("unrelated checkpoint slots".into());
            }
        }
        Ok((
            store,
            selected.ok_or("checkpoint does not match retained pin")?,
        ))
    }

    /// Replace only the unselected slot. The prior independent pin remains
    /// recoverable until the next call. Do not save again or expose a new
    /// effect until the returned pin is durably published.
    pub fn save(&mut self, frontier: &[u8], controller: &[u8]) -> Result<Word, String> {
        if !(1..=FRONTIER).contains(&frontier.len())
            || !(1..=CONTROLLER).contains(&controller.len())
        {
            return Err("invalid checkpoint payload lengths".into());
        }
        let prior = self.current.and_then(|i| self.heads[i]).unwrap_or_default();
        let a = (frontier.len() as u32).to_le_bytes();
        let b = (controller.len() as u32).to_le_bytes();
        let parts: [&[u8]; 8] = [
            MAGIC,
            &self.scope,
            &self.lease,
            &prior,
            &a,
            &b,
            frontier,
            controller,
        ];
        let head = sha256(&[
            DOMAIN,
            MAGIC,
            &self.scope,
            &self.lease,
            &prior,
            &a,
            &b,
            frontier,
            controller,
        ]);
        let target = self.current.map_or(0, |i| 1 - i);
        let path = &self.paths[target];
        let mut tmp = NamedTempFile::new_in(path.parent().ok_or("missing checkpoint directory")?)
            .map_err(|_| "cannot stage checkpoint")?;
        for part in parts {
            tmp.write_all(part).map_err(|_| "cannot write checkpoint")?;
        }
        tmp.as_file()
            .sync_all()
            .map_err(|_| "cannot sync checkpoint")?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let held = self.lock.metadata().map_err(|_| "lost checkpoint lock")?;
            let named = fs::symlink_metadata(sibling(&self.paths[0], ".lock"))
                .map_err(|_| "missing checkpoint lock")?;
            if held.nlink() != 1 || held.ino() != named.ino() || held.dev() != named.dev() {
                return Err("checkpoint lock replaced".into());
            }
        }
        for i in 0..2 {
            if read(&self.paths[i])?.as_ref().map(digest) != self.heads[i] {
                return Err("checkpoint changed beneath writer".into());
            }
        }
        if self.heads[target].is_some() {
            tmp.persist(path).map_err(|_| "cannot replace checkpoint")?;
        } else {
            tmp.persist_noclobber(path)
                .map_err(|_| "cannot create checkpoint")?;
        }
        self.directory
            .sync_all()
            .map_err(|_| "cannot sync checkpoint directory")?;
        self.heads[target] = Some(head);
        self.current = Some(target);
        Ok(head)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const S: Word = [11; 32];
    const L: Word = [22; 32];

    #[test]
    fn interrupted_pin_publication_retains_exact_prior_pair() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("controller");
        let mut writer = CheckpointStore::create(&path, S, L).unwrap();
        let first = writer.save(b"ab", b"c").unwrap();
        assert!(CheckpointStore::resume(&path, S, L, first).is_err());
        let uncommitted = writer.save(b"a", b"bc").unwrap();
        assert_ne!(first, uncommitted);
        drop(writer);
        assert!(CheckpointStore::create(&path, S, L).is_err());
        assert!(CheckpointStore::resume(&path, L, S, first).is_err());
        assert!(CheckpointStore::resume(&path, S, L, [99; 32]).is_err());
        let (mut writer, old) = CheckpointStore::resume(&path, S, L, first).unwrap();
        assert_eq!(old.frontier, b"ab");
        assert_eq!(old.controller, b"c");
        let second = writer.save(b"ab", b"c").unwrap();
        assert_ne!(first, second);
        drop(writer);
        assert!(CheckpointStore::resume(&path, S, L, uncommitted).is_err());
        let (mut writer, _) = CheckpointStore::resume(&path, S, L, second).unwrap();
        let third = writer.save(b"three", b"last").unwrap();
        drop(writer);
        assert!(CheckpointStore::resume(&path, S, L, first).is_err());
        let (_, body) = CheckpointStore::resume(&path, S, L, third).unwrap();
        assert_eq!(body.controller, b"last");
    }

    #[test]
    fn stale_writer_and_bad_frames_fail_closed() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("store");
        assert!(CheckpointStore::create(&path, S, [0; 32]).is_err());
        let mut writer = CheckpointStore::create(&path, S, L).unwrap();
        assert!(writer.save(&[], b"data").is_err());
        assert!(writer.save(&[1; FRONTIER + 1], b"data").is_err());
        assert!(writer.save(b"context", &vec![1; CONTROLLER + 1]).is_err());
        let pin = writer.save(b"a", b"b").unwrap();
        let mut data = fs::read(&path).unwrap();
        data.push(0);
        fs::write(&path, &data).unwrap();
        assert!(writer.save(b"other", b"state").is_err());
        drop(writer);
        assert!(CheckpointStore::resume(&path, S, L, pin).is_err());
        assert!(CheckpointStore::resume(&path, S, L, sha256(&[DOMAIN, &data])).is_err());
        data.truncate(HEADER - 1);
        fs::write(&path, &data).unwrap();
        assert!(CheckpointStore::resume(&path, S, L, pin).is_err());
    }

    #[test]
    fn unrelated_snapshot_cannot_be_overwritten() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("store");
        let other = dir.path().join("other");
        let mut first = CheckpointStore::create(&path, S, L).unwrap();
        let pin = first.save(b"first", b"body").unwrap();
        drop(first);
        let mut fork = CheckpointStore::create(&other, S, L).unwrap();
        fork.save(b"second", b"body").unwrap();
        drop(fork);
        fs::rename(other, sibling(&path, ".previous")).unwrap();
        assert!(CheckpointStore::resume(&path, S, L, pin).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn refuses_public_links_and_replaced_lock() {
        use std::os::unix::fs::{symlink, PermissionsExt};
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("store");
        let mut writer = CheckpointStore::create(&path, S, L).unwrap();
        let pin = writer.save(b"private", b"state").unwrap();
        let lock = sibling(&path, ".lock");
        fs::remove_file(&lock).unwrap();
        let other = CheckpointStore::resume(&path, S, L, pin).unwrap();
        assert!(writer.save(b"sibling", b"write").is_err());
        drop(other);
        drop(writer);
        let alias = dir.path().join("copy");
        symlink(&path, &alias).unwrap();
        assert!(CheckpointStore::resume(&alias, S, L, pin).is_err());
        fs::set_permissions(&path, fs::Permissions::from_mode(0o644)).unwrap();
        assert!(CheckpointStore::resume(&path, S, L, pin).is_err());
    }
}

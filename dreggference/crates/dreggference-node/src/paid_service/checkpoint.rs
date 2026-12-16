//! Private paired checkpoint. One exclusive local writer in a trusted
//! directory. The current and preceding snapshots occupy alternating files.
//! Publish each pin independently before exposing the corresponding effect.
//! Only the caller can establish pin freshness and verify sealed contents,
//! authority and funding. Possession of these files grants no authority.
//!
//! The first record can bind an approved pre-funding intent to the proposed
//! note commitment. Publish its pin before exposing a funding request. Later
//! records can carry a confirmed admission and a pending buyer decision. The
//! consumer checks the phase, grant, bank slot and leaf index. A pre-funding
//! record never implies that any funds were actually deposited.
use dreggference_wire::receipt::sha256;
use std::{
    fs::{self, File, OpenOptions},
    io::{self, IoSlice, Read, Write},
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;
use zeroize::{Zeroize, Zeroizing};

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
    poisoned: bool,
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
    let Some(mut f) = private(path, false)? else {
        return Ok(None);
    };
    let n = f.metadata().map_err(|_| "cannot inspect checkpoint")?.len();
    if !(HEADER as u64..=LIMIT as u64).contains(&n) {
        return Err("invalid checkpoint length".into());
    }
    // An exact read never doubles the allocation to discover EOF on
    // a maximum-sized image. Reject both shrinkage and growth.
    let mut bytes = Zeroizing::new(vec![0u8; n as usize]);
    f.read_exact(bytes.as_mut_slice())
        .map_err(|_| "cannot read checkpoint")?;
    let mut sentinel = [0u8; 1];
    if f.read(&mut sentinel)
        .map_err(|_| "cannot check checkpoint length")?
        != 0
    {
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

/// One writev on native files in the usual case. A short write can
/// straddle the context/controller boundary. Preserve the v1 wire exactly.
fn stage(out: &mut impl Write, parts: &[&[u8]; 8]) -> io::Result<usize> {
    let mut buffers = parts.each_ref().map(|part| IoSlice::new(*part));
    let mut pending = &mut buffers[..];
    let mut calls = 0;
    while !pending.is_empty() {
        calls += 1;
        match out.write_vectored(pending) {
            Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
            Ok(written) => IoSlice::advance_slices(&mut pending, written),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    Ok(calls)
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
            poisoned: false,
        })
    }

    fn check_lock(&self) -> Result<(), String> {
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
        Ok(())
    }

    pub fn create(path: &Path, scope: Word, lease: Word) -> Result<Self, String> {
        let store = Self::locked(path, scope, lease)?;
        for file in &store.paths {
            if !matches!(fs::symlink_metadata(file),Err(e) if e.kind()==std::io::ErrorKind::NotFound)
            {
                return Err("checkpoint already exists or inaccessible".into());
            }
        }
        store.check_lock()?;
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
            if let Some(mut bytes) = read(&store.paths[i])? {
                let (frontier, controller) = decode(&bytes, scope, lease)?;
                prior[i].copy_from_slice(&bytes[72..104]);
                if i == 1 && prior[i] == [0; 32] {
                    return Err("initial checkpoint in wrong slot".into());
                }
                let hash = digest(&bytes);
                store.heads[i] = Some(hash);
                if hash == pin {
                    if selected.is_some() {
                        return Err("ambiguous checkpoint slots".into());
                    }
                    // Reuse the bounded image for the larger payload. Erase
                    // the duplicate tail before transferring the allocation.
                    let len = controller.len();
                    let frontier = frontier.to_vec();
                    bytes.copy_within(HEADER + frontier.len().., 0);
                    bytes[len..].zeroize();
                    bytes.truncate(len);
                    selected = Some(Checkpoint {
                        frontier,
                        controller: std::mem::take(&mut *bytes),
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
        store.check_lock()?;
        Ok((
            store,
            selected.ok_or("checkpoint does not match retained pin")?,
        ))
    }

    /// Replace only the unselected slot. The prior independent pin remains
    /// recoverable until the next call. Do not save again or expose a new
    /// effect until the returned pin is durably published.
    pub fn save(&mut self, frontier: &[u8], controller: &[u8]) -> Result<Word, String> {
        if self.poisoned {
            return Err("checkpoint write interrupted, reopen with independent pin".into());
        }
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
        let mut hashed: [&[u8]; 9] = [DOMAIN; 9];
        hashed[1..].copy_from_slice(&parts);
        let head = sha256(&hashed);
        let target = self.current.map_or(0, |i| 1 - i);
        let path = &self.paths[target];
        let mut tmp = NamedTempFile::new_in(path.parent().ok_or("missing checkpoint directory")?)
            .map_err(|_| "cannot stage checkpoint")?;
        stage(tmp.as_file_mut(), &parts).map_err(|_| "cannot write checkpoint")?;
        tmp.as_file()
            .sync_all()
            .map_err(|_| "cannot sync checkpoint")?;
        self.check_lock()?;
        for i in 0..2 {
            if read(&self.paths[i])?.as_ref().map(digest) != self.heads[i] {
                return Err("checkpoint changed beneath writer".into());
            }
        }
        // A failure from this point may have replaced a slot. Force a fresh
        // pin lookup before allowing any subsequent write in that case.
        self.poisoned = true;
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
        self.poisoned = false;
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

    #[test]
    fn prefunding_admission_survives_both_publication_windows() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("approval");
        let mut store = CheckpointStore::create(&path, S, L).unwrap();
        // The independently retained intent is the only recovery point
        // before the bank response and controller state become durable.
        let intent = store.save(b"unfunded", b"approved terms").unwrap();
        let uncommitted = store.save(b"index 7", b"pending 1").unwrap();
        drop(store);
        let (mut store, checkpoint) = CheckpointStore::resume(&path, S, L, intent).unwrap();
        assert_eq!(checkpoint.frontier, b"unfunded");
        assert_eq!(checkpoint.controller, b"approved terms");
        let admitted = store.save(b"index 8", b"pending 2").unwrap();
        drop(store);
        assert!(CheckpointStore::resume(&path, S, L, uncommitted).is_err());
        let (mut store, checkpoint) = CheckpointStore::resume(&path, S, L, admitted).unwrap();
        assert_eq!(checkpoint.frontier, b"index 8");
        assert_eq!(checkpoint.controller, b"pending 2");
        // A crash on the next write must also preserve the alternate slot.
        store.save(b"index 8", b"response 2").unwrap();
        drop(store);
        assert!(CheckpointStore::resume(&path, S, L, intent).is_err());
        let (_, pending) = CheckpointStore::resume(&path, S, L, admitted).unwrap();
        assert_eq!(pending.controller, b"pending 2");
    }

    #[test]
    fn rejects_misplaced_genesis_and_changed_spare_before_retry() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("checkpoint");
        let spare = sibling(&path, ".previous");
        let mut store = CheckpointStore::create(&path, S, L).unwrap();
        let first = store.save(b"frontier", b"body").unwrap();
        drop(store);
        fs::rename(&path, &spare).unwrap();
        assert!(CheckpointStore::resume(&path, S, L, first).is_err());
        fs::rename(&spare, &path).unwrap();
        let (mut store, _) = CheckpointStore::resume(&path, S, L, first).unwrap();
        let second = store.save(b"frontier", b"next").unwrap();
        let original = fs::read(&path).unwrap();
        let mut changed = original.clone();
        changed[HEADER] ^= 1;
        fs::write(&path, &changed).unwrap();
        let pinned = fs::read(&spare).unwrap();
        assert!(store.save(b"context", b"third").is_err());
        assert_eq!(fs::read(&spare).unwrap(), pinned);
        assert_eq!(fs::read(&path).unwrap(), changed);
        drop(store);
        assert!(CheckpointStore::resume(&path, S, L, second).is_err());
        fs::write(&path, original).unwrap();
        let (_, record) = CheckpointStore::resume(&path, S, L, second).unwrap();
        assert_eq!(record.controller, b"next");
    }

    #[test]
    fn gather_write_preserves_v1_bytes_on_short_writes() {
        struct Limited {
            bytes: Vec<u8>,
            limit: usize,
            interrupt: bool,
        }
        impl Write for Limited {
            fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                let n = buf.len().min(self.limit);
                self.bytes.extend_from_slice(&buf[..n]);
                Ok(n)
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
            fn write_vectored(&mut self, parts: &[IoSlice<'_>]) -> io::Result<usize> {
                if std::mem::take(&mut self.interrupt) {
                    return Err(io::ErrorKind::Interrupted.into());
                }
                let mut n = 0;
                for b in parts {
                    let k = b.len().min(self.limit - n);
                    self.bytes.extend_from_slice(&b[..k]);
                    n += k;
                    if n == self.limit {
                        break;
                    }
                }
                Ok(n)
            }
        }
        let parts: [&[u8]; 8] = [
            MAGIC,
            &S,
            &L,
            &[0; 32],
            &3u32.to_le_bytes(),
            &4u32.to_le_bytes(),
            b"abc",
            b"body",
        ];
        let expected = parts.concat();
        for size in [1, 7, 32, HEADER - 1, HEADER + 1, expected.len()] {
            let mut writer = Limited {
                bytes: vec![],
                limit: size,
                interrupt: true,
            };
            let calls = stage(&mut writer, &parts).unwrap();
            assert_eq!(writer.bytes, expected);
            assert_eq!(calls, 1 + expected.len().div_ceil(size));
        }
        let mut zero = Limited {
            bytes: vec![],
            limit: 0,
            interrupt: false,
        };
        assert_eq!(
            stage(&mut zero, &parts).unwrap_err().kind(),
            io::ErrorKind::WriteZero
        );
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("checkpoint");
        let mut store = CheckpointStore::create(&path, S, L).unwrap();
        let pin = store.save(b"abc", b"body").unwrap();
        assert_eq!(fs::read(path).unwrap(), expected);
        assert_eq!(pin, sha256(&[DOMAIN, &expected]));
    }

    /// This measures only the local store. External pin publication and
    /// controller verification are separate costs. Use a representative
    /// filesystem, since tmpfs timings do not predict durable disk latency.
    #[test]
    #[ignore = "local filesystem cost probe"]
    fn profile_checkpoint_io() {
        use std::time::Instant;
        for len in [4096, 320 * 1024, CONTROLLER] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("profile");
            let context = [4; 256];
            let body = vec![9; len];
            let mut store = CheckpointStore::create(&path, S, L).unwrap();
            store.save(&context, &body).unwrap();
            store.save(&context, &body).unwrap();
            let mut saves = vec![];
            let mut restores = vec![];
            for _ in 0..7 {
                let start = Instant::now();
                let pin = store.save(&context, &body).unwrap();
                saves.push(start.elapsed());
                drop(store);
                let start = Instant::now();
                let (next, decoded) = CheckpointStore::resume(&path, S, L, pin).unwrap();
                restores.push(start.elapsed());
                assert_eq!(decoded.frontier, context);
                assert_eq!(decoded.controller, body);
                store = next;
            }
            saves.sort();
            restores.sort();
            let record = HEADER + context.len() + body.len();
            assert_eq!(fs::metadata(&path).unwrap().len(), record as u64);
            // Isolate syscall overhead. Alternate order and overwrite the
            // same temporary inode. Neither timing includes fsync here.
            use std::io::Seek;
            let mut scratch = tempfile::tempfile_in(dir.path()).unwrap();
            let a = (context.len() as u32).to_le_bytes();
            let b = (body.len() as u32).to_le_bytes();
            let parts: [&[u8]; 8] = [MAGIC, &S, &L, &[0; 32], &a, &b, &context, &body];
            let mut runs = [Vec::new(), Vec::new()];
            let mut writes = 0;
            for round in 0..24 {
                for k in [round % 2, 1 - round % 2] {
                    scratch.rewind().unwrap();
                    let start = Instant::now();
                    if k == 0 {
                        for part in parts {
                            scratch.write_all(part).unwrap();
                        }
                    } else {
                        writes += stage(&mut scratch, &parts).unwrap();
                    }
                    runs[k].push(start.elapsed());
                }
            }
            for run in &mut runs {
                run.sort();
            }
            scratch.rewind().unwrap();
            let mut image = Vec::new();
            scratch.read_to_end(&mut image).unwrap();
            assert_eq!(image, parts.concat());
            eprintln!("checkpoint n=7, write={record} B, validated input={} B, median save={:?}, median reopen={:?}; staging n=24 scalar={:?} gathered={:?} gathered write calls={writes}",2*record,saves[3],restores[3],runs[0][12],runs[1][12]);
        }
    }
}

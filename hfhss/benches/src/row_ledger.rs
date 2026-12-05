//! Per-secret sample counters for the sample caps (TM-HSS `TM_SECRET_ROW_CAP`, Tier-1 `PT6_*_ROW_CAP`).
//!
//! A cap bounds how many LWE samples one *secret* yields, so the counter belongs to the secret, not to a key
//! object: [`RowLedger::shared`] hands every object holding the same secret (found by a digest of it) the same
//! counter. Within one process that is a map entry. A secret re-derived from a kept seed in a new process
//! must find the count it left behind, so with a state directory ([`set_state_dir`]) each counter is a file
//! `<dir>/<label>-<hex id>` holding the count as 8 little-endian bytes, read, checked and rewritten under an
//! exclusive lock and synced before a charge returns. Concurrent processes on one directory serialise on the
//! lock. A charge whose file cannot be read or written panics: the caller does not encrypt.

use std::collections::HashMap;
use std::fs::OpenOptions;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

static STATE_DIR: OnceLock<PathBuf> = OnceLock::new();

/// Persist every counter [`RowLedger::shared`] creates from now on under `dir` (created if missing). Set once
/// per process, before the first key; a second call naming a different directory is refused.
pub fn set_state_dir(dir: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    let dir = dir.canonicalize()?;
    let set = STATE_DIR.get_or_init(|| dir.clone());
    if *set != dir {
        return Err(std::io::Error::other(format!("row ledger state directory already set to {}", set.display())));
    }
    Ok(())
}

/// The directory [`set_state_dir`] fixed, if any.
pub fn state_dir() -> Option<&'static Path> {
    STATE_DIR.get().map(PathBuf::as_path)
}

/// One secret's sample count. Only [`RowLedger::charge`] changes it, and only upwards.
#[derive(Debug)]
pub struct RowLedger {
    file: Option<PathBuf>,
    mem: Mutex<u64>,
}

impl RowLedger {
    /// The counter of secret `id` under `label`, shared by every caller in this process; a file under the state
    /// directory if one is set when the counter is first asked for, process memory otherwise.
    pub fn shared(label: &str, id: &[u8; 32]) -> Arc<Self> {
        static MAP: OnceLock<Mutex<HashMap<(String, [u8; 32]), Arc<RowLedger>>>> = OnceLock::new();
        let mut map = MAP.get_or_init(Default::default).lock().expect("row ledger map poisoned");
        map.entry((label.to_owned(), *id))
            .or_insert_with(|| Arc::new(match state_dir() {
                Some(dir) => Self::at(dir, label, id),
                None => Self::in_memory(),
            }))
            .clone()
    }

    /// Durable file-backed counter of secret `id` under `label`, stored in [`state_dir`] if configured,
    /// otherwise `$XDG_STATE_HOME/hfhss/rows` or `$HOME/.local/state/hfhss/rows` (created if missing).
    /// Never silently falls back to process memory.
    pub fn shared_default_durable(label: &str, id: &[u8; 32]) -> Arc<Self> {
        if let Some(dir) = state_dir() {
            return Self::shared_at(dir, label, id);
        }
        let dir = std::env::var_os("XDG_STATE_HOME")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".local/state")))
            .expect("configure the sample ledger state directory (set_state_dir or XDG_STATE_HOME/HOME)")
            .join("hfhss/rows");
        std::fs::create_dir_all(&dir).expect("create sample ledger directory");
        Self::shared_at(&dir, label, id)
    }

    /// Durable file-backed counter of secret `id` under `label` in the configured [`state_dir`].
    /// Refuses to fall back to process memory when [`set_state_dir`] has not been called.
    pub fn shared_durable(label: &str, id: &[u8; 32]) -> std::io::Result<Arc<Self>> {
        let dir = state_dir().ok_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::NotFound,
                "row ledger state directory is not set; call row_ledger::set_state_dir or use ephemeral_for_test",
            )
        })?;
        Ok(Self::shared_at(dir, label, id))
    }

    /// Durable file-backed counter of secret `id` under `label` in `dir`, shared within this process and
    /// persisted across restarts.
    pub fn shared_at(dir: &Path, label: &str, id: &[u8; 32]) -> Arc<Self> {
        static DIR_MAP: OnceLock<Mutex<HashMap<(PathBuf, String, [u8; 32]), Arc<RowLedger>>>> = OnceLock::new();
        let key_dir = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
        let mut map = DIR_MAP.get_or_init(Default::default).lock().expect("row ledger map poisoned");
        map.entry((key_dir.clone(), label.to_owned(), *id))
            .or_insert_with(|| Arc::new(Self::at(&key_dir, label, id)))
            .clone()
    }

    /// Explicitly ephemeral process-memory counter for tests and benchmarks only.
    pub fn ephemeral_for_test(label: &str, id: &[u8; 32]) -> Arc<Self> {
        static TEST_MAP: OnceLock<Mutex<HashMap<(String, [u8; 32]), Arc<RowLedger>>>> = OnceLock::new();
        let mut map = TEST_MAP.get_or_init(Default::default).lock().expect("row ledger map poisoned");
        map.entry((label.to_owned(), *id))
            .or_insert_with(|| Arc::new(Self::in_memory()))
            .clone()
    }

    /// Path of the durable per-secret counter when persistence is enabled.
    pub fn path(&self) -> Option<&Path> { self.file.as_deref() }

    /// Whether this counter persists to a locked file on disk.
    pub fn is_durable(&self) -> bool {
        self.file.is_some()
    }

    /// A counter that lives as long as the process.
    pub fn in_memory() -> Self {
        Self { file: None, mem: Mutex::new(0) }
    }

    /// The persisted counter of secret `id` under `label` in `dir`: what a restarted process opens.
    pub fn at(dir: &Path, label: &str, id: &[u8; 32]) -> Self {
        assert!(label.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_'), "row ledger label {label:?}");
        let hex: String = id.iter().map(|b| format!("{b:02x}")).collect();
        Self { file: Some(dir.join(format!("{label}-{hex}"))), mem: Mutex::new(0) }
    }

    /// Add `rows` if the total stays within `cap` and return the new total; otherwise change nothing and return
    /// the current total as the error.
    pub fn charge(&self, rows: u64, cap: u64) -> Result<u64, u64> {
        let mut mem = self.mem.lock().expect("row ledger poisoned");
        let Some(path) = &self.file else {
            let next = mem.checked_add(rows).filter(|&n| n <= cap).ok_or(*mem)?;
            *mem = next;
            return Ok(next);
        };
        let fail = |what: &str, e: std::io::Error| -> ! { panic!("row ledger {}: {what}: {e}", path.display()) };
        let mut f = OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path).unwrap_or_else(|e| fail("open", e));
        f.lock().unwrap_or_else(|e| fail("lock", e));
        // An empty file has no synced count yet: its directory entry may not be durable either.
        let unsynced_entry = f.metadata().unwrap_or_else(|e| fail("stat", e)).len() == 0;
        let used = read_count(&mut f, path);
        let next = used.checked_add(rows).filter(|&n| n <= cap).ok_or(used)?;
        f.seek(SeekFrom::Start(0)).unwrap_or_else(|e| fail("seek", e));
        f.write_all(&next.to_le_bytes()).unwrap_or_else(|e| fail("write", e));
        if unsynced_entry {
            f.sync_all().unwrap_or_else(|e| fail("sync", e));
            sync_parent_dir(path).unwrap_or_else(|e| fail("sync directory", e));
        } else {
            f.sync_data().unwrap_or_else(|e| fail("sync", e));
        }
        *mem = next;
        Ok(next)
    }

    /// The current total.
    pub fn used(&self) -> u64 {
        let mem = self.mem.lock().expect("row ledger poisoned");
        let Some(path) = &self.file else { return *mem };
        match OpenOptions::new().read(true).open(path) {
            Ok(mut f) => {
                f.lock_shared().unwrap_or_else(|e| panic!("row ledger {}: lock: {e}", path.display()));
                read_count(&mut f, path)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => 0,
            Err(e) => panic!("row ledger {}: open: {e}", path.display()),
        }
    }
}

/// Sync the directory holding `path`, which makes a newly created entry for `path` durable. Only the
/// immediate parent: its ancestors hold no entry that creating `path` changed.
pub fn sync_parent_dir(path: &Path) -> std::io::Result<()> {
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    std::fs::File::open(parent)?.sync_all()
}

fn read_count(f: &mut std::fs::File, path: &Path) -> u64 {
    let mut buf = Vec::with_capacity(8);
    f.read_to_end(&mut buf).unwrap_or_else(|e| panic!("row ledger {}: read: {e}", path.display()));
    match buf.len() {
        0 => 0,
        8 => u64::from_le_bytes(buf.try_into().unwrap()),
        n => panic!("row ledger {}: {n} bytes, not a count", path.display()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_dir(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("row-ledger-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// A counter filled to its cap and then dropped, as by a process that exits, is found full by the next
    /// process that opens the same secret's file: the crossing charge is refused and the file is unchanged. A
    /// process-memory counter (the construction before this one) starts at zero again and serves it.
    #[test]
    fn a_restarted_process_finds_the_persisted_count() {
        let dir = temp_dir("restart");
        let (cap, id) = (1000u64, [7u8; 32]);
        {
            let first = RowLedger::at(&dir, "tm", &id);
            assert_eq!(first.charge(cap - 10, cap), Ok(cap - 10));
            assert_eq!(first.charge(10, cap), Ok(cap));
        }
        let restarted = RowLedger::at(&dir, "tm", &id);
        assert_eq!(restarted.used(), cap);
        assert_eq!(restarted.charge(1, cap), Err(cap));
        assert_eq!(std::fs::read(dir.join(format!("tm-{}", "07".repeat(32)))).unwrap(), cap.to_le_bytes());
        // another secret, and the same secret under another label, have their own counts
        assert_eq!(RowLedger::at(&dir, "tm", &[8u8; 32]).charge(1, cap), Ok(1));
        assert_eq!(RowLedger::at(&dir, "pt6", &id).charge(1, cap), Ok(1));
        // the earlier construction: nothing survives the process
        let forgetful = RowLedger::in_memory();
        assert_eq!(forgetful.charge(1, cap), Ok(1));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Two ledger objects on one file (two processes) interleave without losing a charge.
    #[test]
    fn concurrent_charges_on_one_file_are_all_counted() {
        let dir = temp_dir("concurrent");
        let id = [9u8; 32];
        let hs: Vec<_> = (0..4)
            .map(|_| {
                let dir = dir.clone();
                std::thread::spawn(move || {
                    let l = RowLedger::at(&dir, "tm", &id);
                    (0..250).filter(|_| l.charge(3, 1_000_000).is_ok()).count()
                })
            })
            .collect();
        let served: usize = hs.into_iter().map(|h| h.join().unwrap()).sum();
        assert_eq!(served, 1000);
        assert_eq!(RowLedger::at(&dir, "tm", &id).used(), 3000);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The first charge creates the counter file and syncs the one directory that holds it. A directory
    /// above it that cannot be opened for reading does not stop the charge.
    #[cfg(unix)]
    #[test]
    fn first_charge_syncs_only_the_parent_directory() {
        use std::os::unix::fs::PermissionsExt;
        let outer = temp_dir("parent_sync");
        let dir = outer.join("state");
        std::fs::create_dir_all(&dir).unwrap();
        sync_parent_dir(&dir.join("absent-file")).unwrap();
        sync_parent_dir(Path::new("bare-file-name")).unwrap();
        assert!(sync_parent_dir(&outer.join("missing-dir").join("file")).is_err());
        // search-only: `state` stays reachable, `outer` itself cannot be opened
        std::fs::set_permissions(&outer, std::fs::Permissions::from_mode(0o300)).unwrap();
        let outer_unreadable = std::fs::File::open(&outer).is_err();
        let l = RowLedger::at(&dir, "tm", &[9u8; 32]);
        let charged = l.charge(5, 10);
        std::fs::set_permissions(&outer, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert!(outer_unreadable, "test needs a non-root user");
        assert_eq!(charged, Ok(5));
        assert_eq!(RowLedger::at(&dir, "tm", &[9u8; 32]).charge(5, 10), Ok(10));
        let _ = std::fs::remove_dir_all(&outer);
    }

    /// A truncated or overlong counter file is not read as zero.
    #[test]
    #[should_panic(expected = "not a count")]
    fn a_damaged_counter_file_refuses_to_charge() {
        let dir = temp_dir("damaged");
        let l = RowLedger::at(&dir, "tm", &[1u8; 32]);
        std::fs::write(dir.join(format!("tm-{}", "01".repeat(32))), [0u8; 5]).unwrap();
        let _ = l.charge(1, 10);
    }

    #[test]
    fn shared_durable_refuses_unset_state_dir_and_shared_at_persists() {
        if state_dir().is_none() {
            assert!(RowLedger::shared_durable("tm", &[3u8; 32]).is_err());
        }
        let dir = temp_dir("shared_at");
        let id = [0x42u8; 32];
        let a = RowLedger::shared_at(&dir, "c127", &id);
        assert!(a.is_durable());
        assert_eq!(a.charge(128, 256), Ok(128));
        let b = RowLedger::shared_at(&dir, "c127", &id);
        assert_eq!(b.used(), 128);
        assert_eq!(b.charge(129, 256), Err(128));
        let eph = RowLedger::ephemeral_for_test("c127", &id);
        assert!(!eph.is_durable());
        let _ = std::fs::remove_dir_all(&dir);
    }
}

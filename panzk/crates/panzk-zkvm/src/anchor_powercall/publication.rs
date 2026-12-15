//! Local single-assignment decisions for policy-approved handoffs. All
//! participants must use one trusted directory on a filesystem providing
//! atomic no-replace hard links and directory sync. This is an ordering
//! service, not a signature or a proof of application authorization.
use super::{AnchorPortalHost, ts256_32};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

type Digest = [u8; 32];
const MAGIC: &[u8; 8] = b"DRGSUCC1";
const RECORD: usize = 8 + 3 * 32 + 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Publication {
    Published,
    Replay,
}

#[derive(Debug)]
pub enum PublicationError {
    Conflict { winner: Digest },
    InvalidRecord,
    Storage(io::Error),
}
impl From<io::Error> for PublicationError {
    fn from(e: io::Error) -> Self {
        Self::Storage(e)
    }
}
impl std::fmt::Display for PublicationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Conflict { .. } => f.write_str("another successor was already selected"),
            Self::InvalidRecord => f.write_str("invalid successor record"),
            Self::Storage(e) => e.fmt(f),
        }
    }
}
impl std::error::Error for PublicationError {}

fn destination(dir: &Path, kernel: &Digest, predecessor: &Digest) -> PathBuf {
    let key = ts256_32(b"DRG/SUCCESSOR/key/v1", &[kernel, predecessor]);
    let name = key.iter().fold(String::from("DRGSUCC1-"), |mut s, b| {
        use std::fmt::Write;
        write!(s, "{b:02x}").unwrap();
        s
    });
    dir.join(name)
}

fn record(kernel: &Digest, predecessor: &Digest, winner: &Digest) -> [u8; RECORD] {
    let mut data = [0; RECORD];
    data[..8].copy_from_slice(MAGIC);
    data[8..40].copy_from_slice(kernel);
    data[40..72].copy_from_slice(predecessor);
    data[72..104].copy_from_slice(winner);
    let tag = ts256_32(b"DRG/SUCCESSOR/record/v1", &[&data[..104]]);
    data[104..].copy_from_slice(&tag);
    data
}

// Only remove a temporary name we created exclusively. A crash may
// leave a staging name behind. It is never consulted as a decision.
struct Staged(PathBuf);
impl Drop for Staged {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}
fn stage(dir: &Path, bytes: &[u8]) -> io::Result<Staged> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    loop {
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = dir.join(format!(".DRGSUCC1-{}-{n}", std::process::id()));
        let mut options = OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let mut file = match options.open(&path) {
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            other => other?,
        };
        let staged = Staged(path);
        file.write_all(bytes)?;
        file.sync_all()?;
        return Ok(staged);
    }
}

impl AnchorPortalHost {
    /// Read the choice for this kernel and application-defined predecessor.
    /// The directory must already exist. An invalid record never means vacant.
    pub fn published_successor(
        &self,
        dir: &Path,
        predecessor: Digest,
    ) -> Result<Option<Digest>, PublicationError> {
        let directory = File::open(dir)?;
        let path = destination(dir, &self.vk_kernel, &predecessor);
        let file = match File::open(path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            other => other?,
        };
        let mut data = Vec::with_capacity(RECORD + 1);
        file.take((RECORD + 1) as u64).read_to_end(&mut data)?;
        if data.len() != RECORD {
            return Err(PublicationError::InvalidRecord);
        }
        let winner = data[72..104].try_into().unwrap();
        if data[..] != record(&self.vk_kernel, &predecessor, &winner) {
            return Err(PublicationError::InvalidRecord);
        }
        // A racing reader can observe the link before its writer syncs.
        directory.sync_all()?;
        Ok(Some(winner))
    }

    /// Publish after policy admission, before retiring a donor or activating
    /// the selected successor. Include the paid boundary and scope in the
    /// predecessor, never the candidate. Bind the candidate in the winner.
    /// On I/O error retry the exact request before applying any effects.
    /// This operation does not move assets or change portal balances.
    pub fn publish_successor(
        &self,
        dir: &Path,
        predecessor: Digest,
        winner: Digest,
    ) -> Result<Publication, PublicationError> {
        let classify = |actual| {
            if actual == winner {
                Ok(Publication::Replay)
            } else {
                Err(PublicationError::Conflict { winner: actual })
            }
        };
        if let Some(actual) = self.published_successor(dir, predecessor)? {
            return classify(actual);
        }
        let path = destination(dir, &self.vk_kernel, &predecessor);
        let staged = stage(dir, &record(&self.vk_kernel, &predecessor, &winner))?;
        let result = fs::hard_link(&staged.0, path);
        drop(staged);
        match result {
            Ok(()) => {
                File::open(dir)?.sync_all()?;
                Ok(Publication::Published)
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
                let actual = self
                    .published_successor(dir, predecessor)?
                    .ok_or(PublicationError::InvalidRecord)?;
                classify(actual)
            }
            Err(e) => Err(e.into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;

    #[test]
    fn competing_successors() {
        let id = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("publication-{}-{id}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let host = || AnchorPortalHost::new([61; 32], 400, 6, false).unwrap();
        let key = [17; 32];
        let candidates = [[91; 32], [92; 32]];
        let gate = Barrier::new(2);
        let attempt = |v| {
            let controller = host();
            gate.wait();
            controller.publish_successor(&dir, key, v)
        };
        let results = std::thread::scope(|scope| {
            let a = scope.spawn(|| attempt(candidates[0]));
            let b = attempt(candidates[1]);
            [a.join().unwrap(), b]
        });
        let fresh = host();
        let winner = fresh.published_successor(&dir, key).unwrap().unwrap();
        for (candidate, result) in candidates.into_iter().zip(results) {
            let retry = fresh.publish_successor(&dir, key, candidate);
            if candidate == winner {
                assert_eq!(result.unwrap(), Publication::Published);
                assert_eq!(retry.unwrap(), Publication::Replay);
            } else {
                for r in [result, retry] {
                    assert!(matches!(r,Err(PublicationError::Conflict{winner:w}) if w==winner));
                }
            }
        }
        assert!(candidates.contains(&winner));
        assert_eq!(fresh.published_successor(&dir, [18; 32]).unwrap(), None);
        let other = AnchorPortalHost::new([62; 32], 400, 6, false).unwrap();
        assert_eq!(other.published_successor(&dir, key).unwrap(), None);
        let path = destination(&dir, &fresh.vk_kernel, &key);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
        let bytes = fs::read(&path).unwrap();
        let mut changed = bytes.clone();
        changed[72] ^= 1;
        for case in [&bytes[..103], &changed[..]] {
            fs::write(&path, case).unwrap();
            assert!(matches!(
                fresh.publish_successor(&dir, key, winner),
                Err(PublicationError::InvalidRecord)
            ));
            assert_eq!(fs::read(&path).unwrap(), case);
        }
        fs::remove_file(path).unwrap();
        fs::remove_dir(&dir).unwrap();
        assert!(matches!(
            fresh.published_successor(&dir, key),
            Err(PublicationError::Storage(_))
        ));
    }
}

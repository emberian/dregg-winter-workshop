// SPDX-License-Identifier: AGPL-3.0-or-later
//! Records on a disk that are there whole, the old one or the new one, whenever the machine stops, and of which nothing is left once they are replaced.
//!
//! [`Records::put`] returns when the new record is durable. In order: a file beside the record, made durable; a second name for the old record; the new one in
//! its place; the directory made durable; the old one written over with zeros, made durable, and its second name removed. A stop after any of these
//! ([`Step`]) leaves a directory that [`Records::open`] and the next `put` go on from.
//!
//! An error of `put` does not say whether the new record is there. So whoever keeps a secret or a promise in one changes a copy of it, puts the copy, and goes by the
//! copy once `put` has returned; on an error nothing was handed out that either record does not know of.
//!
//! Written over with zeros is gone on a filesystem that writes in place. One that copies on write, or a flash drive's spare blocks, may keep the old
//! bytes; there the directory belongs on an encrypted volume whose key goes with it.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Write as _};
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
use std::path::{Path, PathBuf};

const MAGIC: &[u8; 8] = b"SSQREC01";
const NEW: &str = ".new";
const OLD: &str = ".old";
const LOCK: &str = "lock";

/// What `put` has done when it is stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Written,
    Linked,
    Renamed,
    Synced,
    Scrubbed,
    Removed,
}

impl Step {
    pub const ALL: [Step; 6] = [Step::Written, Step::Linked, Step::Renamed, Step::Synced, Step::Scrubbed, Step::Removed];
}

fn there<T>(r: io::Result<T>) -> io::Result<Option<T>> {
    match r {
        Ok(x) => Ok(Some(x)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

fn sync_dir(dir: &Path) -> io::Result<()> {
    File::open(dir)?.sync_all()
}

/// Write zeros over a file that is there, and make them durable.
fn zero(path: &Path) -> io::Result<()> {
    let mut f = OpenOptions::new().write(true).open(path)?;
    let mut left = f.metadata()?.len() as usize;
    while left > 0 {
        let n = left.min(1 << 14);
        f.write_all(&[0; 1 << 14][..n])?;
        left -= n;
    }
    f.sync_all()
}

/// Write a secret's file over with zeros and remove it. That it is not there is as good.
pub fn forget(path: &Path) -> io::Result<()> {
    if there(fs::metadata(path))?.is_none() {
        return Ok(());
    }
    zero(path)?;
    fs::remove_file(path)?;
    sync_dir(path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new(".")))
}

/// Replace a file that has no secret, or make it: whenever the machine stops it is the old one or the new one, whole, and once this has returned the new one. `new` is a name in the same
/// directory that nothing else uses.
pub fn replace(path: &Path, new: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut f = File::create(new)?;
    f.write_all(bytes)?;
    f.sync_all()?;
    fs::rename(new, path)?;
    sync_dir(path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new(".")))
}

/// Get rid of the second name `old` that a `put` which was stopped has left. Where it is still a name of the record itself, writing over it would be writing over the record.
fn reclaim(live: &Path, old: &Path) -> io::Result<()> {
    let Some(was) = there(fs::metadata(old))? else { return Ok(()) };
    if !there(fs::metadata(live))?.is_some_and(|m| (m.dev(), m.ino()) == (was.dev(), was.ino())) {
        zero(old)?;
    }
    fs::remove_file(old)
}

fn framed(name: &str, value: &[u8]) -> Vec<u8> {
    let mut b = [&MAGIC[..], &(name.len() as u32).to_le_bytes(), name.as_bytes(), &(value.len() as u64).to_le_bytes(), value].concat();
    b.extend(blake3::hash(&b).as_bytes());
    b
}

/// Feed the checksum exactly the bytes accepted by the file, including partial writes.
struct RecordWriter<'a> {
    file: &'a mut File,
    hash: &'a mut blake3::Hasher,
}

impl io::Write for RecordWriter<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let n = self.file.write(bytes)?;
        self.hash.update(&bytes[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.file.flush()
    }
}

fn unframed(name: &str, b: &[u8]) -> Option<Vec<u8>> {
    let (body, sum) = b.split_last_chunk::<32>()?;
    if blake3::hash(body) != *sum {
        return None;
    }
    let rest = body.strip_prefix(MAGIC)?.strip_prefix(&(name.len() as u32).to_le_bytes())?.strip_prefix(name.as_bytes())?;
    let (len, value) = rest.split_first_chunk::<8>()?;
    (value.len() as u64 == u64::from_le_bytes(*len)).then(|| value.to_vec())
}

/// The records of one directory, by names of letters, digits and `-`. One process has them at a time.
pub struct Records {
    dir: PathBuf,
    stop: Option<Step>,
    _held: File,
}

impl Records {
    pub fn open(dir: &Path) -> io::Result<Self> {
        fs::create_dir_all(dir)?;
        // The directory's own name too: a record in a directory that is not there after a power cut was not kept.
        if let Some(above) = dir.parent().filter(|p| !p.as_os_str().is_empty()) {
            sync_dir(above)?;
        }
        let held = OpenOptions::new().create(true).truncate(false).write(true).mode(0o600).open(dir.join(LOCK))?;
        held.try_lock().map_err(|_| io::Error::new(io::ErrorKind::WouldBlock, format!("{}: another process has these records", dir.display())))?;
        for e in fs::read_dir(dir)? {
            let path = e?.path();
            let Some(name) = path.file_name().and_then(|n| n.to_str()) else { continue };
            if name.ends_with(NEW) {
                zero(&path)?;
                fs::remove_file(&path)?;
            } else if let Some(live) = name.strip_suffix(OLD) {
                reclaim(&dir.join(live), &path)?;
            }
        }
        sync_dir(dir)?;
        Ok(Records { dir: dir.into(), stop: None, _held: held })
    }

    /// Have the next `put` stop with an error once it has done `step`, as a machine that stops there would.
    #[cfg(test)]
    pub fn stop_after(&mut self, step: Step) {
        self.stop = Some(step);
    }

    fn done(&mut self, step: Step) -> io::Result<()> {
        if self.stop == Some(step) {
            self.stop = None;
            return Err(io::Error::other(format!("stopped after {step:?}")));
        }
        Ok(())
    }

    pub fn put(&mut self, name: &str, value: &[u8]) -> io::Result<()> {
        self.put_with(name, |f| f.write_all(&framed(name, value)))
    }

    /// The same frame and replacement as `put`, without assembling a large record in memory.
    pub(crate) fn put_stream(&mut self, name: &str, len: u64, write: impl FnOnce(&mut dyn io::Write) -> io::Result<()>) -> io::Result<()> {
        self.put_with(name, |file| {
            let mut hash = blake3::Hasher::new();
            let header = [&MAGIC[..], &(name.len() as u32).to_le_bytes(), name.as_bytes(), &len.to_le_bytes()].concat();
            {
                let mut w = io::BufWriter::with_capacity(64 * 1024, RecordWriter { file, hash: &mut hash });
                w.write_all(&header)?;
                write(&mut w)?;
                w.flush()?;
            }
            if hash.count() - header.len() as u64 != len {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "wrong streamed record length"));
            }
            file.write_all(hash.finalize().as_bytes())
        })
    }

    fn put_with(&mut self, name: &str, write_frame: impl FnOnce(&mut File) -> io::Result<()>) -> io::Result<()> {
        if name.is_empty() || name == LOCK || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-') {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "a record's name"));
        }
        let [live, new, old] = ["", NEW, OLD].map(|x| self.dir.join(format!("{name}{x}")));
        reclaim(&live, &old)?;
        let mut f = OpenOptions::new().write(true).create(true).truncate(true).mode(0o600).open(&new)?;
        write_frame(&mut f)?;
        f.sync_all()?;
        self.done(Step::Written)?;
        let had = there(fs::hard_link(&live, &old))?.is_some();
        self.done(Step::Linked)?;
        fs::rename(&new, &live)?;
        self.done(Step::Renamed)?;
        sync_dir(&self.dir)?;
        self.done(Step::Synced)?;
        if had {
            zero(&old)?;
        }
        self.done(Step::Scrubbed)?;
        if had {
            fs::remove_file(&old)?;
        }
        self.done(Step::Removed)
    }

    /// Have no record `name` any more. A stop on the way leaves it whole, or gone.
    pub fn remove(&self, name: &str) -> io::Result<()> {
        let live = self.dir.join(name);
        reclaim(&live, &self.dir.join(format!("{name}{OLD}")))?;
        if there(fs::remove_file(&live))?.is_some() { sync_dir(&self.dir) } else { Ok(()) }
    }

    /// The record `name`. One that does not read is an error, and never as if there were none.
    pub fn get(&self, name: &str) -> io::Result<Option<Vec<u8>>> {
        let path = self.dir.join(name);
        let Some(b) = there(fs::read(&path))? else { return Ok(None) };
        unframed(name, &b).map(Some).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, format!("{}: not a record this node wrote", path.display())))
    }

    /// The names of the records there are.
    pub fn names(&self) -> io::Result<Vec<String>> {
        let all = fs::read_dir(&self.dir)?.map(|e| Ok(e?.file_name().to_string_lossy().into_owned())).collect::<io::Result<Vec<_>>>()?;
        Ok(all.into_iter().filter(|n| n != LOCK && !n.contains('.')).collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whatever a `put` was stopped after, the record is the old one or the new one, both to whoever opens the directory again and to whoever puts once more; and then
    /// there is one file, without a byte of the others.
    #[test]
    fn a_record_is_whole_wherever_the_machine_stops() {
        let (old, new, third) = ([0xA1; 300], [0xB2; 200], [0xC3; 100]);
        for step in Step::ALL {
            for again in [false, true] {
                let dir = tempfile::tempdir().unwrap();
                let at = dir.path().join("records");
                let mut r = Records::open(&at).unwrap();
                r.put("one", &old).unwrap();
                r.stop_after(step);
                assert!(r.put("one", &new).is_err());
                if !again {
                    drop(r);
                    r = Records::open(&at).unwrap();
                }
                let is = r.get("one").unwrap().unwrap();
                assert_eq!(is, if [Step::Written, Step::Linked].contains(&step) { old.to_vec() } else { new.to_vec() }, "{step:?}");
                r.put("one", &third).unwrap();
                assert_eq!((r.get("one").unwrap().unwrap(), r.names().unwrap()), (third.to_vec(), vec!["one".to_string()]));
                let files: Vec<_> = fs::read_dir(&at).unwrap().map(|e| e.unwrap().path()).collect();
                assert_eq!(files.len(), 2, "the record and the lock: {files:?}");
                let left = |x: u8| files.iter().any(|f| fs::read(f).unwrap().windows(16).any(|w| w == [x; 16]));
                assert!(!left(0xA1) && !left(0xB2) && left(0xC3), "{step:?}");
            }
        }
    }

    #[test]
    fn streamed_frames_match_and_failed_writes_never_replace_the_record() {
        let dir = tempfile::tempdir().unwrap();
        let mut r = Records::open(dir.path()).unwrap();
        let value = vec![0x5a; 130_000];
        r.put_stream("one", value.len() as u64, |w| {
            for part in value.chunks(1000) {
                w.write_all(part)?;
            }
            Ok(())
        }).unwrap();
        assert_eq!(fs::read(dir.path().join("one")).unwrap(), framed("one", &value));
        assert!(r.put_stream("one", 2, |w| w.write_all(b"x")).is_err());
        assert!(r.put_stream("one", 2, |w| {
            w.write_all(b"xy")?;
            Err(io::Error::other("interrupted"))
        }).is_err());
        assert_eq!(r.get("one").unwrap(), Some(value));
    }

    #[test]
    fn what_is_replaced_is_written_over() {
        let dir = tempfile::tempdir().unwrap();
        let mut r = Records::open(dir.path()).unwrap();
        r.put("one", &[7; 64]).unwrap();
        // Another name of the old file shows what became of its bytes.
        let kept = dir.path().join("kept.by-the-test");
        fs::hard_link(dir.path().join("one"), &kept).unwrap();
        r.put("one", &[8; 64]).unwrap();
        assert!(fs::read(&kept).unwrap().iter().all(|b| *b == 0));
        let secret = dir.path().join("secret.key");
        fs::write(&secret, [9; 99]).unwrap();
        fs::remove_file(&kept).unwrap();
        fs::hard_link(&secret, &kept).unwrap();
        forget(&secret).unwrap();
        forget(&secret).unwrap();
        assert!(!secret.exists() && fs::read(&kept).unwrap() == [0; 99]);
    }

    #[test]
    fn a_record_that_does_not_read_is_an_error() {
        let dir = tempfile::tempdir().unwrap();
        let mut r = Records::open(dir.path()).unwrap();
        assert!(Records::open(dir.path()).is_err(), "one process has them");
        r.put("one", b"value").unwrap();
        fs::copy(dir.path().join("one"), dir.path().join("two")).unwrap();
        assert!(r.get("two").is_err(), "another record's bytes");
        let mut b = fs::read(dir.path().join("one")).unwrap();
        *b.last_mut().unwrap() ^= 1;
        fs::write(dir.path().join("one"), b).unwrap();
        assert!(r.get("one").is_err() && r.get("three").unwrap().is_none());
        assert!(r.put("../x", b"").is_err() && r.put(LOCK, b"").is_err() && r.put("", b"").is_err());
    }
}

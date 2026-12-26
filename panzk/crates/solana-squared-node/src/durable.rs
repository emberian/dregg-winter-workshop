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
//!
//! A [`Log`] is for what grows by one small thing at a time and has no secret: [`Log::append`] writes that one thing and returns when it is durable, so what a
//! thousand of them cost the disk is a thousand times one, where a record put a thousand times is written whole each time. What a stop left of the last
//! append is cut off when the log is opened; damage before the end is an error ([`Frames::scan`], which the node's own log reads by too).
//!
//! Which of the two it is, the reader tells by whether a whole frame comes after. A frame is whole by its checksum, and the checksum has a key that is the file's own
//! ([`HEAD`]): drawn when the file is made, at its beginning, and in no record. So bytes that a stranger had written down, in an order or a proof's address, are never a
//! frame to the reader, whatever they are and wherever the machine stops; without a key they were, and a power cut in that record left a log that did not open. A file
//! from before the key is read by the old checksum, as it always was, and written anew under a key the first time it is opened.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Write as _};
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
use std::path::{Path, PathBuf};

const MAGIC: &[u8; 8] = b"SSQREC01";
const NEW: &str = ".new";
const OLD: &str = ".old";
const LOCK: &str = "lock";
const LOG: &str = ".log";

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

/// A frame's header: the mark of its log, the payload's length, its number in the log, and eight bytes of BLAKE3 over the last two and the payload, under the file's key.
pub(crate) const FRAME_HEADER: usize = 24;
/// What a file of frames begins with: [`HEAD_MARK`], its key, and eight bytes of BLAKE3 over the kind's domain and those two. It is there whole or the file has another name
/// ([`Frames::beside`]).
pub(crate) const HEAD: usize = 48;
const HEAD_MARK: &[u8; 8] = b"SSQKEYED";
/// The key of one file's checksums. Whoever reads the disk has it; whoever sends the node bytes does not.
pub(crate) type Key = [u8; 32];
/// No payload is longer.
pub(crate) const MAX_PAYLOAD: usize = 64 << 20;

/// The frames of one kind of log: the four bytes each begins with, and what its checksums are of besides the frame.
pub(crate) struct Frames {
    pub magic: [u8; 4],
    pub domain: &'static [u8],
}

/// Damage before the end of a log. Nothing is cut off there.
#[derive(Debug)]
pub(crate) struct Damage {
    pub offset: u64,
    pub reason: String,
}

impl From<Damage> for io::Error {
    fn from(d: Damage) -> Self {
        io::Error::new(io::ErrorKind::InvalidData, format!("a damaged frame at byte {}: {}", d.offset, d.reason))
    }
}

/// Whether the header `h` is one of which a part did not arrive: there are zeros at its beginning or in all of its checksum.
fn holed(h: &[u8]) -> bool {
    h[0] == 0 || h[16..FRAME_HEADER] == [0; 8]
}

impl Frames {
    /// A key for a file that is being made, from the system's randomness.
    pub(crate) fn fresh_key() -> io::Result<Key> {
        panzk_zkvm::fresh_zk_seed(b"solana-squared/log-key/v1", [0; 32])
    }

    fn head_sum(&self, key: &Key) -> [u8; 8] {
        let mut h = blake3::Hasher::new();
        h.update(self.domain);
        h.update(HEAD_MARK);
        h.update(key);
        h.finalize().as_bytes()[..8].try_into().expect("8 bytes")
    }

    /// What a file of these frames under `key` begins with.
    pub(crate) fn head(&self, key: &Key) -> [u8; HEAD] {
        let mut head = [0; HEAD];
        head[..8].copy_from_slice(HEAD_MARK);
        head[8..40].copy_from_slice(key);
        head[40..].copy_from_slice(&self.head_sum(key));
        head
    }

    /// The key of the file `raw`. `None`: it has none, and is a log from before there were keys, or no log yet. A beginning that says it has a key and is not one that
    /// [`Frames::head`] made, for this kind of log, is [`Damage`]: nothing after it can be told from a stranger's bytes.
    pub(crate) fn key_of(&self, raw: &[u8]) -> Result<Option<Key>, Damage> {
        if !raw.starts_with(HEAD_MARK) {
            return Ok(None);
        }
        let key: Option<Key> = raw.get(8..40).map(|k| k.try_into().expect("32 bytes"));
        match key {
            Some(key) if raw.get(40..HEAD) == Some(&self.head_sum(&key)[..]) => Ok(Some(key)),
            _ => Err(Damage { offset: 0, reason: "the beginning of the file is not that of a log of this kind".into() }),
        }
    }

    /// Whether `raw` is a log from before there were keys: nothing but zeros, which is what a first append leaves that did not arrive, or a whole first frame by the old
    /// checksum. A file that begins with neither that nor a key is a log whose beginning is damaged, and its frames cannot be read without the key that was there.
    fn is_without_key(&self, raw: &[u8]) -> bool {
        let first = || {
            let h = raw.get(..FRAME_HEADER)?;
            let len = u32::from_le_bytes(h[4..8].try_into().expect("4 bytes")) as usize;
            let payload = raw.get(FRAME_HEADER..FRAME_HEADER.checked_add(len)?)?;
            Some(h[..4] == self.magic && h[8..16] == [0; 8] && self.sum(None, 0, payload) == h[16..24])
        };
        raw.iter().all(|b| *b == 0) || first() == Some(true)
    }

    /// The checksum of frame `seq` around `payload`: under the file's key, or as it was before files had one.
    pub(crate) fn sum(&self, key: Option<&Key>, seq: u64, payload: &[u8]) -> [u8; 8] {
        let mut h = key.map_or_else(blake3::Hasher::new, blake3::Hasher::new_keyed);
        h.update(self.domain);
        h.update(&seq.to_le_bytes());
        h.update(&(payload.len() as u32).to_le_bytes());
        h.update(payload);
        h.finalize().as_bytes()[..8].try_into().expect("8 bytes")
    }

    /// The frame number `seq` of the file whose key is `key`, around `payload`.
    pub(crate) fn frame(&self, key: &Key, seq: u64, payload: &[u8]) -> Vec<u8> {
        self.framed(Some(key), seq, payload)
    }

    fn framed(&self, key: Option<&Key>, seq: u64, payload: &[u8]) -> Vec<u8> {
        let mut frame = Vec::with_capacity(FRAME_HEADER + payload.len());
        frame.extend_from_slice(&self.magic);
        frame.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        frame.extend_from_slice(&seq.to_le_bytes());
        frame.extend_from_slice(&self.sum(key, seq, payload));
        frame.extend_from_slice(payload);
        frame
    }

    /// A frame as a node wrote it before files had a key. Nothing writes one any more.
    #[cfg(test)]
    pub(crate) fn frame_without_key(&self, seq: u64, payload: &[u8]) -> Vec<u8> {
        self.framed(None, seq, payload)
    }

    /// A file `new` that begins with `key` and has these payloads as its frames, from number 0 on: written and made durable. It is a log once it has a log's name, so a log
    /// is never a part of this. The frames it has, and its bytes.
    pub(crate) fn beside<P: AsRef<[u8]>>(&self, new: &Path, key: &Key, payloads: impl IntoIterator<Item = P>) -> io::Result<(u64, u64)> {
        let mut f = OpenOptions::new().write(true).create(true).truncate(true).mode(0o600).open(new)?;
        let (mut frames, mut bytes) = (0, HEAD as u64);
        {
            let mut w = io::BufWriter::with_capacity(64 * 1024, &mut f);
            w.write_all(&self.head(key))?;
            for payload in payloads {
                let payload = payload.as_ref();
                if payload.len() > MAX_PAYLOAD {
                    return Err(io::Error::new(io::ErrorKind::InvalidInput, "a frame that is too long"));
                }
                let frame = self.frame(key, frames, payload);
                w.write_all(&frame)?;
                bytes += frame.len() as u64;
                frames += 1;
            }
            w.flush()?;
        }
        f.sync_all()?;
        Ok((frames, bytes))
    }

    /// A complete later frame rules out discarding the suffix as a torn append, even
    /// if the damaged length reaches or passes EOF. Under a key (`Some`) a frame is one that this file's writer made, so this is true of a log that has records after
    /// the damage and of no other. Without one (`None`, a log from before the key) a frame that a stranger put into a payload counts too, and a power cut in that
    /// record is refused as damage (Lean's `Unforged`): such a log cannot be told from one whose length was damaged.
    fn goes_on(&self, key: Option<&Key>, rem: &[u8], seq: u64) -> bool {
        let whole = |b: &[u8]| {
            let Some(h) = b.get(..FRAME_HEADER) else { return false };
            let (len, n) = (u32::from_le_bytes(h[4..8].try_into().expect("4 bytes")) as usize, u64::from_le_bytes(h[8..16].try_into().expect("8 bytes")));
            n > seq && b.get(FRAME_HEADER..FRAME_HEADER + len).is_some_and(|p| self.sum(key, n, p) == h[16..24])
        };
        (1..rem.len()).any(|i| rem[i..].starts_with(&self.magic) && whole(&rem[i..]))
    }

    /// What `read` makes of the payloads of a log, in their order from number 0 on, and where in `raw` the last whole frame ends. What a stop left of the last append is
    /// after that end: a header or a payload that is short, one with zeros for what did not arrive, a last frame whose checksum is not its own. Anything else that is
    /// not a frame, or any of those with a whole frame after it, is [`Damage`]. The frames are read under the file's key ([`Frames::key_of`]), and those of a file
    /// without one as they were written.
    pub(crate) fn scan<T, E: From<Damage>>(&self, raw: &[u8], mut read: impl FnMut(u64, &[u8]) -> Result<T, E>) -> Result<(Vec<T>, usize), E> {
        let key = self.key_of(raw)?;
        if key.is_none() && !self.is_without_key(raw) {
            return Err(Damage { offset: 0, reason: "the file begins with neither the key of a log nor a frame from before logs had one".into() }.into());
        }
        let key = key.as_ref();
        let mut all = Vec::new();
        let mut offset = if key.is_some() { HEAD } else { 0 };
        let mut expected_seq = 0u64;
        let damage = |offset: usize, reason: String| Damage { offset: offset as u64, reason };

        while offset < raw.len() {
            let rem = &raw[offset..];
            if rem.len() < FRAME_HEADER {
                // Torn trailing frame header at EOF: truncate cleanly to `offset`.
                break;
            }
            if rem[..4] != self.magic {
                if holed(rem) && !self.goes_on(key, rem, expected_seq) {
                    break;
                }
                return Err(damage(offset, format!("bad frame magic {:02x?}", &rem[..4])).into());
            }
            let len = u32::from_le_bytes(rem[4..8].try_into().expect("4 bytes")) as usize;
            if len > MAX_PAYLOAD {
                return Err(damage(offset, format!("frame payload length {len} exceeds max {MAX_PAYLOAD}")).into());
            }
            let seq = u64::from_le_bytes(rem[8..16].try_into().expect("8 bytes"));
            let tag: [u8; 8] = rem[16..24].try_into().expect("8 bytes");

            if rem.len() < FRAME_HEADER + len {
                if self.goes_on(key, rem, expected_seq) {
                    let old = if key.is_none() { ", or bytes that pass for one in a log from before its checksums had a key" } else { "" };
                    return Err(damage(offset, format!("incomplete frame precedes intact records{old}")).into());
                }
                break;
            }
            let payload = &rem[FRAME_HEADER..FRAME_HEADER + len];
            if self.sum(key, seq, payload) != tag {
                // If this is the very last frame in the file, treat a checksum mismatch at tail as a torn write
                // during crash before `fsync` completed; mid-file corruption is a hard error.
                if (FRAME_HEADER + len == rem.len() || holed(rem)) && !self.goes_on(key, rem, expected_seq) {
                    break;
                }
                return Err(damage(offset, format!("frame {seq} checksum mismatch in the middle of the log")).into());
            }
            if seq != expected_seq {
                return Err(damage(offset, format!("out-of-order frame seq {seq}, expected {expected_seq}")).into());
            }
            all.push(read(seq, payload)?);
            offset += FRAME_HEADER + len;
            expected_seq += 1;
        }
        Ok((all, offset))
    }
}

/// What [`Log::append`] and [`Log::rewrite`] have done when they are stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogStep {
    /// The frame is in the file, and not durable.
    Appended,
    /// The new log is durable beside the old one.
    Beside,
    /// It has the old one's name.
    Renamed,
}

impl LogStep {
    pub const ALL: [LogStep; 3] = [LogStep::Appended, LogStep::Beside, LogStep::Renamed];
}

/// A file of frames that grows at its end, among the records of a directory and held by whoever has those ([`Records::log`]).
pub struct Log {
    kind: &'static Frames,
    path: PathBuf,
    file: File,
    /// The key of the file that has the log's name.
    key: Key,
    frames: u64,
    written: u64,
    /// A write failed. What the disk has is known again when the log is opened.
    unsure: bool,
    stop: Option<LogStep>,
}

impl Log {
    fn open(path: PathBuf, kind: &'static Frames) -> io::Result<(Self, Vec<Vec<u8>>)> {
        let raw = there(fs::read(&path))?.unwrap_or_default();
        let (payloads, end) = kind.scan(&raw, |_, payload| Ok::<_, io::Error>(payload.to_vec()))?;
        let had = kind.key_of(&raw)?;
        let (key, written) = match had {
            Some(key) => (key, 0),
            None => {
                // No log yet, or one from before the checksums had a key: the frames it has, under a key of its own. Whenever the machine stops it is that log or this one.
                let key = Frames::fresh_key()?;
                let new = path.with_added_extension("new");
                let written = kind.beside(&new, &key, &payloads)?.1;
                fs::rename(&new, &path)?;
                (key, written)
            }
        };
        let file = OpenOptions::new().append(true).open(&path)?;
        if had.is_some() && end < raw.len() {
            file.set_len(end as u64)?;
        }
        // A process that was killed may have left a frame that is read here and that the disk does not have. Whoever goes by it says so to others, so it is durable first.
        file.sync_all()?;
        sync_dir(path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new(".")))?;
        Ok((Log { kind, path, file, key, frames: payloads.len() as u64, written, unsure: false, stop: None }, payloads))
    }

    /// The frames it has.
    pub fn frames(&self) -> u64 {
        self.frames
    }

    /// The bytes this process has written to it, by appending and by writing it anew.
    pub fn written(&self) -> u64 {
        self.written
    }

    /// Have the next write stop with an error once it has done `step`, as a machine that stops there would.
    #[cfg(test)]
    pub fn stop_after(&mut self, step: LogStep) {
        self.stop = Some(step);
    }

    fn done(&mut self, step: LogStep) -> io::Result<()> {
        if self.stop == Some(step) {
            self.stop = None;
            return Err(io::Error::other(format!("stopped after {step:?}")));
        }
        Ok(())
    }

    fn sure(&self) -> io::Result<()> {
        if self.unsure { Err(io::Error::other(format!("{}: a write failed, and what is there is known when it is opened again", self.path.display()))) } else { Ok(()) }
    }

    /// One more frame, durable when this returns. After an error the frame may be there or not, and nothing more is written until the log is opened again.
    pub fn append(&mut self, payload: &[u8]) -> io::Result<()> {
        self.sure()?;
        if payload.len() > MAX_PAYLOAD {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "a frame that is too long"));
        }
        self.unsure = true;
        let frame = self.kind.frame(&self.key, self.frames, payload);
        self.file.write_all(&frame)?;
        self.written += frame.len() as u64;
        self.done(LogStep::Appended)?;
        self.file.sync_data()?;
        self.frames += 1;
        self.unsure = false;
        Ok(())
    }

    /// Have these frames and no others: whenever the machine stops it is the old log or the new one, whole, and once this has returned the new one. For a log whose
    /// frames say together what fewer would. The new one has a key of its own, so nothing that is left of the old one on the disk is a frame of it.
    pub fn rewrite(&mut self, payloads: impl IntoIterator<Item = Vec<u8>>) -> io::Result<()> {
        self.sure()?;
        self.unsure = true;
        let new = self.path.with_added_extension("new");
        let key = Frames::fresh_key()?;
        let (frames, bytes) = self.kind.beside(&new, &key, payloads)?;
        self.written += bytes;
        self.done(LogStep::Beside)?;
        fs::rename(&new, &self.path)?;
        self.key = key;
        self.done(LogStep::Renamed)?;
        sync_dir(self.path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new(".")))?;
        self.file = OpenOptions::new().append(true).open(&self.path)?;
        self.frames = frames;
        self.unsure = false;
        Ok(())
    }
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

    /// The log `name` of this directory, and the payloads of the frames it has: beside the records, and no record. What a stop left of its last frame is cut off.
    pub(crate) fn log(&self, name: &str, kind: &'static Frames) -> io::Result<(Log, Vec<Vec<u8>>)> {
        if name.is_empty() || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-') {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "a log's name"));
        }
        Log::open(self.dir.join(format!("{name}{LOG}")), kind)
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

    /// A log is beside the records and none of them, has what was appended in that order, and written anew has what it was given. Frames of another kind are not its own.
    #[test]
    fn a_log_is_beside_the_records() {
        const KIND: Frames = Frames { magic: *b"TEST", domain: b"durable.tests" };
        const OTHER: Frames = Frames { magic: *b"TEST", domain: b"another" };
        let dir = tempfile::tempdir().unwrap();
        let mut r = Records::open(dir.path()).unwrap();
        r.put("one", b"value").unwrap();
        let (mut log, had) = r.log("one", &KIND).unwrap();
        assert!(had.is_empty());
        for i in 0..5u8 {
            log.append(&[i; 3]).unwrap();
        }
        assert_eq!((log.frames(), log.written()), (5, HEAD as u64 + 5 * (FRAME_HEADER as u64 + 3)));
        drop(log);
        assert_eq!(r.names().unwrap(), ["one"]);
        let (mut log, had) = r.log("one", &KIND).unwrap();
        assert_eq!(had, (0..5u8).map(|i| vec![i; 3]).collect::<Vec<_>>());
        log.rewrite([vec![9; 2]]).unwrap();
        log.append(&[8]).unwrap();
        assert_eq!(log.frames(), 2);
        drop(log);
        assert_eq!(r.log("one", &KIND).unwrap().1, [vec![9; 2], vec![8]]);
        assert_eq!(r.get("one").unwrap().unwrap(), b"value");
        assert!(r.log("one", &OTHER).is_err() && r.log("../x", &KIND).is_err() && r.log("", &KIND).is_err());
    }

    /// A log that a node wrote before files had a key is read as it was written, with what a stop left at its end cut off, and is under a key from then on. One whose
    /// beginning is neither is damaged and is left as it is.
    #[test]
    fn a_log_from_before_the_key_is_written_anew_under_one() {
        const KIND: Frames = Frames { magic: *b"TEST", domain: b"durable.tests" };
        let dir = tempfile::tempdir().unwrap();
        let r = Records::open(dir.path()).unwrap();
        let at = dir.path().join("old.log");
        let payloads: Vec<Vec<u8>> = (0..4u8).map(|i| vec![i; 5 + i as usize]).collect();
        let old: Vec<u8> = payloads.iter().enumerate().flat_map(|(n, p)| KIND.frame_without_key(n as u64, p)).collect();
        // Half of a fifth frame.
        fs::write(&at, [&old[..], &KIND.frame_without_key(4, &[9; 40])[..30]].concat()).unwrap();
        let (mut log, had) = r.log("old", &KIND).unwrap();
        assert_eq!((had, log.frames()), (payloads.clone(), 4));
        let now = fs::read(&at).unwrap();
        let key = KIND.key_of(&now).unwrap().expect("a key");
        assert_eq!(now, [&KIND.head(&key)[..], &payloads.iter().enumerate().flat_map(|(n, p)| KIND.frame(&key, n as u64, p)).collect::<Vec<u8>>()].concat());
        assert_eq!(log.written(), now.len() as u64);
        log.append(&[7]).unwrap();
        log.rewrite(payloads[..2].to_vec()).unwrap();
        drop(log);
        let other = KIND.key_of(&fs::read(&at).unwrap()).unwrap().expect("a key");
        assert_ne!(key, other, "a log that is written anew has another key");
        assert_eq!(r.log("old", &KIND).unwrap().1, payloads[..2]);
        // No log, and a file of zeros, are logs with nothing in them.
        let at = dir.path().join("none.log");
        for empty in [None, Some(vec![]), Some(vec![0; 100])] {
            match empty {
                None => drop(fs::remove_file(&at)),
                Some(b) => fs::write(&at, b).unwrap(),
            }
            let (log, had) = r.log("none", &KIND).unwrap();
            assert!(had.is_empty() && log.frames() == 0 && fs::read(&at).unwrap().len() == HEAD);
        }
        // The beginning is not there, of a log with a key and of one without: what comes after it is not read, and not written over.
        let whole = fs::read(&at).unwrap();
        for (bytes, lost) in [(&now, 0..4), (&now, 0..HEAD), (&now, 8..9), (&now, 40..41), (&whole, 0..1), (&whole, HEAD - 1..HEAD), (&old, 0..1), (&old, 20..21), (&old, FRAME_HEADER..FRAME_HEADER + 1)] {
            let mut b = bytes.clone();
            b[lost.clone()].iter_mut().for_each(|x| *x ^= 0x40);
            fs::write(&at, &b).unwrap();
            assert!(r.log("none", &KIND).is_err(), "{lost:?}");
            assert_eq!(fs::read(&at).unwrap(), b, "{lost:?}");
        }
        assert!(!dir.path().join("none.log.new").exists());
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

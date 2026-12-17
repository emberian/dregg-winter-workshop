// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Append-only, crash-persistent storage for [`StreamWorkerDefense`] bundles.
//!
//! Every frame is `payload_len: u32 LE || payload || tag: [u8; 32]`. The tag is BLAKE3 over the
//! journal header, length word, and payload. `open` streams frames instead of loading the whole
//! journal. Replay retains at most 4,096 keys and 512 MiB of resident defenses in append-order
//! FIFO, returning the latest value for each retained key oldest-first. Replacing a duplicate key
//! updates its value without changing its FIFO position. A partial final frame, a bad final tag,
//! or a malformed final payload is truncated and synced. Corruption in a non-final frame is an
//! error and never causes earlier valid records to be discarded.
//!
//! The active segment is sealed after a bounded observed-slot span. Sealed segments are deleted
//! only when their newest receipt is older than the full open-plus-court retention window.
//! On restart, a segment at least half expired by frame bytes can be replaced with its
//! surviving frames. The active file can also shrink to just a header after an idle spell. Reload
//! collapses duplicates and evicts older entries before returning, so the caller's defense cache
//! does not inherit an unbounded replay allocation.
//! Every in-budget record stays reachable through [`DefenseJournal::find_by_y_root`]: the journal
//! indexes the `Y` root of each defense to the offset of its latest frame, so a defense the
//! in-memory cache has evicted is read back (one seek, one frame) when a case names it. Records
//! above the replay byte budget are ignored rather than retained or indexed.
//! `y_tree` itself is derived data and is not serialized. New records store each canonical root for
//! indexing; selected replay records rebuild their trees and verify those roots.

use crate::stream_dispute::StreamWorkerDefense;
use dark_pouw::stream_reinspire::Q_STREAM;
use dreggference_wire::col_dispute::dispute58::host::build_y58_tree;
use dreggference_wire::col_dispute::dispute58::{valid_dispute58_dims, MAX_STREAM_ROWS};
use dreggference_wire::protocol::{COURT_WINDOW_SLOTS, DEFAULT_DISPUTE_OPEN_SLOTS};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

const JOURNAL_MAGIC: &[u8; 8] = b"DRGDEFJ\0";
const JOURNAL_VERSION: u16 = 1;
const LEGACY_HEADER_BYTES: usize = JOURNAL_MAGIC.len() + 2;
const LENGTH_BYTES: usize = 4;
const TAG_BYTES: usize = 32;
const KEY_BYTES: usize = 32 + 8;
const DEFENSE_HEADER_BYTES: usize = 4 * 4;
const MIN_PAYLOAD_BYTES: usize = KEY_BYTES + 4;
const MIN_FRAME_BYTES: usize = LENGTH_BYTES + MIN_PAYLOAD_BYTES + TAG_BYTES;
const MAX_FRAME_BYTES: usize = 512 * 1024 * 1024;
const MAX_PAYLOAD_BYTES: usize = MAX_FRAME_BYTES - LENGTH_BYTES - TAG_BYTES;
const MAX_DEFENSES_PER_RECORD: usize = 2 * MAX_STREAM_ROWS;
const MAX_REPLAY_ENTRIES: usize = 4096;
const MAX_REPLAY_BYTES: usize = 512 << 20;

const SEGMENT_VERSION: u16 = 2;
const SEGMENT_HEADER_BYTES: usize = JOURNAL_MAGIC.len() + 2 + 8 + 8;
const SEGMENT_SLOT_BYTES: usize = 16;
const SEGMENT_MIN_PAYLOAD_BYTES: usize = SEGMENT_SLOT_BYTES + MIN_PAYLOAD_BYTES;
const SEGMENT_MIN_FRAME_BYTES: usize = LENGTH_BYTES + SEGMENT_MIN_PAYLOAD_BYTES + TAG_BYTES;
const DEFENSE_RETENTION_SLOTS: u64 = DEFAULT_DISPUTE_OPEN_SLOTS + COURT_WINDOW_SLOTS;
const DEFENSE_SEGMENT_SPAN_SLOTS: u64 = 4096;
const _: () = assert!(DEFENSE_RETENTION_SLOTS == 53_430);

struct ReplayEntry {
    defenses: Vec<StreamWorkerDefense>,
    bytes: usize,
}

struct ReplayCache {
    entries: BTreeMap<([u8; 32], u64), ReplayEntry>,
    fifo: VecDeque<([u8; 32], u64)>,
    bytes: usize,
    max_entries: usize,
    max_bytes: usize,
}

impl ReplayCache {
    fn new(max_entries: usize, max_bytes: usize) -> Self {
        Self {
            entries: BTreeMap::new(),
            fifo: VecDeque::new(),
            bytes: 0,
            max_entries,
            max_bytes,
        }
    }

    fn evict_oldest(&mut self) -> Result<(), String> {
        let oldest = self
            .fifo
            .pop_front()
            .ok_or_else(|| "defense replay FIFO is empty while over budget".to_string())?;
        let old = self
            .entries
            .remove(&oldest)
            .ok_or_else(|| "defense replay FIFO references a missing key".to_string())?;
        self.bytes = self
            .bytes
            .checked_sub(old.bytes)
            .ok_or_else(|| "defense replay byte accounting underflow".to_string())?;
        Ok(())
    }

    fn insert(
        &mut self,
        key: ([u8; 32], u64),
        defenses: Vec<StreamWorkerDefense>,
    ) -> Result<(), String> {
        let bytes = defenses_bytes(&defenses)?;
        if bytes > self.max_bytes {
            return Err(format!(
                "defense bundle reserves {bytes} bytes, above its replay byte budget"
            ));
        }

        if let Some(old) = self.entries.get(&key) {
            self.bytes = self
                .bytes
                .checked_sub(old.bytes)
                .and_then(|remaining| remaining.checked_add(bytes))
                .ok_or_else(|| "defense replay replacement byte accounting overflow".to_string())?;
            let entry = self
                .entries
                .get_mut(&key)
                .ok_or_else(|| "defense replay replacement key disappeared".to_string())?;
            entry.defenses = defenses;
            entry.bytes = bytes;
        } else {
            self.bytes = self
                .bytes
                .checked_add(bytes)
                .ok_or_else(|| "defense replay byte accounting overflow".to_string())?;
            self.fifo.push_back(key);
            self.entries.insert(key, ReplayEntry { defenses, bytes });
        }

        while self.entries.len() > self.max_entries || self.bytes > self.max_bytes {
            self.evict_oldest()?;
        }
        debug_assert!(self.entries.len() <= self.max_entries);
        debug_assert!(self.bytes <= self.max_bytes);
        Ok(())
    }

    fn into_records(mut self) -> Result<Vec<(([u8; 32], u64), Vec<StreamWorkerDefense>)>, String> {
        let mut records = try_vec_with_capacity(self.entries.len(), "recovered defense records")?;
        while let Some(key) = self.fifo.pop_front() {
            let entry = self
                .entries
                .remove(&key)
                .ok_or_else(|| "defense replay output FIFO references a missing key".to_string())?;
            records.push((key, entry.defenses));
        }
        if !self.entries.is_empty() {
            return Err("defense replay output is missing FIFO entries".into());
        }
        Ok(records)
    }
}

fn defenses_bytes(defenses: &[StreamWorkerDefense]) -> Result<usize, String> {
    defenses
        .iter()
        .try_fold(0usize, |total, defense| {
            let mut bytes = total.checked_add(std::mem::size_of::<StreamWorkerDefense>())?;
            bytes = bytes.checked_add(defense.ksk_rows.capacity().checked_mul(24)?)?;
            bytes = bytes.checked_add(defense.y_tree.layers.capacity().checked_mul(24)?)?;
            bytes = bytes.checked_add(defense.query_b.capacity().checked_mul(8)?)?;
            bytes = bytes.checked_add(defense.y_row_major.capacity().checked_mul(8)?)?;
            for row in &defense.ksk_rows {
                bytes = bytes
                    .checked_add(24)?
                    .checked_add(row.capacity().checked_mul(8)?)?;
            }
            for layer in &defense.y_tree.layers {
                bytes = bytes
                    .checked_add(24)?
                    .checked_add(layer.capacity().checked_mul(32)?)?;
            }
            Some(bytes)
        })
        .ok_or_else(|| "defense byte geometry overflows".into())
}

struct LegacyDefenseJournal {
    file: File,
    /// `Y` root of every journaled defense -> byte offset of the latest frame holding it.
    by_y_root: BTreeMap<[u8; 32], u64>,
}

fn journal_header() -> [u8; LEGACY_HEADER_BYTES] {
    let mut header = [0u8; LEGACY_HEADER_BYTES];
    header[..JOURNAL_MAGIC.len()].copy_from_slice(JOURNAL_MAGIC);
    header[JOURNAL_MAGIC.len()..].copy_from_slice(&JOURNAL_VERSION.to_le_bytes());
    header
}

fn record_tag(length: &[u8; LENGTH_BYTES], payload: &[u8]) -> [u8; TAG_BYTES] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(&journal_header());
    hasher.update(length);
    hasher.update(payload);
    *hasher.finalize().as_bytes()
}

fn try_vec_with_capacity<T>(capacity: usize, what: &str) -> Result<Vec<T>, String> {
    let mut out = Vec::new();
    out.try_reserve_exact(capacity)
        .map_err(|e| format!("cannot allocate {capacity} {what}: {e}"))?;
    Ok(out)
}

fn valid_frame_at(file: &mut File, offset: u64, file_len: u64) -> Result<bool, String> {
    if offset > file_len || file_len - offset < MIN_FRAME_BYTES as u64 {
        return Ok(false);
    }
    file.seek(SeekFrom::Start(offset))
        .map_err(|e| format!("seek possible defense journal successor at {offset}: {e}"))?;
    let mut length = [0u8; LENGTH_BYTES];
    file.read_exact(&mut length)
        .map_err(|e| format!("read possible defense journal successor at {offset}: {e}"))?;
    let payload_len = u32::from_le_bytes(length) as usize;
    if !(MIN_PAYLOAD_BYTES..=MAX_PAYLOAD_BYTES).contains(&payload_len) {
        return Ok(false);
    }
    let frame_len = LENGTH_BYTES as u64 + payload_len as u64 + TAG_BYTES as u64;
    if file_len - offset < frame_len {
        return Ok(false);
    }
    let mut payload = try_vec_with_capacity(payload_len, "possible successor bytes")?;
    payload.resize(payload_len, 0);
    file.read_exact(&mut payload)
        .map_err(|e| format!("read possible defense journal successor payload at {offset}: {e}"))?;
    let mut tag = [0u8; TAG_BYTES];
    file.read_exact(&mut tag)
        .map_err(|e| format!("read possible defense journal successor tag at {offset}: {e}"))?;
    Ok(tag == record_tag(&length, &payload) && decode_record(&payload).is_ok())
}

/// A bad length is a torn tail only when no later byte offset starts a complete valid frame.
/// Checking both the tag and canonical decode prevents garbage in a torn payload from looking
/// like a successor and keeps a bad length ahead of a real frame a startup error.
fn has_valid_successor(file: &mut File, offset: u64, file_len: u64) -> Result<bool, String> {
    let Some(last_start) = file_len.checked_sub(MIN_FRAME_BYTES as u64) else {
        return Ok(false);
    };
    let mut candidate = offset
        .checked_add(1)
        .ok_or_else(|| "defense journal successor offset overflow".to_string())?;
    while candidate <= last_start {
        if valid_frame_at(file, candidate, file_len)? {
            return Ok(true);
        }
        candidate = candidate
            .checked_add(1)
            .ok_or_else(|| "defense journal successor offset overflow".to_string())?;
    }
    Ok(false)
}

fn sync_parent_directory(path: &Path) -> Result<(), String> {
    let dir = match path.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    File::open(dir)
        .and_then(|dir| dir.sync_all())
        .map_err(|e| format!("sync defense journal parent directory {}: {e}", dir.display()))
}

fn truncate_tail(file: &mut File, len: u64) -> Result<(), String> {
    file.set_len(len)
        .map_err(|e| format!("truncate torn/corrupt defense journal tail to {len}: {e}"))?;
    file.sync_data()
        .map_err(|e| format!("sync defense journal tail truncation at {len}: {e}"))?;
    file.seek(SeekFrom::Start(len))
        .map_err(|e| format!("seek recovered defense journal tail at {len}: {e}"))?;
    Ok(())
}

impl LegacyDefenseJournal {
    fn open_with_budget(
        path: impl AsRef<Path>,
        max_entries: usize,
        max_bytes: usize,
    ) -> Result<(Self, Vec<(([u8; 32], u64), Vec<StreamWorkerDefense>)>), String> {
        let mut file = OpenOptions::new()
            .create(true)
            .read(true)
            .append(true)
            .open(path.as_ref())
            .map_err(|e| format!("open defense journal {}: {e}", path.as_ref().display()))?;

        let mut file_len = file
            .metadata()
            .map_err(|e| format!("read defense journal metadata: {e}"))?
            .len();
        if file_len < LEGACY_HEADER_BYTES as u64 {
            file.set_len(0)
                .map_err(|e| format!("reset incomplete defense journal header: {e}"))?;
            file.seek(SeekFrom::Start(0))
                .map_err(|e| format!("seek new defense journal: {e}"))?;
            file.write_all(&journal_header())
                .map_err(|e| format!("write defense journal header: {e}"))?;
            file.sync_data()
                .map_err(|e| format!("sync new defense journal header: {e}"))?;
            sync_parent_directory(path.as_ref())?;
            file_len = LEGACY_HEADER_BYTES as u64;
        } else {
            file.seek(SeekFrom::Start(0))
                .map_err(|e| format!("seek defense journal header: {e}"))?;
            let mut header = [0u8; LEGACY_HEADER_BYTES];
            file.read_exact(&mut header)
                .map_err(|e| format!("read defense journal header: {e}"))?;
            if header != journal_header() {
                return Err("defense journal magic/version mismatch".into());
            }
        }

        let mut replay = ReplayCache::new(max_entries, max_bytes);
        let mut by_y_root = BTreeMap::new();
        let mut offset = LEGACY_HEADER_BYTES as u64;
        while offset < file_len {
            let remaining = file_len - offset;
            if remaining < MIN_FRAME_BYTES as u64 {
                truncate_tail(&mut file, offset)?;
                break;
            }

            file.seek(SeekFrom::Start(offset))
                .map_err(|e| format!("seek defense journal record at {offset}: {e}"))?;
            let mut length = [0u8; LENGTH_BYTES];
            file.read_exact(&mut length)
                .map_err(|e| format!("read defense journal record length at {offset}: {e}"))?;
            let payload_len = u32::from_le_bytes(length) as usize;
            if !(MIN_PAYLOAD_BYTES..=MAX_PAYLOAD_BYTES).contains(&payload_len) {
                if has_valid_successor(&mut file, offset, file_len)? {
                    return Err(format!(
                        "invalid defense journal record length {payload_len} at byte {offset} before a valid successor"
                    ));
                }
                truncate_tail(&mut file, offset)?;
                break;
            }

            let frame_len = LENGTH_BYTES + payload_len + TAG_BYTES;
            if remaining < frame_len as u64 {
                truncate_tail(&mut file, offset)?;
                break;
            }
            let is_tail = remaining == frame_len as u64;
            let mut payload = try_vec_with_capacity(payload_len, "record bytes")?;
            payload.resize(payload_len, 0);
            file.read_exact(&mut payload)
                .map_err(|e| format!("read defense journal payload at {offset}: {e}"))?;
            let mut actual_tag = [0u8; TAG_BYTES];
            file.read_exact(&mut actual_tag)
                .map_err(|e| format!("read defense journal tag at {offset}: {e}"))?;

            if actual_tag != record_tag(&length, &payload) {
                if is_tail {
                    truncate_tail(&mut file, offset)?;
                    break;
                }
                return Err(format!(
                    "non-tail defense journal record checksum mismatch at byte {offset}"
                ));
            }

            let (key, defenses) = match decode_record(&payload) {
                Ok(decoded) => decoded,
                Err(_) if is_tail => {
                    truncate_tail(&mut file, offset)?;
                    break;
                }
                Err(e) => {
                    return Err(format!(
                        "invalid non-tail defense journal record at byte {offset}: {e}"
                    ));
                }
            };
            if defenses_bytes(&defenses)? > max_bytes {
                // Older versions could journal a bundle their own replay cache could not hold.
                // Ignore that record, including its read-back index, and keep replaying later
                // frames instead of making the worker unable to start.
                offset += frame_len as u64;
                continue;
            }
            for defense in &defenses {
                by_y_root.insert(defense.y_tree.root(), offset);
            }
            replay
                .insert(key, defenses)
                .map_err(|e| format!("retain defense journal record at byte {offset}: {e}"))?;
            offset += frame_len as u64;
        }

        let records = replay.into_records()?;
        Ok((Self { file, by_y_root }, records))
    }

    fn read_frame_at(&mut self, offset: u64) -> Result<(([u8; 32], u64), Vec<StreamWorkerDefense>), String> {
        self.file
            .seek(SeekFrom::Start(offset))
            .map_err(|e| format!("seek defense journal record at {offset}: {e}"))?;
        let mut length = [0u8; LENGTH_BYTES];
        self.file
            .read_exact(&mut length)
            .map_err(|e| format!("read defense journal record length at {offset}: {e}"))?;
        let payload_len = u32::from_le_bytes(length) as usize;
        if !(MIN_PAYLOAD_BYTES..=MAX_PAYLOAD_BYTES).contains(&payload_len) {
            return Err(format!("invalid defense journal record length {payload_len} at byte {offset}"));
        }
        let mut payload = try_vec_with_capacity(payload_len, "record bytes")?;
        payload.resize(payload_len, 0);
        self.file
            .read_exact(&mut payload)
            .map_err(|e| format!("read defense journal payload at {offset}: {e}"))?;
        let mut tag = [0u8; TAG_BYTES];
        self.file
            .read_exact(&mut tag)
            .map_err(|e| format!("read defense journal tag at {offset}: {e}"))?;
        if tag != record_tag(&length, &payload) {
            return Err(format!("defense journal record checksum mismatch at byte {offset}"));
        }
        decode_record(&payload)
    }

}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SegmentHeader {
    id: u64,
    start_slot: u64,
}

impl SegmentHeader {
    fn encode(self) -> [u8; SEGMENT_HEADER_BYTES] {
        let mut out = [0u8; SEGMENT_HEADER_BYTES];
        out[..JOURNAL_MAGIC.len()].copy_from_slice(JOURNAL_MAGIC);
        out[JOURNAL_MAGIC.len()..10].copy_from_slice(&SEGMENT_VERSION.to_le_bytes());
        out[10..18].copy_from_slice(&self.id.to_le_bytes());
        out[18..26].copy_from_slice(&self.start_slot.to_le_bytes());
        out
    }

    fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != SEGMENT_HEADER_BYTES
            || src[..JOURNAL_MAGIC.len()] != JOURNAL_MAGIC[..]
            || u16::from_le_bytes(src[8..10].try_into().ok()?) != SEGMENT_VERSION
        {
            return None;
        }
        Some(Self {
            id: u64::from_le_bytes(src[10..18].try_into().ok()?),
            start_slot: u64::from_le_bytes(src[18..26].try_into().ok()?),
        })
    }
}

struct Segment {
    file: File,
    path: PathBuf,
    header: SegmentHeader,
    sealed: bool,
    records: u64,
    max_issued_slot: Option<u64>,
}

fn receipt_expired(issued: u64, observed: u64) -> bool {
    observed.saturating_sub(issued) > DEFENSE_RETENTION_SLOTS
}

impl Segment {
    fn new(file: File, path: PathBuf, header: SegmentHeader, sealed: bool) -> Self {
        Self {
            file,
            path,
            header,
            sealed,
            records: 0,
            max_issued_slot: None,
        }
    }

    fn expired_at(&self, observed_slot: u64) -> bool {
        self.sealed && self.max_issued_slot.is_some_and(|issued| receipt_expired(issued, observed_slot))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FrameLocation {
    segment_id: u64,
    offset: u64,
}

struct FrameMeta {
    location: FrameLocation,
    tag: [u8; TAG_BYTES],
    key: ([u8; 32], u64),
    issued_slot: u64,
    observed_slot: u64,
    resident_bytes: usize,
    y_roots: Vec<[u8; 32]>,
}

struct ReplayPlan {
    entries: BTreeMap<([u8; 32], u64), (usize, usize)>,
    fifo: VecDeque<([u8; 32], u64)>,
    bytes: usize,
    max_entries: usize,
    max_bytes: usize,
}

impl ReplayPlan {
    fn new(max_entries: usize, max_bytes: usize) -> Self {
        Self {
            entries: BTreeMap::new(),
            fifo: VecDeque::new(),
            bytes: 0,
            max_entries,
            max_bytes,
        }
    }

    fn insert(&mut self, index: usize, frame: &FrameMeta) -> Result<bool, String> {
        let bytes = frame.resident_bytes;
        if bytes > self.max_bytes {
            return Ok(false);
        }
        if let Some((old_index, old_bytes)) = self.entries.get_mut(&frame.key) {
            self.bytes = self
                .bytes
                .checked_sub(*old_bytes)
                .and_then(|remaining| remaining.checked_add(bytes))
                .ok_or_else(|| "defense replay replacement byte accounting overflow".to_string())?;
            *old_index = index;
            *old_bytes = bytes;
        } else {
            self.bytes = self
                .bytes
                .checked_add(bytes)
                .ok_or_else(|| "defense replay byte accounting overflow".to_string())?;
            self.fifo.push_back(frame.key);
            self.entries.insert(frame.key, (index, bytes));
        }
        while self.entries.len() > self.max_entries || self.bytes > self.max_bytes {
            let oldest = self
                .fifo
                .pop_front()
                .ok_or_else(|| "defense replay FIFO is empty while over budget".to_string())?;
            let (_, old_bytes) = self
                .entries
                .remove(&oldest)
                .ok_or_else(|| "defense replay FIFO references a missing key".to_string())?;
            self.bytes = self
                .bytes
                .checked_sub(old_bytes)
                .ok_or_else(|| "defense replay byte accounting underflow".to_string())?;
        }
        Ok(true)
    }

    fn into_indices(mut self) -> Result<Vec<usize>, String> {
        let mut indices = try_vec_with_capacity(self.entries.len(), "replayed defense indices")?;
        while let Some(key) = self.fifo.pop_front() {
            let (index, _) = self
                .entries
                .remove(&key)
                .ok_or_else(|| "defense replay output references a missing key".to_string())?;
            indices.push(index);
        }
        if !self.entries.is_empty() {
            return Err("defense replay output is missing FIFO entries".into());
        }
        Ok(indices)
    }
}

fn sealed_segment_path(base: &Path, id: u64) -> PathBuf {
    let mut path = base.as_os_str().to_os_string();
    path.push(format!(".segment-{id:020}.sealed"));
    PathBuf::from(path)
}

fn migration_path(base: &Path) -> PathBuf {
    let mut path = base.as_os_str().to_os_string();
    path.push(".migration.tmp");
    PathBuf::from(path)
}

fn sealed_segment_id(base: &Path, path: &Path) -> Option<u64> {
    let base = base.file_name()?.to_string_lossy();
    let name = path.file_name()?.to_string_lossy();
    name.strip_prefix(base.as_ref())?
        .strip_prefix(".segment-")?
        .strip_suffix(".sealed")?
        .parse()
        .ok()
}

fn create_segment(path: &Path, header: SegmentHeader) -> Result<Segment, String> {
    let mut file = OpenOptions::new()
        .create_new(true)
        .read(true)
        .write(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("create defense segment {}: {e}", path.display()))?;
    file.write_all(&header.encode())
        .and_then(|_| file.sync_all())
        .map_err(|e| format!("write defense segment header {}: {e}", path.display()))?;
    sync_parent_directory(path)?;
    Ok(Segment::new(file, path.to_path_buf(), header, false))
}

fn open_segment(path: &Path, sealed: bool) -> Result<Segment, String> {
    let mut file = OpenOptions::new()
        .read(true)
        .write(true)
        .append(!sealed)
        .open(path)
        .map_err(|e| format!("open defense segment {}: {e}", path.display()))?;
    let mut bytes = [0u8; SEGMENT_HEADER_BYTES];
    file.read_exact(&mut bytes)
        .map_err(|e| format!("read defense segment header {}: {e}", path.display()))?;
    let header = SegmentHeader::decode(&bytes)
        .ok_or_else(|| format!("invalid defense segment header {}", path.display()))?;
    Ok(Segment::new(file, path.to_path_buf(), header, sealed))
}

fn segment_record_tag(
    header: &SegmentHeader,
    length: &[u8; LENGTH_BYTES],
    payload: &[u8],
) -> [u8; TAG_BYTES] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(&header.encode());
    hasher.update(length);
    hasher.update(payload);
    *hasher.finalize().as_bytes()
}

fn valid_segment_frame_at(
    file: &mut File,
    header: &SegmentHeader,
    offset: u64,
    file_len: u64,
) -> Result<bool, String> {
    if offset > file_len || file_len - offset < SEGMENT_MIN_FRAME_BYTES as u64 {
        return Ok(false);
    }
    file.seek(SeekFrom::Start(offset))
        .map_err(|e| format!("seek possible segment successor at {offset}: {e}"))?;
    let mut length = [0u8; LENGTH_BYTES];
    file.read_exact(&mut length)
        .map_err(|e| format!("read possible segment successor at {offset}: {e}"))?;
    let payload_len = u32::from_le_bytes(length) as usize;
    if !(SEGMENT_MIN_PAYLOAD_BYTES..=MAX_PAYLOAD_BYTES).contains(&payload_len) {
        return Ok(false);
    }
    let frame_len = LENGTH_BYTES as u64 + payload_len as u64 + TAG_BYTES as u64;
    if file_len - offset < frame_len {
        return Ok(false);
    }
    let mut payload = try_vec_with_capacity(payload_len, "possible segment successor bytes")?;
    payload.resize(payload_len, 0);
    file.read_exact(&mut payload)
        .map_err(|e| format!("read possible segment successor payload at {offset}: {e}"))?;
    let mut tag = [0u8; TAG_BYTES];
    file.read_exact(&mut tag)
        .map_err(|e| format!("read possible segment successor tag at {offset}: {e}"))?;
    Ok(tag == segment_record_tag(header, &length, &payload)
        && scan_segment_record(&payload).is_ok())
}

fn segment_has_valid_successor(
    file: &mut File,
    header: &SegmentHeader,
    offset: u64,
    file_len: u64,
) -> Result<bool, String> {
    let Some(last_start) = file_len.checked_sub(SEGMENT_MIN_FRAME_BYTES as u64) else {
        return Ok(false);
    };
    let mut candidate = offset
        .checked_add(1)
        .ok_or_else(|| "defense segment successor offset overflow".to_string())?;
    while candidate <= last_start {
        if valid_segment_frame_at(file, header, candidate, file_len)? {
            return Ok(true);
        }
        candidate = candidate
            .checked_add(1)
            .ok_or_else(|| "defense segment successor offset overflow".to_string())?;
    }
    Ok(false)
}

fn scan_segment(segment: &mut Segment) -> Result<Vec<FrameMeta>, String> {
    let file_len = segment
        .file
        .metadata()
        .map_err(|e| format!("read defense segment metadata: {e}"))?
        .len();
    let mut frames = Vec::new();
    let mut offset = SEGMENT_HEADER_BYTES as u64;
    while offset < file_len {
        let remaining = file_len - offset;
        if remaining < SEGMENT_MIN_FRAME_BYTES as u64 {
            truncate_tail(&mut segment.file, offset)?;
            break;
        }
        segment.file.seek(SeekFrom::Start(offset))
            .map_err(|e| format!("seek defense segment record at {offset}: {e}"))?;
        let mut length = [0u8; LENGTH_BYTES];
        segment.file.read_exact(&mut length)
            .map_err(|e| format!("read defense segment length at {offset}: {e}"))?;
        let payload_len = u32::from_le_bytes(length) as usize;
        if !(SEGMENT_MIN_PAYLOAD_BYTES..=MAX_PAYLOAD_BYTES).contains(&payload_len) {
            if segment_has_valid_successor(&mut segment.file, &segment.header, offset, file_len)? {
                return Err(format!(
                    "invalid defense segment record length {payload_len} at byte {offset} before a valid successor"
                ));
            }
            truncate_tail(&mut segment.file, offset)?;
            break;
        }
        let frame_len = LENGTH_BYTES + payload_len + TAG_BYTES;
        if remaining < frame_len as u64 {
            truncate_tail(&mut segment.file, offset)?;
            break;
        }
        let is_tail = remaining == frame_len as u64;
        let mut payload = try_vec_with_capacity(payload_len, "segment record bytes")?;
        payload.resize(payload_len, 0);
        segment.file.read_exact(&mut payload)
            .map_err(|e| format!("read defense segment payload at {offset}: {e}"))?;
        let mut tag = [0u8; TAG_BYTES];
        segment.file.read_exact(&mut tag)
            .map_err(|e| format!("read defense segment tag at {offset}: {e}"))?;
        if tag != segment_record_tag(&segment.header, &length, &payload) {
            if is_tail {
                truncate_tail(&mut segment.file, offset)?;
                break;
            }
            return Err(format!("non-tail defense segment checksum mismatch at byte {offset}"));
        }
        let scanned = match scan_segment_record(&payload) {
            Ok(scanned) => scanned,
            Err(_) if is_tail => {
                truncate_tail(&mut segment.file, offset)?;
                break;
            }
            Err(e) => {
                return Err(format!(
                    "invalid non-tail defense segment record at byte {offset}: {e}"
                ));
            }
        };
        segment.records = segment.records.saturating_add(1);
        segment.max_issued_slot = Some(
            segment.max_issued_slot.map_or(scanned.issued_slot, |slot| slot.max(scanned.issued_slot)),
        );
        frames.push(FrameMeta {
            location: FrameLocation { segment_id: segment.header.id, offset },
            tag,
            key: scanned.key,
            issued_slot: scanned.issued_slot,
            observed_slot: scanned.observed_slot,
            resident_bytes: scanned.resident_bytes,
            y_roots: scanned.y_roots,
        });
        offset += frame_len as u64;
    }
    Ok(frames)
}

/// Copy only live frames, in their original order, without rebuilding resident trees.
/// The caller holds the worker journal lock through scan, replacement and replay.
/// Keep the v2 header verbatim because every frame tag commits to it.
fn compact_on_reopen(
    segment: &mut Segment,
    frames: &mut Vec<FrameMeta>,
    observed: u64,
    create: impl FnOnce(&Path) -> std::io::Result<tempfile::NamedTempFile>,
) -> Result<(), String> {
    let live = |frame: &FrameMeta| !receipt_expired(frame.issued_slot, observed);
    if frames.iter().all(live) {
        return Ok(());
    }
    let path = segment.path.clone();
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let len = segment.file.metadata().map_err(|e| format!("stat defense segment: {e}"))?.len();
    let ranges = || frames.iter().enumerate().filter(|(_, f)| live(f)).map(|(i, f)| {
        let end = frames.get(i + 1).map_or(len, |next| next.location.offset);
        (f.location.offset, end - f.location.offset)
    });
    let retained = ranges().map(|(_, bytes)| bytes).sum::<u64>();
    // Bound rewrite amplification. Every rewritten frame byte frees at least one byte.
    if retained > (len - SEGMENT_HEADER_BYTES as u64) / 2 {
        return Ok(());
    }
    let stage_live = || -> std::io::Result<_> {
        let mut stage = create(parent)?;
        let target = stage.as_file_mut();
        target.write_all(&segment.header.encode())?;
        for (offset, bytes) in ranges() {
            segment.file.seek(SeekFrom::Start(offset))?;
            if std::io::copy(&mut (&mut segment.file).take(bytes), target)? != bytes {
                return Err(std::io::ErrorKind::UnexpectedEof.into());
            }
        }
        target.sync_all()?;
        Ok(stage)
    };
    // Running out of scratch space must not prevent replay of the original.
    // Never suppress source damage, readback mismatches or a post-rename error.
    let before_publish = |e: std::io::Error| {
        use std::io::ErrorKind::{QuotaExceeded, StorageFull};
        if matches!(e.kind(), StorageFull | QuotaExceeded) {
            eprintln!("defense compaction deferred for {}: {e}", path.display());
            Ok(())
        } else {
            Err(format!("compact defense segment {}: {e}", path.display()))
        }
    };
    let stage = match stage_live() {
        Ok(stage) => stage,
        Err(e) => return before_publish(e),
    };

    // A scan may repair a torn tail. Require exact, ordered tag equality as well,
    // including the last live frame, before replacing the only published copy.
    let mut replacement = open_segment(stage.path(), segment.sealed)?;
    let scanned = scan_segment(&mut replacement)?;
    if replacement.header != segment.header
        || !scanned.iter().map(|f| f.tag).eq(frames.iter().filter(|f| live(f)).map(|f| f.tag))
    {
        return Err("compact defense readback differs from original live frames".into());
    }
    if let Err(e) = stage.persist(&path) {
        return before_publish(e.error);
    }
    replacement.path = path;
    *segment = replacement;
    *frames = scanned;
    sync_parent_directory(&segment.path)
}

fn read_segment_frame(
    segment: &mut Segment,
    offset: u64,
) -> Result<(([u8; 32], u64), u64, u64, Vec<StreamWorkerDefense>, usize), String> {
    segment.file.seek(SeekFrom::Start(offset))
        .map_err(|e| format!("seek defense segment record at {offset}: {e}"))?;
    let mut length = [0u8; LENGTH_BYTES];
    segment.file.read_exact(&mut length)
        .map_err(|e| format!("read defense segment length at {offset}: {e}"))?;
    let payload_len = u32::from_le_bytes(length) as usize;
    if !(SEGMENT_MIN_PAYLOAD_BYTES..=MAX_PAYLOAD_BYTES).contains(&payload_len) {
        return Err(format!("invalid defense segment record length {payload_len} at byte {offset}"));
    }
    let mut payload = try_vec_with_capacity(payload_len, "segment record bytes")?;
    payload.resize(payload_len, 0);
    segment.file.read_exact(&mut payload)
        .map_err(|e| format!("read defense segment payload at {offset}: {e}"))?;
    let mut tag = [0u8; TAG_BYTES];
    segment.file.read_exact(&mut tag)
        .map_err(|e| format!("read defense segment tag at {offset}: {e}"))?;
    if tag != segment_record_tag(&segment.header, &length, &payload) {
        return Err(format!("defense segment checksum mismatch at byte {offset}"));
    }
    decode_segment_record(&payload)
}

fn append_segment_record(
    segment: &mut Segment,
    key: ([u8; 32], u64),
    issued_slot: u64,
    observed_slot: u64,
    defenses: &[StreamWorkerDefense],
    max_resident_bytes: usize,
) -> Result<u64, String> {
    let resident_bytes = defenses_bytes(defenses)?;
    if resident_bytes > max_resident_bytes {
        return Err(format!(
            "defense bundle reserves {resident_bytes} bytes, above its append byte budget {max_resident_bytes}"
        ));
    }
    let payload = encode_segment_record(key, issued_slot, observed_slot, defenses)?;
    let payload_len = u32::try_from(payload.len())
        .map_err(|_| "defense segment payload exceeds u32 length encoding".to_string())?;
    let length = payload_len.to_le_bytes();
    let tag = segment_record_tag(&segment.header, &length, &payload);
    let len_before = segment.file.metadata()
        .map_err(|e| format!("read defense segment length before append: {e}"))?
        .len();
    let append_result = segment.file.write_all(&length)
        .and_then(|_| segment.file.write_all(&payload))
        .and_then(|_| segment.file.write_all(&tag))
        .and_then(|_| segment.file.sync_data());
    if let Err(error) = append_result {
        let mut message = format!(
            "defense segment append failed at {len_before}: {error}; rollback set_len({len_before})"
        );
        if let Err(e) = segment.file.set_len(len_before) {
            message.push_str(&format!("; rollback truncation failed: {e}"));
        }
        if let Err(e) = segment.file.sync_data() {
            message.push_str(&format!("; rollback sync failed: {e}"));
        }
        return Err(message);
    }
    segment.records = segment.records.saturating_add(1);
    segment.max_issued_slot = Some(
        segment.max_issued_slot.map_or(issued_slot, |slot| slot.max(issued_slot)),
    );
    Ok(len_before)
}

fn migrate_legacy(base: &Path, id: u64, observed_slot: u64) -> Result<(), String> {
    let (mut legacy, _) = LegacyDefenseJournal::open_with_budget(
        base,
        MAX_REPLAY_ENTRIES,
        MAX_REPLAY_BYTES,
    )?;
    let offsets: BTreeSet<u64> = legacy.by_y_root.values().copied().collect();
    let temporary = migration_path(base);
    match std::fs::remove_file(&temporary) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
            return Err(format!("remove stale defense migration file: {e}"));
        }
        _ => {}
    }
    let mut segment = create_segment(&temporary, SegmentHeader { id, start_slot: observed_slot })?;
    // V1 has no issue time. The policy-adjusted disposal watermark is not
    // a receipt timestamp. Keep undated frames until independently dated.
    let retained_from = u64::MAX;
    for offset in offsets {
        let (key, defenses) = legacy.read_frame_at(offset)?;
        append_segment_record(
            &mut segment,
            key,
            retained_from,
            observed_slot,
            &defenses,
            MAX_REPLAY_BYTES,
        )?;
    }
    segment.file.sync_all()
        .map_err(|e| format!("sync migrated defense segment: {e}"))?;
    drop(segment);
    drop(legacy);
    std::fs::rename(&temporary, base)
        .map_err(|e| format!("install migrated defense journal {}: {e}", base.display()))?;
    sync_parent_directory(base)
}

fn discover_segments(
    base: &Path,
    observed_slot: u64,
) -> Result<(BTreeMap<u64, Segment>, u64), String> {
    let dir = match base.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    let mut segments = BTreeMap::new();
    for entry in std::fs::read_dir(dir)
        .map_err(|e| format!("read defense journal directory {}: {e}", dir.display()))?
    {
        let path = entry.map_err(|e| format!("read defense segment directory entry: {e}"))?.path();
        let Some(id) = sealed_segment_id(base, &path) else {
            continue;
        };
        let segment = open_segment(&path, true)?;
        if segment.header.id != id {
            return Err(format!("defense segment id does not match {}", path.display()));
        }
        if segments.insert(id, segment).is_some() {
            return Err(format!("duplicate defense segment id {id}"));
        }
    }
    let next_id = segments.keys().next_back().map_or(0, |id| id.saturating_add(1));
    if !base.exists() {
        let segment = create_segment(base, SegmentHeader { id: next_id, start_slot: observed_slot })?;
        let id = segment.header.id;
        segments.insert(id, segment);
        return Ok((segments, id));
    }
    let file_len = std::fs::metadata(base)
        .map_err(|e| format!("read defense journal metadata: {e}"))?
        .len();
    if file_len < LEGACY_HEADER_BYTES as u64 {
        std::fs::remove_file(base)
            .map_err(|e| format!("remove incomplete defense segment header: {e}"))?;
        let segment = create_segment(base, SegmentHeader { id: next_id, start_slot: observed_slot })?;
        let id = segment.header.id;
        segments.insert(id, segment);
        return Ok((segments, id));
    }
    let mut version = [0u8; LEGACY_HEADER_BYTES];
    File::open(base).and_then(|mut file| file.read_exact(&mut version))
        .map_err(|e| format!("read defense journal version: {e}"))?;
    let version = u16::from_le_bytes(version[8..10].try_into().unwrap());
    if version == JOURNAL_VERSION {
        migrate_legacy(base, next_id, observed_slot)?;
    } else if version == SEGMENT_VERSION && file_len < SEGMENT_HEADER_BYTES as u64 {
        std::fs::remove_file(base)
            .map_err(|e| format!("remove incomplete v2 defense segment header: {e}"))?;
        let segment = create_segment(base, SegmentHeader { id: next_id, start_slot: observed_slot })?;
        let id = segment.header.id;
        segments.insert(id, segment);
        return Ok((segments, id));
    }
    let current = open_segment(base, false)?;
    if current.header.id <= segments.keys().next_back().copied().unwrap_or(0)
        && !segments.is_empty()
    {
        return Err("current defense segment does not follow its sealed segments".into());
    }
    let id = current.header.id;
    segments.insert(id, current);
    Ok((segments, id))
}

pub(crate) struct DefenseJournal {
    base_path: PathBuf,
    segments: BTreeMap<u64, Segment>,
    current_id: u64,
    observed_slot: u64,
    by_y_root: BTreeMap<[u8; 32], FrameLocation>,
    max_replay_bytes: usize,
}

impl DefenseJournal {
    #[cfg(test)]
    pub(crate) fn open(
        path: impl AsRef<Path>,
    ) -> Result<(Self, Vec<(([u8; 32], u64), Vec<StreamWorkerDefense>)>), String> {
        Self::open_at_with_budget(path, 0, MAX_REPLAY_ENTRIES, MAX_REPLAY_BYTES)
    }

    pub(crate) fn open_at(
        path: impl AsRef<Path>,
        observed_slot: u64,
    ) -> Result<(Self, Vec<(([u8; 32], u64), Vec<StreamWorkerDefense>)>), String> {
        Self::open_at_with_budget(path, observed_slot, MAX_REPLAY_ENTRIES, MAX_REPLAY_BYTES)
    }

    #[cfg(test)]
    fn open_with_budget(
        path: impl AsRef<Path>,
        max_entries: usize,
        max_bytes: usize,
    ) -> Result<(Self, Vec<(([u8; 32], u64), Vec<StreamWorkerDefense>)>), String> {
        Self::open_at_with_budget(path, 0, max_entries, max_bytes)
    }

    fn open_at_with_budget(
        path: impl AsRef<Path>,
        observed_slot: u64,
        max_entries: usize,
        max_bytes: usize,
    ) -> Result<(Self, Vec<(([u8; 32], u64), Vec<StreamWorkerDefense>)>), String> {
        let base_path = path.as_ref().to_path_buf();
        let (mut segments, current_id) = discover_segments(&base_path, observed_slot)?;
        let mut frames_by_segment = BTreeMap::new();
        // Older v2 files recorded the serving clock or a receipt timestamp.
        // They cannot advance the receiver's independently chosen disposal clock.
        for (id, segment) in &mut segments {
            let frames = scan_segment(segment)?;
            frames_by_segment.insert(*id, frames);
        }

        let expired: Vec<u64> = segments
            .iter()
            .filter(|(_, segment)| segment.expired_at(observed_slot))
            .map(|(id, _)| *id)
            .collect();
        for id in &expired {
            let segment = segments.remove(id).expect("expired segment is present");
            std::fs::remove_file(&segment.path)
                .map_err(|e| format!("prune expired defense segment {}: {e}", segment.path.display()))?;
            frames_by_segment.remove(id);
        }
        if !expired.is_empty() {
            sync_parent_directory(&base_path)?;
        }

        let mut frames = Vec::new();
        for (id, segment) in &mut segments {
            if let Some(mut segment_frames) = frames_by_segment.remove(id) {
                compact_on_reopen(segment, &mut segment_frames, observed_slot, |dir| {
                    tempfile::Builder::new().prefix(".defense-compact-").tempfile_in(dir)
                })?;
                frames.append(&mut segment_frames);
            }
        }
        let mut plan = ReplayPlan::new(max_entries, max_bytes);
        let mut by_y_root = BTreeMap::new();
        for (index, frame) in frames.iter().enumerate() {
            if plan.insert(index, frame)? {
                for &root in &frame.y_roots {
                    by_y_root.insert(root, frame.location);
                }
            }
        }
        let selected = plan.into_indices()?;
        let mut records = try_vec_with_capacity(selected.len(), "recovered defense records")?;
        for index in selected {
            let frame = &frames[index];
            let segment = segments
                .get_mut(&frame.location.segment_id)
                .ok_or_else(|| "replayed defense references a pruned segment".to_string())?;
            let (key, issued_slot, record_observed_slot, defenses, resident_bytes) =
                read_segment_frame(segment, frame.location.offset)?;
            if key != frame.key
                || issued_slot != frame.issued_slot
                || record_observed_slot != frame.observed_slot
                || resident_bytes != frame.resident_bytes
            {
                return Err("defense segment replay metadata mismatch".into());
            }
            records.push((key, defenses));
        }
        Ok((
            Self {
                base_path,
                segments,
                current_id,
                observed_slot,
                by_y_root,
                max_replay_bytes: max_bytes,
            },
            records,
        ))
    }

    fn prune_expired(&mut self, observed_slot: u64) -> Result<(), String> {
        self.observed_slot = self.observed_slot.max(observed_slot);
        let expired: Vec<u64> = self
            .segments
            .iter()
            .filter(|(_, segment)| segment.expired_at(observed_slot))
            .map(|(id, _)| *id)
            .collect();
        for id in &expired {
            let path = self.segments.get(id).expect("expired segment is present").path.clone();
            std::fs::remove_file(&path)
                .map_err(|e| format!("prune expired defense segment {}: {e}", path.display()))?;
            self.segments.remove(id);
            self.by_y_root.retain(|_, location| location.segment_id != *id);
        }
        if !expired.is_empty() {
            sync_parent_directory(&self.base_path)?;
        }
        Ok(())
    }

    fn seal_current(&mut self, observed_slot: u64) -> Result<(), String> {
        let current_id = self.current_id;
        let current = self
            .segments
            .get_mut(&current_id)
            .ok_or_else(|| "current defense segment is missing".to_string())?;
        if current.records == 0 {
            current.file.set_len(0)
                .and_then(|_| current.file.seek(SeekFrom::Start(0)).map(|_| ()))
                .map_err(|e| format!("reset empty current defense segment: {e}"))?;
            current.header.start_slot = observed_slot;
            current.file.write_all(&current.header.encode())
                .and_then(|_| current.file.sync_all())
                .map_err(|e| format!("rewrite empty current defense segment: {e}"))?;
            return Ok(());
        }
        current.file.sync_data()
            .map_err(|e| format!("sync current defense segment before sealing: {e}"))?;
        let sealed_path = sealed_segment_path(&self.base_path, current_id);
        std::fs::rename(&current.path, &sealed_path)
            .map_err(|e| format!("seal defense segment {current_id}: {e}"))?;
        current.path = sealed_path;
        current.sealed = true;
        sync_parent_directory(&self.base_path)?;

        let new_id = current_id
            .checked_add(1)
            .ok_or_else(|| "defense segment id overflow".to_string())?;
        let new_segment = create_segment(
            &self.base_path,
            SegmentHeader { id: new_id, start_slot: observed_slot },
        )?;
        self.segments.insert(new_id, new_segment);
        self.current_id = new_id;
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn append(
        &mut self,
        key: ([u8; 32], u64),
        defenses: &[StreamWorkerDefense],
    ) -> Result<(), String> {
        let observed_slot = self.observed_slot;
        self.append_at(key, observed_slot, observed_slot, defenses)
    }

    pub(crate) fn append_at(
        &mut self,
        key: ([u8; 32], u64),
        issued_slot: u64,
        observed_slot: u64,
        defenses: &[StreamWorkerDefense],
    ) -> Result<(), String> {
        let disposal_slot = observed_slot;
        self.prune_expired(disposal_slot)?;
        let observed_slot = self.observed_slot;
        let current = self
            .segments
            .get(&self.current_id)
            .ok_or_else(|| "current defense segment is missing".to_string())?;
        if observed_slot >= current.header.start_slot.saturating_add(DEFENSE_SEGMENT_SPAN_SLOTS) {
            self.seal_current(observed_slot)?;
            self.prune_expired(disposal_slot)?;
        }
        let current_id = self.current_id;
        let current = self
            .segments
            .get_mut(&current_id)
            .ok_or_else(|| "current defense segment is missing".to_string())?;
        let offset = append_segment_record(
            current,
            key,
            issued_slot,
            observed_slot,
            defenses,
            self.max_replay_bytes,
        )?;
        for defense in defenses {
            self.by_y_root.insert(
                defense.y_tree.root(),
                FrameLocation { segment_id: current_id, offset },
            );
        }
        Ok(())
    }

    pub(crate) fn find_by_y_root(
        &mut self,
        y_root: &[u8; 32],
    ) -> Result<Option<(([u8; 32], u64), Vec<StreamWorkerDefense>)>, String> {
        let Some(&location) = self.by_y_root.get(y_root) else {
            return Ok(None);
        };
        let segment = self
            .segments
            .get_mut(&location.segment_id)
            .ok_or_else(|| "defense index references a missing segment".to_string())?;
        let (key, _, _, defenses, _) = read_segment_frame(segment, location.offset)?;
        if !defenses.iter().any(|defense| defense.y_tree.root() == *y_root) {
            return Err(format!(
                "defense segment index names byte {}, which holds no such Y root",
                location.offset
            ));
        }
        Ok(Some((key, defenses)))
    }

    #[cfg(test)]
    fn live_segment_count(&self) -> usize {
        self.segments.len()
    }
}

fn validate_shape(shape: [u32; 4]) -> Result<(), String> {
    let [m_rows, dim_k, dim_n, ksk_row_len] = shape;
    if ksk_row_len == 0 || !valid_dispute58_dims(m_rows, dim_k, dim_n, ksk_row_len) {
        return Err(format!(
            "invalid defense shape m_rows={m_rows} dim_k={dim_k} dim_n={dim_n} ksk_row_len={ksk_row_len}"
        ));
    }
    Ok(())
}

fn validate_values(
    shape: [u32; 4],
    query_b: &[i64],
    ksk_rows: &[Vec<u64>],
    y_row_major: &[u64],
) -> Result<(), String> {
    validate_shape(shape)?;
    let [m_rows, dim_k, dim_n, ksk_row_len] = shape.map(|v| v as usize);
    let query_len = m_rows
        .checked_mul(dim_k)
        .ok_or_else(|| "defense query shape overflow".to_string())?;
    let y_len = m_rows
        .checked_mul(dim_n)
        .ok_or_else(|| "defense Y shape overflow".to_string())?;
    if query_b.len() != query_len {
        return Err(format!(
            "defense query length {} does not equal m_rows*dim_k={query_len}",
            query_b.len()
        ));
    }
    if ksk_rows.len() != m_rows {
        return Err(format!(
            "defense KSK row count {} does not equal m_rows={m_rows}",
            ksk_rows.len()
        ));
    }
    if ksk_rows.iter().any(|row| row.len() != ksk_row_len) {
        return Err("defense KSK rows have inconsistent lengths".into());
    }
    if y_row_major.len() != y_len {
        return Err(format!(
            "defense Y length {} does not equal m_rows*dim_n={y_len}",
            y_row_major.len()
        ));
    }

    let half_q = (Q_STREAM / 2) as i64;
    if query_b.iter().any(|&v| !(-half_q..=half_q).contains(&v)) {
        return Err("non-canonical centered query residue".into());
    }
    if ksk_rows.iter().flatten().any(|&v| v >= Q_STREAM) {
        return Err("non-canonical KSK residue".into());
    }
    if y_row_major.iter().any(|&v| v >= Q_STREAM) {
        return Err("non-canonical Y residue".into());
    }
    Ok(())
}

fn defense_shape(defense: &StreamWorkerDefense) -> Result<[u32; 4], String> {
    let ksk_row_len = defense.ksk_rows.first().map_or(0, Vec::len);
    let shape = [
        u32::try_from(defense.m_rows).map_err(|_| "defense m_rows exceeds u32".to_string())?,
        u32::try_from(defense.dim_k).map_err(|_| "defense dim_k exceeds u32".to_string())?,
        u32::try_from(defense.dim_n).map_err(|_| "defense dim_n exceeds u32".to_string())?,
        u32::try_from(ksk_row_len).map_err(|_| "defense KSK row length exceeds u32".to_string())?,
    ];
    validate_values(
        shape,
        &defense.query_b,
        &defense.ksk_rows,
        &defense.y_row_major,
    )?;
    Ok(shape)
}

fn extend_i64s(out: &mut Vec<u8>, values: &[i64]) {
    for &value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

fn extend_u64s(out: &mut Vec<u8>, values: &[u64]) {
    for &value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

fn encode_record(
    key: ([u8; 32], u64),
    defenses: &[StreamWorkerDefense],
) -> Result<Vec<u8>, String> {
    if defenses.len() > MAX_DEFENSES_PER_RECORD {
        return Err(format!(
            "defense count {} exceeds per-record bound {MAX_DEFENSES_PER_RECORD}",
            defenses.len()
        ));
    }

    let mut shapes = try_vec_with_capacity(defenses.len(), "defense shapes")?;
    let mut payload_len = MIN_PAYLOAD_BYTES;
    for defense in defenses {
        let shape = defense_shape(defense)?;
        let ksk_values = defense.ksk_rows.iter().try_fold(0usize, |total, row| {
            total
                .checked_add(row.len())
                .ok_or_else(|| "defense KSK encoded length overflow".to_string())
        })?;
        let value_count = defense
            .query_b
            .len()
            .checked_add(ksk_values)
            .and_then(|n| n.checked_add(defense.y_row_major.len()))
            .ok_or_else(|| "defense encoded value count overflow".to_string())?;
        let defense_len = value_count
            .checked_mul(8)
            .and_then(|n| n.checked_add(DEFENSE_HEADER_BYTES))
            .ok_or_else(|| "defense encoded byte length overflow".to_string())?;
        payload_len = payload_len
            .checked_add(defense_len)
            .ok_or_else(|| "defense record length overflow".to_string())?;
        if payload_len > MAX_PAYLOAD_BYTES {
            return Err(format!(
                "defense record exceeds 512 MiB frame bound (payload {payload_len} bytes)"
            ));
        }
        shapes.push(shape);
    }

    let mut out = try_vec_with_capacity(payload_len, "encoded record bytes")?;
    out.extend_from_slice(&key.0);
    out.extend_from_slice(&key.1.to_le_bytes());
    out.extend_from_slice(&(defenses.len() as u32).to_le_bytes());
    for (defense, shape) in defenses.iter().zip(shapes) {
        for word in shape {
            out.extend_from_slice(&word.to_le_bytes());
        }
        extend_i64s(&mut out, &defense.query_b);
        for row in &defense.ksk_rows {
            extend_u64s(&mut out, row);
        }
        extend_u64s(&mut out, &defense.y_row_major);
    }
    debug_assert_eq!(out.len(), payload_len);
    Ok(out)
}

struct Cursor<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, offset: 0 }
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], String> {
        let end = self
            .offset
            .checked_add(len)
            .ok_or_else(|| "defense record cursor overflow".to_string())?;
        if end > self.bytes.len() {
            return Err("truncated defense record payload".into());
        }
        let out = &self.bytes[self.offset..end];
        self.offset = end;
        Ok(out)
    }

    fn u32(&mut self) -> Result<u32, String> {
        let bytes = self.take(4)?;
        let mut word = [0u8; 4];
        word.copy_from_slice(bytes);
        Ok(u32::from_le_bytes(word))
    }

    fn u64(&mut self) -> Result<u64, String> {
        let bytes = self.take(8)?;
        let mut word = [0u8; 8];
        word.copy_from_slice(bytes);
        Ok(u64::from_le_bytes(word))
    }

    fn finish(self) -> Result<(), String> {
        if self.offset != self.bytes.len() {
            return Err(format!(
                "defense record has {} trailing payload bytes",
                self.bytes.len() - self.offset
            ));
        }
        Ok(())
    }
}

fn read_u64s(cursor: &mut Cursor<'_>, len: usize) -> Result<Vec<u64>, String> {
    let byte_len = len
        .checked_mul(8)
        .ok_or_else(|| "decoded u64 vector byte length overflow".to_string())?;
    let bytes = cursor.take(byte_len)?;
    let mut out = try_vec_with_capacity(len, "decoded u64 values")?;
    for chunk in bytes.chunks_exact(8) {
        let mut word = [0u8; 8];
        word.copy_from_slice(chunk);
        out.push(u64::from_le_bytes(word));
    }
    Ok(out)
}

fn read_i64s(cursor: &mut Cursor<'_>, len: usize) -> Result<Vec<i64>, String> {
    let byte_len = len
        .checked_mul(8)
        .ok_or_else(|| "decoded i64 vector byte length overflow".to_string())?;
    let bytes = cursor.take(byte_len)?;
    let mut out = try_vec_with_capacity(len, "decoded i64 values")?;
    for chunk in bytes.chunks_exact(8) {
        let mut word = [0u8; 8];
        word.copy_from_slice(chunk);
        out.push(i64::from_le_bytes(word));
    }
    Ok(out)
}

fn decode_record(payload: &[u8]) -> Result<(([u8; 32], u64), Vec<StreamWorkerDefense>), String> {
    let mut cursor = Cursor::new(payload);
    let mut key = [0u8; 32];
    key.copy_from_slice(cursor.take(32)?);
    let sequence = cursor.u64()?;
    let defense_count = cursor.u32()? as usize;
    if defense_count > MAX_DEFENSES_PER_RECORD {
        return Err(format!(
            "decoded defense count {defense_count} exceeds bound {MAX_DEFENSES_PER_RECORD}"
        ));
    }
    let mut defenses = try_vec_with_capacity(defense_count, "decoded defenses")?;
    for _ in 0..defense_count {
        let shape = [cursor.u32()?, cursor.u32()?, cursor.u32()?, cursor.u32()?];
        validate_shape(shape)?;
        let [m_rows, dim_k, dim_n, ksk_row_len] = shape.map(|v| v as usize);
        let query_len = m_rows
            .checked_mul(dim_k)
            .ok_or_else(|| "decoded query shape overflow".to_string())?;
        let y_len = m_rows
            .checked_mul(dim_n)
            .ok_or_else(|| "decoded Y shape overflow".to_string())?;
        let query_b = read_i64s(&mut cursor, query_len)?;
        let mut ksk_rows = try_vec_with_capacity(m_rows, "decoded KSK rows")?;
        for _ in 0..m_rows {
            ksk_rows.push(read_u64s(&mut cursor, ksk_row_len)?);
        }
        let y_row_major = read_u64s(&mut cursor, y_len)?;
        validate_values(shape, &query_b, &ksk_rows, &y_row_major)?;
        // This is the canonical builder used by dark-pouw's Dispute58 methods. The dark-pouw
        // module does not re-export it, while dreggference-wire re-exports the same hfhss-wire type.
        let y_tree = build_y58_tree(&y_row_major)
            .ok_or_else(|| "cannot rebuild canonical defense Y tree".to_string())?;
        defenses.push(StreamWorkerDefense {
            m_rows,
            dim_k,
            dim_n,
            query_b,
            ksk_rows,
            y_row_major,
            y_tree,
        });
    }
    cursor.finish()?;
    Ok(((key, sequence), defenses))
}

struct ScannedSegmentRecord {
    key: ([u8; 32], u64),
    issued_slot: u64,
    observed_slot: u64,
    resident_bytes: usize,
    y_roots: Vec<[u8; 32]>,
    legacy_payload: std::ops::Range<usize>,
}

fn residue_bytes(len: usize) -> Result<usize, String> {
    len.checked_mul(8)
        .ok_or_else(|| "defense residue byte geometry overflow".to_string())
}

fn defense_resident_bytes(shape: [u32; 4]) -> Result<usize, String> {
    validate_shape(shape)?;
    let [m_rows, dim_k, dim_n, ksk_row_len] = shape.map(|value| value as usize);
    let query_len = m_rows
        .checked_mul(dim_k)
        .ok_or_else(|| "defense query geometry overflow".to_string())?;
    let y_len = m_rows
        .checked_mul(dim_n)
        .ok_or_else(|| "defense Y geometry overflow".to_string())?;
    let leaves = y_len
        .checked_next_power_of_two()
        .ok_or_else(|| "defense Y tree geometry overflow".to_string())?;
    let depth = if leaves == 1 { 0 } else { leaves.trailing_zeros() as usize };
    (|| {
        let mut bytes = std::mem::size_of::<StreamWorkerDefense>();
        bytes = bytes.checked_add(m_rows.checked_mul(24)?)?;
        bytes = bytes.checked_add((depth + 1).checked_mul(24)?)?;
        bytes = bytes.checked_add(query_len.checked_mul(8)?)?;
        bytes = bytes.checked_add(y_len.checked_mul(8)?)?;
        for _ in 0..m_rows {
            bytes = bytes
                .checked_add(24)?
                .checked_add(ksk_row_len.checked_mul(8)?)?;
        }
        let mut layer_len = leaves;
        for _ in 0..=depth {
            bytes = bytes
                .checked_add(24)?
                .checked_add(layer_len.checked_mul(32)?)?;
            layer_len /= 2;
        }
        Some(bytes)
    })()
    .ok_or_else(|| "defense byte geometry overflows".to_string())
}

fn raw_u64s_are_canonical(bytes: &[u8]) -> bool {
    bytes.chunks_exact(8).all(|chunk| {
        u64::from_le_bytes(chunk.try_into().expect("eight-byte residue")) < Q_STREAM
    })
}

fn raw_i64s_are_canonical(bytes: &[u8]) -> bool {
    let half_q = (Q_STREAM / 2) as i64;
    bytes.chunks_exact(8).all(|chunk| {
        let value = i64::from_le_bytes(chunk.try_into().expect("eight-byte residue"));
        (-half_q..=half_q).contains(&value)
    })
}

fn scan_legacy_record(payload: &[u8]) -> Result<(usize, u64), String> {
    let mut cursor = Cursor::new(payload);
    let _key = cursor.take(32)?;
    let _sequence = cursor.u64()?;
    let defense_count = cursor.u32()? as usize;
    if defense_count > MAX_DEFENSES_PER_RECORD {
        return Err(format!("decoded defense count {defense_count} exceeds bound"));
    }
    let mut resident_bytes = 0usize;
    for _ in 0..defense_count {
        let shape = [cursor.u32()?, cursor.u32()?, cursor.u32()?, cursor.u32()?];
        validate_shape(shape)?;
        let [m_rows, dim_k, dim_n, ksk_row_len] = shape.map(|value| value as usize);
        let query_len = m_rows
            .checked_mul(dim_k)
            .ok_or_else(|| "scanned query shape overflow".to_string())?;
        let y_len = m_rows
            .checked_mul(dim_n)
            .ok_or_else(|| "scanned Y shape overflow".to_string())?;
        if !raw_i64s_are_canonical(cursor.take(residue_bytes(query_len)?)?) {
            return Err("non-canonical centered query residue".into());
        }
        for _ in 0..m_rows {
            if !raw_u64s_are_canonical(cursor.take(residue_bytes(ksk_row_len)?)?) {
                return Err("non-canonical KSK residue".into());
            }
        }
        if !raw_u64s_are_canonical(cursor.take(residue_bytes(y_len)?)?) {
            return Err("non-canonical Y residue".into());
        }
        resident_bytes = resident_bytes
            .checked_add(defense_resident_bytes(shape)?)
            .ok_or_else(|| "defense resident byte geometry overflow".to_string())?;
    }
    cursor.finish()?;
    Ok((resident_bytes, defense_count as u64))
}

fn scan_segment_record(payload: &[u8]) -> Result<ScannedSegmentRecord, String> {
    if payload.len() < SEGMENT_MIN_PAYLOAD_BYTES {
        return Err("truncated defense segment payload".into());
    }
    let issued_slot = u64::from_le_bytes(payload[0..8].try_into().unwrap());
    let observed_slot = u64::from_le_bytes(payload[8..16].try_into().unwrap());
    let count_at = SEGMENT_SLOT_BYTES + KEY_BYTES;
    let defense_count = u32::from_le_bytes(payload[count_at..count_at + 4].try_into().unwrap()) as usize;
    if defense_count > MAX_DEFENSES_PER_RECORD {
        return Err(format!("decoded defense count {defense_count} exceeds bound"));
    }
    let roots_len = defense_count
        .checked_mul(32)
        .ok_or_else(|| "defense root table overflow".to_string())?;
    let body_end = payload
        .len()
        .checked_sub(roots_len)
        .filter(|end| *end >= SEGMENT_SLOT_BYTES + MIN_PAYLOAD_BYTES)
        .ok_or_else(|| "truncated defense segment root table".to_string())?;
    let (resident_bytes, scanned_count) = scan_legacy_record(&payload[SEGMENT_SLOT_BYTES..body_end])?;
    if scanned_count != defense_count as u64 {
        return Err("defense segment defense count mismatch".into());
    }
    let mut key = [0u8; 32];
    key.copy_from_slice(&payload[SEGMENT_SLOT_BYTES..SEGMENT_SLOT_BYTES + 32]);
    let sequence = u64::from_le_bytes(
        payload[SEGMENT_SLOT_BYTES + 32..SEGMENT_SLOT_BYTES + 40]
            .try_into()
            .unwrap(),
    );
    let mut y_roots = try_vec_with_capacity(defense_count, "defense Y roots")?;
    for root in payload[body_end..].chunks_exact(32) {
        y_roots.push(root.try_into().expect("32-byte Y root"));
    }
    Ok(ScannedSegmentRecord {
        key: (key, sequence),
        issued_slot,
        observed_slot,
        resident_bytes,
        y_roots,
        legacy_payload: SEGMENT_SLOT_BYTES..body_end,
    })
}

fn encode_segment_record(
    key: ([u8; 32], u64),
    issued_slot: u64,
    observed_slot: u64,
    defenses: &[StreamWorkerDefense],
) -> Result<Vec<u8>, String> {
    let legacy = encode_record(key, defenses)?;
    let roots_len = defenses
        .len()
        .checked_mul(32)
        .ok_or_else(|| "defense root table overflow".to_string())?;
    let payload_len = SEGMENT_SLOT_BYTES
        .checked_add(legacy.len())
        .and_then(|len| len.checked_add(roots_len))
        .filter(|len| *len <= MAX_PAYLOAD_BYTES)
        .ok_or_else(|| "defense segment record exceeds 512 MiB frame bound".to_string())?;
    let mut out = try_vec_with_capacity(payload_len, "encoded segment record")?;
    out.extend_from_slice(&issued_slot.to_le_bytes());
    out.extend_from_slice(&observed_slot.to_le_bytes());
    out.extend_from_slice(&legacy);
    for defense in defenses {
        out.extend_from_slice(&defense.y_tree.root());
    }
    debug_assert_eq!(out.len(), payload_len);
    Ok(out)
}

fn decode_segment_record(
    payload: &[u8],
) -> Result<(([u8; 32], u64), u64, u64, Vec<StreamWorkerDefense>, usize), String> {
    let scanned = scan_segment_record(payload)?;
    let (key, defenses) = decode_record(&payload[scanned.legacy_payload.clone()])?;
    if key != scanned.key
        || defenses.len() != scanned.y_roots.len()
        || defenses
            .iter()
            .zip(&scanned.y_roots)
            .any(|(defense, root)| defense.y_tree.root() != *root)
    {
        return Err("defense segment Y root does not match its canonical residues".into());
    }
    let resident_bytes = defenses_bytes(&defenses)?;
    if resident_bytes != scanned.resident_bytes {
        return Err(format!(
            "defense resident geometry mismatch: scanned {}, decoded {resident_bytes}",
            scanned.resident_bytes
        ));
    }
    #[cfg(test)]
    for _ in &defenses {
        Y_TREE_REBUILDS.with(|count| count.set(count.get() + 1));
    }
    Ok((key, scanned.issued_slot, scanned.observed_slot, defenses, resident_bytes))
}

#[cfg(test)]
thread_local! {
    static Y_TREE_REBUILDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(all(test, target_os = "linux"))]
mod cut;

#[cfg(test)]
mod tests {
    use super::*;

    fn test_key(byte: u8, sequence: u64) -> ([u8; 32], u64) {
        ([byte; 32], sequence)
    }

    fn test_defense(seed: u64, m_rows: usize) -> StreamWorkerDefense {
        let dim_k = 128;
        let dim_n = 256;
        let query_b = (0..m_rows * dim_k)
            .map(|i| ((i as i64 * 31 + seed as i64) % 257) - 128)
            .collect();
        let ksk_rows = (0..m_rows)
            .map(|row| {
                (0..16)
                    .map(|col| (seed + (row * 16 + col) as u64 * 17) % Q_STREAM)
                    .collect()
            })
            .collect();
        let y_row_major: Vec<u64> = (0..m_rows * dim_n)
            .map(|i| (seed + i as u64 * 29) % Q_STREAM)
            .collect();
        let y_tree = build_y58_tree(&y_row_major).unwrap();
        StreamWorkerDefense {
            m_rows,
            dim_k,
            dim_n,
            query_b,
            ksk_rows,
            y_row_major,
            y_tree,
        }
    }

    fn assert_same_defense(expected: &StreamWorkerDefense, actual: &StreamWorkerDefense) {
        assert_eq!(actual.m_rows, expected.m_rows);
        assert_eq!(actual.dim_k, expected.dim_k);
        assert_eq!(actual.dim_n, expected.dim_n);
        assert_eq!(actual.query_b, expected.query_b);
        assert_eq!(actual.ksk_rows, expected.ksk_rows);
        assert_eq!(actual.y_row_major, expected.y_row_major);
        assert_eq!(actual.y_tree.root(), expected.y_tree.root());
        assert_eq!(actual.y_tree.depth, expected.y_tree.depth);
        let cell = (expected.m_rows - 1, expected.dim_n - 1);
        assert_eq!(
            actual.open_y_args(cell.0, cell.1),
            expected.open_y_args(cell.0, cell.1)
        );
    }

    fn flip_byte(path: &Path, offset: u64) {
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .open(path)
            .unwrap();
        file.seek(SeekFrom::Start(offset)).unwrap();
        let mut byte = [0u8; 1];
        file.read_exact(&mut byte).unwrap();
        byte[0] ^= 1;
        file.seek(SeekFrom::Start(offset)).unwrap();
        file.write_all(&byte).unwrap();
        file.sync_data().unwrap();
    }

    #[test]
    fn roundtrip_rebuilds_tree_and_preserves_defenses() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let key_a = test_key(1, 10);
        let key_b = test_key(2, 20);
        let defenses_a = vec![test_defense(3, 2)];
        let defenses_b = vec![test_defense(5, 1), test_defense(7, 1)];

        let (mut journal, recovered) = DefenseJournal::open(&path).unwrap();
        assert!(recovered.is_empty());
        journal.append(key_a, &defenses_a).unwrap();
        journal.append(key_b, &defenses_b).unwrap();
        drop(journal);

        let (_journal, recovered) = DefenseJournal::open(&path).unwrap();
        assert_eq!(recovered.len(), 2);
        assert_eq!(recovered[0].0, key_a);
        assert_eq!(recovered[1].0, key_b);
        assert_same_defense(&defenses_a[0], &recovered[0].1[0]);
        assert_eq!(recovered[1].1.len(), 2);
        assert_same_defense(&defenses_b[0], &recovered[1].1[0]);
        assert_same_defense(&defenses_b[1], &recovered[1].1[1]);
    }

    #[test]
    fn packed_rows_plus_their_batch_defense_fit_one_record() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let defenses: Vec<_> = (0..=MAX_STREAM_ROWS)
            .map(|i| test_defense(3 + i as u64, 1))
            .collect();
        assert_eq!(defenses.len(), 257);
        let (mut journal, _) = DefenseJournal::open(&path).unwrap();
        journal.append(test_key(1, 10), &defenses).unwrap();
        drop(journal);

        let (_journal, recovered) = DefenseJournal::open(&path).unwrap();
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0].1.len(), MAX_STREAM_ROWS + 1);
        assert_same_defense(&defenses[MAX_STREAM_ROWS], &recovered[0].1[MAX_STREAM_ROWS]);
    }

    /// A defense that replay evicted (here: a 2-entry budget, 5 records) is still found by its
    /// `Y` root, both on the journal that appended it and on one reopened from disk.
    #[test]
    fn evicted_defense_is_found_on_disk_by_y_root() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let records: Vec<_> = (0..5u8)
            .map(|i| (test_key(i, u64::from(i)), vec![test_defense(11 + u64::from(i), 1), test_defense(40 + u64::from(i), 2)]))
            .collect();
        let (mut journal, _) = DefenseJournal::open_with_budget(&path, 2, usize::MAX).unwrap();
        for (key, defenses) in &records {
            journal.append(*key, defenses).unwrap();
        }
        let oldest_batch = records[0].1[1].y_tree.root();
        let (key, found) = journal.find_by_y_root(&oldest_batch).unwrap().unwrap();
        assert_eq!(key, records[0].0);
        assert_same_defense(&records[0].1[1], &found[1]);
        drop(journal);

        let (mut journal, recovered) = DefenseJournal::open_with_budget(&path, 2, usize::MAX).unwrap();
        assert_eq!(recovered.len(), 2);
        assert!(recovered.iter().all(|(k, _)| *k != records[0].0));
        let (key, found) = journal.find_by_y_root(&oldest_batch).unwrap().unwrap();
        assert_eq!(key, records[0].0);
        assert_same_defense(&records[0].1[0], &found[0]);
        assert!(journal.find_by_y_root(&[0xEE; 32]).unwrap().is_none());
        // Appending after a lookup still lands at the end of the file.
        journal.append(test_key(9, 9), &[test_defense(99, 1)]).unwrap();
        drop(journal);
        let (_journal, recovered) = DefenseJournal::open(&path).unwrap();
        assert_eq!(recovered.len(), 6);
    }

    #[test]
    fn reload_keeps_latest_duplicate_key() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let key_a = test_key(1, 10);
        let key_b = test_key(2, 20);
        let old = vec![test_defense(3, 1)];
        let middle = vec![test_defense(5, 1)];
        let new = vec![test_defense(9, 2)];

        let (mut journal, _) = DefenseJournal::open(&path).unwrap();
        journal.append(key_a, &old).unwrap();
        journal.append(key_b, &middle).unwrap();
        journal.append(key_a, &new).unwrap();
        drop(journal);

        let (_journal, recovered) = DefenseJournal::open(&path).unwrap();
        assert_eq!(recovered.len(), 2);
        // Replacing key_a changes its value but not its original FIFO position.
        assert_eq!(recovered[0].0, key_a);
        assert_eq!(recovered[1].0, key_b);
        assert_same_defense(&new[0], &recovered[0].1[0]);
        assert_same_defense(&middle[0], &recovered[1].1[0]);
    }

    #[test]
    fn replay_small_budgets_bound_every_insert_and_keep_newest() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let (mut journal, _) = DefenseJournal::open(&path).unwrap();
        for sequence in 0..12u64 {
            journal
                .append(test_key(7, sequence), &[test_defense(20 + sequence, 1)])
                .unwrap();
        }
        drop(journal);

        let one_bytes = defenses_bytes(&[test_defense(99, 1)]).unwrap();
        let byte_budget = one_bytes.checked_mul(2).unwrap();
        let (journal, byte_records) =
            DefenseJournal::open_with_budget(&path, 64, byte_budget).unwrap();
        drop(journal);
        let resident_bytes = byte_records
            .iter()
            .try_fold(0usize, |total, (_, defenses)| {
                total.checked_add(defenses_bytes(defenses).unwrap())
            })
            .unwrap();
        assert!(resident_bytes <= byte_budget);
        assert_eq!(byte_records.len(), 2);
        assert_eq!(byte_records[0].0, test_key(7, 10));
        assert_eq!(byte_records[1].0, test_key(7, 11));

        let (_journal, count_records) =
            DefenseJournal::open_with_budget(&path, 3, usize::MAX).unwrap();
        assert_eq!(count_records.len(), 3);
        assert_eq!(count_records[0].0, test_key(7, 9));
        assert_eq!(count_records[1].0, test_key(7, 10));
        assert_eq!(count_records[2].0, test_key(7, 11));
    }

    #[test]
    fn append_rejects_an_over_budget_resident_bundle_before_writing() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let defense = test_defense(3, 1);
        let budget = defenses_bytes(&[test_defense(99, 1)]).unwrap() - 1;
        let (mut journal, _) = DefenseJournal::open_with_budget(&path, 64, budget).unwrap();
        let len_before = std::fs::metadata(&path).unwrap().len();

        let error = journal.append(test_key(1, 10), &[defense]).unwrap_err();
        assert!(error.contains("append byte budget"), "unexpected error: {error}");
        assert_eq!(std::fs::metadata(&path).unwrap().len(), len_before);
    }

    #[test]
    fn replay_skips_an_over_budget_record_and_retains_its_valid_successor() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let big = test_defense(3, 2);
        let small = test_defense(5, 1);
        let big_root = big.y_tree.root();
        let small_root = small.y_tree.root();
        let small_bytes = defenses_bytes(&[test_defense(99, 1)]).unwrap();
        assert!(defenses_bytes(&[test_defense(3, 2)]).unwrap() > small_bytes);
        let (mut journal, _) = DefenseJournal::open(&path).unwrap();
        journal.append(test_key(1, 10), &[big]).unwrap();
        journal.append(test_key(2, 20), &[small]).unwrap();
        drop(journal);

        let (mut journal, recovered) =
            DefenseJournal::open_with_budget(&path, 64, small_bytes).unwrap();
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0].0, test_key(2, 20));
        assert!(journal.find_by_y_root(&big_root).unwrap().is_none());
        assert!(journal.find_by_y_root(&small_root).unwrap().is_some());
    }

    #[test]
    fn torn_tail_is_truncated_and_journal_remains_appendable() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let key_a = test_key(1, 10);
        let key_b = test_key(2, 20);
        let key_c = test_key(3, 30);

        let (mut journal, _) = DefenseJournal::open(&path).unwrap();
        journal.append(key_a, &[test_defense(3, 1)]).unwrap();
        let valid_len = std::fs::metadata(&path).unwrap().len();
        journal.append(key_b, &[test_defense(5, 1)]).unwrap();
        drop(journal);

        let file = OpenOptions::new().write(true).open(&path).unwrap();
        file.set_len(valid_len + 13).unwrap();
        file.sync_data().unwrap();
        drop(file);

        let (mut journal, recovered) = DefenseJournal::open(&path).unwrap();
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0].0, key_a);
        assert_eq!(std::fs::metadata(&path).unwrap().len(), valid_len);
        journal.append(key_c, &[test_defense(7, 1)]).unwrap();
        drop(journal);

        let (_journal, recovered) = DefenseJournal::open(&path).unwrap();
        assert_eq!(recovered.len(), 2);
        assert_eq!(recovered[0].0, key_a);
        assert_eq!(recovered[1].0, key_c);
    }

    #[test]
    fn corrupt_tail_is_truncated_but_corrupt_middle_is_an_error() {
        let dir = tempfile::tempdir().unwrap();
        let tail_path = dir.path().join("tail.journal");
        let (mut journal, _) = DefenseJournal::open(&tail_path).unwrap();
        journal
            .append(test_key(1, 10), &[test_defense(3, 1)])
            .unwrap();
        let valid_len = std::fs::metadata(&tail_path).unwrap().len();
        journal
            .append(test_key(2, 20), &[test_defense(5, 1)])
            .unwrap();
        let full_len = std::fs::metadata(&tail_path).unwrap().len();
        drop(journal);
        flip_byte(&tail_path, full_len - 1);
        let (_journal, recovered) = DefenseJournal::open(&tail_path).unwrap();
        assert_eq!(recovered.len(), 1);
        assert_eq!(std::fs::metadata(&tail_path).unwrap().len(), valid_len);

        let middle_path = dir.path().join("middle.journal");
        let (mut journal, _) = DefenseJournal::open(&middle_path).unwrap();
        journal
            .append(test_key(1, 10), &[test_defense(3, 1)])
            .unwrap();
        journal
            .append(test_key(2, 20), &[test_defense(5, 1)])
            .unwrap();
        let full_len = std::fs::metadata(&middle_path).unwrap().len();
        drop(journal);
        flip_byte(&middle_path, (SEGMENT_HEADER_BYTES + LENGTH_BYTES) as u64);
        let error = match DefenseJournal::open(&middle_path) {
            Ok(_) => panic!("corrupt middle record was accepted"),
            Err(error) => error,
        };
        assert!(error.contains("non-tail"), "unexpected error: {error}");
        assert_eq!(std::fs::metadata(&middle_path).unwrap().len(), full_len);
    }

    #[test]
    fn invalid_trailing_length_without_a_successor_is_a_torn_tail() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let (_journal, _) = DefenseJournal::open(&path).unwrap();
        let mut file = OpenOptions::new().append(true).open(&path).unwrap();
        file.write_all(&u32::MAX.to_le_bytes()).unwrap();
        file.write_all(&vec![0u8; SEGMENT_MIN_FRAME_BYTES - LENGTH_BYTES])
            .unwrap();
        file.sync_data().unwrap();
        drop(file);

        let (mut journal, recovered) = DefenseJournal::open(&path).unwrap();
        assert!(recovered.is_empty());
        assert_eq!(std::fs::metadata(&path).unwrap().len(), SEGMENT_HEADER_BYTES as u64);
        journal.append(test_key(1, 10), &[test_defense(3, 1)]).unwrap();
    }

    #[test]
    fn zeroed_length_with_persisted_tail_pages_is_recovered() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let (mut journal, _) = DefenseJournal::open(&path).unwrap();
        journal.append(test_key(1, 10), &[test_defense(3, 1)]).unwrap();
        let valid_len = std::fs::metadata(&path).unwrap().len();
        journal.append(test_key(2, 20), &[test_defense(5, 1)]).unwrap();
        drop(journal);

        let mut file = OpenOptions::new().write(true).open(&path).unwrap();
        file.seek(SeekFrom::Start(valid_len)).unwrap();
        file.write_all(&[0u8; LENGTH_BYTES]).unwrap();
        file.sync_data().unwrap();
        drop(file);
        let (_journal, recovered) = DefenseJournal::open(&path).unwrap();
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0].0, test_key(1, 10));
        assert_eq!(std::fs::metadata(&path).unwrap().len(), valid_len);
    }

    #[test]
    fn invalid_length_before_a_valid_successor_is_not_truncated() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let (mut journal, _) = DefenseJournal::open(&path).unwrap();
        journal.append(test_key(1, 10), &[test_defense(3, 1)]).unwrap();
        journal.append(test_key(2, 20), &[test_defense(5, 1)]).unwrap();
        let full_len = std::fs::metadata(&path).unwrap().len();
        drop(journal);

        let mut file = OpenOptions::new().write(true).open(&path).unwrap();
        file.seek(SeekFrom::Start(SEGMENT_HEADER_BYTES as u64)).unwrap();
        file.write_all(&[0u8; LENGTH_BYTES]).unwrap();
        file.sync_data().unwrap();
        drop(file);
        let error = match DefenseJournal::open(&path) {
            Ok(_) => panic!("invalid middle length was recovered as a tail"),
            Err(error) => error,
        };
        assert!(error.contains("valid successor"), "unexpected error: {error}");
        assert_eq!(std::fs::metadata(&path).unwrap().len(), full_len);
    }

    #[test]
    fn sealed_live_segment_survives_ram_eviction_and_restart() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let first = test_defense(3, 1);
        let first_root = first.y_tree.root();
        let second = test_defense(5, 1);
        let budget = defenses_bytes(&[test_defense(99, 1)]).unwrap();
        let (mut journal, _) = DefenseJournal::open_at_with_budget(&path, 0, 1, budget).unwrap();
        journal.append_at(test_key(1, 10), 100, 100, &[first]).unwrap();
        let later = 100 + DEFENSE_SEGMENT_SPAN_SLOTS;
        journal.append_at(test_key(2, 20), later, later, &[second]).unwrap();
        assert_eq!(journal.live_segment_count(), 2);
        assert!(journal.find_by_y_root(&first_root).unwrap().is_some());
        drop(journal);

        let (mut journal, recovered) =
            DefenseJournal::open_at_with_budget(&path, later, 1, budget).unwrap();
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0].0, test_key(2, 20));
        let (key, defenses) = journal.find_by_y_root(&first_root).unwrap().unwrap();
        assert_eq!(key, test_key(1, 10));
        assert_same_defense(&test_defense(3, 1), &defenses[0]);
    }

    #[test]
    fn expired_sealed_segment_is_pruned_only_after_its_full_window() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let old = test_defense(3, 1);
        let old_root = old.y_tree.root();
        let (mut journal, _) = DefenseJournal::open_at(&path, 0).unwrap();
        journal.append_at(test_key(1, 10), 100, 100, &[old]).unwrap();
        let boundary = 100 + DEFENSE_RETENTION_SLOTS;
        journal
            .append_at(test_key(2, 20), boundary, boundary, &[test_defense(5, 1)])
            .unwrap();
        assert!(journal.find_by_y_root(&old_root).unwrap().is_some());
        assert_eq!(journal.live_segment_count(), 2);

        journal
            .append_at(test_key(3, 30), boundary + 1, boundary + 1, &[test_defense(7, 1)])
            .unwrap();
        assert!(journal.find_by_y_root(&old_root).unwrap().is_none());
        assert_eq!(journal.live_segment_count(), 1);
        drop(journal);
        let (journal, _) = DefenseJournal::open_at(&path, boundary + 1).unwrap();
        assert_eq!(journal.live_segment_count(), 1);
    }

    #[test]
    fn undated_legacy_defense_survives_offline_migration() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("worker.defenses");
        let old = test_defense(17, 1);
        let root = old.y_tree.root();
        let payload = encode_record(test_key(4, 2), &[old]).unwrap();
        let len = (payload.len() as u32).to_le_bytes();
        let tag = record_tag(&len, &payload);
        std::fs::write(&path, [journal_header().as_slice(), &len, &payload, &tag].concat()).unwrap();
        drop(DefenseJournal::open_at(&path, 0).unwrap());
        let (mut journal, _) = DefenseJournal::open_at(&path, 1_000_000).unwrap();
        let (key, kept) = journal.find_by_y_root(&root).unwrap().unwrap();
        assert_eq!(key, test_key(4, 2));
        assert_same_defense(&test_defense(17, 1), &kept[0]);
    }

    #[test]
    #[ignore = "measures startup over an 8192-frame local journal"]
    fn measure_defense_compaction() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("worker.defenses");
        let (mut journal, _) = DefenseJournal::open_at(&path, 100).unwrap();
        for i in 0..8192 {
            journal.append_at(test_key(1, i), 100 + i % 2, 101, &[test_defense(i, 2)]).unwrap();
        }
        drop(journal);
        let boundary = 100 + DEFENSE_RETENTION_SLOTS;
        for (slot, count) in [(boundary, 8192), (boundary + 1, 4096), (boundary + 1, 4096)] {
            let start = std::time::Instant::now();
            let (mut journal, _) =
                DefenseJournal::open_at_with_budget(&path, slot, 1, MAX_REPLAY_BYTES).unwrap();
            let elapsed = start.elapsed();
            let bytes = std::fs::metadata(&path).unwrap().len();
            assert_eq!(journal.by_y_root.len(), count);
            let root = test_defense(1, 2).y_tree.root();
            assert!(journal.find_by_y_root(&root).unwrap().is_some());
            eprintln!("worker reopen: {count} roots, {bytes} bytes, {elapsed:?}");
        }
    }

    #[test]
    fn historical_clock_does_not_authorize_disposal_on_restart() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("worker.defenses");
        let root = test_defense(3, 1).y_tree.root();
        let (mut journal, _) = DefenseJournal::open_at(&path, 0).unwrap();
        // Old files could record a serving observation ahead of finality.
        let boundary = 10 + DEFENSE_RETENTION_SLOTS;
        journal.append_at(test_key(1, 1), 10, boundary + 1, &[test_defense(3, 1)]).unwrap();
        drop(journal);
        for observed in [0, boundary] {
            let (mut journal, _) = DefenseJournal::open_at(&path, observed).unwrap();
            assert!(journal.find_by_y_root(&root).unwrap().is_some());
        }
        let (mut journal, _) = DefenseJournal::open_at(&path, boundary + 1).unwrap();
        assert!(journal.find_by_y_root(&root).unwrap().is_none());
    }

    #[test]
    fn compact_interleaved_sealed_frames_and_reindex_evicted_roots() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("worker.defenses");
        let (mut journal, _) = DefenseJournal::open_at(&path, 100).unwrap();
        // Signed issue times need not be in append order. The second live
        // bundle deliberately shares a cache key with the first.
        for (seed, issued) in [(3, 100), (5, 101), (7, 100), (9, 102)] {
            journal.append_at(test_key(1, 10), issued, 103, &[test_defense(seed, 1)]).unwrap();
        }
        let active = 100 + DEFENSE_SEGMENT_SPAN_SLOTS;
        journal.append_at(test_key(2, 20), active, active, &[test_defense(11, 1)]).unwrap();
        drop(journal);
        let sealed = sealed_segment_path(&path, 0);
        let before = std::fs::read(&sealed).unwrap();
        let width = (before.len() - SEGMENT_HEADER_BYTES) / 4;
        let now = 101 + DEFENSE_RETENTION_SLOTS;
        let (mut journal, recovered) =
            DefenseJournal::open_at_with_budget(&path, now, 1, MAX_REPLAY_BYTES).unwrap();
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0].0, test_key(2, 20));
        assert_eq!(std::fs::read(&sealed).unwrap(), [
            &before[..SEGMENT_HEADER_BYTES],
            &before[SEGMENT_HEADER_BYTES + width..SEGMENT_HEADER_BYTES + 2 * width],
            &before[SEGMENT_HEADER_BYTES + 3 * width..],
        ].concat());
        for seed in [3, 5, 7, 9] {
            let expected = test_defense(seed, 1);
            let found = journal.find_by_y_root(&expected.y_tree.root()).unwrap();
            if seed == 5 || seed == 9 {
                assert_same_defense(&expected, &found.unwrap().1[0]);
            } else {
                assert!(found.is_none());
            }
        }
        drop(journal);
        let (mut journal, _) = DefenseJournal::open_at(&path, now + 1).unwrap();
        assert!(journal.find_by_y_root(&test_defense(5, 1).y_tree.root()).unwrap().is_none());
        assert!(journal.find_by_y_root(&test_defense(9, 1).y_tree.root()).unwrap().is_some());
        assert!(!receipt_expired(u64::MAX - 1, u64::MAX));
        assert!(!receipt_expired(900, 1));
    }

    #[test]
    fn failed_compact_readback_preserves_published_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("worker.defenses");
        let (mut journal, _) = DefenseJournal::open_at(&path, 100).unwrap();
        for issued in [100, 101] {
            journal.append_at(test_key(1, issued), issued, issued, &[test_defense(issued, 1)]).unwrap();
        }
        drop(journal);
        let original = std::fs::read(&path).unwrap();
        let mut segment = open_segment(&path, false).unwrap();
        let mut frames = scan_segment(&mut segment).unwrap();
        let now = 101 + DEFENSE_RETENTION_SLOTS;
        compact_on_reopen(&mut segment, &mut frames, now, |_| {
            Err(std::io::ErrorKind::StorageFull.into())
        }).unwrap();
        assert_eq!(frames.len(), 2);
        let (_, _, _, kept, _) = read_segment_frame(&mut segment, frames[1].location.offset).unwrap();
        assert_same_defense(&test_defense(101, 1), &kept[0]);
        // Simulate a disagreement between the scan and the staged last frame.
        frames[1].tag[0] ^= 1;
        let err = compact_on_reopen(&mut segment, &mut frames, now, |dir| {
            tempfile::NamedTempFile::new_in(dir)
        }).unwrap_err();
        assert!(err.contains("readback"));
        assert_eq!(std::fs::read(&path).unwrap(), original);
        drop(segment);
        let (mut journal, _) = DefenseJournal::open_at(&path, now).unwrap();
        journal.append_at(test_key(3, 3), now, now, &[test_defense(13, 1)]).unwrap();
        drop(journal);
        let (_, records) = DefenseJournal::open_at(&path, now).unwrap();
        assert_eq!(records.len(), 2);
        assert_eq!(records[0].0, test_key(1, 101));
        assert_eq!(records[1].0, test_key(3, 3));
    }

    #[test]
    fn replay_rebuilds_trees_only_for_resident_records() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let (mut journal, _) = DefenseJournal::open(&path).unwrap();
        let mut evicted_root = [0u8; 32];
        for sequence in 0..5u64 {
            let defense = test_defense(20 + sequence, 1);
            if sequence == 0 {
                evicted_root = defense.y_tree.root();
            }
            journal.append(test_key(7, sequence), &[defense]).unwrap();
        }
        drop(journal);
        Y_TREE_REBUILDS.with(|count| count.set(0));
        let (mut journal, recovered) =
            DefenseJournal::open_with_budget(&path, 2, usize::MAX).unwrap();
        assert_eq!(recovered.len(), 2);
        Y_TREE_REBUILDS.with(|count| assert_eq!(count.get(), 2));
        assert!(journal.find_by_y_root(&evicted_root).unwrap().is_some());
        Y_TREE_REBUILDS.with(|count| assert_eq!(count.get(), 3));
    }

    #[test]
    fn append_rejects_noncanonical_residue_without_writing() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("defenses.journal");
        let (mut journal, _) = DefenseJournal::open(&path).unwrap();
        let len_before = std::fs::metadata(&path).unwrap().len();
        let mut bad = test_defense(3, 1);
        bad.y_row_major[0] = Q_STREAM;
        let error = journal.append(test_key(1, 10), &[bad]).unwrap_err();
        assert!(error.contains("canonical Y"), "unexpected error: {error}");
        assert_eq!(std::fs::metadata(&path).unwrap().len(), len_before);
    }
}

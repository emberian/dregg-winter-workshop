// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGSKT04`: an indexed, per-entry-authenticated cache of weight-free client sketch records.
//!
//! One file holds many layers. Each entry is a canonical [`PackedSketchRecord`] (layer record, public
//! mask, private packed sketch) or an unpacked [`SketchBundle`], keyed by tensor name. A reader loads
//! the footer and index only and then seeks to one entry, so a client holds one layer's record at a
//! time, never the weights and never the whole file.
//!
//! ```text
//! "DRGSKT04" | version u32 | reserved u32
//! entry bodies, back to back
//! index:  count x { name_len u16 | name | kind u8 | offset u64 | len u64 | BLAKE3(entry) [32] }
//! footer: index_offset u64 | index_len u64 | count u32 | reserved u32 | BLAKE3(index) [32] | "DRGSKT04"
//! ```
//!
//! The file holds private probes. A sketch that retires (first relation failure) must not come back on
//! reload: [`retire_entry`] overwrites that entry's body with zeros in place, after which it loads as
//! [`DsketchError::Retired`].
//!
//! [`build_dsketch_from_gguf`] streams a GGUF one tensor at a time: read the tensor, quantize it, run the
//! fused single-pass streaming packed setup and Horner-step adjoint
//! ([`PackedStreamServerLayer::setup_and_build_sketch_streaming`]), append the record, and drop everything
//! before the next tensor. Because the streaming adjoint allocates zero `bc.d` digit buffers and tiles
//! column spectra one bounded block at a time, a phone or laptop builds `.dsketch` directly from streamed
//! public GGUF bytes in `< 32 MiB` peak RSS with zero external providers. A zero-weight client that never
//! streams weights at all uses 1-server Merkle-authenticated RAA PIR
//! (`dark_pouw::stream_reinspire::sketch_io::fetch_raa_sketch_via_single_server_pir`) rather than legacy
//! multi-provider linear probe shares.

use std::collections::HashSet;
use std::fs::{File, OpenOptions};
use std::io::{BufReader, BufWriter, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::proof_freivalds::weight_digest_i8;
use dark_pouw::stream_reinspire::sketch_io::PackedSketchRecord;
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, BundleError, KskUpload, PackedStreamBatchQuery, PackedStreamLayerParams,
    PackedStreamPending, PackedStreamResponse, PackedStreamServerLayer, SketchBundle, StreamError, StreamParams,
    StreamReject, StreamSession,
};
use dark_pouw::xof::{Digest, SeedSource};
use thiserror::Error;

use crate::gguf_import::{
    quantize_ptq1_columns, quantize_q4_0_columns, GgufHeader, ScaleQuantMode, GGML_TYPE_PTQ1_0, GGML_TYPE_Q4_0,
};
use crate::inference::{InferenceError, Ptq1MatrixWorker, StreamReinsPireServer};
use crate::worker_ed448::WorkerStreamReceipt;

/// Magic of the indexed, seekable cache, built in under `32 MiB` with one layer in memory at a
/// time. `DRGSKT03` was retired: all production readers and writers use this container.
pub const DSKETCH_MAGIC: [u8; 8] = *b"DRGSKT04";
const DSKETCH_VERSION: u32 = 1;
const HEADER_LEN: u64 = 16;
const FOOTER_LEN: u64 = 8 + 8 + 4 + 4 + 32 + 8;
const ENTRY_DIGEST_CONTEXT: &str = "DRGSKT04 entry v1";
const INDEX_DIGEST_CONTEXT: &str = "DRGSKT04 index v1";
/// Largest entry accepted on read (a `Standard128`, `R = 16`, `n_cols = 16384` record is ~70 MiB).
pub const DSKETCH_MAX_ENTRY_BYTES: u64 = 256 << 20;
const DSKETCH_MAX_ENTRIES: u32 = 1 << 16;
const DSKETCH_MAX_NAME: usize = 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum DsketchKind {
    /// [`SketchBundle`]: unpacked layer record and direct sketch.
    Direct = 1,
    /// [`PackedSketchRecord`]: packed layer record, public mask, packed sketch.
    Packed = 2,
    /// Fixed-size mutable retirement state of one multi-slot packed sketch bank.
    SketchBankState = 3,
}

impl DsketchKind {
    fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::Direct),
            2 => Some(Self::Packed),
            3 => Some(Self::SketchBankState),
            _ => None,
        }
    }
}

#[derive(Debug, Error)]
pub enum DsketchError {
    #[error("DRGSKT04 I/O: {0}")]
    Io(#[from] std::io::Error),
    #[error("DRGSKT04: {0}")]
    Format(&'static str),
    #[error("DRGSKT04: no entry named {0:?}")]
    Missing(String),
    #[error("DRGSKT04: entry {0:?} was retired")]
    Retired(String),
    #[error("DRGSKT04: entry {0:?} is corrupt")]
    Corrupt(String),
    #[error("DRGSKT04: entry {name:?} is {found:?}, not {want:?}")]
    Kind { name: String, found: DsketchKind, want: DsketchKind },
    #[error("DRGSKT04: {0}")]
    Mismatch(String),
    #[error("DRGSKT04 record: {0:?}")]
    Record(BundleError),
    #[error("StreamReinsPIRe: {0:?}")]
    Stream(StreamError),
    #[error("inference: {0}")]
    Inference(#[from] InferenceError),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DsketchEntry {
    pub name: String,
    pub kind: DsketchKind,
    pub offset: u64,
    pub len: u64,
    pub digest: [u8; 32],
}

fn entry_digest_for_kind(kind: DsketchKind, body: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(ENTRY_DIGEST_CONTEXT);
    // A sketch bank's retirement bitmask is the only mutable byte range in `DRGSKT04`. It is
    // canonicalized to zero for the container digest so `sync_data` retirement does not make the
    // bank state corrupt on reload. Every slot body remains covered by its own immutable entry
    // digest; the mask is monotone local state, never a re-arming authorization.
    if kind == DsketchKind::SketchBankState && body.len() >= SKETCH_BANK_MASK_END && body[..8] == SKETCH_BANK_MAGIC {
        h.update(&body[..SKETCH_BANK_MASK_AT]);
        h.update(&[0u8; 8]);
        h.update(&body[SKETCH_BANK_MASK_END..]);
    } else {
        h.update(body);
    }
    h.finalize().into()
}

fn encode_index(entries: &[DsketchEntry]) -> Vec<u8> {
    let mut o = Vec::new();
    for e in entries {
        o.extend_from_slice(&(e.name.len() as u16).to_le_bytes());
        o.extend_from_slice(e.name.as_bytes());
        o.push(e.kind as u8);
        o.extend_from_slice(&e.offset.to_le_bytes());
        o.extend_from_slice(&e.len.to_le_bytes());
        o.extend_from_slice(&e.digest);
    }
    o
}

/// Appends entries to a fresh file and publishes it atomically on [`Self::finish`].
pub struct DsketchWriter {
    out: BufWriter<tempfile::NamedTempFile>,
    path: PathBuf,
    entries: Vec<DsketchEntry>,
    offset: u64,
}

impl DsketchWriter {
    pub fn create(path: &Path) -> Result<Self, DsketchError> {
        let dir = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let mut out = BufWriter::new(tempfile::NamedTempFile::new_in(dir)?);
        out.write_all(&DSKETCH_MAGIC)?;
        out.write_all(&DSKETCH_VERSION.to_le_bytes())?;
        out.write_all(&0u32.to_le_bytes())?;
        Ok(Self { out, path: path.to_path_buf(), entries: Vec::new(), offset: HEADER_LEN })
    }

    pub fn append(&mut self, name: &str, kind: DsketchKind, body: &[u8]) -> Result<(), DsketchError> {
        if name.is_empty() || name.len() > DSKETCH_MAX_NAME || self.entries.iter().any(|e| e.name == name) {
            return Err(DsketchError::Format("entry name empty, too long or duplicated"));
        }
        if body.is_empty() || body.len() as u64 > DSKETCH_MAX_ENTRY_BYTES || self.entries.len() as u32 >= DSKETCH_MAX_ENTRIES {
            return Err(DsketchError::Format("entry too large or too many entries"));
        }
        self.out.write_all(body)?;
        self.entries.push(DsketchEntry {
            name: name.to_string(),
            kind,
            offset: self.offset,
            len: body.len() as u64,
            digest: entry_digest_for_kind(kind, body),
        });
        self.offset += body.len() as u64;
        Ok(())
    }

    pub fn append_packed(&mut self, name: &str, rec: &PackedSketchRecord) -> Result<usize, DsketchError> {
        if rec.sketch.is_retired() {
            return Err(DsketchError::Record(BundleError::Retired));
        }
        let body = rec.encode().map_err(DsketchError::Record)?;
        self.append(name, DsketchKind::Packed, &body)?;
        Ok(body.len())
    }


    /// Append one logical matrix layer's multi-slot packed sketch bank. The slot records are
    /// ordinary immutable `Packed` entries; the extra fixed-size state entry carries their durable
    /// retirement bitmask and geometry. Independent slots must be built independently (fresh probe
    /// entropy) but for the same packed layer and public mask.
    pub fn append_packed_sketch_bank(&mut self, name: &str, records: &[PackedSketchRecord]) -> Result<usize, DsketchError> {
        let state = encode_sketch_bank_state(records)?;
        self.append(&sketch_bank_state_name(name), DsketchKind::SketchBankState, &state)?;
        let mut bytes = state.len();
        for (slot, record) in records.iter().enumerate() {
            bytes += self.append_packed(&sketch_bank_slot_name(name, slot), record)?;
        }
        Ok(bytes)
    }

    /// Refuses a retired sketch, as [`Self::append_packed`] does: a retired entry is zeros on disk.
    pub fn append_direct(&mut self, name: &str, bundle: &SketchBundle) -> Result<usize, DsketchError> {
        if bundle.sketch.is_retired() {
            return Err(DsketchError::Record(BundleError::Retired));
        }
        let body = bundle.encode();
        self.append(name, DsketchKind::Direct, &body)?;
        Ok(body.len())
    }

    /// Write index and footer, sync, and atomically replace `path`. Returns the file size.
    pub fn finish(mut self) -> Result<u64, DsketchError> {
        let index = encode_index(&self.entries);
        let index_digest: [u8; 32] =
            blake3::Hasher::new_derive_key(INDEX_DIGEST_CONTEXT).update(&index).finalize().into();
        self.out.write_all(&index)?;
        self.out.write_all(&self.offset.to_le_bytes())?;
        self.out.write_all(&(index.len() as u64).to_le_bytes())?;
        self.out.write_all(&(self.entries.len() as u32).to_le_bytes())?;
        self.out.write_all(&0u32.to_le_bytes())?;
        self.out.write_all(&index_digest)?;
        self.out.write_all(&DSKETCH_MAGIC)?;
        let tmp = self.out.into_inner().map_err(|e| e.into_error())?;
        tmp.as_file().sync_all()?;
        tmp.persist(&self.path).map_err(|e| e.error)?;
        Ok(self.offset + index.len() as u64 + FOOTER_LEN)
    }
}

/// Reads the footer and index on open; entries are read one at a time.
pub struct DsketchReader {
    file: File,
    entries: Vec<DsketchEntry>,
}

fn take<'a>(src: &mut &'a [u8], n: usize) -> Result<&'a [u8], DsketchError> {
    if src.len() < n {
        return Err(DsketchError::Format("truncated index"));
    }
    let (a, b) = src.split_at(n);
    *src = b;
    Ok(a)
}

impl DsketchReader {
    pub fn open(path: &Path) -> Result<Self, DsketchError> {
        let mut file = File::open(path)?;
        let size = file.metadata()?.len();
        if size < HEADER_LEN + FOOTER_LEN {
            return Err(DsketchError::Format("file too short"));
        }
        let mut header = [0u8; HEADER_LEN as usize];
        file.read_exact(&mut header)?;
        if header[..8] != DSKETCH_MAGIC || header[8..12] != DSKETCH_VERSION.to_le_bytes() {
            return Err(DsketchError::Format("bad magic or version"));
        }
        let mut footer = [0u8; FOOTER_LEN as usize];
        file.seek(SeekFrom::Start(size - FOOTER_LEN))?;
        file.read_exact(&mut footer)?;
        let word = |o: usize| u64::from_le_bytes(footer[o..o + 8].try_into().expect("8 bytes"));
        let (index_offset, index_len) = (word(0), word(8));
        let count = u32::from_le_bytes(footer[16..20].try_into().expect("4 bytes"));
        if footer[FOOTER_LEN as usize - 8..] != DSKETCH_MAGIC
            || count > DSKETCH_MAX_ENTRIES
            || index_offset < HEADER_LEN
            || index_offset.checked_add(index_len) != Some(size - FOOTER_LEN)
        {
            return Err(DsketchError::Format("bad footer"));
        }
        let mut index = vec![0u8; index_len as usize];
        file.seek(SeekFrom::Start(index_offset))?;
        file.read_exact(&mut index)?;
        let digest: [u8; 32] = blake3::Hasher::new_derive_key(INDEX_DIGEST_CONTEXT).update(&index).finalize().into();
        if digest[..] != footer[24..56] {
            return Err(DsketchError::Format("index digest mismatch"));
        }
        let mut src = index.as_slice();
        let mut entries = Vec::with_capacity(count as usize);
        let mut names = HashSet::with_capacity(count as usize);
        let mut next = HEADER_LEN;
        for _ in 0..count {
            let name_len = u16::from_le_bytes(take(&mut src, 2)?.try_into().expect("2 bytes")) as usize;
            let name_bytes = take(&mut src, name_len)?;
            let name = std::str::from_utf8(name_bytes)
                .map_err(|_| DsketchError::Format("entry name is not UTF-8"))?
                .to_string();
            let kind = DsketchKind::from_u8(take(&mut src, 1)?[0]).ok_or(DsketchError::Format("unknown entry kind"))?;
            let offset = u64::from_le_bytes(take(&mut src, 8)?.try_into().expect("8 bytes"));
            let len = u64::from_le_bytes(take(&mut src, 8)?.try_into().expect("8 bytes"));
            let digest: [u8; 32] = take(&mut src, 32)?.try_into().expect("32 bytes");
            if offset != next || len == 0 || len > DSKETCH_MAX_ENTRY_BYTES || !names.insert(name_bytes) {
                return Err(DsketchError::Format("entries overlap, leave gaps, or repeat a name"));
            }
            next = offset + len;
            entries.push(DsketchEntry { name, kind, offset, len, digest });
        }
        if !src.is_empty() || next != index_offset {
            return Err(DsketchError::Format("index does not cover the entry region"));
        }
        Ok(Self { file, entries })
    }

    pub fn entries(&self) -> &[DsketchEntry] {
        &self.entries
    }

    pub fn entry(&self, name: &str) -> Option<&DsketchEntry> {
        self.entries.iter().find(|e| e.name == name)
    }

    /// The authenticated body of one entry.
    pub fn read_entry(&mut self, name: &str) -> Result<(DsketchKind, Vec<u8>), DsketchError> {
        let e = self.entry(name).ok_or_else(|| DsketchError::Missing(name.to_string()))?.clone();
        let mut body = vec![0u8; e.len as usize];
        self.file.seek(SeekFrom::Start(e.offset))?;
        self.file.read_exact(&mut body)?;
        if entry_digest_for_kind(e.kind, &body) != e.digest {
            return Err(if body.iter().all(|&b| b == 0) {
                DsketchError::Retired(e.name)
            } else {
                DsketchError::Corrupt(e.name)
            });
        }
        Ok((e.kind, body))
    }

    fn read_kind(&mut self, name: &str, want: DsketchKind) -> Result<Vec<u8>, DsketchError> {
        let (found, body) = self.read_entry(name)?;
        if found != want {
            return Err(DsketchError::Kind { name: name.to_string(), found, want });
        }
        Ok(body)
    }

    pub fn load_packed(&mut self, name: &str) -> Result<PackedSketchRecord, DsketchError> {
        let record = PackedSketchRecord::decode(&self.read_kind(name, DsketchKind::Packed)?).map_err(DsketchError::Record)?;
        if record.sketch.is_retired() {
            return Err(DsketchError::Retired(name.to_string()));
        }
        Ok(record)
    }

    pub fn load_direct(&mut self, name: &str) -> Result<SketchBundle, DsketchError> {
        let bundle =
            SketchBundle::decode(&self.read_kind(name, DsketchKind::Direct)?).map_err(DsketchError::Record)?;
        if bundle.sketch.is_retired() {
            return Err(DsketchError::Retired(name.to_string()));
        }
        Ok(bundle)
    }
}

/// Zero entry `name`'s body in place and sync, so a retired sketch can never be reloaded.
pub fn retire_entry(path: &Path, name: &str) -> Result<(), DsketchError> {
    let e = DsketchReader::open(path)?.entry(name).cloned().ok_or_else(|| DsketchError::Missing(name.to_string()))?;
    let mut f = OpenOptions::new().write(true).open(path)?;
    f.seek(SeekFrom::Start(e.offset))?;
    let zeros = vec![0u8; 1 << 16];
    let mut left = e.len as usize;
    while left > 0 {
        let n = left.min(zeros.len());
        f.write_all(&zeros[..n])?;
        left -= n;
    }
    f.sync_all()?;
    Ok(())
}


// ============================================================================
// Multi-slot packed sketch banks
// ============================================================================

/// Default number of independent single-use probe slots kept for each matrix layer. A thin client
/// can therefore survive seven independently bad worker replies and still verify the eighth fresh
/// query without ever holding the weights needed to rebuild a sketch.
pub const DEFAULT_SKETCH_BANK_SLOTS: usize = 8;
/// The persistent mask is one `u64`, so a bank can hold at most 64 slots.
pub const SKETCH_BANK_MAX_SLOTS: usize = 64;
const SKETCH_BANK_MAGIC: [u8; 8] = *b"DRGSBK01";
const SKETCH_BANK_VERSION: u32 = 1;
const SKETCH_BANK_STATE_LEN: usize = 64;
const SKETCH_BANK_MASK_AT: usize = 16;
const SKETCH_BANK_MASK_END: usize = SKETCH_BANK_MASK_AT + 8;

/// Name of the fixed-size bank-state entry belonging to logical matrix layer `name`.
pub fn sketch_bank_state_name(name: &str) -> String {
    format!("{name}.bank")
}

/// Name of slot `slot` belonging to logical matrix layer `name`.
pub fn sketch_bank_slot_name(name: &str, slot: usize) -> String {
    format!("{name}.slot.{slot}")
}

fn encode_sketch_bank_state(records: &[PackedSketchRecord]) -> Result<Vec<u8>, DsketchError> {
    if records.is_empty() || records.len() > SKETCH_BANK_MAX_SLOTS {
        return Err(DsketchError::Format("sketch bank requires 1..=64 slots"));
    }
    let first = &records[0];
    if first.sketch.is_retired()
        || records.iter().any(|rec| {
            rec.layer != first.layer || rec.mask != first.mask || rec.sketch.is_retired() || rec.sketch.probes() != first.sketch.probes()
        })
    {
        return Err(DsketchError::Format("sketch bank slots must be live records of one layer and mask"));
    }
    let mut out = vec![0u8; SKETCH_BANK_STATE_LEN];
    out[..8].copy_from_slice(&SKETCH_BANK_MAGIC);
    out[8..12].copy_from_slice(&SKETCH_BANK_VERSION.to_le_bytes());
    out[12..16].copy_from_slice(&(records.len() as u32).to_le_bytes());
    // Bytes 16..24 are the mutable persistent per-slot retirement bitmask, initially zero.
    out[24..32].copy_from_slice(&first.layer.base.layer.to_le_bytes());
    out[32..36].copy_from_slice(&(first.layer.packed_rows as u32).to_le_bytes());
    out[36..40].copy_from_slice(&(first.layer.block_cols as u32).to_le_bytes());
    out[40..44].copy_from_slice(&(first.layer.base.k as u32).to_le_bytes());
    out[44..48].copy_from_slice(&(first.layer.base.n_cols as u32).to_le_bytes());
    out[48..52].copy_from_slice(&(first.sketch.probes() as u32).to_le_bytes());
    Ok(out)
}

fn decode_sketch_bank_state(body: &[u8]) -> Result<(usize, u64), DsketchError> {
    if body.len() != SKETCH_BANK_STATE_LEN
        || body[..8] != SKETCH_BANK_MAGIC
        || body[8..12] != SKETCH_BANK_VERSION.to_le_bytes()
        || body[52..].iter().any(|&b| b != 0)
    {
        return Err(DsketchError::Format("bad sketch bank state"));
    }
    let slots = u32::from_le_bytes(body[12..16].try_into().expect("4 bytes")) as usize;
    let mask = u64::from_le_bytes(body[SKETCH_BANK_MASK_AT..SKETCH_BANK_MASK_END].try_into().expect("8 bytes"));
    if slots == 0 || slots > SKETCH_BANK_MAX_SLOTS || (slots < 64 && mask >> slots != 0) {
        return Err(DsketchError::Format("bad sketch bank slot count or retirement mask"));
    }
    Ok((slots, mask))
}

fn first_live_slot(mask: u64, slots: usize) -> Option<usize> {
    (0..slots).find(|slot| mask & (1u64 << slot) == 0)
}

/// The public dispute export produced when a worker reply burns one probe slot. `query` and `ksk`
/// are public uplink bytes and `receipt` is the worker-signed Ed448/ML-DSA-44 stream receipt. A
/// watchtower holding the weights can recompute the honest masked response and compare its root to
/// the receipt without ever learning the retired sketch probes.
#[derive(Clone)]
pub struct SketchBankDispute {
    pub slot: usize,
    pub query: PackedStreamBatchQuery,
    pub ksk: KskUpload,
    pub receipt: WorkerStreamReceipt,
}

impl std::fmt::Debug for SketchBankDispute {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SketchBankDispute")
            .field("slot", &self.slot)
            .field("query", &self.query)
            .field("ksk_rows", &self.ksk.b.len())
            .field("receipt", &self.receipt)
            .finish()
    }
}

#[derive(Debug, Error)]
pub enum SketchBankError {
    #[error("DRGSKT04 sketch bank: {0}")]
    Dsketch(#[from] DsketchError),
    /// Fail-closed exhaustion: every probe slot is retired and no two-time probe use is possible.
    #[error("DRGSKT04 sketch bank {entry:?} exhausted: all {slots} probe slots are retired")]
    SketchBankExhausted { entry: String, slots: usize },
    /// The worker's algebraically wrong reply burned one slot. The dispute bundle is exported with
    /// the error while the bank has already advanced to the next fresh slot (when one remains).
    #[error("worker reply burned sketch bank slot {slot} ({reject:?})")]
    WorkerRejected { slot: usize, reject: StreamReject, dispute: Box<SketchBankDispute> },
    /// A shape or public-mask rejection did not satisfy the sketch relation oracle, so no probe
    /// was burned and no worker-slashing bundle is exported as if it were a weight proof.
    #[error("worker reply rejected without burning a sketch slot: {0:?}")]
    RejectedNoBurn(StreamReject),
}

/// A file-backed multi-slot packed sketch bank on top of `DRGSKT04`.
///
/// The slots are ordinary immutable `Packed` entries (`<name>.slot.N`), so the seekable container
/// still loads one layer probe record at a time. The tiny `<name>.bank` entry carries exactly one
/// mutable field: the persistent per-slot `retired` bitmask. Retirement updates only those eight
/// bytes in place and calls `sync_data`; it never rewrites the file and never re-arms a probe.
pub struct SketchBank {
    path: PathBuf,
    entry_name: String,
    state_entry: DsketchEntry,
    slots_per_layer: usize,
    retired_mask: u64,
    active_slot: Option<usize>,
}

impl SketchBank {
    /// Open logical matrix layer `name`'s bank. Opening succeeds even when exhausted; verification
    /// is the operation that fails closed with [`SketchBankError::SketchBankExhausted`].
    pub fn open(path: &Path, name: &str) -> Result<Self, DsketchError> {
        let mut reader = DsketchReader::open(path)?;
        let state_name = sketch_bank_state_name(name);
        let state_entry = reader
            .entry(&state_name)
            .cloned()
            .ok_or_else(|| DsketchError::Missing(state_name.clone()))?;
        if state_entry.kind != DsketchKind::SketchBankState {
            return Err(DsketchError::Kind {
                name: state_name,
                found: state_entry.kind,
                want: DsketchKind::SketchBankState,
            });
        }
        let body = reader.read_kind(&sketch_bank_state_name(name), DsketchKind::SketchBankState)?;
        let (slots_per_layer, retired_mask) = decode_sketch_bank_state(&body)?;
        for slot in 0..slots_per_layer {
            let slot_name = sketch_bank_slot_name(name, slot);
            let entry = reader.entry(&slot_name).ok_or_else(|| DsketchError::Missing(slot_name.clone()))?;
            if entry.kind != DsketchKind::Packed {
                return Err(DsketchError::Kind { name: slot_name, found: entry.kind, want: DsketchKind::Packed });
            }
        }
        Ok(Self {
            path: path.to_path_buf(),
            entry_name: name.to_string(),
            state_entry,
            slots_per_layer,
            retired_mask,
            active_slot: first_live_slot(retired_mask, slots_per_layer),
        })
    }

    pub fn slots_per_layer(&self) -> usize {
        self.slots_per_layer
    }

    pub fn retired_mask(&self) -> u64 {
        self.retired_mask
    }

    pub fn active_slot(&self) -> Option<usize> {
        self.active_slot
    }

    fn load_active_record(&self, slot: usize) -> Result<PackedSketchRecord, DsketchError> {
        let mut reader = DsketchReader::open(&self.path)?;
        reader.load_packed(&sketch_bank_slot_name(&self.entry_name, slot))
    }

    /// Persist `slot`'s retirement bit in place with `sync_data`, preserving any bits already on
    /// disk. Only after this durable write does the in-memory bank advance to the next fresh slot.
    fn retire_slot(&mut self, slot: usize) -> Result<(), DsketchError> {
        if slot >= self.slots_per_layer {
            return Err(DsketchError::Format("sketch bank slot out of range"));
        }
        let bit = 1u64 << slot;
        let mut file = OpenOptions::new().read(true).write(true).open(&self.path)?;
        let mask_at = self.state_entry.offset + SKETCH_BANK_MASK_AT as u64;
        file.seek(SeekFrom::Start(mask_at))?;
        let mut raw = [0u8; 8];
        file.read_exact(&mut raw)?;
        let disk_mask = u64::from_le_bytes(raw);
        let new_mask = disk_mask | bit;
        if new_mask != disk_mask {
            file.seek(SeekFrom::Start(mask_at))?;
            file.write_all(&new_mask.to_le_bytes())?;
            file.sync_data()?;
        }
        self.retired_mask = new_mask;
        self.active_slot = first_live_slot(self.retired_mask, self.slots_per_layer);
        Ok(())
    }

    /// Verify and decrypt one packed worker reply through the first live probe slot. On an
    /// algebraic mismatch the slot has already retired itself in the sketch object; this method
    /// persists that retirement before returning the exported public dispute bundle. The consumed
    /// query cannot be retried (by design of `PackedStreamPending`), but the next query uses the
    /// next fresh slot without any weight rebuild.
    pub fn verify_and_decrypt_packed(
        &mut self,
        session: &StreamSession,
        pending: PackedStreamPending,
        query: &PackedStreamBatchQuery,
        ksk: &KskUpload,
        resp: &PackedStreamResponse,
        receipt: &WorkerStreamReceipt,
    ) -> Result<Vec<i64>, SketchBankError> {
        let slot = self.active_slot.ok_or_else(|| SketchBankError::SketchBankExhausted {
            entry: self.entry_name.clone(),
            slots: self.slots_per_layer,
        })?;
        let record = self.load_active_record(slot)?;
        let verified = session.verify_and_decrypt_packed(pending, &record.layer, resp, &record.mask, &record.sketch);
        match verified {
            Ok(out) => Ok(out),
            Err(reject) if record.sketch.is_retired() => {
                self.retire_slot(slot)?;
                let dispute = Box::new(SketchBankDispute {
                    slot,
                    query: query.clone(),
                    ksk: ksk.clone(),
                    receipt: *receipt,
                });
                Err(SketchBankError::WorkerRejected { slot, reject, dispute })
            }
            Err(reject) => Err(SketchBankError::RejectedNoBurn(reject)),
        }
    }
}

/// What to sketch from a GGUF and under which session geometry.
#[derive(Clone, Debug)]
pub struct DsketchBuildSpec {
    pub params: StreamParams,
    pub crs: [u8; 32],
    pub packed_rows: usize,
    /// `(tensor name, layer id)`, in file order.
    pub tensors: Vec<(String, u64)>,
}

#[derive(Clone, Debug, Default)]
pub struct DsketchBuildReport {
    pub file_bytes: u64,
    /// `(name, k, n_cols, record bytes, build ms)` per tensor.
    pub entries: Vec<(String, usize, usize, usize, f64)>,
    /// Largest raw tensor buffer held at once.
    pub max_tensor_bytes: usize,
}

/// Packing used by `build-dsketch` unless the operator selects another width.
pub const DEFAULT_DSKETCH_PACKED_ROWS: usize = 8;

/// Name of the direct, unpacked record used by `query --matrix-idx N`.
pub fn direct_dsketch_entry_name(matrix_idx: u32) -> String {
    format!("matrix.{matrix_idx}")
}

/// Enumerate exactly the fused projection names and one-based layer ids registered by
/// `bonsai-infer --packed-gpu`, without loading any tensor bodies.
pub fn bonsai_dsketch_spec_from_gguf(
    gguf: &Path,
    params: StreamParams,
    crs: [u8; 32],
    packed_rows: usize,
    include_mtp: bool,
) -> Result<DsketchBuildSpec, DsketchError> {
    let mut f = BufReader::new(File::open(gguf)?);
    let header = GgufHeader::read(&mut f)?;
    let config = header.to_bonsai_config()?;
    let mut tensors = Vec::new();
    let mut next_layer = 1u64;
    let mut push = |name: String| {
        tensors.push((name, next_layer));
        next_layer += 1;
    };
    for layer in 0..config.num_layers {
        if config.is_full_attention(layer) {
            push(format!(
                "blk.{layer}.attn_q.weight+blk.{layer}.attn_k.weight+blk.{layer}.attn_v.weight"
            ));
            push(format!("blk.{layer}.attn_output.weight"));
        } else {
            push(format!("blk.{layer}.attn_qkv.weight+blk.{layer}.attn_gate.weight"));
            push(format!("blk.{layer}.ssm_out.weight"));
        }
        push(format!("blk.{layer}.ffn_gate.weight+blk.{layer}.ffn_up.weight"));
        push(format!("blk.{layer}.ffn_down.weight"));
    }
    if include_mtp {
        if let Some(mtp) = config.mtp.as_ref().filter(|m| header.mtp_head_is_supported(m.layer_index)) {
            let layer = mtp.layer_index;
            push(format!(
                "blk.{layer}.attn_q.weight+blk.{layer}.attn_k.weight+blk.{layer}.attn_v.weight"
            ));
            push(format!("blk.{layer}.attn_output.weight"));
            push(format!("blk.{layer}.ffn_gate.weight+blk.{layer}.ffn_up.weight"));
            push(format!("blk.{layer}.ffn_down.weight"));
            push(header.mtp_tensor_name(layer, "eh_proj"));
        }
    }
    Ok(DsketchBuildSpec { params, crs, packed_rows, tensors })
}

/// Read one real tensor or a `+`-joined same-input fusion into the exact integer matrix registered
/// by `BonsaiFusedProj::fuse` followed by `ColMaxNorm7` quantization.
fn read_gguf_int_weight<R: Read + Seek>(
    header: &GgufHeader,
    r: &mut R,
    name: &str,
    max_tensor_bytes: &mut usize,
) -> Result<IntWeight, DsketchError> {
    let mut parts = Vec::new();
    let mut part_type = None;
    for part_name in name.split('+') {
        let tensor = header.find_tensor(part_name).ok_or_else(|| DsketchError::Missing(part_name.to_string()))?;
        if part_type.is_some_and(|ty| ty != tensor.ggml_type) {
            return Err(DsketchError::Format("fused tensor parts use different GGUF types"));
        }
        part_type = Some(tensor.ggml_type);
        let iw = match tensor.ggml_type {
            GGML_TYPE_PTQ1_0 => {
                let (k, n, raw) = header.read_ptq1_bytes(r, part_name)?;
                *max_tensor_bytes = (*max_tensor_bytes).max(raw.len());
                quantize_ptq1_columns(&raw, k, n, ScaleQuantMode::ColMaxNorm7)?.to_int_weight(part_name)?
            }
            GGML_TYPE_Q4_0 => {
                let (k, n, raw) = header.read_q4_0_bytes(r, part_name)?;
                *max_tensor_bytes = (*max_tensor_bytes).max(raw.len());
                quantize_q4_0_columns(&raw, k, n, ScaleQuantMode::ColMaxNorm7)?.to_int_weight(part_name)?
            }
            _ => return Err(DsketchError::Format("tensor is neither PTQ1_0 nor Q4_0")),
        };
        if parts.first().is_some_and(|first: &IntWeight| first.k != iw.k) {
            return Err(DsketchError::Format("fused tensor parts have different input widths"));
        }
        parts.push(iw);
    }
    if parts.len() == 1 {
        Ok(parts.pop().expect("one part"))
    } else {
        let refs: Vec<&IntWeight> = parts.iter().collect();
        Ok(IntWeight::hstack(name, &refs))
    }
}

/// Verify a packed record against the actual GGUF-derived integer weight and the public layer
/// geometry `bonsai-infer` would register. Decoding has already checked the mask digest and the
/// sketch geometry; a record assembled any other way is re-checked here for a zero or non-canonical
/// mask and a sketch that leaves a row unchecked. The mask and the probe images are not recomputed
/// from the weight (that is the build this cache replaces), and the container digests are unkeyed:
/// the file must come from this client's own build.
pub fn validate_packed_record(
    rec: &PackedSketchRecord,
    params: &StreamParams,
    crs: &Digest,
    layer: u64,
    iw: &IntWeight,
    packed_rows: usize,
) -> Result<(), DsketchError> {
    if rec.is_degenerate() {
        return Err(DsketchError::Mismatch(format!(
            "entry {:?} has a zero mask or a sketch that checks nothing on some row",
            iw.name
        )));
    }
    let expected_digest = weight_digest_i8(&iw.w, iw.k, iw.n);
    if rec.layer.base.w_digest != expected_digest {
        return Err(DsketchError::Mismatch(format!("entry {:?} weight digest mismatch", iw.name)));
    }
    let block_cols = default_packed_block_cols(params.n, iw.k, packed_rows)
        .ok_or(DsketchError::Stream(StreamError::Shape))?;
    let expected = PackedStreamLayerParams::derive(
        params,
        crs,
        layer,
        iw,
        packed_rows,
        block_cols,
        rec.layer.base.mask_digest,
    )
    .map_err(DsketchError::Stream)?;
    if rec.layer != expected {
        return Err(DsketchError::Mismatch(format!("entry {:?} packed layer parameters mismatch", iw.name)));
    }
    Ok(())
}

/// Validate every requested cache entry against `gguf`, one tensor and one record at a time.
/// Extra entries (for example an MTP head unused by this run) are allowed.
pub fn validate_dsketch_from_gguf(
    gguf: &Path,
    cache: &Path,
    spec: &DsketchBuildSpec,
) -> Result<usize, DsketchError> {
    let mut reader = DsketchReader::open(cache)?;
    let mut f = BufReader::new(File::open(gguf)?);
    let header = GgufHeader::read(&mut f)?;
    let mut max_tensor_bytes = 0usize;
    for (name, layer) in &spec.tensors {
        let iw = read_gguf_int_weight(&header, &mut f, name, &mut max_tensor_bytes)?;
        let rec = reader.load_packed(name)?;
        validate_packed_record(&rec, &spec.params, &spec.crs, *layer, &iw, spec.packed_rows)?;
    }
    Ok(spec.tensors.len())
}

/// Build direct `matrix.N` entries for the binary/HTTP `query` client. No `DRGSKT03` bundle or
/// optional self-signed wrapper is emitted; the worker's public layer and mask are pinned on load.
pub fn build_direct_dsketch_from_ptq1(
    out: &Path,
    params: &StreamParams,
    crs: &Digest,
    max_rows: usize,
    workers: &[Ptq1MatrixWorker],
) -> Result<DsketchBuildReport, DsketchError> {
    if workers.is_empty()
        || workers.len() > dreggference_wire::protocol::MAX_MANIFEST_MATRICES as usize
    {
        return Err(DsketchError::Format("direct cache requires 1..=512 matrices"));
    }
    let mut writer = DsketchWriter::create(out)?;
    let mut report = DsketchBuildReport::default();
    for (i, worker) in workers.iter().enumerate() {
        let t0 = Instant::now();
        let name = direct_dsketch_entry_name(i as u32);
        let server = StreamReinsPireServer::setup(params, crs, i as u64, worker, max_rows)?;
        let bundle = SketchBundle::new(server.layer.public, server.build_direct_sketch()?);
        let bytes = writer.append_direct(&name, &bundle)?;
        report.max_tensor_bytes = report.max_tensor_bytes.max(worker.weight_tiles().len());
        report.entries.push((
            name,
            worker.k_cols as usize,
            worker.n_cols as usize,
            bytes,
            t0.elapsed().as_secs_f64() * 1e3,
        ));
    }
    report.file_bytes = writer.finish()?;
    Ok(report)
}

/// Stream `gguf` one tensor at a time into a fresh `DRGSKT04` at `out`. Only `PTQ1_0` and `Q4_0`
/// tensors (`ColMaxNorm7` integer weights) are accepted.
pub fn build_dsketch_from_gguf(
    gguf: &Path,
    out: &Path,
    spec: &DsketchBuildSpec,
    entropy: &SeedSource,
) -> Result<DsketchBuildReport, DsketchError> {
    let mut f = BufReader::new(File::open(gguf)?);
    let header = GgufHeader::read(&mut f)?;
    let mut writer = DsketchWriter::create(out)?;
    let mut report = DsketchBuildReport::default();
    for (name, layer) in &spec.tensors {
        let t0 = Instant::now();
        let iw = read_gguf_int_weight(&header, &mut f, name, &mut report.max_tensor_bytes)?;
        let bc = default_packed_block_cols(spec.params.n, iw.k, spec.packed_rows)
            .ok_or(DsketchError::Stream(StreamError::Shape))?;
        let (srv, mask, sketch) = PackedStreamServerLayer::setup_and_build_sketch_streaming(
            &spec.params,
            &spec.crs,
            *layer,
            &iw,
            spec.packed_rows,
            bc,
            entropy,
        )
        .map_err(DsketchError::Stream)?;
        let (k, n_cols) = (iw.k, iw.n);
        drop(iw);
        let rec = PackedSketchRecord::new(srv.public, mask, sketch).map_err(DsketchError::Record)?;
        let bytes = writer.append_packed(name, &rec)?;
        report.entries.push((name.clone(), k, n_cols, bytes, t0.elapsed().as_secs_f64() * 1e3));
    }
    report.file_bytes = writer.finish()?;
    Ok(report)
}

/// Peak resident set of this process so far, in bytes (`getrusage`).
pub fn peak_rss_bytes() -> u64 {
    let mut ru: libc::rusage = unsafe { std::mem::zeroed() };
    // SAFETY: `getrusage` writes one `rusage` into the valid, exclusively borrowed `ru`.
    if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut ru) } != 0 {
        return 0;
    }
    let max = ru.ru_maxrss.max(0) as u64;
    if cfg!(target_os = "macos") { max } else { max * 1024 }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_pouw::bonsai_ternary_pouw::IntWeight;
    use dark_pouw::stream_reinspire::{
        ksk_upload_dispute58_root, DirectStreamSketch, PackedDirectStreamSketch, StreamMaskPublic,
        StreamServerLayer, StreamSession, Q_STREAM,
    };
    use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, SIGNATURE_LEN};
    use dreggference_wire::pq_receipt::PqAttestation;

    const CRS: [u8; 32] = [0x71; 32];

    fn weight(k: usize, n: usize, seed: u64) -> IntWeight {
        let mut s = seed;
        let w = (0..k * n)
            .map(|_| {
                s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (((s >> 33) % 15) as i64 - 7) as i8
            })
            .collect();
        IntWeight::from_integers(k, n, w).unwrap()
    }


    fn clear_packed_product(x: &[i8], w: &IntWeight, rows: usize) -> Vec<i64> {
        assert_eq!(x.len(), rows * w.k);
        let mut out = vec![0i64; rows * w.n];
        for r in 0..rows {
            for i in 0..w.k {
                for j in 0..w.n {
                    out[r * w.n + j] += x[r * w.k + i] as i64 * w.w[i * w.n + j] as i64;
                }
            }
        }
        out
    }

    fn bank_test_receipt(
        worker: &Ed448SigningKey,
        query: &PackedStreamBatchQuery,
        ksk: &KskUpload,
        resp: &PackedStreamResponse,
        seq: u64,
    ) -> WorkerStreamReceipt {
        WorkerStreamReceipt {
            channel: [0xB4; 32],
            worker: worker.verifying_key(),
            model_id: 9,
            matrix_idx: 0,
            m_rows: query.packed_rows as u32,
            seq,
            issued_slot: 1_000 + seq,
            query_root: query.dispute58_query_root().unwrap(),
            ksk_root: ksk_upload_dispute58_root(std::slice::from_ref(ksk)).unwrap(),
            y_root: resp.y_root,
            b_star_root: resp.dispute58_b_star_root().unwrap(),
            fee: 7,
            signature: Ed448Signature([0; SIGNATURE_LEN]),
            pq: PqAttestation::UNSIGNED,
        }
        .sign(worker)
    }

    #[test]
    fn dsketch_round_trips_seeks_one_entry_and_retires_in_place() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("model.dsketch");
        let p = StreamParams::insecure_test(64);
        let ws: Vec<IntWeight> = (0..3).map(|i| weight(32, 24 + 8 * i, 0xD5 + i as u64)).collect();
        let mut writer = DsketchWriter::create(&path).unwrap();
        let mut recs = Vec::new();
        for (i, w) in ws.iter().enumerate() {
            let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, i as u64, w, 2, 32).unwrap();
            let sk = PackedDirectStreamSketch::build(&srv.public, w, &SeedSource::OsEntropy).unwrap();
            let rec = PackedSketchRecord::new(srv.public, mask, sk).unwrap();
            writer.append_packed(&format!("blk.{i}.w"), &rec).unwrap();
            recs.push((srv, rec));
        }
        let (dsrv, _) = StreamServerLayer::setup(&p, &CRS, 9, &ws[0], 1).unwrap();
        let dsk = DirectStreamSketch::build(&dsrv.public, &ws[0], &SeedSource::OsEntropy).unwrap();
        writer.append_direct("direct.w", &SketchBundle::new(dsrv.public, dsk)).unwrap();
        let size = writer.finish().unwrap();
        assert_eq!(size, std::fs::metadata(&path).unwrap().len());

        let mut rd = DsketchReader::open(&path).unwrap();
        assert_eq!(rd.entries().len(), 4);
        let back = rd.load_packed("blk.1.w").unwrap();
        assert_eq!(back.layer, recs[1].1.layer);
        assert_eq!(back.encode().unwrap(), recs[1].1.encode().unwrap());
        validate_packed_record(&back, &p, &CRS, 1, &ws[1], 2).unwrap();
        let mut wrong_weight = ws[1].clone();
        wrong_weight.w[0] += 1;
        assert!(matches!(
            validate_packed_record(&back, &p, &CRS, 1, &wrong_weight, 2),
            Err(DsketchError::Mismatch(_))
        ));
        assert!(validate_packed_record(&back, &p, &CRS, 2, &ws[1], 2).is_err());
        assert!(validate_packed_record(&back, &p, &CRS, 1, &ws[1], 1).is_err());
        assert_eq!(rd.load_direct("direct.w").unwrap().layer, dsrv.public);
        assert!(matches!(rd.load_direct("blk.0.w"), Err(DsketchError::Kind { .. })));
        assert!(matches!(rd.load_packed("nope"), Err(DsketchError::Missing(_))));

        // The reloaded sketch verifies a real reply and rejects a tampered one before any secret read.
        let (srv, w) = (&recs[1].0, &ws[1]);
        let session = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
        let x = vec![2i8; 2 * 32];
        let (q, pending) = session.query_packed_rows(&back.layer, &x, 2).unwrap();
        let (mut resp, _, _) = srv.respond_packed_rows(w, &q, &session.upload()[0]).unwrap();
        resp.b_star[1] = (resp.b_star[1] + 1) % Q_STREAM;
        assert!(session.verify_and_decrypt_packed(pending, &back.layer, &resp, &back.mask, &back.sketch).is_err());
        assert_eq!(session.sk_reads(), 0);
        assert!(back.sketch.is_retired());

        retire_entry(&path, "blk.1.w").unwrap();
        let mut rd = DsketchReader::open(&path).unwrap();
        assert!(matches!(rd.load_packed("blk.1.w"), Err(DsketchError::Retired(_))));
        assert!(rd.load_packed("blk.2.w").is_ok());

        // A flipped byte inside an entry is corruption, not a retirement.
        let e = rd.entry("blk.2.w").unwrap().clone();
        let mut raw = std::fs::read(&path).unwrap();
        raw[(e.offset + e.len / 2) as usize] ^= 0x10;
        std::fs::write(&path, &raw).unwrap();
        assert!(matches!(DsketchReader::open(&path).unwrap().load_packed("blk.2.w"), Err(DsketchError::Corrupt(_))));
        // And a flipped index byte refuses the file.
        let idx_at = raw.len() - FOOTER_LEN as usize - 5;
        raw[idx_at] ^= 1;
        std::fs::write(&path, &raw).unwrap();
        assert!(matches!(DsketchReader::open(&path), Err(DsketchError::Format(_))));
    }

    /// Three bad replies burn slots 0, 1 and 2 durably in place; slot 3 still verifies an honest
    /// reply after reload. Burning the final slot makes every later verification fail closed rather
    /// than reusing a two-time probe.
    #[test]
    fn sketch_bank_burns_slots_persists_reload_and_fails_closed_when_exhausted() {
        const SLOTS: usize = 4;
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("bank.dsketch");
        let p = StreamParams::insecure_test(64);
        let (rows, block_cols) = (2usize, 32usize);
        let w = weight(32, 24, 0xBAA);
        let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, 17, &w, rows, block_cols).unwrap();
        let mut records = Vec::new();
        for _ in 0..SLOTS {
            let sketch = PackedDirectStreamSketch::build(&srv.public, &w, &SeedSource::OsEntropy).unwrap();
            records.push(PackedSketchRecord::new(srv.public, mask.clone(), sketch).unwrap());
        }
        // Slots are independent probes, not copies of one two-time pad.
        for i in 0..SLOTS {
            for j in i + 1..SLOTS {
                assert_ne!(records[i].encode().unwrap(), records[j].encode().unwrap());
            }
        }
        let mut writer = DsketchWriter::create(&path).unwrap();
        writer.append_packed_sketch_bank("matrix.0", &records).unwrap();
        writer.finish().unwrap();
        assert_eq!(DEFAULT_SKETCH_BANK_SLOTS, 8);

        let worker = Ed448SigningKey::from_seed([0x5B; 57]);
        let exchange = |seq: u64, corrupt: bool| {
            let session = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
            let x = vec![2i8; rows * 32];
            let (query, pending) = session.query_packed_rows(&records[0].layer, &x, rows).unwrap();
            let ksk = session.upload()[0].clone();
            let (mut resp, _, _) = srv.respond_packed_rows(&w, &query, &ksk).unwrap();
            if corrupt {
                resp.b_star[1] = (resp.b_star[1] + 1) % Q_STREAM;
            }
            let receipt = bank_test_receipt(&worker, &query, &ksk, &resp, seq);
            (session, x, query, pending, ksk, resp, receipt)
        };

        for slot in 0..3 {
            let mut bank = SketchBank::open(&path, "matrix.0").unwrap();
            assert_eq!(bank.slots_per_layer(), SLOTS);
            assert_eq!(bank.active_slot(), Some(slot));
            let (session, _x, query, pending, ksk, resp, receipt) = exchange(slot as u64, true);
            let err = bank
                .verify_and_decrypt_packed(&session, pending, &query, &ksk, &resp, &receipt)
                .unwrap_err();
            match err {
                SketchBankError::WorkerRejected { slot: got, dispute, .. } => {
                    assert_eq!(got, slot);
                    assert_eq!(dispute.slot, slot);
                    assert_eq!(dispute.receipt, receipt);
                    assert_eq!(dispute.query, query);
                    assert!(dispute.ksk == ksk);
                    assert!(dispute.receipt.verify_worker_sig());
                }
                other => panic!("expected slot-burning worker rejection, got {other:?}"),
            }
            // Reopen from disk: the retirement bit survives reload and the next fresh slot is active.
            let bank = SketchBank::open(&path, "matrix.0").unwrap();
            assert_eq!(bank.retired_mask(), (1u64 << (slot + 1)) - 1);
            assert_eq!(bank.active_slot(), Some(slot + 1));
        }

        // Slot 3, loaded only after three durable burns, still verifies and decrypts an honest reply.
        let mut bank = SketchBank::open(&path, "matrix.0").unwrap();
        assert_eq!(bank.active_slot(), Some(3));
        let (session, x, query, pending, ksk, resp, receipt) = exchange(3, false);
        let got = bank.verify_and_decrypt_packed(&session, pending, &query, &ksk, &resp, &receipt).unwrap();
        assert_eq!(got, clear_packed_product(&x, &w, rows));
        assert_eq!(bank.retired_mask(), 0b0111, "honest verification does not burn its slot");

        // One more bad reply burns the final slot of this deliberately small four-slot bank.
        let (session, _x, query, pending, ksk, resp, receipt) = exchange(4, true);
        let err = bank
            .verify_and_decrypt_packed(&session, pending, &query, &ksk, &resp, &receipt)
            .unwrap_err();
        assert!(matches!(err, SketchBankError::WorkerRejected { slot: 3, .. }));
        let bank = SketchBank::open(&path, "matrix.0").unwrap();
        assert_eq!(bank.retired_mask(), 0b1111);
        assert_eq!(bank.active_slot(), None);

        // Even a perfectly honest later reply fails closed: there is no fresh probe left to consume.
        let mut bank = SketchBank::open(&path, "matrix.0").unwrap();
        let (session, _x, query, pending, ksk, resp, receipt) = exchange(5, false);
        let err = bank
            .verify_and_decrypt_packed(&session, pending, &query, &ksk, &resp, &receipt)
            .unwrap_err();
        assert!(matches!(
            err,
            SketchBankError::SketchBankExhausted { ref entry, slots: SLOTS } if entry == "matrix.0"
        ));
    }

    /// R2-1: a cache entry whose probes, images and mask are all zero accepts every `b*` and decrypts to
    /// whatever the worker sent, under a layer record with the right weight digest and geometry.
    #[test]
    fn dsketch_refuses_a_vacuous_packed_record() {
        let p = StreamParams::insecure_test(64);
        let (k, n_cols, rows) = (32usize, 24usize, 2usize);
        let w = weight(k, n_cols, 0xDE6);
        let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, 1, &w, rows, 32).unwrap();
        let sketch = PackedDirectStreamSketch::build(&srv.public, &w, &SeedSource::OsEntropy).unwrap();
        let honest = PackedSketchRecord::new(srv.public, mask, sketch).unwrap();
        validate_packed_record(&honest, &p, &CRS, 1, &w, rows).unwrap();

        // The honest sketch under an all-zero mask, with the layer record's digest recomputed over it.
        let mut layer = honest.layer;
        let zero_mask = StreamMaskPublic {
            a1: vec![vec![0u64; p.n]; layer.out_blocks],
            a2: vec![vec![0u64; p.n]; layer.out_blocks],
        };
        layer.base.mask_digest = zero_mask.packed_digest(&layer);
        let forged = PackedSketchRecord { layer, mask: zero_mask, sketch: honest.sketch };
        assert!(matches!(
            validate_packed_record(&forged, &p, &CRS, 1, &w, rows),
            Err(DsketchError::Mismatch(_))
        ));

        // Zero every residue of the body (mask, two probes, their images): `0 == 0` for every reply.
        let mut bytes = forged.encode().unwrap();
        let residues = 2 * layer.out_blocks * p.n + 2 * rows * n_cols + 2 * rows * k + rows * 2 * p.ell * p.n;
        let at = bytes.len() - 32 - (residues * 58).div_ceil(8);
        bytes[at..].fill(0);
        assert!(matches!(PackedSketchRecord::decode(&bytes), Err(BundleError::Integrity)));

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("vacuous.dsketch");
        let mut writer = DsketchWriter::create(&path).unwrap();
        writer.append("blk.0.w", DsketchKind::Packed, &bytes).unwrap();
        writer.finish().unwrap();
        assert!(matches!(
            DsketchReader::open(&path).unwrap().load_packed("blk.0.w"),
            Err(DsketchError::Record(BundleError::Integrity))
        ));
    }

    /// R1-F4: a direct sketch that failed a relation is not persisted, and bytes that carry the retired
    /// flag do not load as a live sketch.
    #[test]
    fn dsketch_never_persists_or_reloads_a_retired_direct_sketch() {
        let dir = tempfile::tempdir().unwrap();
        let p = StreamParams::insecure_test(64);
        let w = weight(32, 24, 0xF4);
        let (dsrv, _) = StreamServerLayer::setup(&p, &CRS, 9, &w, 1).unwrap();
        let lp = dsrv.public;
        let bundle = SketchBundle::new(lp, DirectStreamSketch::build(&lp, &w, &SeedSource::OsEntropy).unwrap());
        let session = StreamSession::new(&p, &CRS, 1, &SeedSource::OsEntropy).unwrap();
        let (query, pending) = session.encrypt(&lp, &vec![1i8; 32]).unwrap();
        let (mut resp, _, _) = dsrv.respond(&w, &query, session.upload()).unwrap();
        resp.b_star[0] = (resp.b_star[0] + 1) % Q_STREAM;
        assert!(!bundle.sketch.verify_row(&lp, pending.centered(), &resp.b_star, &session.upload()[0]));
        assert!(bundle.sketch.is_retired());

        let path = dir.path().join("retired.dsketch");
        let mut writer = DsketchWriter::create(&path).unwrap();
        assert!(matches!(
            writer.append_direct("direct.w", &bundle),
            Err(DsketchError::Record(BundleError::Retired))
        ));
        // The raw encoding still says so, for any other container.
        writer.append("direct.w", DsketchKind::Direct, &bundle.encode()).unwrap();
        writer.finish().unwrap();
        assert!(matches!(
            DsketchReader::open(&path).unwrap().load_direct("direct.w"),
            Err(DsketchError::Retired(_))
        ));
    }

    /// Real `Ternary-Bonsai-2-2B` tensors at `Everyday80` (`n = 2048`), `R = 8`: stream the GGUF into a
    /// `DRGSKT04`, then reload one entry. `DREGG_BONSAI_GGUF=<path> cargo test -p dreggference-node --lib
    /// dsketch_streams_real_bonsai -- --ignored --nocapture`.
    #[test]
    #[ignore = "needs DREGG_BONSAI_GGUF"]
    fn dsketch_streams_real_bonsai_gguf_and_reloads_one_layer() {
        use crate::inference::SecurityTier;
        let gguf = std::env::var("DREGG_BONSAI_GGUF").expect("DREGG_BONSAI_GGUF");
        let out = std::env::var("DSKETCH_OUT").map(PathBuf::from).unwrap_or_else(|_| std::env::temp_dir().join("bonsai2b.dsketch"));
        let params = SecurityTier::Everyday80.stream_profile().params();
        let tensors: Vec<(String, u64)> = ["blk.0.attn_gate.weight", "blk.0.attn_qkv.weight", "blk.0.ffn_down.weight", "blk.0.ffn_gate.weight"]
            .iter()
            .enumerate()
            .map(|(i, n)| (n.to_string(), i as u64))
            .collect();
        let spec = DsketchBuildSpec { params, crs: CRS, packed_rows: 8, tensors };
        let rss0 = peak_rss_bytes();
        let t0 = Instant::now();
        let rep = build_dsketch_from_gguf(Path::new(&gguf), &out, &spec, &SeedSource::OsEntropy).unwrap();
        eprintln!(
            "DSKETCH_BUILD | {} tensors | {:.1} s | file {:.2} MiB | max tensor buffer {:.2} MiB | peak RSS {:.0} MiB (before {:.0} MiB)",
            rep.entries.len(),
            t0.elapsed().as_secs_f64(),
            rep.file_bytes as f64 / (1 << 20) as f64,
            rep.max_tensor_bytes as f64 / (1 << 20) as f64,
            peak_rss_bytes() as f64 / (1 << 20) as f64,
            rss0 as f64 / (1 << 20) as f64,
        );
        for (name, k, n, bytes, ms) in &rep.entries {
            eprintln!("DSKETCH_ENTRY | {name:24} | {k:5} x {n:5} | {:.2} MiB | {ms:.0} ms", *bytes as f64 / (1 << 20) as f64);
        }
        for name in ["blk.0.attn_gate.weight", "blk.0.ffn_gate.weight"] {
            let t = Instant::now();
            let mut rd = DsketchReader::open(&out).unwrap();
            let rec = rd.load_packed(name).unwrap();
            eprintln!("DSKETCH_RELOAD | {name:24} | {:.2} ms | R = {}", t.elapsed().as_secs_f64() * 1e3, rec.layer.packed_rows);
        }

        // Two providers, each holding the public weights and one additive share of the client's probes.
        let name = "blk.0.attn_gate.weight";
        let rec = DsketchReader::open(&out).unwrap().load_packed(name).unwrap();
        let mut f = BufReader::new(File::open(&gguf).unwrap());
        let header = GgufHeader::read(&mut f).unwrap();
        let (k, n, raw) = header.read_ptq1_bytes(&mut f, name).unwrap();
        let iw = quantize_ptq1_columns(&raw, k, n, ScaleQuantMode::ColMaxNorm7).unwrap().to_int_weight(name).unwrap();
        let plp = rec.layer;
        let shares = PackedDirectStreamSketch::sample_probe_shares(&plp, 2, 2, &SeedSource::OsEntropy).unwrap();
        let t = Instant::now();
        let images: Vec<_> = shares.iter().map(|sh| PackedDirectStreamSketch::probe_images(&plp, &iw, sh).unwrap()).collect();
        let provider_ms = t.elapsed().as_secs_f64() * 1e3 / 2.0;
        let t = Instant::now();
        let combined = PackedDirectStreamSketch::from_linear_shares(&plp, &shares, &images).unwrap();
        let combine_ms = t.elapsed().as_secs_f64() * 1e3;
        let rho: Vec<Vec<u64>> = (0..2)
            .map(|t| shares[0][t].iter().zip(&shares[1][t]).map(|(&a, &b)| (a + b) % dark_pouw::stream_reinspire::Q_STREAM).collect())
            .collect();
        let local = PackedDirectStreamSketch::build_with_probes(&plp, &iw, rho).unwrap();
        let enc = |s: PackedDirectStreamSketch| PackedSketchRecord::new(plp, rec.mask.clone(), s).unwrap().encode().unwrap();
        let (a, b) = (enc(combined), enc(local));
        assert_eq!(a, b, "shared-probe sketch must equal the local build bit for bit");
        let share_bytes: usize = shares[0].iter().map(|r| r.len() * 8).sum();
        eprintln!(
            "DSKETCH_SHARES | {name:24} | 2 providers | {provider_ms:.0} ms per provider | combine {combine_ms:.1} ms | share upload {:.2} MiB/provider | record {:.2} MiB | bit-identical to local build",
            share_bytes as f64 / (1 << 20) as f64,
            a.len() as f64 / (1 << 20) as f64,
        );
    }

    /// Reload only: run in its own process to read the reload's own peak RSS.
    /// `DSKETCH_IN=<file> cargo test -p dreggference-node --lib dsketch_reload_only -- --ignored --nocapture`.
    #[test]
    #[ignore = "needs DSKETCH_IN"]
    fn dsketch_reload_only_peak_rss() {
        let path = PathBuf::from(std::env::var("DSKETCH_IN").expect("DSKETCH_IN"));
        let rss0 = peak_rss_bytes();
        let t = Instant::now();
        let mut rd = DsketchReader::open(&path).unwrap();
        let names: Vec<String> = rd.entries().iter().map(|e| e.name.clone()).collect();
        let mut worst = 0f64;
        for name in &names {
            let t1 = Instant::now();
            let rec = rd.load_packed(name).unwrap();
            worst = worst.max(t1.elapsed().as_secs_f64() * 1e3);
            drop(rec);
        }
        eprintln!(
            "DSKETCH_RELOAD_ONLY | {} entries | total {:.2} ms | worst entry {worst:.2} ms | peak RSS {:.1} MiB (harness before {:.1} MiB)",
            names.len(),
            t.elapsed().as_secs_f64() * 1e3,
            peak_rss_bytes() as f64 / (1 << 20) as f64,
            rss0 as f64 / (1 << 20) as f64,
        );
    }
}

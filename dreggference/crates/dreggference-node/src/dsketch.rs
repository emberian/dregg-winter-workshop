// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGSKT04`: an indexed, per-entry-authenticated cache of weight-free client sketch records.
//!
//! One file holds many layers. Each entry is a canonical [`PackedSketchRecord`] (layer record, public
//! mask, private packed sketch) or an unpacked [`SketchBundle`], keyed by tensor name. A reader loads
//! the footer and index only and then seeks to one entry, so a client holds one layer's record at a
//! time, never the weights and never the whole file.
//!
//! ```text
//! "DRGSKT04" | version u32 (= 2) | reserved u32 | file_id [32]
//! entry bodies, back to back; the last is "@provenance" (CRS seed + one WeightBinding per matrix)
//! index:  count x { name_len u16 | name | kind u8 | offset u64 | len u64 | BLAKE3(entry) [32] }
//! footer: index_offset u64 | index_len u64 | count u32 | reserved u32 | MAC [32] | "DRGSKT04"
//! ```
//!
//! `MAC` is keyed BLAKE3 under this client's [`SketchMacKey`] (a 32-byte secret in a `0600` file
//! that never leaves the client) over header, footer fields and index. Entry digests sit in the
//! index, so the MAC authenticates every body: a planted or swapped file with the same format but
//! different probes fails it and is refused. The provenance entry records the public matrix seed
//! and, per logical matrix, the weight digest and the `Dispute58` `W` root the sketch was built
//! from, which [`SketchProvenance::check_model_record`] compares with the on-chain
//! `ModelRecord.w_mat_root` before any query.
//!
//! The file holds private probes. A sketch that retires (first relation failure) must not come back on
//! reload: [`retire_entry`] overwrites that entry's body with zeros in place, after which it loads as
//! [`DsketchError::Retired`]. A [`SketchBank`] keeps its retirement mask under a separate keyed tag.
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
use std::os::unix::fs::{DirBuilderExt, FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::time::Instant;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::proof_freivalds::weight_digest_i8;
use dark_pouw::stream_reinspire::sketch_io::PackedSketchRecord;
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, BsgsSketchRecord, BsgsSubringConfig, BsgsSubringLayerParams, BundleError,
    KskUpload, PackedStreamBatchQuery, PackedStreamLayerParams, PackedStreamPending, PackedStreamResponse,
    PackedStreamServerLayer, SketchBundle, StreamError, StreamParams, StreamReject, StreamSession,
};
use dark_pouw::xof::{Digest, SeedSource};
use dreggference_wire::protocol::ModelRecord;
use dreggference_wire::receipt::{manifest_root, manifest_root_from_path, sha256, ManifestEntry};
use rand_core::{OsRng, RngCore};
use thiserror::Error;
use zeroize::Zeroizing;

use crate::verified_receipt::{sketch_verify_packed, SketchVerifiedOutput};

use crate::gguf_import::{
    ptq1_with_column_roots, quantize_q4_0_columns, w_matrix_root, w_matrix_root_from_ptq1_tiles,
    GgufHeader, ScaleQuantMode, GGML_TYPE_PTQ1_0, GGML_TYPE_Q4_0,
};
use crate::inference::{InferenceError, Ptq1MatrixWorker, StreamReinsPireServer};
use crate::worker_ed448::WorkerStreamReceipt;

/// Magic of the indexed, seekable cache, built in under `32 MiB` with one layer in memory at a
/// time. `DRGSKT03` was retired: all production readers and writers use this container.
pub const DSKETCH_MAGIC: [u8; 8] = *b"DRGSKT04";
/// Version 2: keyed container MAC, per-file identity, weight-commitment provenance entry, and
/// authenticated sketch-bank retirement state. Version 1 files (unkeyed digests) are refused.
const DSKETCH_VERSION: u32 = 2;
const FILE_ID_LEN: usize = 32;
const HEADER_LEN: u64 = 16 + FILE_ID_LEN as u64;
const FOOTER_LEN: u64 = 8 + 8 + 4 + 4 + 32 + 8;
const ENTRY_DIGEST_CONTEXT: &str = "DRGSKT04 entry v1";
/// Largest entry accepted on read (a `Standard128`, `R = 16`, `n_cols = 16384` record is ~70 MiB).
pub const DSKETCH_MAX_ENTRY_BYTES: u64 = 256 << 20;
const DSKETCH_MAX_ENTRIES: u32 = 1 << 16;
const DSKETCH_MAX_NAME: usize = 1024;
/// Name of the mandatory provenance entry every version-2 container carries.
pub const DSKETCH_PROVENANCE_ENTRY: &str = "@provenance";
const PROVENANCE_MAGIC: [u8; 8] = *b"DRGSKPV2";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum DsketchKind {
    /// [`SketchBundle`]: unpacked layer record and direct sketch.
    Direct = 1,
    /// [`PackedSketchRecord`]: packed layer record, public mask, packed sketch.
    Packed = 2,
    /// Fixed-size mutable retirement state of one multi-slot packed sketch bank.
    SketchBankState = 3,
    /// [`SketchProvenance`]: the CRS seed and the weight commitment every entry was built from.
    Provenance = 4,
    /// [`BsgsSketchRecord`]: `8x4` BSGS subring layer record, single public mask `A_pub`, and
    /// constant-time 3-probe shift-equivariant row-0 sketch (`c_0` only, `T`-fold smaller adjoint).
    BsgsSubring = 5,
}

impl DsketchKind {
    fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::Direct),
            2 => Some(Self::Packed),
            3 => Some(Self::SketchBankState),
            4 => Some(Self::Provenance),
            5 => Some(Self::BsgsSubring),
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
    #[error("DRGSKT04: container MAC mismatch (not built under this client's sketch key, or modified)")]
    Unauthenticated,
    #[error("DRGSKT04 sketch key {path:?}: {reason}")]
    Key { path: PathBuf, reason: String },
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

// ============================================================================
// Client-local sketch MAC key
// ============================================================================

/// Length of the client-local secret a [`SketchMacKey`] is derived from.
pub const SKETCH_SECRET_LEN: usize = 32;
/// File name of the auto-created secret inside [`default_state_dir`].
pub const SKETCH_KEYFILE_NAME: &str = "sketch-mac.key";
const CONTAINER_MAC_CONTEXT: &str = "dreggference DRGSKT04 v2 container MAC";
const BANK_TAG_CONTEXT: &str = "dreggference DRGSBK02 retirement-state tag";

/// Keys under which this client authenticates every sketch container it trusts. Derived from one
/// 32-byte secret that never leaves the client, with one domain-separated subkey per use: the
/// container MAC (header, file identity, index and so every entry digest) and the sketch-bank
/// retirement tag. A file built under another key, or edited after the build, is refused.
#[derive(Clone)]
pub struct SketchMacKey {
    container: Zeroizing<[u8; 32]>,
    bank: Zeroizing<[u8; 32]>,
}

impl std::fmt::Debug for SketchMacKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SketchMacKey(..)")
    }
}

/// Per-user state directory for client secrets: `$DREGG_STATE_DIR`, else
/// `$XDG_STATE_HOME/dreggference`, else `$HOME/.local/state/dreggference`. Created `0700`; an
/// existing directory must be owned by this user and not group- or world-writable.
pub fn default_state_dir() -> Result<PathBuf, DsketchError> {
    let dir = if let Some(d) = std::env::var_os("DREGG_STATE_DIR").filter(|d| !d.is_empty()) {
        PathBuf::from(d)
    } else if let Some(d) = std::env::var_os("XDG_STATE_HOME").filter(|d| !d.is_empty()) {
        PathBuf::from(d).join("dreggference")
    } else if let Some(h) = std::env::var_os("HOME").filter(|h| !h.is_empty()) {
        PathBuf::from(h).join(".local/state/dreggference")
    } else {
        return Err(DsketchError::Format("no DREGG_STATE_DIR, XDG_STATE_HOME or HOME for the sketch key"));
    };
    let key_err = |reason: String| DsketchError::Key { path: dir.clone(), reason };
    std::fs::DirBuilder::new().recursive(true).mode(0o700).create(&dir)?;
    let md = std::fs::symlink_metadata(&dir)?;
    // SAFETY: `geteuid` has no preconditions.
    let uid = unsafe { libc::geteuid() };
    if !md.is_dir() || md.uid() != uid || md.mode() & 0o022 != 0 {
        return Err(key_err("state directory is not a directory owned by this user, or is group/world-writable".into()));
    }
    Ok(dir)
}

impl SketchMacKey {
    /// Separate domain for local registration receipts. Never reuse container tags.
    pub(crate) fn registration_hasher(&self) -> blake3::Hasher {
        let key = Zeroizing::new(blake3::derive_key(
            "dreggference/ptq1-colmaxnorm7/validated-registration/v1",
            &self.container[..],
        ));
        blake3::Hasher::new_keyed(&key)
    }

    /// Derive the subkeys from a 32-byte client secret.
    pub fn from_secret(secret: &[u8; SKETCH_SECRET_LEN]) -> Self {
        Self {
            container: Zeroizing::new(blake3::derive_key(CONTAINER_MAC_CONTEXT, secret)),
            bank: Zeroizing::new(blake3::derive_key(BANK_TAG_CONTEXT, secret)),
        }
    }

    /// The key at `keyfile` (`--sketch-keyfile`), or the auto-created
    /// `<default_state_dir>/sketch-mac.key` when `None`. Only a missing default keyfile is
    /// created; an explicit path must already exist.
    pub fn load_or_create(keyfile: Option<&Path>) -> Result<Self, DsketchError> {
        match keyfile {
            Some(path) => Self::load(path),
            None => {
                let path = default_state_dir()?.join(SKETCH_KEYFILE_NAME);
                match Self::load(&path) {
                    Err(DsketchError::Io(e)) if e.kind() == std::io::ErrorKind::NotFound => Self::create(&path),
                    other => other,
                }
            }
        }
    }

    /// Read a secret file: a regular file (never a symlink) of exactly 32 bytes, owned by this
    /// user, with no group or world permission bits.
    pub fn load(path: &Path) -> Result<Self, DsketchError> {
        let key_err = |reason: &str| DsketchError::Key { path: path.to_path_buf(), reason: reason.into() };
        let mut f = OpenOptions::new().read(true).custom_flags(libc::O_NOFOLLOW).open(path)?;
        let md = f.metadata()?;
        // SAFETY: `geteuid` has no preconditions.
        let uid = unsafe { libc::geteuid() };
        if !md.is_file() {
            return Err(key_err("not a regular file"));
        }
        if md.uid() != uid {
            return Err(key_err("not owned by this user"));
        }
        if md.mode() & 0o077 != 0 {
            return Err(key_err("group- or world-accessible; chmod 600"));
        }
        if md.len() != SKETCH_SECRET_LEN as u64 {
            return Err(key_err("must hold exactly 32 bytes"));
        }
        let mut secret = Zeroizing::new([0u8; SKETCH_SECRET_LEN]);
        f.read_exact(&mut secret[..])?;
        Ok(Self::from_secret(&secret))
    }

    /// Create a fresh `0600` secret at `path` (refusing to replace anything), `fsync` it and its
    /// directory. A concurrent creator that wins the race is loaded instead.
    pub fn create(path: &Path) -> Result<Self, DsketchError> {
        let mut secret = Zeroizing::new([0u8; SKETCH_SECRET_LEN]);
        OsRng.fill_bytes(&mut secret[..]);
        let opened = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW)
            .open(path);
        let mut f = match opened {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => return Self::load(path),
            Err(e) => return Err(e.into()),
        };
        f.write_all(&secret[..])?;
        f.sync_all()?;
        let dir = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        File::open(dir)?.sync_all()?;
        Ok(Self::from_secret(&secret))
    }

    fn container_mac(&self, header: &[u8], footer_prefix: &[u8], index: &[u8]) -> [u8; 32] {
        let mut h = blake3::Hasher::new_keyed(&self.container);
        h.update(header).update(footer_prefix).update(index);
        h.finalize().into()
    }

    fn bank_tag(&self, state_head: &[u8], file_id: &[u8; FILE_ID_LEN], entry_name: &str, mask: u64) -> [u8; 32] {
        let mut h = blake3::Hasher::new_keyed(&self.bank);
        h.update(state_head)
            .update(file_id)
            .update(&(entry_name.len() as u64).to_le_bytes())
            .update(entry_name.as_bytes())
            .update(&mask.to_le_bytes());
        h.finalize().into()
    }
}

// ============================================================================
// Weight-commitment provenance
// ============================================================================

/// The weight commitment one logical matrix entry was built from.
///
/// `w_mat_root` is the canonical `Dispute58` `W` matrix root (2-level SHA-256 tree over the
/// court blocks of the `PTQ1_0` tiles, [`w_matrix_root_from_ptq1_tiles`]; a `+`-fused projection
/// concatenates its parts' column roots), i.e. exactly what a registrar commits on chain as
/// `ModelRecord.w_mat_root` for a one-matrix model or as `ManifestEntry.matrix_ptq1_root` of a
/// multi-matrix manifest. It is `None` for a tensor with no court commitment (`Q4_0`).
/// `w_digest` is the StreamReinsPIRe weight digest of the same integer matrix; every record
/// loaded under this binding must carry it. `manifest_path` (empty for a cache that binds every
/// matrix of its model) holds the `ModelManifest` sibling hashes proving this one matrix's entry
/// under a multi-matrix model's `w_mat_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightBinding {
    pub matrix_idx: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub w_digest: Digest,
    pub w_mat_root: Option<[u8; 32]>,
    pub manifest_path: Vec<[u8; 32]>,
}

/// Longest `ModelManifest` inclusion path (`512` matrices).
const MAX_MANIFEST_PATH: usize = 9;

/// The authenticated provenance entry of a version-2 container: the public matrix seed (CRS) and
/// one [`WeightBinding`] per logical matrix name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SketchProvenance {
    pub crs: Digest,
    pub bindings: Vec<(String, WeightBinding)>,
}

impl SketchProvenance {
    fn encode(&self) -> Vec<u8> {
        let mut o = Vec::with_capacity(48 + self.bindings.len() * 128);
        o.extend_from_slice(&PROVENANCE_MAGIC);
        o.extend_from_slice(&self.crs);
        o.extend_from_slice(&(self.bindings.len() as u32).to_le_bytes());
        for (name, b) in &self.bindings {
            o.extend_from_slice(&(name.len() as u16).to_le_bytes());
            o.extend_from_slice(name.as_bytes());
            o.extend_from_slice(&b.matrix_idx.to_le_bytes());
            o.extend_from_slice(&b.dim_k.to_le_bytes());
            o.extend_from_slice(&b.dim_n.to_le_bytes());
            o.extend_from_slice(&b.w_digest);
            match b.w_mat_root {
                Some(root) => {
                    o.push(1);
                    o.extend_from_slice(&root);
                }
                None => o.push(0),
            }
            o.push(b.manifest_path.len() as u8);
            for sib in &b.manifest_path {
                o.extend_from_slice(sib);
            }
        }
        o
    }

    fn decode(body: &[u8]) -> Result<Self, DsketchError> {
        let bad = DsketchError::Format("bad provenance entry");
        let mut src = body;
        if take(&mut src, 8)? != PROVENANCE_MAGIC {
            return Err(bad);
        }
        let crs: Digest = take(&mut src, 32)?.try_into().expect("32 bytes");
        let count = u32::from_le_bytes(take(&mut src, 4)?.try_into().expect("4 bytes"));
        if count > DSKETCH_MAX_ENTRIES {
            return Err(bad);
        }
        let mut bindings = Vec::with_capacity(count as usize);
        let mut names = HashSet::new();
        for _ in 0..count {
            let len = u16::from_le_bytes(take(&mut src, 2)?.try_into().expect("2 bytes")) as usize;
            let name = std::str::from_utf8(take(&mut src, len)?).map_err(|_| DsketchError::Format("bad provenance entry"))?;
            if name.is_empty() || len > DSKETCH_MAX_NAME || !names.insert(name.to_string()) {
                return Err(DsketchError::Format("bad provenance entry"));
            }
            let u32_at = |s: &mut &[u8]| -> Result<u32, DsketchError> {
                Ok(u32::from_le_bytes(take(s, 4)?.try_into().expect("4 bytes")))
            };
            let (matrix_idx, dim_k, dim_n) = (u32_at(&mut src)?, u32_at(&mut src)?, u32_at(&mut src)?);
            let w_digest: Digest = take(&mut src, 32)?.try_into().expect("32 bytes");
            let w_mat_root = match take(&mut src, 1)?[0] {
                0 => None,
                1 => Some(take(&mut src, 32)?.try_into().expect("32 bytes")),
                _ => return Err(DsketchError::Format("bad provenance entry")),
            };
            let path_len = take(&mut src, 1)?[0] as usize;
            if path_len > MAX_MANIFEST_PATH {
                return Err(DsketchError::Format("bad provenance entry"));
            }
            let manifest_path = (0..path_len)
                .map(|_| Ok(take(&mut src, 32)?.try_into().expect("32 bytes")))
                .collect::<Result<Vec<[u8; 32]>, DsketchError>>()?;
            bindings.push((
                name.to_string(),
                WeightBinding { matrix_idx, dim_k, dim_n, w_digest, w_mat_root, manifest_path },
            ));
        }
        if !src.is_empty() {
            return Err(DsketchError::Format("bad provenance entry"));
        }
        Ok(Self { crs, bindings })
    }

    pub fn binding(&self, name: &str) -> Option<&WeightBinding> {
        self.bindings.iter().find(|(n, _)| n == name).map(|(_, b)| b)
    }

    /// The model-level weight commitment these bindings recompute: the single matrix's `W` root
    /// for one binding, otherwise the SHA-256 `ModelManifest` root over
    /// `ManifestEntry { matrix_idx, dim_k, dim_n, matrix_ptq1_root: w_mat_root }` in `matrix_idx`
    /// order `0..count`. `None` when any matrix lacks a court commitment or the indices are not
    /// exactly `0..count`.
    pub fn model_w_mat_root(&self) -> Option<[u8; 32]> {
        let mut entries = Vec::with_capacity(self.bindings.len());
        for want in 0..self.bindings.len() as u32 {
            let (_, b) = self.bindings.iter().find(|(_, b)| b.matrix_idx == want)?;
            entries.push(ManifestEntry {
                matrix_idx: want,
                dim_k: b.dim_k,
                dim_n: b.dim_n,
                matrix_ptq1_root: b.w_mat_root?,
            });
        }
        if entries.len() == 1 {
            return Some(entries[0].matrix_ptq1_root);
        }
        manifest_root(sha256, &entries)
    }

    /// Refuse sketches built for another public matrix seed (deployment or CRS epoch).
    pub fn require_crs(&self, crs: &Digest) -> Result<(), DsketchError> {
        if &self.crs != crs {
            return Err(DsketchError::Mismatch(
                "cache was built under a different StreamReinsPIRe CRS seed (cluster genesis / CRS epoch)".into(),
            ));
        }
        Ok(())
    }

    /// Refuse sketches whose weight commitment is not the on-chain `ModelRecord.w_mat_root`.
    ///
    /// One-matrix model: exactly one binding, with the registered dimensions and `W` root. A
    /// multi-matrix model: either the bindings cover every matrix and recompute the manifest root,
    /// or every binding carries a `ModelManifest` inclusion path from its entry to `w_mat_root`.
    pub fn check_model_record(&self, record: &ModelRecord) -> Result<(), DsketchError> {
        let refuse = |why: String| Err(DsketchError::Mismatch(format!("model {}: {why}", record.model_id)));
        if record.w_mat_root == [0u8; 32] {
            return refuse("no Dispute58 W commitment on chain".into());
        }
        if self.bindings.is_empty() || self.bindings.len() > record.num_layers as usize {
            return refuse(format!("cache binds {} matrices, model registers {}", self.bindings.len(), record.num_layers));
        }
        if record.num_layers == 1 {
            let b = &self.bindings[0].1;
            if b.matrix_idx != 0 || b.dim_k != record.dim_k || b.dim_n != record.dim_n || !b.manifest_path.is_empty() {
                return refuse(format!("cache matrix is {}x{}, model registers {}x{}", b.dim_k, b.dim_n, record.dim_k, record.dim_n));
            }
            return match b.w_mat_root {
                Some(root) if root == record.w_mat_root => Ok(()),
                Some(_) => refuse("cache weight commitment differs from the on-chain w_mat_root".into()),
                None => refuse("cache matrix has no Dispute58 weight commitment".into()),
            };
        }
        if self.bindings.len() == record.num_layers as usize && self.bindings.iter().all(|(_, b)| b.manifest_path.is_empty()) {
            return match self.model_w_mat_root() {
                Some(root) if root == record.w_mat_root => Ok(()),
                Some(_) => refuse("cache weight commitment differs from the on-chain w_mat_root".into()),
                None => refuse("cache carries no complete Dispute58 weight commitment".into()),
            };
        }
        for (name, b) in &self.bindings {
            let root = b.w_mat_root.ok_or_else(|| {
                DsketchError::Mismatch(format!("model {}: matrix {name:?} has no Dispute58 weight commitment", record.model_id))
            })?;
            let entry = ManifestEntry { matrix_idx: b.matrix_idx, dim_k: b.dim_k, dim_n: b.dim_n, matrix_ptq1_root: root };
            if manifest_root_from_path(sha256, record.num_layers, &entry, &b.manifest_path) != Some(record.w_mat_root) {
                return refuse(format!("matrix {name:?} is not in the on-chain ModelManifest"));
            }
        }
        Ok(())
    }
}

/// The logical matrix name of an entry: a sketch-bank slot `X.slot.N` or state `X.bank` belongs to `X`.
fn logical_entry_name(name: &str) -> &str {
    if let Some(base) = name.strip_suffix(".bank") {
        return base;
    }
    if let Some((base, slot)) = name.rsplit_once(".slot.") {
        if !slot.is_empty() && slot.bytes().all(|b| b.is_ascii_digit()) {
            return base;
        }
    }
    name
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
    // A sketch bank's `mask || tag` is the only mutable byte range in `DRGSKT04`. It is
    // canonicalized to zero for the container digest so retirement does not make the container
    // MAC fail; the range is authenticated instead by its own keyed tag (`SketchMacKey::bank_tag`).
    if kind == DsketchKind::SketchBankState && body.len() == SKETCH_BANK_STATE_LEN {
        h.update(&body[..SKETCH_BANK_MASK_AT]);
        h.update(&[0u8; SKETCH_BANK_MUTABLE_LEN]);
        h.update(&body[SKETCH_BANK_TAG_END..]);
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
///
/// Every sketch entry is written with the [`WeightBinding`] of the matrix it was built from; the
/// provenance entry, index and keyed container MAC are written on [`Self::finish`].
pub struct DsketchWriter<'k> {
    out: BufWriter<tempfile::NamedTempFile>,
    path: PathBuf,
    key: &'k SketchMacKey,
    header: [u8; HEADER_LEN as usize],
    provenance: SketchProvenance,
    entries: Vec<DsketchEntry>,
    offset: u64,
}

impl<'k> DsketchWriter<'k> {
    /// A fresh container for sketches built under public matrix seed `crs`.
    pub fn create(path: &Path, key: &'k SketchMacKey, crs: &Digest) -> Result<Self, DsketchError> {
        let dir = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let mut out = BufWriter::new(tempfile::NamedTempFile::new_in(dir)?);
        let mut header = [0u8; HEADER_LEN as usize];
        header[..8].copy_from_slice(&DSKETCH_MAGIC);
        header[8..12].copy_from_slice(&DSKETCH_VERSION.to_le_bytes());
        OsRng.fill_bytes(&mut header[16..]);
        out.write_all(&header)?;
        Ok(Self {
            out,
            path: path.to_path_buf(),
            key,
            header,
            provenance: SketchProvenance { crs: *crs, bindings: Vec::new() },
            entries: Vec::new(),
            offset: HEADER_LEN,
        })
    }

    fn file_id(&self) -> [u8; FILE_ID_LEN] {
        self.header[16..].try_into().expect("32 bytes")
    }

    /// Append a raw entry body. Sketch entries normally go through the typed appenders, which
    /// also record the entry's [`WeightBinding`].
    pub fn append(&mut self, name: &str, kind: DsketchKind, body: &[u8]) -> Result<(), DsketchError> {
        if name.is_empty()
            || name.len() > DSKETCH_MAX_NAME
            || name == DSKETCH_PROVENANCE_ENTRY
            || self.entries.iter().any(|e| e.name == name)
        {
            return Err(DsketchError::Format("entry name empty, too long, reserved or duplicated"));
        }
        self.append_unchecked(name, kind, body)
    }

    fn append_unchecked(&mut self, name: &str, kind: DsketchKind, body: &[u8]) -> Result<(), DsketchError> {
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

    /// Record the weight commitment logical matrix `name` was built from.
    pub fn bind(&mut self, name: &str, binding: WeightBinding) -> Result<(), DsketchError> {
        if name.is_empty() || name.len() > DSKETCH_MAX_NAME || self.provenance.binding(name).is_some() {
            return Err(DsketchError::Format("binding name empty, too long or duplicated"));
        }
        self.provenance.bindings.push((name.to_string(), binding));
        Ok(())
    }

    fn check_record_binding(&self, seed: &Digest, w_digest: &Digest, k: usize, n: usize, b: &WeightBinding) -> Result<(), DsketchError> {
        if seed != &self.provenance.crs || w_digest != &b.w_digest || k != b.dim_k as usize || n != b.dim_n as usize {
            return Err(DsketchError::Format("record does not match its weight binding or the container CRS"));
        }
        Ok(())
    }

    pub fn append_packed(&mut self, name: &str, rec: &PackedSketchRecord, binding: WeightBinding) -> Result<usize, DsketchError> {
        let base = &rec.layer.base;
        self.check_record_binding(&base.seed, &base.w_digest, base.k, base.n_cols, &binding)?;
        let n = self.append_packed_body(name, rec)?;
        self.bind(name, binding)?;
        Ok(n)
    }

    fn append_packed_body(&mut self, name: &str, rec: &PackedSketchRecord) -> Result<usize, DsketchError> {
        if rec.sketch.is_retired() {
            return Err(DsketchError::Record(BundleError::Retired));
        }
        let body = rec.encode().map_err(DsketchError::Record)?;
        self.append(name, DsketchKind::Packed, &body)?;
        Ok(body.len())
    }

    /// Append one logical matrix layer's multi-slot packed sketch bank. The slot records are
    /// ordinary immutable `Packed` entries; the extra fixed-size state entry carries their
    /// authenticated retirement mask and geometry. Independent slots must be built independently
    /// (fresh probe entropy) but for the same packed layer and public mask.
    pub fn append_packed_sketch_bank(
        &mut self,
        name: &str,
        records: &[PackedSketchRecord],
        binding: WeightBinding,
    ) -> Result<usize, DsketchError> {
        let first = records.first().ok_or(DsketchError::Format("sketch bank requires 1..=64 slots"))?;
        let base = &first.layer.base;
        self.check_record_binding(&base.seed, &base.w_digest, base.k, base.n_cols, &binding)?;
        let mut state = encode_sketch_bank_state(records)?;
        let tag = self.key.bank_tag(&state[..SKETCH_BANK_MASK_AT], &self.file_id(), name, 0);
        state[SKETCH_BANK_TAG_AT..SKETCH_BANK_TAG_END].copy_from_slice(&tag);
        self.append(&sketch_bank_state_name(name), DsketchKind::SketchBankState, &state)?;
        let mut bytes = state.len();
        for (slot, record) in records.iter().enumerate() {
            bytes += self.append_packed_body(&sketch_bank_slot_name(name, slot), record)?;
        }
        self.bind(name, binding)?;
        Ok(bytes)
    }

    /// Refuses a retired sketch, as [`Self::append_packed`] does: a retired entry is zeros on disk.
    pub fn append_direct(&mut self, name: &str, bundle: &SketchBundle, binding: WeightBinding) -> Result<usize, DsketchError> {
        let lp = &bundle.layer;
        self.check_record_binding(&lp.seed, &lp.w_digest, lp.k, lp.n_cols, &binding)?;
        if bundle.sketch.is_retired() {
            return Err(DsketchError::Record(BundleError::Retired));
        }
        let body = bundle.encode();
        self.append(name, DsketchKind::Direct, &body)?;
        self.bind(name, binding)?;
        Ok(body.len())
    }

    /// Append a `BSGS-Epoch-StreamReinsPIRe` record (single public mask `A_pub` + 3-probe
    /// shift-equivariant row-0 sketch storing only `c_0`). Refuses retired sketches.
    pub fn append_bsgs_subring(
        &mut self,
        name: &str,
        rec: &BsgsSketchRecord,
        binding: WeightBinding,
    ) -> Result<usize, DsketchError> {
        let lp = &rec.layer;
        self.check_record_binding(&lp.seed, &lp.w_digest, lp.k, lp.n_cols, &binding)?;
        if rec.sketch.is_retired() {
            return Err(DsketchError::Record(BundleError::Retired));
        }
        let body = rec.encode().map_err(DsketchError::Record)?;
        self.append(name, DsketchKind::BsgsSubring, &body)?;
        self.bind(name, binding)?;
        Ok(body.len())
    }

    /// Write provenance, index and the keyed footer MAC, sync, and atomically replace `path`.
    /// Returns the file size.
    pub fn finish(mut self) -> Result<u64, DsketchError> {
        let provenance = self.provenance.encode();
        self.append_unchecked(DSKETCH_PROVENANCE_ENTRY, DsketchKind::Provenance, &provenance)?;
        let index = encode_index(&self.entries);
        let mut footer_prefix = [0u8; 24];
        footer_prefix[..8].copy_from_slice(&self.offset.to_le_bytes());
        footer_prefix[8..16].copy_from_slice(&(index.len() as u64).to_le_bytes());
        footer_prefix[16..20].copy_from_slice(&(self.entries.len() as u32).to_le_bytes());
        let mac = self.key.container_mac(&self.header, &footer_prefix, &index);
        self.out.write_all(&index)?;
        self.out.write_all(&footer_prefix)?;
        self.out.write_all(&mac)?;
        self.out.write_all(&DSKETCH_MAGIC)?;
        let tmp = self.out.into_inner().map_err(|e| e.into_error())?;
        tmp.as_file().sync_all()?;
        tmp.persist(&self.path).map_err(|e| e.error)?;
        Ok(self.offset + index.len() as u64 + FOOTER_LEN)
    }
}

/// Reads and authenticates the footer, index and provenance on open; entries are read one at a time.
pub struct DsketchReader {
    file: File,
    file_id: [u8; FILE_ID_LEN],
    entries: Vec<DsketchEntry>,
    provenance: SketchProvenance,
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
    /// Open `path` and verify its container MAC under `key` before parsing the index. A file
    /// built under another key, a version-1 (unkeyed) file, or any edit outside a bank's
    /// separately tagged retirement state is refused.
    pub fn open(path: &Path, key: &SketchMacKey) -> Result<Self, DsketchError> {
        let mut file = File::open(path)?;
        let size = file.metadata()?.len();
        if size < HEADER_LEN + FOOTER_LEN {
            return Err(DsketchError::Format("file too short"));
        }
        let mut header = [0u8; HEADER_LEN as usize];
        file.read_exact(&mut header)?;
        if header[..8] != DSKETCH_MAGIC || header[8..12] != DSKETCH_VERSION.to_le_bytes() || header[12..16] != [0; 4] {
            return Err(DsketchError::Format("bad magic or version"));
        }
        let mut footer = [0u8; FOOTER_LEN as usize];
        file.seek(SeekFrom::Start(size - FOOTER_LEN))?;
        file.read_exact(&mut footer)?;
        let word = |o: usize| u64::from_le_bytes(footer[o..o + 8].try_into().expect("8 bytes"));
        let (index_offset, index_len) = (word(0), word(8));
        let count = u32::from_le_bytes(footer[16..20].try_into().expect("4 bytes"));
        if footer[FOOTER_LEN as usize - 8..] != DSKETCH_MAGIC
            || footer[20..24] != [0; 4]
            || count > DSKETCH_MAX_ENTRIES
            || index_offset < HEADER_LEN
            || index_offset.checked_add(index_len) != Some(size - FOOTER_LEN)
        {
            return Err(DsketchError::Format("bad footer"));
        }
        let mut index = vec![0u8; index_len as usize];
        file.seek(SeekFrom::Start(index_offset))?;
        file.read_exact(&mut index)?;
        let mac = key.container_mac(&header, &footer[..24], &index);
        if !constant_time_eq(&mac, &footer[24..56]) {
            return Err(DsketchError::Unauthenticated);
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
        let file_id = header[16..].try_into().expect("32 bytes");
        let mut reader = Self {
            file,
            file_id,
            entries,
            provenance: SketchProvenance { crs: [0; 32], bindings: Vec::new() },
        };
        let body = reader.read_kind(DSKETCH_PROVENANCE_ENTRY, DsketchKind::Provenance)?;
        reader.provenance = SketchProvenance::decode(&body)?;
        Ok(reader)
    }

    pub fn entries(&self) -> &[DsketchEntry] {
        &self.entries
    }

    pub fn entry(&self, name: &str) -> Option<&DsketchEntry> {
        self.entries.iter().find(|e| e.name == name)
    }

    /// The authenticated CRS seed and weight bindings this container was built under.
    pub fn provenance(&self) -> &SketchProvenance {
        &self.provenance
    }

    fn file_id(&self) -> &[u8; FILE_ID_LEN] {
        &self.file_id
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

    /// Check a decoded record against the container CRS and its logical matrix's binding.
    fn check_bound(&self, name: &str, seed: &Digest, w_digest: &Digest, k: usize, n: usize) -> Result<(), DsketchError> {
        let logical = logical_entry_name(name);
        let b = self
            .provenance
            .binding(logical)
            .ok_or_else(|| DsketchError::Mismatch(format!("entry {name:?} has no weight binding")))?;
        if seed != &self.provenance.crs {
            return Err(DsketchError::Mismatch(format!("entry {name:?} was built under another CRS seed")));
        }
        if w_digest != &b.w_digest || k != b.dim_k as usize || n != b.dim_n as usize {
            return Err(DsketchError::Mismatch(format!("entry {name:?} disagrees with its weight binding")));
        }
        Ok(())
    }

    pub fn load_packed(&mut self, name: &str) -> Result<PackedSketchRecord, DsketchError> {
        let body = Zeroizing::new(self.read_kind(name, DsketchKind::Packed)?);
        let record = PackedSketchRecord::decode(&body).map_err(DsketchError::Record)?;
        if record.sketch.is_retired() {
            return Err(DsketchError::Retired(name.to_string()));
        }
        let base = &record.layer.base;
        self.check_bound(name, &base.seed, &base.w_digest, base.k, base.n_cols)?;
        Ok(record)
    }

    /// Persist retirement on the very same file whose authenticated index
    /// supplied the projection. The buyer holds its cache lease throughout.
    pub(crate) fn retire_packed(&self, path: &Path, name: &str) -> Result<(), DsketchError> {
        let e = self.entry(name).ok_or_else(|| DsketchError::Missing(name.to_string()))?;
        if e.kind != DsketchKind::Packed {
            return Err(DsketchError::Kind { name: name.to_string(), found: e.kind, want: DsketchKind::Packed });
        }
        let target = OpenOptions::new().write(true).open(path)?;
        let original = self.file.metadata()?;
        let current = target.metadata()?;
        if (original.dev(), original.ino()) != (current.dev(), current.ino()) {
            return Err(DsketchError::Mismatch("registered packed cache was replaced".into()));
        }
        zero_range(&target, e.offset, e.len)?;
        target.sync_all()?;
        Ok(())
    }

    pub fn load_direct(&mut self, name: &str) -> Result<SketchBundle, DsketchError> {
        let bundle =
            SketchBundle::decode(&self.read_kind(name, DsketchKind::Direct)?).map_err(DsketchError::Record)?;
        if bundle.sketch.is_retired() {
            return Err(DsketchError::Retired(name.to_string()));
        }
        let lp = &bundle.layer;
        self.check_bound(name, &lp.seed, &lp.w_digest, lp.k, lp.n_cols)?;
        Ok(bundle)
    }

    pub fn load_bsgs_subring(&mut self, name: &str) -> Result<BsgsSketchRecord, DsketchError> {
        let record =
            BsgsSketchRecord::decode(&self.read_kind(name, DsketchKind::BsgsSubring)?).map_err(DsketchError::Record)?;
        if record.sketch.is_retired() {
            return Err(DsketchError::Retired(name.to_string()));
        }
        let lp = &record.layer;
        self.check_bound(name, &lp.seed, &lp.w_digest, lp.k, lp.n_cols)?;
        Ok(record)
    }
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).fold(0u8, |acc, (x, y)| acc | (x ^ y)) == 0
}

fn zero_range(f: &File, offset: u64, len: u64) -> Result<(), DsketchError> {
    let zeros = vec![0u8; 1 << 16];
    let mut done = 0u64;
    while done < len {
        let n = (len - done).min(zeros.len() as u64) as usize;
        f.write_all_at(&zeros[..n], offset + done)?;
        done += n as u64;
    }
    Ok(())
}

/// Zero entry `name`'s body in place and sync, so a retired sketch can never be reloaded.
pub fn retire_entry(path: &Path, key: &SketchMacKey, name: &str) -> Result<(), DsketchError> {
    let e = DsketchReader::open(path, key)?
        .entry(name)
        .cloned()
        .ok_or_else(|| DsketchError::Missing(name.to_string()))?;
    if matches!(e.kind, DsketchKind::Provenance | DsketchKind::SketchBankState) {
        return Err(DsketchError::Format("only sketch entries retire"));
    }
    let f = OpenOptions::new().write(true).open(path)?;
    zero_range(&f, e.offset, e.len)?;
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
const SKETCH_BANK_MAGIC: [u8; 8] = *b"DRGSBK02";
const SKETCH_BANK_VERSION: u32 = 2;
/// `magic 8 | version 4 | slots 4 | layer 8 | packed_rows 4 | block_cols 4 | k 4 | n_cols 4 |
/// probes 4 | reserved 4 || mask 8 | tag 32`.
const SKETCH_BANK_STATE_LEN: usize = 88;
const SKETCH_BANK_MASK_AT: usize = 48;
const SKETCH_BANK_TAG_AT: usize = SKETCH_BANK_MASK_AT + 8;
const SKETCH_BANK_TAG_END: usize = SKETCH_BANK_TAG_AT + 32;
const SKETCH_BANK_MUTABLE_LEN: usize = SKETCH_BANK_TAG_END - SKETCH_BANK_MASK_AT;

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
    out[16..24].copy_from_slice(&first.layer.base.layer.to_le_bytes());
    out[24..28].copy_from_slice(&(first.layer.packed_rows as u32).to_le_bytes());
    out[28..32].copy_from_slice(&(first.layer.block_cols as u32).to_le_bytes());
    out[32..36].copy_from_slice(&(first.layer.base.k as u32).to_le_bytes());
    out[36..40].copy_from_slice(&(first.layer.base.n_cols as u32).to_le_bytes());
    out[40..44].copy_from_slice(&(first.sketch.probes() as u32).to_le_bytes());
    // 48..56 is the retirement mask (initially zero), 56..88 its keyed tag.
    Ok(out)
}

/// The immutable head and slot count of a bank state; the mask and tag are checked separately.
fn decode_sketch_bank_state(body: &[u8]) -> Result<usize, DsketchError> {
    if body.len() != SKETCH_BANK_STATE_LEN
        || body[..8] != SKETCH_BANK_MAGIC
        || body[8..12] != SKETCH_BANK_VERSION.to_le_bytes()
        || body[44..SKETCH_BANK_MASK_AT].iter().any(|&b| b != 0)
    {
        return Err(DsketchError::Format("bad or unauthenticated (pre-v2) sketch bank state"));
    }
    let slots = u32::from_le_bytes(body[12..16].try_into().expect("4 bytes")) as usize;
    if slots == 0 || slots > SKETCH_BANK_MAX_SLOTS {
        return Err(DsketchError::Format("bad sketch bank slot count"));
    }
    Ok(slots)
}

fn all_slots_mask(slots: usize) -> u64 {
    if slots >= 64 {
        u64::MAX
    } else {
        (1u64 << slots) - 1
    }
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
    /// Fail-closed exhaustion: every probe slot is retired (or the retirement state failed its
    /// tag) and no two-time probe use is possible.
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
/// still loads one layer probe record at a time. The `<name>.bank` entry carries the only mutable
/// bytes: the per-slot `retired` mask and a keyed tag over the bank geometry, this file's random
/// identity, the entry name and the mask. Retirement writes `mask || tag` in one positioned write
/// followed by `sync_data`, then zeroes the burned slot's body, so even a replayed older state
/// cannot re-arm a burned probe. Any tag mismatch makes every slot retired.
pub struct SketchBank {
    path: PathBuf,
    key: SketchMacKey,
    file_id: [u8; FILE_ID_LEN],
    entry_name: String,
    state_entry: DsketchEntry,
    state_head: [u8; SKETCH_BANK_MASK_AT],
    slots_per_layer: usize,
    retired_mask: u64,
    tag_failed: bool,
    active_slot: Option<usize>,
    /// The live slot's decoded record, reloaded only when the slot changes.
    cached: Option<(usize, PackedSketchRecord)>,
}

impl SketchBank {
    /// Open logical matrix layer `name`'s bank. Opening succeeds even when exhausted; verification
    /// is the operation that fails closed with [`SketchBankError::SketchBankExhausted`].
    pub fn open(path: &Path, key: &SketchMacKey, name: &str) -> Result<Self, DsketchError> {
        let key = key.clone();
        let mut reader = DsketchReader::open(path, &key)?;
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
        if reader.provenance().binding(name).is_none() {
            return Err(DsketchError::Mismatch(format!("sketch bank {name:?} has no weight binding")));
        }
        let body = reader.read_kind(&state_name, DsketchKind::SketchBankState)?;
        let slots_per_layer = decode_sketch_bank_state(&body)?;
        for slot in 0..slots_per_layer {
            let slot_name = sketch_bank_slot_name(name, slot);
            let entry = reader.entry(&slot_name).ok_or_else(|| DsketchError::Missing(slot_name.clone()))?;
            if entry.kind != DsketchKind::Packed {
                return Err(DsketchError::Kind { name: slot_name, found: entry.kind, want: DsketchKind::Packed });
            }
        }
        let state_head: [u8; SKETCH_BANK_MASK_AT] = body[..SKETCH_BANK_MASK_AT].try_into().expect("48 bytes");
        let mut bank = Self {
            path: path.to_path_buf(),
            key,
            file_id: *reader.file_id(),
            entry_name: name.to_string(),
            state_entry,
            state_head,
            slots_per_layer,
            retired_mask: 0,
            tag_failed: false,
            active_slot: None,
            cached: None,
        };
        let mutable: [u8; SKETCH_BANK_MUTABLE_LEN] =
            body[SKETCH_BANK_MASK_AT..SKETCH_BANK_TAG_END].try_into().expect("40 bytes");
        let mask = bank.authenticated_mask(&mutable);
        bank.set_mask(mask);
        Ok(bank)
    }

    /// The mask the on-disk `mask || tag` authenticates, or every slot when the tag fails or the
    /// mask names a slot past the bank.
    fn authenticated_mask(&mut self, mutable: &[u8; SKETCH_BANK_MUTABLE_LEN]) -> u64 {
        let mask = u64::from_le_bytes(mutable[..8].try_into().expect("8 bytes"));
        let tag = self.key.bank_tag(&self.state_head, &self.file_id, &self.entry_name, mask);
        if !constant_time_eq(&tag, &mutable[8..]) || mask & !all_slots_mask(self.slots_per_layer) != 0 {
            self.tag_failed = true;
            return all_slots_mask(self.slots_per_layer);
        }
        mask
    }

    fn set_mask(&mut self, mask: u64) {
        self.retired_mask = mask;
        self.active_slot = first_live_slot(mask, self.slots_per_layer);
        if self.cached.as_ref().is_some_and(|(slot, _)| Some(*slot) != self.active_slot) {
            self.cached = None;
        }
    }

    /// Fold in retirements another process persisted since open (and fail closed on a tag that
    /// no longer verifies). Reads only the 40-byte `mask || tag`.
    fn refresh_mask(&mut self) -> Result<(), DsketchError> {
        let file = File::open(&self.path)?;
        let mut mutable = [0u8; SKETCH_BANK_MUTABLE_LEN];
        file.read_exact_at(&mut mutable, self.state_entry.offset + SKETCH_BANK_MASK_AT as u64)?;
        let disk = self.authenticated_mask(&mutable);
        self.set_mask(self.retired_mask | disk);
        Ok(())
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

    /// `true` when the on-disk retirement state failed its keyed tag, which retires every slot.
    pub fn tamper_detected(&self) -> bool {
        self.tag_failed
    }

    /// The logical matrix name this bank serves.
    pub fn entry_name(&self) -> &str {
        &self.entry_name
    }

    /// Load the active slot's record (authenticated, CRS- and weight-bound), for the caller to
    /// compare its public layer and mask with the worker's before querying.
    pub fn active_record(&self) -> Result<PackedSketchRecord, SketchBankError> {
        let slot = self.active_slot.ok_or_else(|| self.exhausted())?;
        Ok(self.load_slot(slot)?)
    }

    fn exhausted(&self) -> SketchBankError {
        SketchBankError::SketchBankExhausted { entry: self.entry_name.clone(), slots: self.slots_per_layer }
    }

    fn load_slot(&self, slot: usize) -> Result<PackedSketchRecord, DsketchError> {
        let mut reader = DsketchReader::open(&self.path, &self.key)?;
        if reader.file_id() != &self.file_id {
            return Err(DsketchError::Mismatch("sketch bank file was replaced while open".into()));
        }
        reader.load_packed(&sketch_bank_slot_name(&self.entry_name, slot))
    }

    /// Persist `slot`'s retirement: re-read and re-authenticate the on-disk `mask || tag` (a tag
    /// failure there retires every slot), OR in `slot`, write `mask || tag` with one positioned
    /// write and `sync_data`, then zero the slot's body and sync again. Only after the durable
    /// state write does the in-memory bank advance to the next fresh slot.
    fn retire_slot(&mut self, slot: usize) -> Result<(), DsketchError> {
        if slot >= self.slots_per_layer {
            return Err(DsketchError::Format("sketch bank slot out of range"));
        }
        let file = OpenOptions::new().read(true).write(true).open(&self.path)?;
        let mut header = [0u8; HEADER_LEN as usize];
        file.read_exact_at(&mut header, 0)?;
        if header[16..] != self.file_id {
            return Err(DsketchError::Mismatch("sketch bank file was replaced while open".into()));
        }
        let state_at = self.state_entry.offset + SKETCH_BANK_MASK_AT as u64;
        let mut mutable = [0u8; SKETCH_BANK_MUTABLE_LEN];
        file.read_exact_at(&mut mutable, state_at)?;
        let disk_mask = self.authenticated_mask(&mutable);
        let new_mask = disk_mask | self.retired_mask | (1u64 << slot);
        let mut out = [0u8; SKETCH_BANK_MUTABLE_LEN];
        out[..8].copy_from_slice(&new_mask.to_le_bytes());
        out[8..].copy_from_slice(&self.key.bank_tag(&self.state_head, &self.file_id, &self.entry_name, new_mask));
        if out != mutable {
            file.write_all_at(&out, state_at)?;
            file.sync_data()?;
        }
        self.set_mask(new_mask);
        let slot_name = sketch_bank_slot_name(&self.entry_name, slot);
        let reader = DsketchReader::open(&self.path, &self.key)?;
        let e = reader.entry(&slot_name).ok_or_else(|| DsketchError::Missing(slot_name.clone()))?;
        zero_range(&file, e.offset, e.len)?;
        file.sync_data()?;
        Ok(())
    }

    /// Verify and decrypt one packed worker reply through the first live probe slot. On an
    /// algebraic mismatch the slot has already retired itself in the sketch object; this method
    /// persists that retirement before returning the exported public dispute bundle. The consumed
    /// query cannot be retried (by design of `PackedStreamPending`), but the next query uses the
    /// next fresh slot without any weight rebuild. A slot whose body was already zeroed (a
    /// retirement that crashed before its state write) is retired durably and skipped.
    pub fn verify_and_decrypt_packed(
        &mut self,
        session: &StreamSession,
        pending: PackedStreamPending,
        query: &PackedStreamBatchQuery,
        ksk: &KskUpload,
        resp: &PackedStreamResponse,
        receipt: &WorkerStreamReceipt,
    ) -> Result<(Vec<i64>, SketchVerifiedOutput), SketchBankError> {
        self.refresh_mask()?;
        let slot = loop {
            let slot = self.active_slot.ok_or_else(|| self.exhausted())?;
            if self.cached.as_ref().is_some_and(|(s, _)| *s == slot) {
                break slot;
            }
            match self.load_slot(slot) {
                Ok(record) => {
                    self.cached = Some((slot, record));
                    break slot;
                }
                Err(DsketchError::Retired(_)) => self.retire_slot(slot)?,
                Err(e) => return Err(e.into()),
            }
        };
        let (_, record) = self.cached.as_ref().expect("loaded above");
        let verified = sketch_verify_packed(session, pending, &record.layer, resp, &record.mask, &record.sketch);
        let burned = record.sketch.is_retired();
        match verified {
            Ok(out) => Ok(out),
            Err(reject) if burned => {
                self.cached = None;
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

/// Enumerate exactly the fused projection names and zero-based canonical manifest indices (`0..m`)
/// registered by `bonsai-infer --packed-gpu`, without loading any tensor bodies.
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
    let mut next_layer = 0u64;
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

/// One GGUF tensor (or `+`-fusion) read as the integer matrix the sketch is built from, plus its
/// court commitment: the `Dispute58` `W` root of its transcoded `PTQ1_0` tiles (column roots of a
/// fusion's parts concatenated, as `IntWeight::hstack` concatenates their columns), or `None`
/// when any part is not `PTQ1_0` or does not transcode.
struct GgufMatrix {
    iw: IntWeight,
    w_mat_root: Option<[u8; 32]>,
}

/// Read one real tensor or a `+`-joined same-input fusion into the exact integer matrix registered
/// by `BonsaiFusedProj::fuse` followed by `ColMaxNorm7` quantization.
fn read_gguf_int_weight<R: Read + Seek>(
    header: &GgufHeader,
    r: &mut R,
    name: &str,
    max_tensor_bytes: &mut usize,
) -> Result<GgufMatrix, DsketchError> {
    read_gguf_matrix(header, r, name, max_tensor_bytes, None)
}

fn read_gguf_matrix<R: Read + Seek>(
    header: &GgufHeader,
    r: &mut R,
    name: &str,
    max_tensor_bytes: &mut usize,
    mut raw_ptq1: Option<&mut Vec<u8>>,
) -> Result<GgufMatrix, DsketchError> {
    let mut parts = Vec::new();
    let mut part_type = None;
    let mut col_roots: Option<Vec<[u8; 32]>> = Some(Vec::new());
    for part_name in name.split('+') {
        let tensor = header
            .find_tensor(part_name)
            .ok_or_else(|| DsketchError::Missing(part_name.to_string()))?;
        if part_type.is_some_and(|ty| ty != tensor.ggml_type) {
            return Err(DsketchError::Format("fused tensor parts use different GGUF types"));
        }
        part_type = Some(tensor.ggml_type);
        let iw = match tensor.ggml_type {
            GGML_TYPE_PTQ1_0 => {
                let (k, n, raw) = header.read_ptq1_bytes(r, part_name)?;
                *max_tensor_bytes = (*max_tensor_bytes).max(raw.len());
                if let Some(bytes) = raw_ptq1.as_mut() {
                    bytes.extend_from_slice(&raw);
                }
                let (iw, part_roots) = ptq1_with_column_roots(&raw, k, n, part_name)?;
                col_roots = col_roots.zip(part_roots).map(|(mut all, part)| {
                    all.extend(part);
                    all
                });
                iw
            }
            GGML_TYPE_Q4_0 => {
                let (k, n, raw) = header.read_q4_0_bytes(r, part_name)?;
                *max_tensor_bytes = (*max_tensor_bytes).max(raw.len());
                col_roots = None;
                quantize_q4_0_columns(&raw, k, n, ScaleQuantMode::ColMaxNorm7)?.to_int_weight(part_name)?
            }
            _ => return Err(DsketchError::Format("tensor is neither PTQ1_0 nor Q4_0")),
        };
        if parts.first().is_some_and(|first: &IntWeight| first.k != iw.k) {
            return Err(DsketchError::Format("fused tensor parts have different input widths"));
        }
        parts.push(iw);
    }
    let iw = if parts.len() == 1 {
        parts.pop().expect("one part")
    } else {
        let refs: Vec<&IntWeight> = parts.iter().collect();
        IntWeight::hstack(name, &refs)
    };
    let w_mat_root = col_roots
        .filter(|roots| roots.len() == iw.n)
        .map(|roots| w_matrix_root(&roots));
    Ok(GgufMatrix { iw, w_mat_root })
}

/// The [`WeightBinding`] of matrix `matrix_idx` read from a GGUF.
fn gguf_binding(matrix_idx: usize, m: &GgufMatrix) -> WeightBinding {
    WeightBinding {
        matrix_idx: matrix_idx as u32,
        dim_k: m.iw.k as u32,
        dim_n: m.iw.n as u32,
        w_digest: weight_digest_i8(&m.iw.w, m.iw.k, m.iw.n),
        w_mat_root: m.w_mat_root,
        manifest_path: Vec::new(),
    }
}

/// Verify a packed record against the actual GGUF-derived integer weight and the public layer
/// geometry `bonsai-infer` would register. Decoding has already checked the mask digest and the
/// sketch geometry; a record assembled any other way is re-checked here for a zero or non-canonical
/// mask and a sketch that leaves a row unchecked. The mask and the probe images are not recomputed
/// from the weight (that is the build this cache replaces); their origin is the container's keyed
/// MAC under this client's [`SketchMacKey`].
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

/// Verify a `BSGS-Epoch-StreamReinsPIRe` record against an integer weight matrix and expected
/// `(config, crs, layer)`: non-degenerate single mask + 3-probe shift-equivariant row-0 sketch,
/// matching weight digest and exact coherent MGF layer parameters.
pub fn validate_bsgs_record(
    rec: &BsgsSketchRecord,
    config: &BsgsSubringConfig,
    crs: &Digest,
    layer: u64,
    iw: &IntWeight,
) -> Result<(), DsketchError> {
    if rec.is_degenerate() {
        return Err(DsketchError::Mismatch(format!(
            "entry {:?} has a zero BSGS mask or a degenerate 3-probe shift-equivariant sketch",
            iw.name
        )));
    }
    let expected_digest = weight_digest_i8(&iw.w, iw.k, iw.n);
    if rec.layer.w_digest != expected_digest {
        return Err(DsketchError::Mismatch(format!("entry {:?} weight digest mismatch", iw.name)));
    }
    let expected = BsgsSubringLayerParams::derive(config, crs, layer, iw, rec.layer.mask_digest)
        .map_err(DsketchError::Stream)?;
    if rec.layer != expected {
        return Err(DsketchError::Mismatch(format!(
            "entry {:?} BSGS subring layer parameters mismatch",
            iw.name
        )));
    }
    Ok(())
}

/// Validate every requested cache entry against `gguf`, one tensor and one record at a time: the
/// container MAC under `key`, the CRS seed, each record's layer geometry and weight digest, and
/// each matrix's recorded court commitment recomputed from the GGUF. Extra entries (for example an
/// MTP head unused by this run) are allowed.
pub fn validate_dsketch_from_gguf(
    gguf: &Path,
    cache: &Path,
    key: &SketchMacKey,
    spec: &DsketchBuildSpec,
) -> Result<usize, DsketchError> {
    let mut reader = DsketchReader::open(cache, key)?;
    reader.provenance().require_crs(&spec.crs)?;
    let mut f = BufReader::new(File::open(gguf)?);
    let header = GgufHeader::read(&mut f)?;
    let mut max_tensor_bytes = 0usize;
    for (idx, (name, layer)) in spec.tensors.iter().enumerate() {
        let m = read_gguf_int_weight(&header, &mut f, name, &mut max_tensor_bytes)?;
        if reader.provenance().binding(name) != Some(&gguf_binding(idx, &m)) {
            return Err(DsketchError::Mismatch(format!("entry {name:?} weight binding differs from the GGUF")));
        }
        let rec = reader.load_packed(name)?;
        validate_packed_record(&rec, &spec.params, &spec.crs, *layer, &m.iw, spec.packed_rows)?;
    }
    Ok(spec.tensors.len())
}

/// Build direct `matrix.N` entries for the binary/HTTP `query` client, each bound to matrix `N`'s
/// `Dispute58` `W` root over its `.ptq1` tiles.
pub fn build_direct_dsketch_from_ptq1(
    out: &Path,
    key: &SketchMacKey,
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
    let mut writer = DsketchWriter::create(out, key, crs)?;
    let mut report = DsketchBuildReport::default();
    for (i, worker) in workers.iter().enumerate() {
        let t0 = Instant::now();
        let name = direct_dsketch_entry_name(i as u32);
        let server = StreamReinsPireServer::setup(params, crs, i as u64, worker, max_rows)?;
        let (w_mat_root, _) =
            w_matrix_root_from_ptq1_tiles(worker.weight_tiles(), worker.k_cols as usize, worker.n_cols as usize)?;
        let binding = WeightBinding {
            matrix_idx: i as u32,
            dim_k: worker.k_cols,
            dim_n: worker.n_cols,
            w_digest: server.layer.public.w_digest,
            w_mat_root: Some(w_mat_root),
            manifest_path: Vec::new(),
        };
        let bundle = SketchBundle::new(server.layer.public, server.build_direct_sketch()?);
        let bytes = writer.append_direct(&name, &bundle, binding)?;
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

/// Stream `gguf` one tensor at a time into a fresh `DRGSKT04` at `out`, MACed under `key`. Only
/// `PTQ1_0` and `Q4_0` tensors (`ColMaxNorm7` integer weights) are accepted. Tensor `i` of the
/// spec is matrix `i` of the recorded weight commitment.
pub fn build_dsketch_from_gguf(
    gguf: &Path,
    out: &Path,
    key: &SketchMacKey,
    spec: &DsketchBuildSpec,
    entropy: &SeedSource,
) -> Result<DsketchBuildReport, DsketchError> {
    build_dsketch_local(gguf, out, key, spec, entropy, None, false, None)
}

/// Hardware-assisted variant. The device must be trusted with buyer-only
/// verification material. It is never the outsourced worker connection.
#[allow(clippy::too_many_arguments)]
pub fn build_dsketch_local(
    gguf: &Path,
    out: &Path,
    key: &SketchMacKey,
    spec: &DsketchBuildSpec,
    entropy: &SeedSource,
    device: Option<&mut dyn dark_pouw::stream_reinspire::LocalR1Adjoint>,
    audit: bool,
    private_memos: Option<&Path>,
) -> Result<DsketchBuildReport, DsketchError> {
    let mut f = BufReader::new(File::open(gguf)?);
    let header = GgufHeader::read(&mut f)?;
    build_from_matrices(out, key, spec, entropy, device, audit, private_memos, |idx| {
        let mut largest = 0;
        let mut raw = Vec::new();
        let m = read_gguf_matrix(
            &header, &mut f, &spec.tensors[idx].0, &mut largest,
            private_memos.map(|_| &mut raw),
        )?;
        Ok((m, std::borrow::Cow::Owned(raw), largest))
    })
}

/// Build from the already pinned trunk. The layer number is the canonical
/// model index, even for a single-layer audit. Never reopen the input path.
#[allow(clippy::too_many_arguments)]
pub fn build_dsketch_from_loaded(
    model: &crate::bonsai_engine::BonsaiGgufModel,
    out: &Path,
    key: &SketchMacKey,
    spec: &DsketchBuildSpec,
    entropy: &SeedSource,
    device: Option<&mut dyn dark_pouw::stream_reinspire::LocalR1Adjoint>,
    audit: bool,
    private_memos: Option<&Path>,
) -> Result<DsketchBuildReport, DsketchError> {
    let weights = model.trunk_only_weights();
    build_from_matrices(out, key, spec, entropy, device, audit, private_memos, |idx| {
        let (name, layer) = &spec.tensors[idx];
        let index = usize::try_from(*layer).map_err(|_| DsketchError::Format("invalid trunk index"))?;
        let w = weights.get(index).ok_or(DsketchError::Format("missing trunk projection"))?;
        if name != &w.name || !matches!(w.quant, crate::bonsai_engine::BonsaiWeightQuant::Ptq1_0) {
            return Err(DsketchError::Format("expected canonical PTQ1 trunk projection"));
        }
        let (iw, roots) = ptq1_with_column_roots(&w.raw_blocks, w.k, w.n, name)?;
        let w_mat_root = roots.map(|columns| w_matrix_root(&columns));
        Ok((GgufMatrix { iw, w_mat_root }, std::borrow::Cow::Borrowed(w.raw_blocks.as_slice()), w.raw_blocks.len()))
    })
}

#[allow(clippy::too_many_arguments)]
fn build_from_matrices<'a>(
    out: &Path,
    key: &SketchMacKey,
    spec: &DsketchBuildSpec,
    entropy: &SeedSource,
    mut device: Option<&mut dyn dark_pouw::stream_reinspire::LocalR1Adjoint>,
    audit: bool,
    private_memos: Option<&Path>,
    mut source: impl FnMut(usize) -> Result<(GgufMatrix, std::borrow::Cow<'a, [u8]>, usize), DsketchError> + Send,
) -> Result<DsketchBuildReport, DsketchError> {
    let mut writer = DsketchWriter::create(out, key, &spec.crs)?;
    let mut report = DsketchBuildReport::default();
    let accelerated = device.is_some();
    if accelerated && spec.tensors.is_empty() {
        return Err(DsketchError::Format("cannot audit an empty accelerated plan"));
    }
    let mut need_canary = accelerated;
    let mut load = |idx: usize| -> Result<_, DsketchError> {
        let start = Instant::now();
        let (m, raw, largest) = source(idx)?;
        Ok((m, raw, largest, start.elapsed()))
    };
    let mut consume = |idx: usize,
                       (m, raw, largest, read_time): (GgufMatrix, std::borrow::Cow<'a, [u8]>, usize, std::time::Duration)|
     -> Result<(), DsketchError> {
        let t0 = Instant::now();
        let (name, layer) = &spec.tensors[idx];
        report.max_tensor_bytes = report.max_tensor_bytes.max(largest);
        let iw = &m.iw;
        // Prefer a single-block matrix. A plan of only wide matrices
        // must still check at least one whole record before publication.
        let canary = need_canary && (iw.n <= spec.params.n || idx + 1 == spec.tensors.len());
        need_canary &= !canary;
        let bc = default_packed_block_cols(spec.params.n, iw.k, spec.packed_rows)
            .ok_or(DsketchError::Stream(StreamError::Shape))?;
        let (srv, mask, sketch) = PackedStreamServerLayer::setup_with_local_adjoint(
            &spec.params,
            &spec.crs,
            *layer,
            iw,
            spec.packed_rows,
            bc,
            entropy,
            dark_pouw::stream_reinspire::STREAM_SKETCH_TAU,
            match device {
                Some(ref mut d) => Some(&mut **d),
                None => None,
            },
            audit || canary,
        )
        .map_err(DsketchError::Stream)?;
        let (k, n_cols) = (iw.k, iw.n);
        // Setup has already computed the canonical digest of this exact immutable matrix.
        let binding = WeightBinding {
            matrix_idx: idx as u32,
            dim_k: k as u32,
            dim_n: n_cols as u32,
            w_digest: srv.public.base.w_digest,
            w_mat_root: m.w_mat_root,
            manifest_path: Vec::new(),
        };
        let rec = PackedSketchRecord::new(srv.public, mask, sketch).map_err(DsketchError::Record)?;
        let bytes = writer.append_packed(name, &rec, binding)?;
        if let Some(dir) = private_memos.filter(|_| !raw.is_empty()) {
            use crate::dpw_packed_gpu::registration::{registration_tag, remember};
            let digest = &writer.entries.last().expect("appended above").digest;
            let index = u32::try_from(*layer).map_err(|_| DsketchError::Format("layer beyond manifest"))?;
            let tag = registration_tag(key, digest, index, k, n_cols, name, &raw);
            remember(dir, index, tag, &iw.col_scale);
        }
        report.entries.push((
            name.clone(),
            k,
            n_cols,
            bytes,
            (read_time + t0.elapsed()).as_secs_f64() * 1e3,
        ));
        Ok(())
    };
    if accelerated {
        // Overlap decoding and court-root generation with the previous
        // device contraction. Rendezvous bounds the reader to one ahead.
        std::thread::scope(|scope| -> Result<(), DsketchError> {
            let (tx, rx) = std::sync::mpsc::sync_channel(0);
            let count = spec.tensors.len();
            scope.spawn(move || {
                for i in 0..count {
                    if tx.send(load(i)).is_err() {
                        break;
                    }
                }
            });
            for i in 0..count {
                let m = rx
                    .recv()
                    .map_err(|_| DsketchError::Format("preparation reader stopped"))??;
                consume(i, m)?;
            }
            Ok(())
        })?;
    } else {
        for i in 0..spec.tensors.len() {
            consume(i, load(i)?)?;
        }
    }
    report.file_bytes = writer.finish()?;
    Ok(report)
}

/// Stream `gguf` into a fresh `DRGSKT04` of [`SketchBank`]s: `slots` independent single-use probe
/// slots per tensor (`1..=64`), all for the tensor's one packed layer and public mask, MACed under
/// `key` and bound like [`build_dsketch_from_gguf`]. Slot 0 comes from the fused streaming setup;
/// every further slot draws fresh probes through the bounded-RAM streaming adjoint.
pub fn build_dsketch_bank_from_gguf(
    gguf: &Path,
    out: &Path,
    key: &SketchMacKey,
    spec: &DsketchBuildSpec,
    slots: usize,
    entropy: &SeedSource,
) -> Result<DsketchBuildReport, DsketchError> {
    if slots == 0 || slots > SKETCH_BANK_MAX_SLOTS {
        return Err(DsketchError::Format("sketch bank requires 1..=64 slots"));
    }
    let mut f = BufReader::new(File::open(gguf)?);
    let header = GgufHeader::read(&mut f)?;
    let mut writer = DsketchWriter::create(out, key, &spec.crs)?;
    let mut report = DsketchBuildReport::default();
    for (idx, (name, layer)) in spec.tensors.iter().enumerate() {
        let t0 = Instant::now();
        let m = read_gguf_int_weight(&header, &mut f, name, &mut report.max_tensor_bytes)?;
        let binding = gguf_binding(idx, &m);
        let iw = m.iw;
        let bc = default_packed_block_cols(spec.params.n, iw.k, spec.packed_rows)
            .ok_or(DsketchError::Stream(StreamError::Shape))?;
        let (srv, mask, first) = PackedStreamServerLayer::setup_and_build_sketch_streaming(
            &spec.params,
            &spec.crs,
            *layer,
            &iw,
            spec.packed_rows,
            bc,
            entropy,
        )
        .map_err(DsketchError::Stream)?;
        let mut records = Vec::with_capacity(slots);
        records.push(PackedSketchRecord::new(srv.public, mask.clone(), first).map_err(DsketchError::Record)?);
        for _ in 1..slots {
            let sketch = dark_pouw::stream_reinspire::PackedDirectStreamSketch::build(&srv.public, &iw, entropy)
                .map_err(DsketchError::Stream)?;
            records.push(PackedSketchRecord::new(srv.public, mask.clone(), sketch).map_err(DsketchError::Record)?);
        }
        let bytes = writer.append_packed_sketch_bank(name, &records, binding)?;
        report.entries.push((name.clone(), iw.k, iw.n, bytes, t0.elapsed().as_secs_f64() * 1e3));
    }
    report.file_bytes = writer.finish()?;
    Ok(report)
}

/// Validate a sketch-bank cache against `gguf`: the container MAC under `key`, the CRS seed, every
/// tensor's recorded weight binding recomputed from the GGUF, and the active slot's packed layer
/// (all slots of a bank share one layer and mask, enforced when the bank was written).
pub fn validate_dsketch_bank_from_gguf(
    gguf: &Path,
    cache: &Path,
    key: &SketchMacKey,
    spec: &DsketchBuildSpec,
) -> Result<usize, DsketchError> {
    let reader = DsketchReader::open(cache, key)?;
    reader.provenance().require_crs(&spec.crs)?;
    let mut f = BufReader::new(File::open(gguf)?);
    let header = GgufHeader::read(&mut f)?;
    let mut max_tensor_bytes = 0usize;
    for (idx, (name, layer)) in spec.tensors.iter().enumerate() {
        let m = read_gguf_int_weight(&header, &mut f, name, &mut max_tensor_bytes)?;
        if reader.provenance().binding(name) != Some(&gguf_binding(idx, &m)) {
            return Err(DsketchError::Mismatch(format!("bank {name:?} weight binding differs from the GGUF")));
        }
        let bank = SketchBank::open(cache, key, name)?;
        match bank.active_record() {
            Ok(rec) => validate_packed_record(&rec, &spec.params, &spec.crs, *layer, &m.iw, spec.packed_rows)?,
            Err(SketchBankError::SketchBankExhausted { .. }) => {
                return Err(DsketchError::Mismatch(format!("bank {name:?} is exhausted")))
            }
            Err(SketchBankError::Dsketch(e)) => return Err(e),
            Err(e) => return Err(DsketchError::Mismatch(e.to_string())),
        }
    }
    Ok(spec.tensors.len())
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

    fn key() -> SketchMacKey {
        SketchMacKey::from_secret(&[0x4B; SKETCH_SECRET_LEN])
    }

    fn binding(matrix_idx: u32, w: &IntWeight, w_mat_root: Option<[u8; 32]>) -> WeightBinding {
        WeightBinding {
            matrix_idx,
            dim_k: w.k as u32,
            dim_n: w.n as u32,
            w_digest: weight_digest_i8(&w.w, w.k, w.n),
            w_mat_root,
            manifest_path: Vec::new(),
        }
    }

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
        let key = key();
        let mut writer = DsketchWriter::create(&path, &key, &CRS).unwrap();
        let mut recs = Vec::new();
        for (i, w) in ws.iter().enumerate() {
            let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, i as u64, w, 2, 32).unwrap();
            let sk = PackedDirectStreamSketch::build(&srv.public, w, &SeedSource::OsEntropy).unwrap();
            let rec = PackedSketchRecord::new(srv.public, mask, sk).unwrap();
            writer.append_packed(&format!("blk.{i}.w"), &rec, binding(i as u32, w, None)).unwrap();
            recs.push((srv, rec));
        }
        let (dsrv, _) = StreamServerLayer::setup(&p, &CRS, 9, &ws[0], 1).unwrap();
        let dsk = DirectStreamSketch::build(&dsrv.public, &ws[0], &SeedSource::OsEntropy).unwrap();
        writer.append_direct("direct.w", &SketchBundle::new(dsrv.public, dsk), binding(3, &ws[0], None)).unwrap();
        let size = writer.finish().unwrap();
        assert_eq!(size, std::fs::metadata(&path).unwrap().len());

        let mut rd = DsketchReader::open(&path, &key).unwrap();
        assert_eq!(rd.entries().len(), 5, "four sketch entries and the provenance entry");
        rd.provenance().require_crs(&CRS).unwrap();
        assert!(rd.provenance().require_crs(&[0x72; 32]).is_err());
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

        retire_entry(&path, &key, "blk.1.w").unwrap();
        let mut rd = DsketchReader::open(&path, &key).unwrap();
        assert!(matches!(rd.load_packed("blk.1.w"), Err(DsketchError::Retired(_))));
        assert!(rd.load_packed("blk.2.w").is_ok());

        // A flipped byte inside an entry is corruption, not a retirement.
        let e = rd.entry("blk.2.w").unwrap().clone();
        let mut raw = std::fs::read(&path).unwrap();
        raw[(e.offset + e.len / 2) as usize] ^= 0x10;
        std::fs::write(&path, &raw).unwrap();
        assert!(matches!(DsketchReader::open(&path, &key).unwrap().load_packed("blk.2.w"), Err(DsketchError::Corrupt(_))));
        // And a flipped index byte fails the container MAC.
        let idx_at = raw.len() - FOOTER_LEN as usize - 5;
        raw[idx_at] ^= 1;
        std::fs::write(&path, &raw).unwrap();
        assert!(matches!(DsketchReader::open(&path, &key), Err(DsketchError::Unauthenticated)));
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
        let key = key();
        let mut writer = DsketchWriter::create(&path, &key, &CRS).unwrap();
        writer.append_packed_sketch_bank("matrix.0", &records, binding(0, &w, None)).unwrap();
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
            let mut bank = SketchBank::open(&path, &key, "matrix.0").unwrap();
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
            let bank = SketchBank::open(&path, &key, "matrix.0").unwrap();
            assert_eq!(bank.retired_mask(), (1u64 << (slot + 1)) - 1);
            assert_eq!(bank.active_slot(), Some(slot + 1));
        }

        // Slot 3, loaded only after three durable burns, still verifies and decrypts an honest reply.
        let mut bank = SketchBank::open(&path, &key, "matrix.0").unwrap();
        assert_eq!(bank.active_slot(), Some(3));
        let (session, x, query, pending, ksk, resp, receipt) = exchange(3, false);
        let (got, _sketch_pass) =
            bank.verify_and_decrypt_packed(&session, pending, &query, &ksk, &resp, &receipt).unwrap();
        assert_eq!(got, clear_packed_product(&x, &w, rows));
        assert_eq!(bank.retired_mask(), 0b0111, "honest verification does not burn its slot");

        // One more bad reply burns the final slot of this deliberately small four-slot bank.
        let (session, _x, query, pending, ksk, resp, receipt) = exchange(4, true);
        let err = bank
            .verify_and_decrypt_packed(&session, pending, &query, &ksk, &resp, &receipt)
            .unwrap_err();
        assert!(matches!(err, SketchBankError::WorkerRejected { slot: 3, .. }));
        let bank = SketchBank::open(&path, &key, "matrix.0").unwrap();
        assert_eq!(bank.retired_mask(), 0b1111);
        assert_eq!(bank.active_slot(), None);

        // Even a perfectly honest later reply fails closed: there is no fresh probe left to consume.
        let mut bank = SketchBank::open(&path, &key, "matrix.0").unwrap();
        let (session, _x, query, pending, ksk, resp, receipt) = exchange(5, false);
        let err = bank
            .verify_and_decrypt_packed(&session, pending, &query, &ksk, &resp, &receipt)
            .unwrap_err();
        assert!(matches!(
            err,
            SketchBankError::SketchBankExhausted { ref entry, slots: SLOTS } if entry == "matrix.0"
        ));
    }

    /// A small `SLOTS`-slot bank on disk plus an exchange generator whose reply is optionally corrupted.
    struct BankFixture {
        _dir: tempfile::TempDir,
        path: PathBuf,
        key: SketchMacKey,
        p: StreamParams,
        w: IntWeight,
        srv: PackedStreamServerLayer,
        layer: PackedStreamLayerParams,
        worker: Ed448SigningKey,
    }

    type Exchange = (StreamSession, PackedStreamBatchQuery, PackedStreamPending, KskUpload, PackedStreamResponse, WorkerStreamReceipt);

    impl BankFixture {
        fn new(slots: usize) -> Self {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("bank.dsketch");
            let p = StreamParams::insecure_test(64);
            let w = weight(32, 24, 0xB0B);
            let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, 3, &w, 2, 32).unwrap();
            let records: Vec<_> = (0..slots)
                .map(|_| {
                    let sk = PackedDirectStreamSketch::build(&srv.public, &w, &SeedSource::OsEntropy).unwrap();
                    PackedSketchRecord::new(srv.public, mask.clone(), sk).unwrap()
                })
                .collect();
            let key = key();
            let mut writer = DsketchWriter::create(&path, &key, &CRS).unwrap();
            writer.append_packed_sketch_bank("matrix.0", &records, binding(0, &w, None)).unwrap();
            writer.finish().unwrap();
            let layer = records[0].layer;
            Self { _dir: dir, path, key, p, w, srv, layer, worker: Ed448SigningKey::from_seed([0x6C; 57]) }
        }

        fn exchange(&self, seq: u64, corrupt: bool) -> Exchange {
            let session = StreamSession::new_single(&self.p, &CRS, &SeedSource::OsEntropy).unwrap();
            let (query, pending) = session.query_packed_rows(&self.layer, &vec![3i8; 2 * 32], 2).unwrap();
            let ksk = session.upload()[0].clone();
            let (mut resp, _, _) = self.srv.respond_packed_rows(&self.w, &query, &ksk).unwrap();
            if corrupt {
                resp.b_star[0] = (resp.b_star[0] + 1) % Q_STREAM;
            }
            let receipt = bank_test_receipt(&self.worker, &query, &ksk, &resp, seq);
            (session, query, pending, ksk, resp, receipt)
        }

        fn run(&self, bank: &mut SketchBank, seq: u64, corrupt: bool) -> Result<Vec<i64>, SketchBankError> {
            let (session, query, pending, ksk, resp, receipt) = self.exchange(seq, corrupt);
            bank.verify_and_decrypt_packed(&session, pending, &query, &ksk, &resp, &receipt).map(|(y, _)| y)
        }

        /// File offset of the bank state's `mask || tag`.
        fn mutable_at(&self) -> usize {
            let rd = DsketchReader::open(&self.path, &self.key).unwrap();
            (rd.entry(&sketch_bank_state_name("matrix.0")).unwrap().offset as usize) + SKETCH_BANK_MASK_AT
        }
    }

    fn assert_all_retired(bank: &SketchBank, slots: usize) {
        assert!(bank.tamper_detected());
        assert_eq!(bank.retired_mask(), all_slots_mask(slots));
        assert_eq!(bank.active_slot(), None);
    }

    /// GLM-PE-U-2a: clearing a burned slot's bit on disk does not re-arm it. The tag no longer
    /// authenticates the mask, so every slot is retired and even an honest reply fails closed.
    #[test]
    fn sketch_bank_cleared_retired_bit_on_disk_retires_every_slot() {
        let fx = BankFixture::new(4);
        let mut bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
        assert!(matches!(fx.run(&mut bank, 0, true), Err(SketchBankError::WorkerRejected { slot: 0, .. })));
        let bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
        assert_eq!((bank.retired_mask(), bank.active_slot(), bank.tamper_detected()), (0b0001, Some(1), false));

        let at = fx.mutable_at();
        let mut raw = std::fs::read(&fx.path).unwrap();
        assert_eq!(raw[at], 0b0001);
        raw[at] = 0;
        std::fs::write(&fx.path, &raw).unwrap();
        // The container MAC still verifies (the mutable range is canonicalized out of it) ...
        DsketchReader::open(&fx.path, &fx.key).unwrap();
        // ... but the bank state does not.
        let mut bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
        assert_all_retired(&bank, 4);
        assert!(matches!(
            fx.run(&mut bank, 1, false),
            Err(SketchBankError::SketchBankExhausted { slots: 4, .. })
        ));
    }

    /// Flipping any single byte of the 32-byte tag (or of the mask) retires every slot.
    #[test]
    fn sketch_bank_any_flipped_tag_or_mask_byte_retires_every_slot() {
        let fx = BankFixture::new(3);
        let at = fx.mutable_at();
        let honest = std::fs::read(&fx.path).unwrap();
        for i in 0..SKETCH_BANK_MUTABLE_LEN {
            let mut raw = honest.clone();
            raw[at + i] ^= 0x01;
            std::fs::write(&fx.path, &raw).unwrap();
            let bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
            assert_all_retired(&bank, 3);
        }
        std::fs::write(&fx.path, &honest).unwrap();
        let bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
        assert_eq!((bank.retired_mask(), bank.active_slot(), bank.tamper_detected()), (0, Some(0), false));
        // The same state under another client's key is not this client's state.
        let other = SketchMacKey::from_secret(&[0x4C; SKETCH_SECRET_LEN]);
        assert!(matches!(SketchBank::open(&fx.path, &other, "matrix.0"), Err(DsketchError::Unauthenticated)));
    }

    /// The re-read inside `retire_slot` re-authenticates the on-disk state: a tag tampered after
    /// open makes the burn persist every slot as retired (under a valid tag), and the burned slot's
    /// probes are zeroed, so replaying the old honest `mask || tag` cannot re-arm it either.
    #[test]
    fn sketch_bank_retire_reread_fails_closed_and_burned_probes_are_destroyed() {
        let fx = BankFixture::new(4);
        let at = fx.mutable_at();
        let pristine = std::fs::read(&fx.path).unwrap();
        let old_state = pristine[at..at + SKETCH_BANK_MUTABLE_LEN].to_vec();

        // Honest burn of slot 0, then replay the pristine `mask = 0 || tag` bytes.
        let mut bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
        assert!(matches!(fx.run(&mut bank, 0, true), Err(SketchBankError::WorkerRejected { slot: 0, .. })));
        let mut raw = std::fs::read(&fx.path).unwrap();
        raw[at..at + SKETCH_BANK_MUTABLE_LEN].copy_from_slice(&old_state);
        std::fs::write(&fx.path, &raw).unwrap();
        let mut bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
        assert_eq!(bank.active_slot(), Some(0), "the replayed state authenticates");
        assert!(matches!(bank.active_record(), Err(SketchBankError::Dsketch(DsketchError::Retired(_)))));
        // Slot 0's probes are gone: verification skips it, re-retires it durably, and uses slot 1.
        let y = fx.run(&mut bank, 1, false).unwrap();
        assert_eq!(y, clear_packed_product(&vec![3i8; 64], &fx.w, 2));
        assert_eq!(bank.retired_mask(), 0b0001);

        // Tamper the tag after open: the next verification re-reads the state and fails closed.
        let mut bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
        assert_eq!(bank.active_slot(), Some(1));
        let good = std::fs::read(&fx.path).unwrap();
        let mut raw = good.clone();
        raw[at + 8] ^= 0x80;
        std::fs::write(&fx.path, &raw).unwrap();
        assert!(matches!(fx.run(&mut bank, 2, false), Err(SketchBankError::SketchBankExhausted { .. })));
        // A burn whose state re-read fails the tag persists every slot as retired.
        std::fs::write(&fx.path, &good).unwrap();
        let mut bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
        assert_eq!(bank.active_slot(), Some(1));
        std::fs::write(&fx.path, &raw).unwrap();
        bank.retire_slot(1).unwrap();
        assert_eq!(bank.retired_mask(), 0b1111);
        let bank = SketchBank::open(&fx.path, &fx.key, "matrix.0").unwrap();
        assert!(!bank.tamper_detected(), "the fail-closed state was rewritten under a valid tag");
        assert_eq!((bank.retired_mask(), bank.active_slot()), (0b1111, None));
    }

    /// GLM-PE-U-2b: a file with the right format but planted or swapped probes, built under any
    /// key but this client's, is refused before any entry is read.
    #[test]
    fn dsketch_planted_or_swapped_container_fails_the_client_mac() {
        let dir = tempfile::tempdir().unwrap();
        let p = StreamParams::insecure_test(64);
        let w = weight(32, 24, 0x5A);
        let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, 0, &w, 2, 32).unwrap();
        let build = |path: &Path, key: &SketchMacKey| {
            let sk = PackedDirectStreamSketch::build(&srv.public, &w, &SeedSource::OsEntropy).unwrap();
            let rec = PackedSketchRecord::new(srv.public, mask.clone(), sk).unwrap();
            let mut writer = DsketchWriter::create(path, key, &CRS).unwrap();
            writer.append_packed("blk.0.w", &rec, binding(0, &w, None)).unwrap();
            writer.finish().unwrap();
        };
        let ours = dir.path().join("ours.dsketch");
        let planted = dir.path().join("planted.dsketch");
        build(&ours, &key());
        build(&planted, &SketchMacKey::from_secret(&[0xEE; SKETCH_SECRET_LEN]));
        DsketchReader::open(&ours, &key()).unwrap().load_packed("blk.0.w").unwrap();
        assert!(matches!(DsketchReader::open(&planted, &key()), Err(DsketchError::Unauthenticated)));

        // Splicing the planted file's entry body and index into ours still fails our MAC.
        let (a, b) = (std::fs::read(&ours).unwrap(), std::fs::read(&planted).unwrap());
        assert_eq!(a.len(), b.len());
        let mut spliced = a.clone();
        spliced[HEADER_LEN as usize..a.len() - FOOTER_LEN as usize + 24]
            .copy_from_slice(&b[HEADER_LEN as usize..b.len() - FOOTER_LEN as usize + 24]);
        std::fs::write(&ours, &spliced).unwrap();
        assert!(matches!(DsketchReader::open(&ours, &key()), Err(DsketchError::Unauthenticated)));

        // A version-1 (unkeyed) header is refused outright.
        let mut v1 = a;
        v1[8..12].copy_from_slice(&1u32.to_le_bytes());
        std::fs::write(&ours, &v1).unwrap();
        assert!(matches!(DsketchReader::open(&ours, &key()), Err(DsketchError::Format(_))));
    }

    /// The keyfile is a `0600` regular file of 32 bytes owned by the user; anything else is refused.
    #[test]
    fn sketch_keyfile_is_created_private_and_refused_when_exposed() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(SKETCH_KEYFILE_NAME);
        let created = SketchMacKey::create(&path).unwrap();
        let md = std::fs::metadata(&path).unwrap();
        assert_eq!((md.len(), md.mode() & 0o777), (32, 0o600));
        // Same secret on reload, and `create` never replaces an existing secret.
        assert_eq!(*SketchMacKey::load(&path).unwrap().container, *created.container);
        assert_eq!(*SketchMacKey::create(&path).unwrap().bank, *created.bank);
        assert_ne!(*created.container, *created.bank, "subkeys are domain-separated");

        for mode in [0o640, 0o604, 0o660] {
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(mode)).unwrap();
            assert!(matches!(SketchMacKey::load(&path), Err(DsketchError::Key { .. })), "mode {mode:o}");
        }
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600)).unwrap();
        let link = dir.path().join("link.key");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        assert!(SketchMacKey::load(&link).is_err(), "a symlinked keyfile is refused");
        let short = dir.path().join("short.key");
        std::fs::write(&short, [7u8; 31]).unwrap();
        std::fs::set_permissions(&short, std::fs::Permissions::from_mode(0o600)).unwrap();
        assert!(matches!(SketchMacKey::load(&short), Err(DsketchError::Key { .. })));
    }

    fn model_record(num_layers: u32, dim_k: u32, dim_n: u32, w_mat_root: [u8; 32]) -> ModelRecord {
        ModelRecord {
            model_id: 41,
            registrar: [5; 32],
            ptq1_merkle_root: [3; 32],
            dim_m: 1,
            dim_k,
            dim_n,
            dim_r: 128,
            num_layers,
            block_admissible_flag: 1,
            creator_royalty_pubkey: [0; 32],
            royalty_bps: 0,
            bump: 0,
            w_mat_root,
            h_mat_root: [0; 32],
            case_a_len: 0,
            scale_mode: 1,
            scale_shift_s: 0,
        }
    }

    /// ATL-13j / F11-GCB-05: a cache records the `Dispute58` `W` root of the tiles it was built
    /// from, and is accepted only against a `ModelRecord` whose `w_mat_root` is that root (computed
    /// here by the court's own `build_w_mat_tree_from_ptq1_tiles`). A cache built from other
    /// weights, a relabelled record, or a manifest of the wrong shape is refused.
    #[test]
    fn dsketch_binds_to_onchain_w_mat_root_and_refuses_other_weights() {
        use dreggference_wire::col_dispute::dispute58::host::build_w_mat_tree_from_ptq1_tiles;
        let dir = tempfile::tempdir().unwrap();
        let p = StreamParams::insecure_test(16);
        let (k, n) = (5120u32, 128u32);
        let tiles = crate::inference::bonsai_column::packed_weights();
        // Other weights: one column's scale `q` changes (still a valid `1..=127` court scale).
        let mut other_tiles = tiles.clone();
        let q_at = crate::inference::PTQ1_TILE_BYTES - 128 + 5;
        other_tiles[q_at] = if other_tiles[q_at] == 1 { 2 } else { other_tiles[q_at] - 1 };
        let worker = |t: Vec<u8>| Ptq1MatrixWorker::new_with_k(1, k, n).unwrap().with_weight_tiles(t).unwrap();
        let court_root = |t: &[u8]| build_w_mat_tree_from_ptq1_tiles(t, k as usize, n as usize, true).unwrap().0.root();
        let (honest_root, other_root) = (court_root(&tiles), court_root(&other_tiles));
        assert_ne!(honest_root, other_root);
        let honest_record = model_record(1, k, n, honest_root);
        let key = key();

        let honest = dir.path().join("honest.dsketch");
        build_direct_dsketch_from_ptq1(&honest, &key, &p, &CRS, 1, &[worker(tiles.clone())]).unwrap();
        let rd = DsketchReader::open(&honest, &key).unwrap();
        assert_eq!(rd.provenance().model_w_mat_root(), Some(honest_root));
        rd.provenance().check_model_record(&honest_record).unwrap();
        let mut zero = honest_record;
        zero.w_mat_root = [0; 32];
        assert!(rd.provenance().check_model_record(&zero).is_err());
        let mut wide = honest_record;
        wide.dim_n = 256;
        assert!(rd.provenance().check_model_record(&wide).is_err());

        let other = dir.path().join("other.dsketch");
        build_direct_dsketch_from_ptq1(&other, &key, &p, &CRS, 1, &[worker(other_tiles.clone())]).unwrap();
        let rd_other = DsketchReader::open(&other, &key).unwrap();
        assert!(matches!(rd_other.provenance().check_model_record(&honest_record), Err(DsketchError::Mismatch(_))));
        rd_other.provenance().check_model_record(&model_record(1, k, n, other_root)).unwrap();

        // Relabelling: a record built from the other weights cannot be written under the honest
        // binding, and an entry whose binding is absent never loads.
        let srv_other = StreamReinsPireServer::setup(&p, &CRS, 0, &worker(other_tiles), 1).unwrap();
        let bundle_other = SketchBundle::new(srv_other.layer.public, srv_other.build_direct_sketch().unwrap());
        let honest_binding = rd.provenance().binding(&direct_dsketch_entry_name(0)).unwrap().clone();
        let relabelled = dir.path().join("relabelled.dsketch");
        let mut writer = DsketchWriter::create(&relabelled, &key, &CRS).unwrap();
        assert!(writer.append_direct("matrix.0", &bundle_other, honest_binding).is_err());
        writer.append("matrix.0", DsketchKind::Direct, &bundle_other.encode()).unwrap();
        writer.finish().unwrap();
        let mut rd_rel = DsketchReader::open(&relabelled, &key).unwrap();
        assert!(matches!(rd_rel.load_direct("matrix.0"), Err(DsketchError::Mismatch(_))));
        assert!(rd_rel.provenance().check_model_record(&honest_record).is_err());

        // Two matrices: the model root is the SHA-256 ModelManifest root over the court W roots.
        let two = dir.path().join("two.dsketch");
        build_direct_dsketch_from_ptq1(&two, &key, &p, &CRS, 1, &[worker(tiles.clone()), worker(tiles)]).unwrap();
        let entries: Vec<ManifestEntry> = (0..2)
            .map(|i| ManifestEntry { matrix_idx: i, dim_k: k, dim_n: n, matrix_ptq1_root: honest_root })
            .collect();
        let manifest = manifest_root(sha256, &entries).unwrap();
        let rd_two = DsketchReader::open(&two, &key).unwrap();
        rd_two.provenance().check_model_record(&model_record(2, 0, 0, manifest)).unwrap();
        assert!(rd_two.provenance().check_model_record(&model_record(3, 0, 0, manifest)).is_err());
        assert!(rd_two.provenance().check_model_record(&honest_record).is_err());

        // One matrix of that two-matrix model, carried with its ModelManifest inclusion path.
        let (_, path1) = dreggference_wire::receipt::manifest_tree(sha256, &entries, 1).unwrap();
        let one_of_two = |path: Vec<[u8; 32]>, root: [u8; 32]| SketchProvenance {
            crs: CRS,
            bindings: vec![(
                "matrix.1".into(),
                WeightBinding { matrix_idx: 1, dim_k: k, dim_n: n, w_digest: [0; 32], w_mat_root: Some(root), manifest_path: path },
            )],
        };
        one_of_two(path1.clone(), honest_root).check_model_record(&model_record(2, 0, 0, manifest)).unwrap();
        assert!(one_of_two(path1.clone(), other_root).check_model_record(&model_record(2, 0, 0, manifest)).is_err());
        assert!(one_of_two(vec![[9; 32]], honest_root).check_model_record(&model_record(2, 0, 0, manifest)).is_err());
        assert!(one_of_two(Vec::new(), honest_root).check_model_record(&model_record(2, 0, 0, manifest)).is_err());
        // The encoding round-trips the path.
        let prov = one_of_two(path1, honest_root);
        assert_eq!(SketchProvenance::decode(&prov.encode()).unwrap(), prov);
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
        let key = key();
        let mut writer = DsketchWriter::create(&path, &key, &CRS).unwrap();
        writer.append("blk.0.w", DsketchKind::Packed, &bytes).unwrap();
        writer.finish().unwrap();
        assert!(matches!(
            DsketchReader::open(&path, &key).unwrap().load_packed("blk.0.w"),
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
        let key = key();
        let mut writer = DsketchWriter::create(&path, &key, &CRS).unwrap();
        assert!(matches!(
            writer.append_direct("direct.w", &bundle, binding(0, &w, None)),
            Err(DsketchError::Record(BundleError::Retired))
        ));
        // The raw encoding still says so, for any other container.
        writer.append("direct.w", DsketchKind::Direct, &bundle.encode()).unwrap();
        writer.finish().unwrap();
        assert!(matches!(
            DsketchReader::open(&path, &key).unwrap().load_direct("direct.w"),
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
        let key = SketchMacKey::load_or_create(std::env::var_os("DSKETCH_KEYFILE").as_deref().map(Path::new)).unwrap();
        let rep = build_dsketch_from_gguf(Path::new(&gguf), &out, &key, &spec, &SeedSource::OsEntropy).unwrap();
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
            let mut rd = DsketchReader::open(&out, &key).unwrap();
            let rec = rd.load_packed(name).unwrap();
            eprintln!("DSKETCH_RELOAD | {name:24} | {:.2} ms | R = {}", t.elapsed().as_secs_f64() * 1e3, rec.layer.packed_rows);
        }

        // Two providers, each holding the public weights and one additive share of the client's probes.
        let name = "blk.0.attn_gate.weight";
        let rec = DsketchReader::open(&out, &key).unwrap().load_packed(name).unwrap();
        let mut f = BufReader::new(File::open(&gguf).unwrap());
        let header = GgufHeader::read(&mut f).unwrap();
        let (k, n, raw) = header.read_ptq1_bytes(&mut f, name).unwrap();
        let iw = crate::gguf_import::quantize_ptq1_columns(&raw, k, n, ScaleQuantMode::ColMaxNorm7).unwrap().to_int_weight(name).unwrap();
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
        let key = SketchMacKey::load_or_create(std::env::var_os("DSKETCH_KEYFILE").as_deref().map(Path::new)).unwrap();
        let rss0 = peak_rss_bytes();
        let t = Instant::now();
        let mut rd = DsketchReader::open(&path, &key).unwrap();
        let names: Vec<String> = rd
            .entries()
            .iter()
            .filter(|e| e.kind == DsketchKind::Packed)
            .map(|e| e.name.clone())
            .collect();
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

    #[test]
    fn dsketch_bsgs_subring_3probe_shift_equivariant_round_trip_and_tamper_retire() {
        use dark_pouw::stream_reinspire::{
            BsgsSubringServerLayer, BsgsSubringSession, BSGS_SKETCH_TAU,
        };
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("bsgs.dsketch");
        let cfg = BsgsSubringConfig::insecure_test(64, 16, 4, 4).unwrap();
        let w = weight(32, 32, 0xB565_D5);
        let (srv, mask, sketch) =
            BsgsSubringServerLayer::setup_and_build_sketch(&cfg, &CRS, 5, &w, &SeedSource::OsEntropy).unwrap();
        assert_eq!(sketch.probes(), BSGS_SKETCH_TAU);
        assert_eq!(sketch.row0_adjoint().len(), BSGS_SKETCH_TAU);

        let rec = BsgsSketchRecord::new(srv.public, mask, sketch).unwrap();
        validate_bsgs_record(&rec, &cfg, &CRS, 5, &w).unwrap();
        assert!(validate_bsgs_record(&rec, &cfg, &CRS, 6, &w).is_err());

        let key = key();
        let mut writer = DsketchWriter::create(&path, &key, &CRS).unwrap();
        writer.append_bsgs_subring("blk.5.bsgs", &rec, binding(0, &w, None)).unwrap();
        writer.finish().unwrap();

        let mut rd = DsketchReader::open(&path, &key).unwrap();
        assert!(matches!(rd.load_packed("blk.5.bsgs"), Err(DsketchError::Kind { .. })));
        let back = rd.load_bsgs_subring("blk.5.bsgs").unwrap();
        assert_eq!(back.layer, rec.layer);
        assert_eq!(back.mask, rec.mask);
        assert_eq!(back.sketch.probes(), 3);
        validate_bsgs_record(&back, &cfg, &CRS, 5, &w).unwrap();

        // Verify honest multi-row slices across t=0 and t=1..3 using ONLY row-0 adjoint c_0.
        let session = BsgsSubringSession::new(&cfg, &CRS, &SeedSource::OsEntropy).unwrap();
        let prestaged = srv.prestage_ksk(session.ksk()).unwrap();
        let x0 = vec![2i8; 32];
        let (q0, p0) = session.query_slice(&back.layer, &x0, 0, 1).unwrap();
        let r0 = srv.respond_slice(&w, &q0, &prestaged).unwrap();
        let y0 = session.verify_and_decrypt_slice(p0, &back.layer, &r0, &back.mask, &back.sketch).unwrap();
        assert_eq!(y0, clear_packed_product(&x0, &w, 1));

        let x12: Vec<i8> = (0..64).map(|i| ((i % 9) as i8) - 4).collect();
        let (q12, p12) = session.query_slice(&back.layer, &x12, 1, 2).unwrap();
        let r12 = srv.respond_slice(&w, &q12, &prestaged).unwrap();
        let y12 = session.verify_and_decrypt_slice(p12, &back.layer, &r12, &back.mask, &back.sketch).unwrap();
        assert_eq!(y12, clear_packed_product(&x12, &w, 2));
        assert_eq!(session.sk_reads(), 2);

        // Cancelling tamper (+1 on row 0, -1 on row 1) MUST be caught by per-row constant-time 3-probe guard!
        let sess_t = BsgsSubringSession::new(&cfg, &CRS, &SeedSource::OsEntropy).unwrap();
        let pre_t = srv.prestage_ksk(sess_t.ksk()).unwrap();
        let (qt, pt) = sess_t.query_slice(&back.layer, &x12, 2, 2).unwrap();
        let mut rt = srv.respond_slice(&w, &qt, &pre_t).unwrap();
        rt.b_star[3] = (rt.b_star[3] + 1) % Q_STREAM;
        rt.b_star[w.n + 3] = (rt.b_star[w.n + 3] + Q_STREAM - 1) % Q_STREAM;
        assert_eq!(
            sess_t.verify_and_decrypt_slice(pt, &back.layer, &rt, &back.mask, &back.sketch),
            Err(StreamReject::Direct)
        );
        assert_eq!(sess_t.sk_reads(), 0, "sk_reads MUST remain 0 on tampered BSGS reply");
        assert!(back.sketch.is_retired());

        // Persisting a retired BsgsSketchRecord is refused, and in-place retire_entry blocks reload.
        let retired_path = dir.path().join("retired_bsgs.dsketch");
        let mut w_ret = DsketchWriter::create(&retired_path, &key, &CRS).unwrap();
        assert!(matches!(
            w_ret.append_bsgs_subring("blk.5.bsgs", &back, binding(0, &w, None)),
            Err(DsketchError::Record(BundleError::Retired))
        ));
        retire_entry(&path, &key, "blk.5.bsgs").unwrap();
        assert!(matches!(
            DsketchReader::open(&path, &key).unwrap().load_bsgs_subring("blk.5.bsgs"),
            Err(DsketchError::Retired(_))
        ));
    }
}

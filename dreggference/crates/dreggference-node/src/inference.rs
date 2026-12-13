// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Confidential inference primitives for `dreggference`:
//! - `SecurityTier`: `Everyday80` (`>= 80-bit` quantum Core-SVP, shipping default) and `Standard128` (`--security 128`).
//! - `Ptq1MatrixWorker`: any-width (`K >= 128`, multiple of 128) `PTQ1_0` tiled matmul.
//! - `StreamReinsPireClient` / `StreamReinsPireServer`: Zero-Custodian Hintless mode backed directly
//!   by `dark_pouw::stream_reinspire` (`Everyday80` default: `n = 2048`, `54.0 KiB` upload; `Standard128`: `n = 4096`).
//! - `DRGSKT04`: indexed direct/packed zero-weight client verification caches (`crate::dsketch`).
//!   The legacy `DRGSKT03` decoder below exists only for test fixtures; production cannot generate it.
//! - `SubprocessBridgeBackend`: owner-side `llama-dark-pouw` bridge.

use std::io::Write;
use std::os::unix::io::AsRawFd;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::edge_head::{
    Drafter, EdgeHeadWeights, EdgeSovereignHead, SpecBatcher, TreeShape, Verified, DEFAULT_T,
};
use dark_pouw::stream_reinspire::{
    pack_bits, unpack_bits, DirectStreamSketch, KskUpload, PrestagedMask, ScanRecord, SketchBundle,
    StreamError, StreamLayerParams, StreamMaskPublic, StreamParams, StreamPending, StreamQuery,
    StreamReinsPireProfile, StreamReject, StreamResponse, StreamServerLayer, StreamSession,
    Q_STREAM, STREAM_Q_BITS, STREAM_TAG_MASK,
};
use dark_pouw::xof::{ds as pouw_ds, Digest, SeedSource, Ts};
use dreggference_wire::receipt::{manifest_root, sha256, ManifestEntry};
#[cfg(test)]
use dreggference_wire::receipt::manifest_tree;
use dreggference_wire::col_dispute::{ptq1_block_leaf_hash, PTQ1_BLOCK_BYTES, TILE};
use dreggference_wire::protocol::ModelRecord;
use dreggference_wire::{node_hash, TurboShake256};
use ed25519_dalek::{Signature, VerifyingKey};
#[cfg(test)]
use ed25519_dalek::{Signer as EdSigner, SigningKey};
use sha2::{Digest as Sha2Digest, Sha256};
use thiserror::Error;

/// Default input width of a single `PTQ1_0` matrix on the CLI.
pub const DEFAULT_DIM_K: usize = 5120;
/// Whether `k` is an input width the node can scan: any multiple of the 128-weight tile, `k >= 128`.
pub fn ptq1_width(k: u32) -> bool {
    k >= TILE as u32 && k as usize % TILE == 0
}
/// `PTQ1_0` tile side (`128`).
pub const PTQ1_GROUP: usize = TILE;
/// Bytes of one `128 x 128` `PTQ1_0` tile (`128` packed blocks plus `128` scales, `3,712 B`).
pub const PTQ1_TILE_BYTES: usize = PTQ1_GROUP * (PTQ1_BLOCK_BYTES + 1);
/// Leaf domain of a query-row Merkle tree (`prompt_root`).
pub const ROW_LEAF_DOMAIN: &[u8] = b"dreggference/Bc-i40/v1";
/// Node domain of every matrix-shaped Merkle tree.
pub const MATRIX_NODE_DOMAIN: &[u8] = b"dreggference/matrix-node/v1";

/// Shipping post-quantum security tier (`Everyday80` is the default across CLI, SDK, and node).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SecurityTier {
    /// `>= 80-bit` quantum Core-SVP (`StreamReinsPIRe n = 2048`).
    #[default]
    Everyday80,
    /// `>= 128-bit` quantum Core-SVP opt-in (`StreamReinsPIRe n = 4096`).
    Standard128,
}

impl SecurityTier {
    pub fn parse_bits(bits: u32) -> Result<Self, InferenceError> {
        match bits {
            80 => Ok(Self::Everyday80),
            128 => Ok(Self::Standard128),
            other => Err(InferenceError::InvalidMatrixDims(format!(
                "unsupported security tier {other} (use 80 for Everyday80 or 128 for Standard128)"
            ))),
        }
    }

    pub fn bits(self) -> u32 {
        match self {
            Self::Everyday80 => 80,
            Self::Standard128 => 128,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Everyday80 => "Everyday80",
            Self::Standard128 => "Standard128",
        }
    }

    pub fn stream_profile(self) -> StreamReinsPireProfile {
        match self {
            Self::Everyday80 => StreamReinsPireProfile::Everyday80,
            Self::Standard128 => StreamReinsPireProfile::Standard128,
        }
    }
}

#[derive(Debug, Error)]
pub enum InferenceError {
    #[error("blind inference hook: {0}")]
    BlindHook(String),
    #[error("inference I/O error: {0}")]
    Io(#[from] std::io::Error),
    #[error("inference subprocess exited with status {status}: {stderr}")]
    SubprocessFailed { status: i32, stderr: String },
    #[error("invalid PTQ1_0 matrix dimensions or encoding: {0}")]
    InvalidMatrixDims(String),
    #[error("GGUF import: {0}")]
    Gguf(String),
    #[error("StreamReinsPIRe error: {0:?}")]
    Stream(StreamError),
    #[error("StreamReinsPIRe pre-decrypt rejection: {0:?}")]
    StreamRejected(StreamReject),
}

impl From<StreamError> for InferenceError {
    fn from(e: StreamError) -> Self {
        Self::Stream(e)
    }
}

// -----------------------------------------------------------------------------------------------
// Any-Width `PTQ1_0` Tiled Matrix Worker (`K >= 128`, multiple of 128)
// -----------------------------------------------------------------------------------------------

/// Read-only POSIX `mmap` backing for `Tier L` laptop local weight tiles (zero heap copy).
struct MmapBacking {
    ptr: *mut libc::c_void,
    len: usize,
}

unsafe impl Send for MmapBacking {}
unsafe impl Sync for MmapBacking {}

impl MmapBacking {
    fn map_readonly(path: &Path) -> Result<Self, std::io::Error> {
        let file = std::fs::File::open(path)?;
        let len = file.metadata()?.len() as usize;
        if len == 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "cannot mmap empty PTQ1 weight file",
            ));
        }
        let ptr = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                len,
                libc::PROT_READ,
                libc::MAP_PRIVATE,
                file.as_raw_fd(),
                0,
            )
        };
        if ptr == libc::MAP_FAILED {
            return Err(std::io::Error::last_os_error());
        }
        Ok(Self { ptr, len })
    }

    fn as_slice(&self) -> &[u8] {
        unsafe { std::slice::from_raw_parts(self.ptr as *const u8, self.len) }
    }
}

impl Drop for MmapBacking {
    fn drop(&mut self) {
        if self.len > 0 && !self.ptr.is_null() && self.ptr != libc::MAP_FAILED {
            unsafe {
                let _ = libc::munmap(self.ptr, self.len);
            }
        }
    }
}

impl std::fmt::Debug for MmapBacking {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("MmapBacking").field("len", &self.len).finish()
    }
}

#[derive(Clone, Debug)]
enum Ptq1WeightStorage {
    Owned(Vec<u8>),
    Mapped(Arc<MmapBacking>),
}

impl Ptq1WeightStorage {
    fn as_slice(&self) -> &[u8] {
        match self {
            Self::Owned(v) => v.as_slice(),
            Self::Mapped(m) => m.as_slice(),
        }
    }
}

/// Real `PTQ1_0` tiled matrix worker supporting any width `K >= 128` that is a multiple of 128
/// backed by either owned memory or zero-copy read-only `mmap` (`Tier L` laptop mode).
#[derive(Clone, Debug)]
pub struct Ptq1MatrixWorker {
    weight_tiles: Ptq1WeightStorage,
    pub k_cols: u32,
    pub n_cols: u32,
    pub m_rows: u32,
}

impl Ptq1MatrixWorker {
    /// Construct a worker for default Bonsai width `K = 5120`.
    pub fn new(m_rows: u32, n_cols: u32) -> Result<Self, InferenceError> {
        Self::new_with_k(m_rows, DEFAULT_DIM_K as u32, n_cols)
    }

    /// Construct a worker for any width `K >= 128` that is a multiple of 128.
    pub fn new_with_k(m_rows: u32, k_cols: u32, n_cols: u32) -> Result<Self, InferenceError> {
        if m_rows == 0 || !ptq1_width(k_cols) || n_cols == 0 || (n_cols as usize) % PTQ1_GROUP != 0
        {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "require m >= 1, k >= 128 a multiple of 128, n > 0 a multiple of 128; got m={m_rows} k={k_cols} n={n_cols}"
            )));
        }
        Ok(Self {
            weight_tiles: Ptq1WeightStorage::Owned(Vec::new()),
            k_cols,
            n_cols,
            m_rows,
        })
    }

    /// Map a `PTQ1_0` tile file directly via read-only OS `mmap` (zero heap copy for `Tier L` laptops).
    pub fn from_mmap(
        m_rows: u32,
        k_cols: u32,
        n_cols: u32,
        path: &Path,
    ) -> Result<Self, InferenceError> {
        let mut worker = Self::new_with_k(m_rows, k_cols, n_cols)?;
        let mapping = MmapBacking::map_readonly(path)?;
        let expected = (k_cols as usize / PTQ1_GROUP)
            * (n_cols as usize / PTQ1_GROUP)
            * PTQ1_TILE_BYTES;
        if mapping.len != expected {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "expected {expected} mapped weight tile bytes for {k_cols}x{n_cols}, got {}",
                mapping.len
            )));
        }
        worker.weight_tiles = Ptq1WeightStorage::Mapped(Arc::new(mapping));
        Ok(worker)
    }

    pub fn is_mmap(&self) -> bool {
        matches!(self.weight_tiles, Ptq1WeightStorage::Mapped(_))
    }

    pub fn with_weight_tiles(mut self, bytes: Vec<u8>) -> Result<Self, InferenceError> {
        let k_tiles = self.k_cols as usize / PTQ1_GROUP;
        let n_tiles = self.n_cols as usize / PTQ1_GROUP;
        let expected = k_tiles * n_tiles * PTQ1_TILE_BYTES;
        if bytes.len() != expected {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "expected {expected} weight tile bytes for {}x{}, got {}",
                self.k_cols,
                self.n_cols,
                bytes.len()
            )));
        }
        self.weight_tiles = Ptq1WeightStorage::Owned(bytes);
        Ok(self)
    }

    pub fn weight_tiles(&self) -> &[u8] {
        self.weight_tiles.as_slice()
    }

    fn weight_tree(&self) -> Result<Vec<Vec<[u8; 32]>>, InferenceError> {
        let k_tiles = self.k_cols as usize / PTQ1_GROUP;
        let tile_cols = self.n_cols as usize / PTQ1_GROUP;
        let tiles = self.weight_tiles().chunks_exact(PTQ1_TILE_BYTES);
        if tiles.len() != k_tiles * tile_cols {
            return Err(InferenceError::InvalidMatrixDims(
                "registered weight tiles required".into(),
            ));
        }
        let w_leaves: Vec<_> = tiles
            .enumerate()
            .map(|(i, tile)| {
                let (blocks, scales) = tile.split_at(PTQ1_GROUP * PTQ1_BLOCK_BYTES);
                let q: Vec<_> = scales.iter().map(|&v| v as i8).collect();
                ptq1_block_leaf_hash(i / tile_cols, i % tile_cols, blocks, &q)
            })
            .collect();
        Ok(build_merkle_tree(&w_leaves, node_hash))
    }

    pub fn weight_root(&self) -> Result<[u8; 32], InferenceError> {
        Ok(self.weight_tree()?.last().expect("nonempty")[0])
    }

    pub fn verify_registered_weights(
        &self,
        model: &ModelRecord,
        gate: &mut crate::admissibility::ModelAdmissibilityGate,
    ) -> Result<(), crate::admissibility::AdmissibilityError> {
        use crate::admissibility::AdmissibilityError;
        if model.dim_k != self.k_cols
            || model.dim_r as usize != PTQ1_GROUP
            || model.dim_n != self.n_cols
        {
            return Err(AdmissibilityError::MalformedOpening);
        }
        let tree = self
            .weight_tree()
            .map_err(|_| AdmissibilityError::MalformedOpening)?;
        if tree.last().and_then(|v| v.first()) != Some(&model.ptq1_merkle_root) {
            return Err(AdmissibilityError::MerkleRootMismatch(model.model_id));
        }
        let width = self.n_cols as usize / PTQ1_GROUP;
        for (i, tile) in self.weight_tiles().chunks_exact(PTQ1_TILE_BYTES).enumerate() {
            let (blocks, scales) = tile.split_at(PTQ1_GROUP * PTQ1_BLOCK_BYTES);
            let path = tree
                .iter()
                .take(tree.len() - 1)
                .enumerate()
                .map(|(depth, level)| level[(i >> depth) ^ 1])
                .collect();
            let opening = dreggference_wire::pouw::Ptq1WeightOpening {
                blocks: blocks.to_vec(),
                q: scales.iter().map(|&v| v as i8).collect(),
                path,
            };
            gate.verify_and_admit_ptq1_block(model, i / width, i % width, &opening)?;
        }
        gate.check_model(model)
    }

    /// Decode packed `PTQ1_0` tiles into row-major `K x N` signed `i16` weights.
    pub fn decode_int_weights(&self) -> Result<Vec<i16>, InferenceError> {
        let k = self.k_cols as usize;
        let n = self.n_cols as usize;
        let k_tiles = k / PTQ1_GROUP;
        let tile_cols = n / PTQ1_GROUP;
        let tiles: Vec<_> = self.weight_tiles().chunks_exact(PTQ1_TILE_BYTES).collect();
        if tiles.len() != k_tiles * tile_cols {
            return Err(InferenceError::InvalidMatrixDims(
                "registered weight tiles required".into(),
            ));
        }
        let mut out = vec![0i16; k * n];
        for bj in 0..tile_cols {
            for col_in_tile in 0..PTQ1_GROUP {
                let c = bj * PTQ1_GROUP + col_in_tile;
                for bl in 0..k_tiles {
                    let tile = tiles[bl * tile_cols + bj];
                    let packed = &tile
                        [col_in_tile * PTQ1_BLOCK_BYTES..(col_in_tile + 1) * PTQ1_BLOCK_BYTES];
                    let scale = i16::from(tile[PTQ1_GROUP * PTQ1_BLOCK_BYTES + col_in_tile] as i8);
                    let mut row = bl * PTQ1_GROUP;
                    for (strip, planes) in [
                        (&packed[..16], 5usize),
                        (&packed[16..24], 5),
                        (&packed[24..26], 4),
                    ] {
                        let powers = [1u8, 3, 9, 27, 81];
                        for &power in &powers[..planes] {
                            for &b in strip {
                                let digit = b.wrapping_mul(power);
                                let trit = ((u16::from(digit) * 3) >> 8) as i16 - 1;
                                out[row * n + c] = trit * scale;
                                row += 1;
                            }
                        }
                    }
                    debug_assert_eq!(row, (bl + 1) * PTQ1_GROUP);
                }
            }
        }
        Ok(out)
    }

    /// Convert decoded `PTQ1_0` tiles into `dark_pouw::IntWeight` for `StreamReinsPIRe-PTQ1`.
    pub fn to_int_weight(&self, name: &str) -> Result<IntWeight, InferenceError> {
        let w16 = self.decode_int_weights()?;
        let k = self.k_cols as usize;
        let n = self.n_cols as usize;
        let mut w = Vec::with_capacity(w16.len());
        let mut l2 = vec![0u64; n];
        let mut l1 = vec![0u64; n];
        let mut wmax = 0u32;
        for (idx, &v) in w16.iter().enumerate() {
            if !(-127..=127).contains(&v) {
                return Err(InferenceError::InvalidMatrixDims(format!(
                    "weight entry {v} outside [-127, 127] for StreamReinsPIRe IntWeight"
                )));
            }
            let vi = v as i8;
            let a = vi.unsigned_abs() as u64;
            let c = idx % n;
            l2[c] += a * a;
            l1[c] += a;
            wmax = wmax.max(a as u32);
            w.push(vi);
        }
        Ok(IntWeight {
            name: name.to_string(),
            k,
            n,
            w,
            col_scale: vec![1.0; n],
            lq: 12,
            col_l2sq_max: l2.into_iter().max().unwrap_or(0),
            wmax,
            col_l1_max: l1.into_iter().max().unwrap_or(0),
            scale_rel_err_rms: 0.0,
        })
    }
}

// -----------------------------------------------------------------------------------------------
// Zero-Custodian Hintless Mode (`StreamReinsPIRe-PTQ1`, `Everyday80` Default / `Standard128`)
// -----------------------------------------------------------------------------------------------

/// Compute the canonical digest of `(A_1, A_2)` matching `dark_pouw::stream_reinspire::mask_public_digest`.
pub fn stream_mask_digest(
    params: &StreamParams,
    seed: &Digest,
    layer: u64,
    w_digest: &Digest,
    mask: &StreamMaskPublic,
) -> Digest {
    let mut h = Ts::new(pouw_ds::FREIVALDS);
    h.absorb(STREAM_TAG_MASK)
        .absorb(seed)
        .absorb_u64(layer)
        .absorb(w_digest)
        .absorb_u64(params.n as u64)
        .absorb_u64(params.q_bits as u64)
        .absorb_u64(params.z_bits as u64)
        .absorb_u64(params.ell as u64)
        .absorb(&[params.is_production() as u8]);
    for (x, y) in mask.a1.iter().zip(&mask.a2) {
        for &v in x.iter().chain(y) {
            h.absorb_u64(v);
        }
    }
    h.digest()
}

/// Wire bytes of a stream query: the centered residues mod `Q_STREAM`, `STREAM_Q_BITS` (58) bits each, row-major.
pub fn stream_query_bytes(query: &StreamQuery) -> Vec<u8> {
    let residues: Vec<u64> = query.b.iter().map(|&v| v.rem_euclid(Q_STREAM as i64) as u64).collect();
    pack_bits(&residues, STREAM_Q_BITS)
}

/// Inverse of [`stream_query_bytes`]: `None` unless `bytes` is exactly the canonical packing of
/// `rows * k` residues.
pub fn stream_query_from_bytes(layer: u64, rows: usize, k: usize, bytes: &[u8]) -> Option<StreamQuery> {
    let residues = unpack_bits(bytes, STREAM_Q_BITS, rows.checked_mul(k)?)?;
    if residues.iter().any(|&v| v >= Q_STREAM) {
        return None;
    }
    let b = residues
        .into_iter()
        .map(|v| if v > Q_STREAM / 2 { v as i64 - Q_STREAM as i64 } else { v as i64 })
        .collect();
    Some(StreamQuery { layer, rows, k, b })
}

/// Server-side `StreamReinsPIRe-PTQ1` layer holder: no client hint, one block of scratch.
pub struct StreamReinsPireServer {
    pub weight: IntWeight,
    pub layer: StreamServerLayer,
    pub mask_public: StreamMaskPublic,
}

impl StreamReinsPireServer {
    pub fn setup(
        params: &StreamParams,
        seed: &Digest,
        layer_idx: u64,
        worker: &Ptq1MatrixWorker,
        max_rows: usize,
    ) -> Result<Self, InferenceError> {
        let weight = worker.to_int_weight("ptq1-layer")?;
        let (layer, mask_public) =
            StreamServerLayer::setup(params, seed, layer_idx, &weight, max_rows)?;
        Ok(Self {
            weight,
            layer,
            mask_public,
        })
    }

    /// A fresh [`DirectStreamSketch`] of this layer; its probes come from OS entropy and belong to
    /// one client.
    pub fn build_direct_sketch(&self) -> Result<DirectStreamSketch, InferenceError> {
        Ok(DirectStreamSketch::build(
            &self.layer.public,
            &self.weight,
            &SeedSource::OsEntropy,
        )?)
    }

    /// Wavefront stage: `H' * vec(ksk)` for every row, from the uploaded keys alone. It can run as
    /// soon as the session key is staged, before any query exists.
    pub fn prestage(&self, upload: &[KskUpload]) -> Result<PrestagedMask, InferenceError> {
        if upload.is_empty() {
            return Err(InferenceError::InvalidMatrixDims(
                "empty KSK upload for wavefront pre-staging".into(),
            ));
        }
        Ok(self.layer.prestage_mask(&self.weight, upload)?)
    }

    /// Critical path: the plain scan `Y = B_in * W mod q` plus the prestaged mask. The response
    /// carries `b*` and the Merkle root of `Y`; the [`ScanRecord`] keeps `Y` for a challenge.
    pub fn respond(
        &self,
        query: &StreamQuery,
        prestaged: &PrestagedMask,
    ) -> Result<(StreamResponse, ScanRecord), InferenceError> {
        self.layer
            .apply_prestaged_scan(&self.weight, query, prestaged)
            .ok_or_else(|| {
                InferenceError::InvalidMatrixDims("StreamReinsPIRe scan rejected query".into())
            })
    }
}

/// Client-side Zero-Custodian Hintless `StreamReinsPIRe-PTQ1` session (`Everyday80` default:
/// `n = 2048, q ~ 2^54, z = 2^14, ell = 4`, `54.0 KiB` KSK upload per row, verify-before-decrypt).
pub struct StreamReinsPireClient {
    session: StreamSession,
}

impl StreamReinsPireClient {
    pub fn new(params: &StreamParams, crs: &Digest, rows: usize) -> Result<Self, InferenceError> {
        Ok(Self {
            session: StreamSession::new(params, crs, rows, &SeedSource::OsEntropy)?,
        })
    }

    pub fn params(&self) -> &StreamParams {
        self.session.params()
    }

    pub fn upload(&self) -> &[KskUpload] {
        self.session.upload()
    }

    /// Underlying `StreamSession` for proof-carrying [`crate::verified_receipt::sketch_verify_direct`].
    pub fn session(&self) -> &StreamSession {
        &self.session
    }

    pub fn upload_bytes(&self) -> usize {
        self.session.upload_bytes()
    }

    /// Secret-key reads so far; stays `0` while every response is rejected before decryption.
    pub fn sk_reads(&self) -> u64 {
        self.session.sk_reads()
    }

    /// Encrypt `rows x K` signed `i8` activations: the wire bytes of the query, the query, and the
    /// pending state that [`Self::verify_and_decrypt`] consumes.
    pub fn encrypt(
        &self,
        lp: &StreamLayerParams,
        x_i8: &[i8],
    ) -> Result<(Vec<u8>, StreamQuery, StreamPending), InferenceError> {
        let (query, pending) = self.session.encrypt(lp, x_i8)?;
        Ok((stream_query_bytes(&query), query, pending))
    }

    /// Check the mask digest and the direct relation `b* = B_in W + H' ksk_b` through `sketch`, and
    /// only then decrypt `X W`. `pending` is consumed, so a query decrypts at most once, and the
    /// first failed relation retires `sketch`.
    pub fn verify_and_decrypt(
        &self,
        pending: StreamPending,
        lp: &StreamLayerParams,
        resp: &StreamResponse,
        mask: &StreamMaskPublic,
        sketch: &DirectStreamSketch,
    ) -> Result<Vec<i64>, InferenceError> {
        self.session
            .verify_and_decrypt(pending, lp, resp, mask, sketch)
            .map_err(InferenceError::StreamRejected)
    }
}

// -----------------------------------------------------------------------------------------------
// 3-Tier Thin-Client Spectrum and legacy `DRGSKT03` test fixture (production uses `DRGSKT04`)
// -----------------------------------------------------------------------------------------------

/// Thin-Client Spectrum tier (`--client-tier laptop|mobile|browser`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClientTier {
    /// `Tier L` (Laptop): local read-only `mmap` of `--weights`, zero external sketch needed.
    Laptop,
    /// `Tier M` (Mobile): `--dsketch model.dsketch` (`0 B` trunk weights) + optional local `EdgeSovereignHead` + `SpecBatcher` (`T = 8`).
    Mobile,
    /// `Tier P` (Ultra-Thin Browser/Phone): `--dsketch model.dsketch` only (`0 B` weights), `b*`-only compact wire + Watcher auto-slash on cheat.
    Browser,
}

impl ClientTier {
    pub fn parse(s: &str) -> Result<Self, InferenceError> {
        match s.to_ascii_lowercase().as_str() {
            "laptop" | "l" | "tier-l" => Ok(Self::Laptop),
            "mobile" | "m" | "tier-m" => Ok(Self::Mobile),
            "browser" | "phone" | "p" | "tier-p" => Ok(Self::Browser),
            other => Err(InferenceError::InvalidMatrixDims(format!(
                "unknown --client-tier '{other}' (use laptop|mobile|browser)"
            ))),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Laptop => "laptop(Tier-L)",
            Self::Mobile => "mobile(Tier-M)",
            Self::Browser => "browser(Tier-P)",
        }
    }
}

/// One matrix entry inside a zero-weight [`ModelSketchBundle`] (`DRGSKT03`).
pub struct MatrixSketchEntry {
    pub entry: ManifestEntry,
    pub manifest_path: Vec<[u8; 32]>,
    pub mask_public: StreamMaskPublic,
    /// The layer record with this client's private direct sketch.
    pub sketch: SketchBundle,
}

/// Legacy whole-model `DRGSKT03` fixture. Production uses indexed `DRGSKT04` direct entries;
/// this type is retained only to read old test vectors and has no production encoder.
pub struct ModelSketchBundle {
    pub model_id: u64,
    pub security_bits: u32,
    pub manifest_root: [u8; 32],
    pub signer_pk: [u8; 32],
    pub signature: [u8; 64],
    pub matrices: Vec<MatrixSketchEntry>,
}

/// Magic of the retired one-shot signed bundle. No production encoder or CLI consumer remains.
const SKETCH_BUNDLE_MAGIC: [u8; 8] = *b"DRGSKT03";
const SKETCH_SIGN_DOMAIN: &[u8] = b"DRGSKT03/SIGN/v1";

impl ModelSketchBundle {
    #[cfg(test)]
    pub fn build(
        model_id: u64,
        security: SecurityTier,
        params_override: Option<StreamParams>,
        crs: &[u8; 32],
        max_rows: usize,
        workers: &[Ptq1MatrixWorker],
        signer: Option<&SigningKey>,
    ) -> Result<Self, InferenceError> {
        if workers.is_empty() || workers.len() > dreggference_wire::protocol::MAX_MANIFEST_MATRICES as usize {
            return Err(InferenceError::InvalidMatrixDims(
                "sketch bundle requires 1..=512 matrices".into(),
            ));
        }
        let params = params_override.unwrap_or_else(|| security.stream_profile().params());
        let mut entries = Vec::with_capacity(workers.len());
        for (i, w) in workers.iter().enumerate() {
            entries.push(ManifestEntry {
                matrix_idx: i as u32,
                dim_k: w.k_cols,
                dim_n: w.n_cols,
                matrix_ptq1_root: w.weight_root()?,
            });
        }
        let mroot = manifest_root(sha256, &entries).ok_or_else(|| {
            InferenceError::InvalidMatrixDims("failed to compute ModelManifest root".into())
        })?;
        let mut matrices = Vec::with_capacity(workers.len());
        for (i, w) in workers.iter().enumerate() {
            let (_, mpath) = manifest_tree(sha256, &entries, i).ok_or_else(|| {
                InferenceError::InvalidMatrixDims("failed to compute manifest path".into())
            })?;
            let srv = StreamReinsPireServer::setup(&params, crs, i as u64, w, max_rows)?;
            let sketch = SketchBundle::new(srv.layer.public, srv.build_direct_sketch()?);
            matrices.push(MatrixSketchEntry {
                entry: entries[i],
                manifest_path: mpath,
                mask_public: srv.mask_public,
                sketch,
            });
        }
        let mut bundle = Self {
            model_id,
            security_bits: security.bits(),
            manifest_root: mroot,
            signer_pk: [0; 32],
            signature: [0; 64],
            matrices,
        };
        if let Some(sk) = signer {
            let body = bundle.encode_unsigned_body()?;
            let digest = sha256_parts(&[SKETCH_SIGN_DOMAIN, &body]);
            bundle.signer_pk = sk.verifying_key().to_bytes();
            bundle.signature = sk.sign(&digest).to_bytes();
        }
        Ok(bundle)
    }

    #[cfg(test)]
    fn encode_unsigned_body(&self) -> Result<Vec<u8>, InferenceError> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.model_id.to_le_bytes());
        out.extend_from_slice(&self.security_bits.to_le_bytes());
        out.extend_from_slice(&(self.matrices.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.manifest_root);
        for m in &self.matrices {
            out.extend_from_slice(&m.entry.encode());
            out.push(m.manifest_path.len() as u8);
            for sib in &m.manifest_path {
                out.extend_from_slice(sib);
            }
            // Layer record and direct sketch, then the public mask (58-bit packed).
            let sk = m.sketch.encode();
            out.extend_from_slice(&(sk.len() as u32).to_le_bytes());
            out.extend_from_slice(&sk);
            let (blocks, ring_n) = (m.mask_public.a1.len(), m.sketch.layer.params.n);
            let mut flat_mask = Vec::with_capacity(2 * blocks * ring_n);
            for p1 in &m.mask_public.a1 {
                flat_mask.extend_from_slice(p1);
            }
            for p2 in &m.mask_public.a2 {
                flat_mask.extend_from_slice(p2);
            }
            out.extend_from_slice(&pack_bits(&flat_mask, STREAM_Q_BITS));
        }
        Ok(out)
    }

    #[cfg(test)]
    pub fn write_file(&self, path: &Path) -> Result<usize, InferenceError> {
        let body = self.encode_unsigned_body()?;
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut f = tempfile::NamedTempFile::new_in(dir)?;
        f.write_all(&SKETCH_BUNDLE_MAGIC)?;
        f.write_all(&self.signer_pk)?;
        f.write_all(&self.signature)?;
        f.write_all(&body)?;
        f.as_file().sync_all()?;
        f.persist(path).map_err(|e| e.error)?;
        Ok(8 + 32 + 64 + body.len())
    }

    /// The signature check of a `DRGSKT03` file. The signer key travels in the file, so it proves
    /// nothing by itself: it must equal `pinned_signer`, which the caller holds from elsewhere. A
    /// zero key means "unsigned" and is accepted only when `allow_unsigned` is set; the one caller
    /// sets it to `cfg!(test)`.
    fn check_signer(
        signer_pk: &[u8; 32],
        signature: &[u8; 64],
        body: &[u8],
        pinned_signer: &[u8; 32],
        allow_unsigned: bool,
    ) -> Result<(), InferenceError> {
        let bad = |msg: &str| InferenceError::InvalidMatrixDims(format!("DRGSKT03: {msg}"));
        if signer_pk != pinned_signer {
            return Err(bad("signer is not the pinned key"));
        }
        if *signer_pk == [0; 32] {
            return if allow_unsigned {
                Ok(())
            } else {
                Err(bad("unsigned bundle (zero signer key)"))
            };
        }
        let digest = sha256_parts(&[SKETCH_SIGN_DOMAIN, body]);
        let vk = VerifyingKey::from_bytes(signer_pk)
            .map_err(|_| bad("invalid signer Ed25519 pubkey"))?;
        vk.verify_strict(&digest, &Signature::from_bytes(signature))
            .map_err(|_| bad("Ed25519 signature verification failed"))
    }

    /// `pinned_signer` is the Ed25519 key the caller expects to have signed the file (see
    /// [`Self::check_signer`]). `allow_insecure_test` admits a non-production ring only in a build
    /// with fault injection compiled in.
    pub fn load_file(
        path: &Path,
        pinned_signer: &[u8; 32],
        allow_insecure_test: bool,
    ) -> Result<Self, InferenceError> {
        let allow_insecure_test =
            allow_insecure_test && cfg!(any(test, feature = "fault-injection"));
        let raw = std::fs::read(path)?;
        let bad = |msg: &str| InferenceError::InvalidMatrixDims(format!("DRGSKT03: {msg}"));
        if raw.len() < 8 + 32 + 64 + 8 + 4 + 4 + 32 || raw[..8] != SKETCH_BUNDLE_MAGIC {
            return Err(bad("invalid magic or truncated header"));
        }
        let signer_pk: [u8; 32] = raw[8..40].try_into().unwrap();
        let signature: [u8; 64] = raw[40..104].try_into().unwrap();
        let body = &raw[104..];
        Self::check_signer(&signer_pk, &signature, body, pinned_signer, cfg!(test))?;
        let mut o = 0usize;
        let model_id = u64::from_le_bytes(body[o..o + 8].try_into().unwrap());
        o += 8;
        let security_bits = u32::from_le_bytes(body[o..o + 4].try_into().unwrap());
        o += 4;
        let num_matrices = u32::from_le_bytes(body[o..o + 4].try_into().unwrap()) as usize;
        o += 4;
        let expected_root: [u8; 32] = body[o..o + 32].try_into().unwrap();
        o += 32;
        if num_matrices == 0
            || num_matrices > dreggference_wire::protocol::MAX_MANIFEST_MATRICES as usize
        {
            return Err(bad("invalid num_matrices"));
        }
        let mut matrices = Vec::with_capacity(num_matrices);
        let mut entries = Vec::with_capacity(num_matrices);
        for i in 0..num_matrices {
            if body.len() < o + ManifestEntry::LEN + 1 {
                return Err(bad("truncated matrix entry"));
            }
            let entry = ManifestEntry::decode(&body[o..o + ManifestEntry::LEN])
                .ok_or_else(|| bad("entry decode"))?;
            o += ManifestEntry::LEN;
            if entry.matrix_idx != i as u32 {
                return Err(bad("non-sequential matrix_idx"));
            }
            let path_len = usize::from(body[o]);
            o += 1;
            if body.len() < o + path_len * 32 {
                return Err(bad("truncated manifest path"));
            }
            let mut manifest_path = Vec::with_capacity(path_len);
            for _ in 0..path_len {
                manifest_path.push(body[o..o + 32].try_into().unwrap());
                o += 32;
            }
            if body.len() < o + 4 {
                return Err(bad("truncated sketch"));
            }
            let sk_len = u32::from_le_bytes(body[o..o + 4].try_into().unwrap()) as usize;
            o += 4;
            if body.len() < o + sk_len {
                return Err(bad("truncated sketch"));
            }
            let sketch = SketchBundle::decode(&body[o..o + sk_len])
                .map_err(|e| bad(&format!("sketch: {e:?}")))?;
            o += sk_len;
            let lp = &sketch.layer;
            if !lp.params.is_production() && !allow_insecure_test {
                return Err(bad("refusing non-production ring in sketch bundle"));
            }
            let (blocks, ring_n) = (lp.blocks(), lp.params.n);
            let mask_len = (2 * blocks * ring_n * STREAM_Q_BITS as usize).div_ceil(8);
            if body.len() < o + mask_len {
                return Err(bad("truncated mask_public"));
            }
            let flat_mask = unpack_bits(&body[o..o + mask_len], STREAM_Q_BITS, 2 * blocks * ring_n)
                .filter(|m| m.iter().all(|&v| v < Q_STREAM))
                .ok_or_else(|| bad("non-canonical mask_public"))?;
            o += mask_len;
            let a1 = (0..blocks).map(|b| flat_mask[b * ring_n..(b + 1) * ring_n].to_vec()).collect();
            let a2 = (0..blocks)
                .map(|b| flat_mask[(blocks + b) * ring_n..(blocks + b + 1) * ring_n].to_vec())
                .collect();
            let mask_public = StreamMaskPublic { a1, a2 };
            if stream_mask_digest(&lp.params, &lp.seed, lp.layer, &lp.w_digest, &mask_public)
                != lp.mask_digest
            {
                return Err(bad("StreamMaskPublic digest mismatch"));
            }
            entries.push(entry);
            matrices.push(MatrixSketchEntry {
                entry,
                manifest_path,
                mask_public,
                sketch,
            });
        }
        if o != body.len() {
            return Err(bad("trailing bytes in DRGSKT03 bundle"));
        }
        let computed_root = manifest_root(sha256, &entries)
            .ok_or_else(|| bad("manifest_root computation failed"))?;
        if computed_root != expected_root {
            return Err(bad("ModelManifest root mismatch"));
        }
        Ok(Self {
            model_id,
            security_bits,
            manifest_root: expected_root,
            signer_pk,
            signature,
            matrices,
        })
    }
}

/// Deterministic bigram/fallback drafter used by Mobile (`Tier M`) `SpecBatcher` (`T = 8`).
pub struct RepeatModDrafter {
    pub vocab: u32,
}

impl Drafter for RepeatModDrafter {
    fn candidates(&mut self, path: &[u32], n: usize) -> Vec<u32> {
        let last = path.last().copied().unwrap_or(0);
        (0..n)
            .map(|i| (last.wrapping_add(i as u32 + 1)) % self.vocab.max(1))
            .collect()
    }
}

/// Mobile (`Tier M`) open-weight `EdgeSovereignHead` + constant-shape `SpecBatcher` (`T = 8`, depth 4, branch 2).
pub struct MobileEdgeSpecRunner {
    pub head: EdgeSovereignHead,
    pub batcher: SpecBatcher,
}

impl MobileEdgeSpecRunner {
    pub fn from_ternary(
        codes: &[i8],
        scales: &[f32],
        signs: &[i8],
        vocab: usize,
        hidden: usize,
        pad_token: u32,
    ) -> Result<Self, InferenceError> {
        let weights = EdgeHeadWeights::from_ternary(codes, scales, signs, vocab, hidden)
            .map_err(InferenceError::InvalidMatrixDims)?;
        Ok(Self {
            head: EdgeSovereignHead::new(weights, None),
            batcher: SpecBatcher::new(TreeShape::default_tree(), pad_token),
        })
    }

    /// Build a deterministic open-weight ternary head (`vocab x hidden`, `hidden` multiple of 1024)
    /// for Tier M mobile speculative verification.
    pub fn deterministic_for_dim(vocab: usize, hidden: usize) -> Result<Self, InferenceError> {
        let mut h = TurboShake256::new(0x63);
        h.absorb(b"dreggference/mobile-edge-head/v1")
            .absorb_u64(vocab as u64)
            .absorb_u64(hidden as u64);
        let mut rd = h.reader();
        let codes: Vec<i8> = (0..vocab * hidden)
            .map(|_| (rd.next_byte() % 3) as i8 - 1)
            .collect();
        let scales: Vec<f32> = (0..vocab * hidden / PTQ1_GROUP)
            .map(|_| (1 + (rd.next_byte() % 15)) as f32 / 64.0)
            .collect();
        let signs: Vec<i8> = (0..hidden)
            .map(|_| if rd.next_byte() & 1 == 0 { 1 } else { -1 })
            .collect();
        Self::from_ternary(&codes, &scales, &signs, vocab, hidden, 0)
    }

    pub fn batch_rows(&self) -> usize {
        self.batcher.shape().rows()
    }

    /// Plan a constant-shape `T = 8` verify batch and verify against `T` decrypted trunk hidden rows
    /// (`T x hidden` quantized `i64` outputs scaled to `f32`).
    pub fn verify_spec_batch(&self, root_token: u32, hidden_rows: &[f32]) -> Verified {
        let mut drafter = RepeatModDrafter {
            vocab: self.head.weights.vocab() as u32,
        };
        let batch = self.batcher.plan(root_token, &mut drafter);
        debug_assert_eq!(batch.server_view().rows, DEFAULT_T);
        self.batcher.verify(&batch, &self.head, hidden_rows)
    }
}

// -----------------------------------------------------------------------------------------------
// Owner-Side `llama-dark-pouw` Subprocess Bridge
// -----------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct LlamaDarkPouwBridge {
    pub llama_bin: PathBuf,
    pub model_gguf: PathBuf,
    pub hook_lib: PathBuf,
    pub max_tokens: u32,
    pub security: SecurityTier,
    pub dpw_scheme: String,
    pub extra_args: Vec<String>,
    pub extra_env: Vec<(String, String)>,
}

impl LlamaDarkPouwBridge {
    pub fn new(
        llama_bin: impl Into<PathBuf>,
        model_gguf: impl Into<PathBuf>,
        hook_lib: impl Into<PathBuf>,
        max_tokens: u32,
    ) -> Self {
        Self {
            llama_bin: llama_bin.into(),
            model_gguf: model_gguf.into(),
            hook_lib: hook_lib.into(),
            max_tokens,
            security: SecurityTier::Everyday80,
            dpw_scheme: "lpn".into(),
            extra_args: Vec::new(),
            extra_env: Vec::new(),
        }
    }

    pub fn generate(&self, prompt: &[u8]) -> Result<Vec<u8>, InferenceError> {
        let stats_dir = tempfile::tempdir()?;
        let stats_path = stats_dir.path().join("hook.json");
        let mut cmd = Command::new(&self.llama_bin);
        cmd.arg("-m")
            .arg(&self.model_gguf)
            .args([
                "-ngl",
                "0",
                "-t",
                "1",
                "-f",
                "/dev/stdin",
                "-n",
                &self.max_tokens.to_string(),
                "-no-cnv",
                "--no-display-prompt",
                "--log-disable",
                "--no-warmup",
            ])
            .args(&self.extra_args)
            .env("LLAMA_MUL_MAT_HOOK_LIB", self.hook_lib.canonicalize()?)
            .env("DPW_SCHEME", &self.dpw_scheme)
            .env("DPW_VERIFY_TILES", "1")
            .env("DPW_SECURITY", self.security.bits().to_string())
            .env("DPW_PAD", "128")
            .env("DPW_LAYERS", "all")
            .env("DPW_HEAD", "1")
            .env("DPW_SETTLE", "1")
            .env("DPW_STATS", &stats_path);
        for (k, v) in &self.extra_env {
            if k.starts_with("DPW_") || k == "LLAMA_MUL_MAT_HOOK_LIB" {
                return Err(InferenceError::BlindHook("unsafe hook override".into()));
            }
            cmd.env(k, v);
        }
        cmd.env_remove("DPW_SEED")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());

        let mut child = cmd.spawn()?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(prompt)?;
        }
        let output = child.wait_with_output()?;
        if !output.status.success() {
            return Err(InferenceError::SubprocessFailed {
                status: output.status.code().unwrap_or(-1),
                stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
            });
        }
        let stats: serde_json::Value = serde_json::from_slice(
            &std::fs::read(&stats_path)
                .map_err(|e| InferenceError::BlindHook(e.to_string()))?,
        )
        .map_err(|e| InferenceError::BlindHook(e.to_string()))?;
        let calls = stats["calls"].as_u64().unwrap_or(0);
        let expected_bits = u64::from(self.security.bits());
        if calls == 0
            || stats["settlements"].as_u64() != Some(calls)
            || stats["settlement_failures"].as_u64() != Some(0)
            || stats["route_head"] != true
            || stats["security_bits"].as_u64().unwrap_or(0) < expected_bits
            || stats["tile_verifies"].as_u64().unwrap_or(0) == 0
            || stats["tile_failures"].as_u64() != Some(0)
        {
            return Err(InferenceError::BlindHook(
                "missing or failed masked matrix settlements".into(),
            ));
        }
        Ok(output.stdout)
    }
}

// -----------------------------------------------------------------------------------------------
// Shared Matrix Hashing & Merkle Helpers
// -----------------------------------------------------------------------------------------------

pub(crate) fn sha256_parts(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

pub(crate) fn build_merkle_tree<F>(leaves: &[[u8; 32]], node_fn: F) -> Vec<Vec<[u8; 32]>>
where
    F: Fn(&[u8; 32], &[u8; 32]) -> [u8; 32],
{
    let width = leaves.len().max(1).next_power_of_two();
    let mut level = Vec::with_capacity(width);
    level.extend_from_slice(leaves);
    level.resize(width, [0u8; 32]);
    let mut levels = vec![level];
    while levels.last().expect("non-empty").len() > 1 {
        let prev = levels.last().expect("non-empty");
        let mut next = Vec::with_capacity(prev.len() / 2);
        for pair in prev.chunks_exact(2) {
            next.push(node_fn(&pair[0], &pair[1]));
        }
        levels.push(next);
    }
    levels
}

#[cfg(test)]
#[path = "../tests/bonsai_column/mod.rs"]
pub(crate) mod bonsai_column;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn everyday80_is_the_default_stream_profile() {
        assert_eq!(SecurityTier::default(), SecurityTier::Everyday80);
        let ev = SecurityTier::Everyday80.stream_profile().params();
        assert_eq!((ev.n, ev.q_bits, ev.z_bits, ev.ell), (2048, 58, 8, 8));
        assert_eq!(ev.upload_bytes_per_row(), 118_784);
    }

    fn stream_activations(lp: &StreamLayerParams, salt: usize) -> Vec<i8> {
        let amp = lp.x_abs_max().min(4).max(1) as i8;
        (0..DEFAULT_DIM_K)
            .map(|i| (((i * 13 + salt) % (2 * amp as usize + 1)) as i8) - amp)
            .collect()
    }

    fn assert_exact_product(worker: &Ptq1MatrixWorker, x: &[i8], got: &[i64]) {
        let w = worker.decode_int_weights().unwrap();
        for c in 0..128 {
            let expected: i64 = (0..DEFAULT_DIM_K)
                .map(|k| i64::from(x[k]) * i64::from(w[k * 128 + c]))
                .sum();
            assert_eq!(got[c], expected, "column {c} mismatch");
        }
    }

    #[test]
    fn stream_reinspire_roundtrip_and_tamper_rejected_before_sk_read() {
        let worker = Ptq1MatrixWorker::new(1, 128)
            .unwrap()
            .with_weight_tiles(bonsai_column::packed_weights())
            .unwrap();
        // Fast ring n=16 exercises the full algebra; production Everyday80 n=2048 runs in the
        // release integration tests.
        let params = StreamParams::insecure_test(16);
        let crs = [7u8; 32];
        let server = StreamReinsPireServer::setup(&params, &crs, 0, &worker, 1).unwrap();
        let lp = server.layer.public;
        let x = stream_activations(&lp, 0);

        // A session encrypts a row at most once per layer, and a sketch retires on its first
        // failure, so the tampered and the honest run each get their own session and sketch.
        let bad_client = StreamReinsPireClient::new(&params, &crs, 1).unwrap();
        let bad_sketch = server.build_direct_sketch().unwrap();
        let (qbytes, q, pending) = bad_client.encrypt(&lp, &x).unwrap();
        assert_eq!(stream_query_from_bytes(lp.layer, 1, lp.k, &qbytes).map(|r| r.b), Some(q.b.clone()));
        let pre = server.prestage(bad_client.upload()).unwrap();
        let (resp, _scan) = server.respond(&q, &pre).unwrap();
        let mut tampered = resp.clone();
        tampered.b_star[3] = (tampered.b_star[3] + 1) % Q_STREAM;
        assert!(matches!(
            bad_client.verify_and_decrypt(pending, &lp, &tampered, &server.mask_public, &bad_sketch),
            Err(InferenceError::StreamRejected(StreamReject::Direct))
        ));
        assert_eq!(bad_client.sk_reads(), 0, "a tampered response must never touch sk");
        assert!(bad_sketch.is_retired());

        // The failure retired the sketch: it refuses every later response, even an honest one.
        assert!(!bad_sketch.verify_row(&lp, &vec![0i64; lp.k], &resp.b_star, &bad_client.upload()[0]));

        // Honest run on a fresh session and sketch: exact `X * W`.
        let client = StreamReinsPireClient::new(&params, &crs, 1).unwrap();
        let sketch = server.build_direct_sketch().unwrap();
        let (_, q, pending) = client.encrypt(&lp, &x).unwrap();
        let pre = server.prestage(client.upload()).unwrap();
        let (resp, _scan) = server.respond(&q, &pre).unwrap();
        // The wavefront path and the one-call path agree bit for bit.
        let (one_call, _, mask) = server.layer.respond(&server.weight, &q, client.upload()).unwrap();
        assert!(one_call == resp, "wavefront prestaged b* must be bit-exact");
        assert!(mask == server.mask_public);
        let got = client
            .verify_and_decrypt(pending, &lp, &resp, &server.mask_public, &sketch)
            .unwrap();
        assert_eq!(client.sk_reads(), 1);
        assert!(!sketch.is_retired());
        assert_exact_product(&worker, &x, &got);
    }

    #[test]
    fn stream_query_wire_mmap_loader_and_sketch_bundle_roundtrip() {
        // 1. Exact 58-bit query packing: canonical roundtrip, non-canonical rejection.
        let params = StreamParams::insecure_test(16);
        let q = StreamQuery {
            layer: 3,
            rows: 2,
            k: 3,
            b: vec![0, 1, -1, (Q_STREAM / 2) as i64, -((Q_STREAM / 2) as i64), 123_456_789],
        };
        let bytes = stream_query_bytes(&q);
        assert_eq!(bytes.len(), (6 * STREAM_Q_BITS as usize).div_ceil(8));
        assert_eq!(stream_query_from_bytes(3, 2, 3, &bytes).map(|r| r.b), Some(q.b));
        assert!(stream_query_from_bytes(3, 2, 3, &bytes[1..]).is_none());
        assert!(stream_query_from_bytes(3, 2, 4, &bytes).is_none());

        // 2. mmap Tier-L loader produces identical weights & Merkle root as owned loader.
        let dir = tempfile::tempdir().unwrap();
        let wpath = dir.path().join("weights.ptq1");
        let tiles = bonsai_column::packed_weights();
        std::fs::write(&wpath, &tiles).unwrap();
        let worker_owned = Ptq1MatrixWorker::new(1, 128)
            .unwrap()
            .with_weight_tiles(tiles)
            .unwrap();
        let worker_mmap = Ptq1MatrixWorker::from_mmap(1, DEFAULT_DIM_K as u32, 128, &wpath).unwrap();
        assert!(worker_mmap.is_mmap());
        assert_eq!(
            worker_owned.weight_root().unwrap(),
            worker_mmap.weight_root().unwrap()
        );

        // 3. DRGSKT03 signed zero-weight ModelSketchBundle: write, load twice (a sketch retires on
        //    its first failure), reject a cheat with 0 sk reads, then recover exact X * W.
        let crs = [0x5Au8; 32];
        let sk = SigningKey::from_bytes(&[0x33; 32]);
        let bundle = ModelSketchBundle::build(
            1,
            SecurityTier::Everyday80,
            Some(params),
            &crs,
            1,
            &[worker_mmap.clone()],
            Some(&sk),
        )
        .unwrap();
        let spath = dir.path().join("model.sketch");
        assert!(bundle.write_file(&spath).unwrap() > 0);
        let pinned = sk.verifying_key().to_bytes();
        assert!(ModelSketchBundle::load_file(&spath, &pinned, false).is_err(), "test ring refused as production");
        let cheat_bundle = ModelSketchBundle::load_file(&spath, &pinned, true).unwrap();
        let loaded = ModelSketchBundle::load_file(&spath, &pinned, true).unwrap();
        assert_eq!(loaded.manifest_root, worker_mmap.weight_root().unwrap());
        let mut flipped = std::fs::read(&spath).unwrap();
        *flipped.last_mut().unwrap() ^= 1;
        let bad_path = dir.path().join("bad.sketch");
        std::fs::write(&bad_path, flipped).unwrap();
        assert!(ModelSketchBundle::load_file(&bad_path, &pinned, true).is_err(), "signature covers the body");

        // R1-F2: the key in the file is not a trust root. A bundle validly signed by another key is
        // refused against the pinned one, and an unsigned bundle (zero key) is refused wherever
        // `allow_unsigned` is off, which is every build but this crate's tests.
        let other_sk = SigningKey::from_bytes(&[0x34; 32]);
        let resigned = ModelSketchBundle::build(
            1,
            SecurityTier::Everyday80,
            Some(params),
            &crs,
            1,
            &[worker_mmap.clone()],
            Some(&other_sk),
        )
        .unwrap();
        let resigned_path = dir.path().join("resigned.sketch");
        resigned.write_file(&resigned_path).unwrap();
        assert!(ModelSketchBundle::load_file(&resigned_path, &other_sk.verifying_key().to_bytes(), true).is_ok());
        assert!(ModelSketchBundle::load_file(&resigned_path, &pinned, true).is_err(), "self-asserted signer");
        let unsigned = ModelSketchBundle::build(
            1,
            SecurityTier::Everyday80,
            Some(params),
            &crs,
            1,
            &[worker_mmap.clone()],
            None,
        )
        .unwrap();
        let unsigned_path = dir.path().join("unsigned.sketch");
        unsigned.write_file(&unsigned_path).unwrap();
        let raw = std::fs::read(&unsigned_path).unwrap();
        let (zero_pk, zero_sig, body) = ([0u8; 32], [0u8; 64], &raw[104..]);
        assert_eq!(raw[8..40], zero_pk);
        assert!(ModelSketchBundle::check_signer(&zero_pk, &zero_sig, body, &zero_pk, false).is_err());
        assert!(ModelSketchBundle::check_signer(&zero_pk, &zero_sig, body, &pinned, true).is_err());
        assert!(ModelSketchBundle::check_signer(&zero_pk, &zero_sig, body, &zero_pk, true).is_ok());
        assert!(ModelSketchBundle::load_file(&unsigned_path, &pinned, true).is_err());

        let server = StreamReinsPireServer::setup(&params, &crs, 0, &worker_mmap, 1).unwrap();
        let x = stream_activations(&server.layer.public, 5);
        for (entry, honest) in [(&cheat_bundle.matrices[0], false), (&loaded.matrices[0], true)] {
            let (lp, mask) = (&entry.sketch.layer, &entry.mask_public);
            assert_eq!(*lp, server.layer.public);
            let client = StreamReinsPireClient::new(&params, &crs, 1).unwrap();
            let (_, q, pending) = client.encrypt(lp, &x).unwrap();
            let pre = server.prestage(client.upload()).unwrap();
            let (mut resp, _scan) = server.respond(&q, &pre).unwrap();
            if !honest {
                resp.b_star[17] = (resp.b_star[17] + 1) % Q_STREAM;
                assert!(matches!(
                    client.verify_and_decrypt(pending, lp, &resp, mask, &entry.sketch.sketch),
                    Err(InferenceError::StreamRejected(StreamReject::Direct))
                ));
                assert_eq!(client.sk_reads(), 0, "a tampered response must never touch sk");
            } else {
                let got = client
                    .verify_and_decrypt(pending, lp, &resp, mask, &entry.sketch.sketch)
                    .unwrap();
                assert_eq!(client.sk_reads(), 1);
                assert_exact_product(&worker_owned, &x, &got);
            }
        }

        // 4. Tier M Mobile EdgeSovereignHead + SpecBatcher (T=8) constant-shape verification.
        let runner = MobileEdgeSpecRunner::deterministic_for_dim(64, 1024).unwrap();
        assert_eq!(runner.batch_rows(), DEFAULT_T);
        let hidden = vec![0.125f32; DEFAULT_T * 1024];
        let verified = runner.verify_spec_batch(3, &hidden);
        assert!(!verified.emitted.is_empty());
        assert!(!verified.kept_rows.is_empty());
    }
}

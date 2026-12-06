// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Confidential inference primitives for `dreggference`:
//! - `SecurityTier`: `Everyday80` (`>= 80-bit` quantum Core-SVP, shipping default) and `Standard128` (`--security 128`).
//! - `Ptq1MatrixWorker`: any-width (`K >= 128`, multiple of 128) `PTQ1_0` tiled matmul.
//! - `StageSettledVerifier`: `< 0.2 ms` pre-decrypt zero-weight `p61 x M61 + Q5` Freivalds verifier.
//! - `StreamReinsPireClient` / `StreamReinsPireServer`: Zero-Custodian Hintless mode backed directly
//!   by `dark_pouw::stream_reinspire` (`Everyday80` default: `n = 2048`, `54.0 KiB` upload; `Standard128`: `n = 4096`).
//! - `ThinClientHint` (`TCH1`): reusable zero-weight LWE hint (`Everyday80` default: `D = 1536` for `Q5` /
//!   `D = 1216` for `Q4`; `Standard128`: `D = 2560`), with split X-independent `precompute_pad` + `encrypt_with_pad`.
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
    Q_STREAM, STREAM_Q_BITS,
};
use dark_pouw::xof::{ds as pouw_ds, Digest, SeedSource, Ts};
use dreggference_wire::channel::{
    manifest_root, manifest_tree, sha256, ManifestEntry,
};
use dreggference_wire::col_dispute::{
    decode_signed_i40, dot_ptq1_column_mod_q5, ptq1_block_leaf_hash, PTQ1_BLOCK_BYTES, TILE,
};
use dreggference_wire::protocol::ModelRecord;
use dreggference_wire::{node_hash, TurboShake256, M61, P61, Q5};
use ed25519_dalek::{Signature, Signer as EdSigner, SigningKey, VerifyingKey};
use rand_core::{OsRng, RngCore};
use sha2::{Digest as Sha2Digest, Sha256};
use thiserror::Error;
use zeroize::Zeroizing;

pub const PTJ1_K: usize = 5120;
/// Whether `k` is an input width the node can scan: any multiple of the 128-weight tile, `k >= 128`.
/// The on-chain `PTJ1` court judges only `dreggference_wire::channel::COURT_WIDTHS`; scanning,
/// sketching and serving are not bound to them.
pub fn ptq1_width(k: u32) -> bool {
    k >= TILE as u32 && k as usize % TILE == 0
}
pub const PTJ1_GROUP: usize = TILE; // 128
pub const PTJ1_Q5: i64 = Q5 as i64; // 771_400_770_593
pub const PTJ1_TILE_BYTES: usize = PTJ1_GROUP * (PTQ1_BLOCK_BYTES + 1); // 3,712 B
pub const PTJ1_ROW_DOMAIN: &[u8] = b"dreggference/Bc-i40/v1";
pub const PTJ1_OUTPUT_DOMAIN: &[u8] = b"dreggference/Yq5/v1";
pub const PTJ1_NODE_DOMAIN: &[u8] = b"dreggference/matrix-node/v1";

/// `Everyday80` Q5 thin-client LWE dimension (`>= 80.9b` quantum Core-SVP, default).
pub const EVERYDAY80_LWE_DIM_Q5: usize = 1536;
/// `Everyday80` Q4 thin-client LWE dimension (minimum accepted without `--allow-insecure-test-dim`).
pub const EVERYDAY80_LWE_DIM_Q4: usize = 1216;
/// `Standard128` Q5 thin-client LWE dimension (`--security 128`).
pub const STANDARD128_LWE_DIM: usize = 2560;
/// Default thin-client LWE dimension (`Everyday80` Q5: `D = 1536`).
pub const DEFAULT_THIN_LWE_DIM: usize = EVERYDAY80_LWE_DIM_Q5;
/// Maximum rows masked under one thin-client secret key (`2^16`).
pub const THIN_CLIENT_SAMPLE_CAP: u64 = 1 << 16;
/// Number of independent probes per modulus (`p61`, `M61`, `Q5`) in [`StageSettledVerifier`].
pub const STAGE_SETTLED_PROBES: usize = 4;

/// Shipping post-quantum security tier (`Everyday80` is the default across CLI, SDK, and node).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SecurityTier {
    /// `>= 80-bit` quantum Core-SVP (`StreamReinsPIRe n = 2048`, `TCH1 D = 1536` Q5 / `1216` Q4).
    #[default]
    Everyday80,
    /// `>= 128-bit` quantum Core-SVP opt-in (`StreamReinsPIRe n = 4096`, `TCH1 D = 2560` Q5).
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

    pub fn thin_lwe_dim_q5(self) -> usize {
        match self {
            Self::Everyday80 => EVERYDAY80_LWE_DIM_Q5,
            Self::Standard128 => STANDARD128_LWE_DIM,
        }
    }

    pub fn thin_lwe_dim_q4(self) -> usize {
        match self {
            Self::Everyday80 => EVERYDAY80_LWE_DIM_Q4,
            Self::Standard128 => STANDARD128_LWE_DIM,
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
        Self::new_with_k(m_rows, PTJ1_K as u32, n_cols)
    }

    /// Construct a worker for any width `K >= 128` that is a multiple of 128.
    pub fn new_with_k(m_rows: u32, k_cols: u32, n_cols: u32) -> Result<Self, InferenceError> {
        if m_rows == 0 || !ptq1_width(k_cols) || n_cols == 0 || (n_cols as usize) % PTJ1_GROUP != 0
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
        let expected = (k_cols as usize / PTJ1_GROUP)
            * (n_cols as usize / PTJ1_GROUP)
            * PTJ1_TILE_BYTES;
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
        let k_tiles = self.k_cols as usize / PTJ1_GROUP;
        let n_tiles = self.n_cols as usize / PTJ1_GROUP;
        let expected = k_tiles * n_tiles * PTJ1_TILE_BYTES;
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
        let k_tiles = self.k_cols as usize / PTJ1_GROUP;
        let tile_cols = self.n_cols as usize / PTJ1_GROUP;
        let tiles = self.weight_tiles().chunks_exact(PTJ1_TILE_BYTES);
        if tiles.len() != k_tiles * tile_cols {
            return Err(InferenceError::InvalidMatrixDims(
                "registered weight tiles required".into(),
            ));
        }
        let w_leaves: Vec<_> = tiles
            .enumerate()
            .map(|(i, tile)| {
                let (blocks, scales) = tile.split_at(PTJ1_GROUP * PTQ1_BLOCK_BYTES);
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
            || model.dim_r as usize != PTJ1_GROUP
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
        let width = self.n_cols as usize / PTJ1_GROUP;
        for (i, tile) in self.weight_tiles().chunks_exact(PTJ1_TILE_BYTES).enumerate() {
            let (blocks, scales) = tile.split_at(PTJ1_GROUP * PTQ1_BLOCK_BYTES);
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
        let k_tiles = k / PTJ1_GROUP;
        let tile_cols = n / PTJ1_GROUP;
        let tiles: Vec<_> = self.weight_tiles().chunks_exact(PTJ1_TILE_BYTES).collect();
        if tiles.len() != k_tiles * tile_cols {
            return Err(InferenceError::InvalidMatrixDims(
                "registered weight tiles required".into(),
            ));
        }
        let mut out = vec![0i16; k * n];
        for bj in 0..tile_cols {
            for col_in_tile in 0..PTJ1_GROUP {
                let c = bj * PTJ1_GROUP + col_in_tile;
                for bl in 0..k_tiles {
                    let tile = tiles[bl * tile_cols + bj];
                    let packed = &tile
                        [col_in_tile * PTQ1_BLOCK_BYTES..(col_in_tile + 1) * PTQ1_BLOCK_BYTES];
                    let scale = i16::from(tile[PTJ1_GROUP * PTQ1_BLOCK_BYTES + col_in_tile] as i8);
                    let mut row = bl * PTJ1_GROUP;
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
                    debug_assert_eq!(row, (bl + 1) * PTJ1_GROUP);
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

    /// Exact `Y = B * W mod Q5` and wrap quotient `Z` (`exact == Y + Q5 * Z`) for signed-i40 rows.
    pub fn eval_q5_with_wrap(
        &self,
        b_i40: &[u8],
        m_rows: usize,
    ) -> Result<(Vec<u64>, Vec<i64>), InferenceError> {
        let k = self.k_cols as usize;
        let n = self.n_cols as usize;
        if m_rows == 0 || b_i40.len() != m_rows * 5 * k {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "expected {} signed-i40 bytes for {m_rows}x{k}, got {}",
                m_rows * 5 * k,
                b_i40.len()
            )));
        }
        let w = self.decode_int_weights()?;
        let q = PTJ1_Q5 as i128;
        let mut y_q5 = vec![0u64; m_rows * n];
        let mut z_wrap = vec![0i64; m_rows * n];
        let mut acc = vec![0i128; n];
        for r in 0..m_rows {
            acc.fill(0);
            let row = &b_i40[r * 5 * k..(r + 1) * 5 * k];
            for (ki, word) in row.chunks_exact(5).enumerate() {
                let bv = i128::from(signed_i40(word));
                if bv == 0 {
                    continue;
                }
                let w_row = &w[ki * n..(ki + 1) * n];
                for c in 0..n {
                    acc[c] += bv * i128::from(w_row[c]);
                }
            }
            for c in 0..n {
                let rem = acc[c].rem_euclid(q);
                y_q5[r * n + c] = rem as u64;
                z_wrap[r * n + c] = ((acc[c] - rem) / q) as i64;
            }
        }
        Ok((y_q5, z_wrap))
    }
}

// -----------------------------------------------------------------------------------------------
// Zero-Weight Pre-Decrypt `StageSettledVerifier` (`p61 x M61 + Q5` Freivalds, < 0.2 ms)
// -----------------------------------------------------------------------------------------------

#[inline(always)]
fn red_m61(x: u128) -> u64 {
    let r = (x & (M61 as u128)) + (x >> 61);
    let r = (r & (M61 as u128)) + (r >> 61);
    let r = r as u64;
    if r >= M61 {
        r - M61
    } else {
        r
    }
}

fn expand_uniform_mod(seed: &[u8; 32], domain: &[u8], modulus: u64, count: usize) -> Vec<u64> {
    let threshold = modulus.wrapping_neg() % modulus;
    let mut h = TurboShake256::new(0x5B);
    h.absorb(domain).absorb(seed).absorb_u64(modulus);
    let mut rd = h.reader();
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let mut buf = [0u8; 8];
        for b in &mut buf {
            *b = rd.next_byte();
        }
        let v = u64::from_le_bytes(buf);
        if v >= threshold {
            out.push(v % modulus);
        }
    }
    out
}

/// Precomputed zero-weight dual-prime `Settled` (`p61 x M61`) + `Q5` Freivalds verifier.
/// Verifies `B * (W * R) == (Y + Q5 * Z) * R` over `p61` and `M61`, and `B * (W * R) == Y * R`
/// over `Q5` strictly before decryption or payment signing (`0 B` model weights online).
#[derive(Clone)]
pub struct StageSettledVerifier {
    pub stage_idx: usize,
    pub worker_pk: [u8; 32],
    pub weight_root: [u8; 32],
    pub k_cols: usize,
    pub n_cols: usize,
    r_seed: Option<Zeroizing<[u8; 32]>>,
    r_p61: Zeroizing<Vec<u64>>,
    wr_p61: Zeroizing<Vec<u64>>,
    r_m61: Zeroizing<Vec<u64>>,
    wr_m61: Zeroizing<Vec<u64>>,
    r_q5: Zeroizing<Vec<u64>>,
    wr_q5: Zeroizing<Vec<u64>>,
}

impl StageSettledVerifier {
    pub fn precompute(
        stage_idx: usize,
        worker_pk: [u8; 32],
        worker: &Ptq1MatrixWorker,
    ) -> Result<Self, InferenceError> {
        let weight_root = worker.weight_root()?;
        let k_cols = worker.k_cols as usize;
        let n = worker.n_cols as usize;
        let w = worker.decode_int_weights()?;

        let mut seed = Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut *seed);

        let r_p61 = Zeroizing::new(expand_uniform_mod(
            &seed,
            b"dreggference/stage-settled/p61",
            P61,
            n * STAGE_SETTLED_PROBES,
        ));
        let r_m61 = Zeroizing::new(expand_uniform_mod(
            &seed,
            b"dreggference/stage-settled/m61",
            M61,
            n * STAGE_SETTLED_PROBES,
        ));
        let r_q5 = Zeroizing::new(expand_uniform_mod(
            &seed,
            b"dreggference/stage-settled/q5",
            Q5,
            n * STAGE_SETTLED_PROBES,
        ));

        let mut wr_p61 = Zeroizing::new(vec![0u64; k_cols * STAGE_SETTLED_PROBES]);
        let mut wr_m61 = Zeroizing::new(vec![0u64; k_cols * STAGE_SETTLED_PROBES]);
        let mut wr_q5 = Zeroizing::new(vec![0u64; k_cols * STAGE_SETTLED_PROBES]);

        let p61_i = P61 as i128;
        let m61_i = M61 as i128;
        let q5_i = PTJ1_Q5 as i128;
        for k in 0..k_cols {
            let w_row = &w[k * n..(k + 1) * n];
            let mut acc_p = [0i128; STAGE_SETTLED_PROBES];
            let mut acc_m = [0i128; STAGE_SETTLED_PROBES];
            let mut acc_q = [0i128; STAGE_SETTLED_PROBES];
            for c in 0..n {
                let wv = i128::from(w_row[c]);
                if wv == 0 {
                    continue;
                }
                let off = c * STAGE_SETTLED_PROBES;
                for t in 0..STAGE_SETTLED_PROBES {
                    acc_p[t] += wv * (r_p61[off + t] as i128);
                    acc_m[t] += wv * (r_m61[off + t] as i128);
                    acc_q[t] += wv * (r_q5[off + t] as i128);
                }
            }
            let dst = k * STAGE_SETTLED_PROBES;
            for t in 0..STAGE_SETTLED_PROBES {
                wr_p61[dst + t] = acc_p[t].rem_euclid(p61_i) as u64;
                wr_m61[dst + t] = acc_m[t].rem_euclid(m61_i) as u64;
                wr_q5[dst + t] = acc_q[t].rem_euclid(q5_i) as u64;
            }
        }

        Ok(Self {
            stage_idx,
            worker_pk,
            weight_root,
            k_cols,
            n_cols: n,
            r_seed: Some(seed),
            r_p61,
            wr_p61,
            r_m61,
            wr_m61,
            r_q5,
            wr_q5,
        })
    }

    /// Encode into a compact seed-backed binary blob (stores `r_seed` + `wr_*` only, half the size of `SSV1`).
    pub fn encode_compact(&self, out: &mut Vec<u8>) -> Result<(), InferenceError> {
        let Some(ref seed) = self.r_seed else {
            return Err(InferenceError::InvalidMatrixDims(
                "StageSettledVerifier lacks seed for compact bundle encoding".into(),
            ));
        };
        out.extend_from_slice(&(self.stage_idx as u32).to_le_bytes());
        out.extend_from_slice(&self.worker_pk);
        out.extend_from_slice(&self.weight_root);
        out.extend_from_slice(&(self.k_cols as u32).to_le_bytes());
        out.extend_from_slice(&(self.n_cols as u32).to_le_bytes());
        out.extend_from_slice(seed.as_slice());
        for slice in [
            self.wr_p61.as_slice(),
            self.wr_m61.as_slice(),
            self.wr_q5.as_slice(),
        ] {
            for &v in slice {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        Ok(())
    }

    pub fn decode_compact(src: &[u8]) -> Result<(Self, usize), InferenceError> {
        let bad = || InferenceError::InvalidMatrixDims("corrupt compact StageSettledVerifier".into());
        if src.len() < 4 + 32 + 32 + 4 + 4 + 32 {
            return Err(bad());
        }
        let mut o = 0usize;
        let stage_idx = u32::from_le_bytes(src[o..o + 4].try_into().unwrap()) as usize;
        o += 4;
        let worker_pk: [u8; 32] = src[o..o + 32].try_into().unwrap();
        o += 32;
        let weight_root: [u8; 32] = src[o..o + 32].try_into().unwrap();
        o += 32;
        let k_cols = u32::from_le_bytes(src[o..o + 4].try_into().unwrap()) as usize;
        o += 4;
        let n_cols = u32::from_le_bytes(src[o..o + 4].try_into().unwrap()) as usize;
        o += 4;
        if !ptq1_width(k_cols as u32) || n_cols == 0 || n_cols % PTJ1_GROUP != 0 {
            return Err(bad());
        }
        let mut seed = Zeroizing::new([0u8; 32]);
        seed.copy_from_slice(&src[o..o + 32]);
        o += 32;
        let wr_len = k_cols * STAGE_SETTLED_PROBES;
        let need = o + 3 * wr_len * 8;
        if src.len() < need {
            return Err(bad());
        }
        let mut read_wr = |max: u64| -> Result<Zeroizing<Vec<u64>>, InferenceError> {
            let mut out = Zeroizing::new(Vec::with_capacity(wr_len));
            for _ in 0..wr_len {
                let v = u64::from_le_bytes(src[o..o + 8].try_into().unwrap());
                o += 8;
                if v >= max {
                    return Err(bad());
                }
                out.push(v);
            }
            Ok(out)
        };
        let wr_p61 = read_wr(P61)?;
        let wr_m61 = read_wr(M61)?;
        let wr_q5 = read_wr(Q5)?;
        let r_p61 = Zeroizing::new(expand_uniform_mod(
            &seed,
            b"dreggference/stage-settled/p61",
            P61,
            n_cols * STAGE_SETTLED_PROBES,
        ));
        let r_m61 = Zeroizing::new(expand_uniform_mod(
            &seed,
            b"dreggference/stage-settled/m61",
            M61,
            n_cols * STAGE_SETTLED_PROBES,
        ));
        let r_q5 = Zeroizing::new(expand_uniform_mod(
            &seed,
            b"dreggference/stage-settled/q5",
            Q5,
            n_cols * STAGE_SETTLED_PROBES,
        ));
        Ok((
            Self {
                stage_idx,
                worker_pk,
                weight_root,
                k_cols,
                n_cols,
                r_seed: Some(seed),
                r_p61,
                wr_p61,
                r_m61,
                wr_m61,
                r_q5,
                wr_q5,
            },
            o,
        ))
    }

    /// Persist zero-weight `SSV1` verifier to disk so online clients need `0 B` of model weights.
    pub fn write_file(&self, path: &Path) -> Result<(), InferenceError> {
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut f = tempfile::NamedTempFile::new_in(dir)?;
        f.write_all(b"SSV1")?;
        f.write_all(&self.worker_pk)?;
        f.write_all(&self.weight_root)?;
        f.write_all(&(self.k_cols as u32).to_le_bytes())?;
        f.write_all(&(self.n_cols as u32).to_le_bytes())?;
        for slice in [
            self.r_p61.as_slice(),
            self.wr_p61.as_slice(),
            self.r_m61.as_slice(),
            self.wr_m61.as_slice(),
            self.r_q5.as_slice(),
            self.wr_q5.as_slice(),
        ] {
            for &v in slice {
                f.write_all(&v.to_le_bytes())?;
            }
        }
        f.as_file().sync_all()?;
        f.persist(path).map_err(|e| e.error)?;
        Ok(())
    }

    pub fn load_file(path: &Path) -> Result<Self, InferenceError> {
        use std::io::Read;
        let bad = || InferenceError::InvalidMatrixDims("corrupt SSV1 settled verifier file".into());
        let mut file = std::fs::File::open(path)?;
        let mut hdr = [0u8; 76];
        file.read_exact(&mut hdr)?;
        if &hdr[..4] != b"SSV1" {
            return Err(bad());
        }
        let worker_pk: [u8; 32] = hdr[4..36].try_into().unwrap();
        let weight_root: [u8; 32] = hdr[36..68].try_into().unwrap();
        let k_cols = u32::from_le_bytes(hdr[68..72].try_into().unwrap()) as usize;
        let n_cols = u32::from_le_bytes(hdr[72..76].try_into().unwrap()) as usize;
        if !ptq1_width(k_cols as u32) || n_cols == 0 || n_cols % PTJ1_GROUP != 0 {
            return Err(bad());
        }
        let r_len = n_cols * STAGE_SETTLED_PROBES;
        let wr_len = k_cols * STAGE_SETTLED_PROBES;
        let expected_bytes = 76u64 + 3 * ((r_len + wr_len) as u64) * 8;
        if file.metadata()?.len() != expected_bytes {
            return Err(bad());
        }
        let mut reader = std::io::BufReader::new(file);
        let mut read_vec = |len: usize, max: u64| -> Result<Zeroizing<Vec<u64>>, InferenceError> {
            let mut out = Zeroizing::new(Vec::with_capacity(len));
            let mut w = [0u8; 8];
            for _ in 0..len {
                reader.read_exact(&mut w)?;
                let v = u64::from_le_bytes(w);
                if v >= max {
                    return Err(bad());
                }
                out.push(v);
            }
            Ok(out)
        };
        let r_p61 = read_vec(r_len, P61)?;
        let wr_p61 = read_vec(wr_len, P61)?;
        let r_m61 = read_vec(r_len, M61)?;
        let wr_m61 = read_vec(wr_len, M61)?;
        let r_q5 = read_vec(r_len, Q5)?;
        let wr_q5 = read_vec(wr_len, Q5)?;
        Ok(Self {
            stage_idx: 0,
            worker_pk,
            weight_root,
            k_cols,
            n_cols,
            r_seed: None,
            r_p61,
            wr_p61,
            r_m61,
            wr_m61,
            r_q5,
            wr_q5,
        })
    }

    /// Verify pre-decrypt `Settled` (`p61 x M61 + Q5` Freivalds). Returns `Ok(())` if every row
    /// passes all 3 moduli, or `Err(bad_row)` pinpointing the exact corrupted row.
    pub fn verify_handoff(
        &self,
        b_i40: &[u8],
        y_q5: &[u64],
        z_wrap: &[i64],
        m_rows: usize,
    ) -> Result<(), usize> {
        let k_cols = self.k_cols;
        let n = self.n_cols;
        if m_rows == 0
            || b_i40.len() != m_rows * 5 * k_cols
            || y_q5.len() != m_rows * n
            || z_wrap.len() != m_rows * n
        {
            return Err(0);
        }
        let p61_i = P61 as i128;
        let m61_i = M61 as i128;
        let q5_i = PTJ1_Q5 as i128;
        for r in 0..m_rows {
            let row_b = &b_i40[r * 5 * k_cols..(r + 1) * 5 * k_cols];
            let row_y = &y_q5[r * n..(r + 1) * n];
            let row_z = &z_wrap[r * n..(r + 1) * n];
            if row_y.iter().any(|&v| v >= Q5) {
                return Err(r);
            }
            let mut lp = [0i128; STAGE_SETTLED_PROBES];
            let mut lm = [0i128; STAGE_SETTLED_PROBES];
            let mut lq = [0i128; STAGE_SETTLED_PROBES];
            for (k, word) in row_b.chunks_exact(5).enumerate() {
                let bv = i128::from(signed_i40(word));
                if bv == 0 {
                    continue;
                }
                let off = k * STAGE_SETTLED_PROBES;
                for t in 0..STAGE_SETTLED_PROBES {
                    lp[t] = (lp[t] + (bv % p61_i) * (self.wr_p61[off + t] as i128)) % p61_i;
                    lm[t] = (lm[t] + (bv % m61_i) * (self.wr_m61[off + t] as i128)) % m61_i;
                    lq[t] = (lq[t] + bv * (self.wr_q5[off + t] as i128)) % q5_i;
                }
            }
            let mut rp = [0i128; STAGE_SETTLED_PROBES];
            let mut rm = [0i128; STAGE_SETTLED_PROBES];
            let mut rq = [0u128; STAGE_SETTLED_PROBES];
            for c in 0..n {
                let exact_cell = (row_y[c] as i128) + q5_i * (row_z[c] as i128);
                let cell_p = exact_cell.rem_euclid(p61_i);
                let cell_m = exact_cell.rem_euclid(m61_i);
                let yv = row_y[c] as u128;
                let off = c * STAGE_SETTLED_PROBES;
                for t in 0..STAGE_SETTLED_PROBES {
                    rp[t] = (rp[t] + cell_p * (self.r_p61[off + t] as i128)) % p61_i;
                    rm[t] = (rm[t] + cell_m * (self.r_m61[off + t] as i128)) % m61_i;
                    rq[t] += yv * (self.r_q5[off + t] as u128);
                }
            }
            for t in 0..STAGE_SETTLED_PROBES {
                let lp_u = lp[t].rem_euclid(p61_i) as u64;
                let rp_u = rp[t].rem_euclid(p61_i) as u64;
                let lm_u = red_m61(lm[t].rem_euclid(m61_i) as u128);
                let rm_u = red_m61(rm[t].rem_euclid(m61_i) as u128);
                let lq_u = lq[t].rem_euclid(q5_i) as u64;
                let rq_u = (rq[t] % (Q5 as u128)) as u64;
                if lp_u != rp_u || lm_u != rm_u || lq_u != rq_u {
                    return Err(r);
                }
            }
        }
        Ok(())
    }

    /// Run pre-decrypt `Settled` verification and emit an unforgeable [`SettledOutputCert`]
    /// authorizing [`ThinClientHint::unmask`].
    pub fn certify_output<'a>(
        &self,
        b_i40: &[u8],
        y_q5: &'a [u64],
        z_wrap: &[i64],
        m_rows: usize,
    ) -> Result<SettledOutputCert<'a>, usize> {
        self.verify_handoff(b_i40, y_q5, z_wrap, m_rows)?;
        Ok(SettledOutputCert {
            weight_root: self.weight_root,
            input_root: compute_rows_merkle_root(b_i40, self.k_cols),
            output_root: compute_output_merkle_root(y_q5, self.n_cols),
            n_cols: self.n_cols,
            masked_y_q5: y_q5,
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
    h.absorb(b"dark-pouw/stream-reinspire/mask/v1")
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
// Zero-Weight `DRGSKT02` Sketch Bundle (`export-sketch`) and 3-Tier Thin-Client Spectrum
// -----------------------------------------------------------------------------------------------

/// Thin-Client Spectrum tier (`--client-tier laptop|mobile|browser`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClientTier {
    /// `Tier L` (Laptop): local read-only `mmap` of `--weights`, zero external sketch needed.
    Laptop,
    /// `Tier M` (Mobile): `--sketch model.sketch` (`0 B` trunk weights) + optional local `EdgeSovereignHead` + `SpecBatcher` (`T = 8`).
    Mobile,
    /// `Tier P` (Ultra-Thin Browser/Phone): `--sketch model.sketch` only (`0 B` weights), `b*`-only compact wire + Watcher auto-slash on cheat.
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

/// One matrix entry inside a zero-weight [`ModelSketchBundle`] (`DRGSKT02`).
pub struct MatrixSketchEntry {
    pub entry: ManifestEntry,
    pub manifest_path: Vec<[u8; 32]>,
    pub mask_public: StreamMaskPublic,
    /// The layer record with this client's private direct sketch.
    pub sketch: SketchBundle,
    pub settled_verifier: StageSettledVerifier,
}

/// Compact signed/pinned client verification sketch bundle (`DRGSKT02`, **`0 B` raw weights**!).
/// Enables `Tier M` (Mobile) and `Tier P` (Browser/Phone) clients to run full pre-decrypt
/// `StreamReinsPIRe-PTQ1` (`b*`-only happy path) AND generate `ModelManifest` Watcher evidence
/// without downloading `15 GB` model weights.
pub struct ModelSketchBundle {
    pub model_id: u64,
    pub security_bits: u32,
    pub manifest_root: [u8; 32],
    pub signer_pk: [u8; 32],
    pub signature: [u8; 64],
    pub matrices: Vec<MatrixSketchEntry>,
}

const SKETCH_BUNDLE_MAGIC: [u8; 8] = *b"DRGSKT02";
const SKETCH_SIGN_DOMAIN: &[u8] = b"DRGSKT02/SIGN/v1";

impl ModelSketchBundle {
    pub fn build(
        model_id: u64,
        security: SecurityTier,
        params_override: Option<StreamParams>,
        crs: &[u8; 32],
        max_rows: usize,
        worker_pk: [u8; 32],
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
            let settled_verifier = StageSettledVerifier::precompute(i, worker_pk, w)?;
            matrices.push(MatrixSketchEntry {
                entry: entries[i],
                manifest_path: mpath,
                mask_public: srv.mask_public,
                sketch,
                settled_verifier,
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
            // compact StageSettledVerifier
            m.settled_verifier.encode_compact(&mut out)?;
        }
        Ok(out)
    }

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

    pub fn load_file(path: &Path, allow_insecure_test: bool) -> Result<Self, InferenceError> {
        let raw = std::fs::read(path)?;
        let bad = |msg: &str| InferenceError::InvalidMatrixDims(format!("DRGSKT02: {msg}"));
        if raw.len() < 8 + 32 + 64 + 8 + 4 + 4 + 32 || raw[..8] != SKETCH_BUNDLE_MAGIC {
            return Err(bad("invalid magic or truncated header"));
        }
        let signer_pk: [u8; 32] = raw[8..40].try_into().unwrap();
        let signature: [u8; 64] = raw[40..104].try_into().unwrap();
        let body = &raw[104..];
        if signer_pk != [0; 32] {
            let digest = sha256_parts(&[SKETCH_SIGN_DOMAIN, body]);
            let vk = VerifyingKey::from_bytes(&signer_pk)
                .map_err(|_| bad("invalid signer Ed25519 pubkey"))?;
            vk.verify_strict(&digest, &Signature::from_bytes(&signature))
                .map_err(|_| bad("Ed25519 signature verification failed"))?;
        }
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
            let (settled_verifier, used_sv) = StageSettledVerifier::decode_compact(&body[o..])?;
            o += used_sv;
            if settled_verifier.weight_root != entry.matrix_ptq1_root
                || settled_verifier.k_cols != entry.dim_k as usize
                || settled_verifier.n_cols != entry.dim_n as usize
            {
                return Err(bad("StageSettledVerifier does not match ManifestEntry"));
            }
            entries.push(entry);
            matrices.push(MatrixSketchEntry {
                entry,
                manifest_path,
                mask_public,
                sketch,
                settled_verifier,
            });
        }
        if o != body.len() {
            return Err(bad("trailing bytes in DRGSKT02 bundle"));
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
        let scales: Vec<f32> = (0..vocab * hidden / PTJ1_GROUP)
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
// Reusable Zero-Weight Thin-Client Hint (`TCH1`, `Everyday80` `D=1536` Default / `Standard128` `D=2560`)
// -----------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct MaskedMatrixInput {
    pub public_b_i40: Vec<u8>,
    pub input_root: [u8; 32],
}

pub struct ThinClientUnmaskHandle {
    pub seed_a: Zeroizing<[u8; 32]>,
    a_mat: Zeroizing<Vec<u64>>,
    au_mask_q5: Option<Zeroizing<Vec<u64>>>,
    pub input_root: [u8; 32],
    pub m_rows: usize,
    pub n_cols: usize,
    pub delta: u64,
    pub weight_root: [u8; 32],
}

pub struct PrecomputedLwePad {
    pub pad_id: [u8; 32],
    pub weight_root: [u8; 32],
    pub m_rows: usize,
    pub k_cols: usize,
    pub n_cols: usize,
    pub delta: u64,
    pub row_counter_base: u64,
    seed_a: Zeroizing<[u8; 32]>,
    a_mat: Zeroizing<Vec<u64>>,
    b_mask_q5: Zeroizing<Vec<u64>>,
    au_mask_q5: Zeroizing<Vec<u64>>,
}

/// Unforgeable token attesting that `masked_y_q5` passed pre-decrypt `Settled` verification
/// before [`ThinClientHint::unmask`] touches secret hint material `U = S * W`.
#[derive(Clone, Debug)]
pub struct SettledOutputCert<'a> {
    weight_root: [u8; 32],
    input_root: [u8; 32],
    output_root: [u8; 32],
    n_cols: usize,
    masked_y_q5: &'a [u64],
}

impl SettledOutputCert<'_> {
    pub fn output_root(&self) -> [u8; 32] {
        self.output_root
    }
}

/// Reusable thin-client weight hint (`U = S * W mod Q5`, `d x N`, `0 B` model weights online).
/// Defaults to `Everyday80` (`D = 1536` for `Q5`; minimum `D = 1216` for `Q4` without
/// `--allow-insecure-test-dim`), with `Standard128` (`D = 2560`) via `SecurityTier::Standard128`.
pub struct ThinClientHint {
    pub weight_root: [u8; 32],
    pub k_cols: u32,
    pub n_cols: u32,
    pub lwe_dim: u32,
    pub delta: u64,
    pub col_l1_max: u64,
    sk_seed: Zeroizing<[u8; 32]>,
    pub row_counter: u64,
    hint_u: Zeroizing<Vec<u64>>,
}

fn expand_ternary_s_row(sk_seed: &[u8; 32], d_idx: usize, k_cols: usize) -> Vec<i8> {
    let mut h = TurboShake256::new(0x56);
    h.absorb(b"dreggference/thin-hint/S/v1")
        .absorb(sk_seed)
        .absorb_u64(d_idx as u64);
    let mut st = h.reader();
    let mut row = vec![0i8; k_cols];
    for v in &mut row {
        let b = loop {
            let x = st.next_byte();
            if x < 252 {
                break x % 6;
            }
        };
        *v = match b {
            0 => -1,
            1 => 1,
            _ => 0,
        };
    }
    row
}

fn expand_uniform_q5_mat(seed_a: &[u8; 32], rows: usize, cols: usize) -> Vec<u64> {
    let threshold = Q5.wrapping_neg() % Q5;
    let mut out = vec![0u64; rows * cols];
    for r in 0..rows {
        let mut h = TurboShake256::new(0x57);
        h.absorb(b"dreggference/thin-hint/A/v1")
            .absorb(seed_a)
            .absorb_u64(r as u64);
        let mut st = h.reader();
        for c in 0..cols {
            let v = loop {
                let mut bytes = [0u8; 8];
                for b in &mut bytes {
                    *b = st.next_byte();
                }
                let sample = u64::from_le_bytes(bytes);
                if sample >= threshold {
                    break sample % Q5;
                }
            };
            out[r * cols + c] = v;
        }
    }
    out
}

fn round_div_i128(v: i128, delta: i128) -> i64 {
    let half = delta / 2;
    let q = if v >= 0 {
        (v + half) / delta
    } else {
        -((-v + half) / delta)
    };
    q as i64
}

impl ThinClientHint {
    pub fn precompute(worker: &Ptq1MatrixWorker, tier: SecurityTier) -> Result<Self, InferenceError> {
        Self::precompute_with_policy(worker, tier.thin_lwe_dim_q5(), false)
    }

    /// Precompute a reusable thin-client hint `U = S * W mod Q5`. Refuses `lwe_dim < 1216`
    /// (`Everyday80` Q4 floor) unless `allow_insecure_test_dim` is explicitly enabled.
    pub fn precompute_with_policy(
        worker: &Ptq1MatrixWorker,
        lwe_dim: usize,
        allow_insecure_test_dim: bool,
    ) -> Result<Self, InferenceError> {
        let k_cols = worker.k_cols as usize;
        if lwe_dim == 0 || lwe_dim >= k_cols {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "lwe_dim must lie in 1..{k_cols}, got {lwe_dim}"
            )));
        }
        if !allow_insecure_test_dim && lwe_dim < EVERYDAY80_LWE_DIM_Q4 {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "refusing insecure LWE dimension {lwe_dim} < Everyday80 floor ({EVERYDAY80_LWE_DIM_Q4}); \
                 pass --allow-insecure-test-dim only for local tests"
            )));
        }
        let weight_root = worker.weight_root()?;
        let n = worker.n_cols as usize;
        let w = worker.decode_int_weights()?;
        let mut col_l1_max = 0u64;
        for c in 0..n {
            let mut l1 = 0u64;
            for k in 0..k_cols {
                l1 += w[k * n + c].unsigned_abs() as u64;
            }
            col_l1_max = col_l1_max.max(l1);
        }
        let delta = 2u64.saturating_mul(col_l1_max).saturating_add(1);
        if 2u128 * (delta as u128) >= PTJ1_Q5 as u128 {
            return Err(InferenceError::InvalidMatrixDims(
                "weight L1 norm exceeds Q5 headroom".into(),
            ));
        }

        let mut sk_seed = Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut *sk_seed);

        let mut hint_u = Zeroizing::new(vec![0u64; lwe_dim * n]);
        let mut acc = vec![0i64; n];
        for d in 0..lwe_dim {
            let s_row = expand_ternary_s_row(&sk_seed, d, k_cols);
            acc.fill(0);
            for k in 0..k_cols {
                let sv = s_row[k];
                if sv == 0 {
                    continue;
                }
                let w_row = &w[k * n..(k + 1) * n];
                if sv == 1 {
                    for (a, &wv) in acc.iter_mut().zip(w_row) {
                        *a += i64::from(wv);
                    }
                } else {
                    for (a, &wv) in acc.iter_mut().zip(w_row) {
                        *a -= i64::from(wv);
                    }
                }
            }
            for c in 0..n {
                hint_u[d * n + c] = acc[c].rem_euclid(PTJ1_Q5) as u64;
            }
        }
        Ok(Self {
            weight_root,
            k_cols: worker.k_cols,
            n_cols: worker.n_cols,
            lwe_dim: lwe_dim as u32,
            delta,
            col_l1_max,
            sk_seed,
            row_counter: 0,
            hint_u,
        })
    }

    pub fn write_file(&self, path: &Path) -> Result<(), InferenceError> {
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut file = tempfile::NamedTempFile::new_in(dir)?;
        file.write_all(b"TCH2")?;
        file.write_all(&self.weight_root)?;
        file.write_all(&self.k_cols.to_le_bytes())?;
        file.write_all(&self.n_cols.to_le_bytes())?;
        file.write_all(&self.lwe_dim.to_le_bytes())?;
        file.write_all(&self.delta.to_le_bytes())?;
        file.write_all(&self.col_l1_max.to_le_bytes())?;
        file.write_all(&self.row_counter.to_le_bytes())?;
        file.write_all(&*self.sk_seed)?;
        for &v in self.hint_u.iter() {
            file.write_all(&v.to_le_bytes())?;
        }
        file.as_file().sync_all()?;
        file.persist(path).map_err(|e| e.error)?;
        Ok(())
    }

    pub fn load_file_with_policy(
        path: &Path,
        expected_k: u32,
        expected_n: u32,
        expected_root: [u8; 32],
        allow_insecure_test_dim: bool,
    ) -> Result<Self, InferenceError> {
        use std::io::Read;
        let invalid =
            || InferenceError::InvalidMatrixDims("thin-client hint mismatch or corrupt".into());
        let mut file = std::fs::File::open(path)?;
        let mut hdr = [0u8; 104];
        file.read_exact(&mut hdr)?;
        if &hdr[..4] != b"TCH2"
            || hdr[4..36] != expected_root
            || u32::from_le_bytes(hdr[36..40].try_into().unwrap()) != expected_k
            || u32::from_le_bytes(hdr[40..44].try_into().unwrap()) != expected_n
        {
            return Err(invalid());
        }
        let lwe_dim = u32::from_le_bytes(hdr[44..48].try_into().unwrap());
        let delta = u64::from_le_bytes(hdr[48..56].try_into().unwrap());
        let col_l1_max = u64::from_le_bytes(hdr[56..64].try_into().unwrap());
        let row_counter = u64::from_le_bytes(hdr[64..72].try_into().unwrap());
        let mut sk_seed = Zeroizing::new([0u8; 32]);
        sk_seed.copy_from_slice(&hdr[72..104]);
        if lwe_dim == 0 || lwe_dim >= expected_k || delta == 0 {
            return Err(invalid());
        }
        if !allow_insecure_test_dim && (lwe_dim as usize) < EVERYDAY80_LWE_DIM_Q4 {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "refusing insecure hint with lwe_dim={lwe_dim} < Everyday80 floor ({EVERYDAY80_LWE_DIM_Q4})"
            )));
        }
        let cells = (lwe_dim as usize)
            .checked_mul(expected_n as usize)
            .ok_or_else(invalid)?;
        let expected_bytes = 104u64 + (cells as u64) * 8;
        if file.metadata()?.len() != expected_bytes {
            return Err(invalid());
        }
        let mut hint_u = Zeroizing::new(Vec::with_capacity(cells));
        let mut reader = std::io::BufReader::new(file);
        let mut word = [0u8; 8];
        for _ in 0..cells {
            reader.read_exact(&mut word)?;
            let v = u64::from_le_bytes(word);
            if v >= Q5 {
                return Err(invalid());
            }
            hint_u.push(v);
        }
        Ok(Self {
            weight_root: expected_root,
            k_cols: expected_k,
            n_cols: expected_n,
            lwe_dim,
            delta,
            col_l1_max,
            sk_seed,
            row_counter,
            hint_u,
        })
    }

    pub fn precompute_pad(&mut self, m_rows: usize) -> Result<PrecomputedLwePad, InferenceError> {
        if m_rows == 0 {
            return Err(InferenceError::InvalidMatrixDims(
                "m_rows must be positive".into(),
            ));
        }
        let next_counter = self
            .row_counter
            .checked_add(m_rows as u64)
            .ok_or_else(|| InferenceError::InvalidMatrixDims("row counter overflow".into()))?;
        if next_counter > THIN_CLIENT_SAMPLE_CAP {
            return Err(InferenceError::InvalidMatrixDims(
                "thin-client key sample cap exceeded; rotate hint key".into(),
            ));
        }
        let d = self.lwe_dim as usize;
        let k_cols = self.k_cols as usize;
        let n = self.n_cols as usize;
        let row_counter_base = self.row_counter;
        let mut seed_a = Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut *seed_a);
        let a_mat = Zeroizing::new(expand_uniform_q5_mat(&seed_a, m_rows, d));

        let q = PTJ1_Q5 as u128;
        let mut b_acc = vec![0u128; m_rows * k_cols];
        for di in 0..d {
            let s_row = expand_ternary_s_row(&self.sk_seed, di, k_cols);
            for r in 0..m_rows {
                let av = a_mat[r * d + di] as u128;
                if av == 0 {
                    continue;
                }
                let neg_av = q - av;
                let dst = &mut b_acc[r * k_cols..(r + 1) * k_cols];
                for k in 0..k_cols {
                    match s_row[k] {
                        1 => dst[k] += av,
                        -1 => dst[k] += neg_av,
                        _ => {}
                    }
                }
            }
        }

        let mut au_mask_q5 = Zeroizing::new(vec![0u64; m_rows * n]);
        for r in 0..m_rows {
            let mut au = vec![0u128; n];
            for di in 0..d {
                let av = a_mat[r * d + di] as u128;
                let u_row = &self.hint_u[di * n..(di + 1) * n];
                for c in 0..n {
                    au[c] += av * (u_row[c] as u128);
                }
            }
            for c in 0..n {
                au_mask_q5[r * n + c] = (au[c] % q) as u64;
            }
        }

        let mut noise_seed = Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut *noise_seed);
        let mut nh = TurboShake256::new(0x58);
        nh.absorb(b"dreggference/thin-hint/E/v1")
            .absorb(&*noise_seed)
            .absorb_u64(row_counter_base);
        let mut nr = nh.reader();

        let mut b_mask_q5 = Zeroizing::new(vec![0u64; m_rows * k_cols]);
        for i in 0..(m_rows * k_cols) {
            let e_mod: u128 = match nr.next_byte() & 3 {
                0 => q - 1,
                1 => 1,
                _ => 0,
            };
            b_mask_q5[i] = ((b_acc[i] + e_mod) % q) as u64;
        }

        let mut ph = TurboShake256::new(0x59);
        ph.absorb(b"dreggference/thin-hint/pad-id/v1")
            .absorb(&self.weight_root)
            .absorb(&*seed_a)
            .absorb_u64(row_counter_base);
        let pad_id = ph.digest32();

        self.row_counter = next_counter;
        Ok(PrecomputedLwePad {
            pad_id,
            weight_root: self.weight_root,
            m_rows,
            k_cols,
            n_cols: n,
            delta: self.delta,
            row_counter_base,
            seed_a,
            a_mat,
            b_mask_q5,
            au_mask_q5,
        })
    }

    pub fn encrypt_with_pad(
        &self,
        pad: PrecomputedLwePad,
        x_i8: &[i8],
    ) -> Result<(MaskedMatrixInput, ThinClientUnmaskHandle), InferenceError> {
        let k_cols = self.k_cols as usize;
        if pad.weight_root != self.weight_root
            || pad.k_cols != k_cols
            || pad.n_cols != self.n_cols as usize
        {
            return Err(InferenceError::InvalidMatrixDims(
                "precomputed pad does not match thin-client hint".into(),
            ));
        }
        let m_rows = pad.m_rows;
        if x_i8.len() != m_rows * k_cols {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "expected {} signed int8 input values",
                m_rows * k_cols
            )));
        }
        let max_abs_x = x_i8
            .iter()
            .map(|&v| v.unsigned_abs() as u128)
            .max()
            .unwrap_or(0);
        let max_total = max_abs_x
            .saturating_mul(self.col_l1_max as u128)
            .saturating_mul(self.delta as u128)
            .saturating_add(self.col_l1_max as u128);
        if max_total >= (PTJ1_Q5 as u128) / 2 {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "activation magnitude {max_abs_x} exceeds exact Q5 wrap-free bound"
            )));
        }

        let q = PTJ1_Q5;
        let half_q = PTJ1_Q5 / 2;
        let delta = self.delta as i64;
        let mut public_b_i40 = Vec::with_capacity(m_rows * 5 * k_cols);
        for i in 0..(m_rows * k_cols) {
            let msg = i64::from(x_i8[i]) * delta;
            let v = ((pad.b_mask_q5[i] as i64) + msg).rem_euclid(q);
            let centered = if v > half_q { v - q } else { v };
            public_b_i40.extend_from_slice(&centered.to_le_bytes()[..5]);
        }
        let input_root = compute_rows_merkle_root(&public_b_i40, k_cols);
        Ok((
            MaskedMatrixInput {
                public_b_i40,
                input_root,
            },
            ThinClientUnmaskHandle {
                seed_a: pad.seed_a,
                a_mat: pad.a_mat,
                au_mask_q5: Some(pad.au_mask_q5),
                input_root,
                m_rows,
                n_cols: pad.n_cols,
                delta: pad.delta,
                weight_root: pad.weight_root,
            },
        ))
    }

    pub fn mask_int8_rows(
        &mut self,
        x_i8: &[i8],
        m_rows: usize,
    ) -> Result<(MaskedMatrixInput, ThinClientUnmaskHandle), InferenceError> {
        let pad = self.precompute_pad(m_rows)?;
        self.encrypt_with_pad(pad, x_i8)
    }

    /// Unmask a response that already passed pre-decrypt `Settled` verification.
    pub fn unmask(
        &self,
        handle: &ThinClientUnmaskHandle,
        cert: &SettledOutputCert<'_>,
    ) -> Result<Vec<i64>, InferenceError> {
        if handle.weight_root != self.weight_root
            || handle.n_cols != self.n_cols as usize
            || cert.weight_root != self.weight_root
            || cert.input_root != handle.input_root
            || cert.n_cols != handle.n_cols
        {
            return Err(InferenceError::InvalidMatrixDims(
                "unmask handle or settled certificate does not match thin-client hint".into(),
            ));
        }
        let m = handle.m_rows;
        let n = handle.n_cols;
        let d = self.lwe_dim as usize;
        let masked_y_q5 = cert.masked_y_q5;
        if masked_y_q5.len() != m * n || masked_y_q5.iter().any(|&v| v >= Q5) {
            return Err(InferenceError::InvalidMatrixDims(
                "noncanonical or wrong-sized masked output".into(),
            ));
        }
        if compute_output_merkle_root(masked_y_q5, n) != cert.output_root {
            return Err(InferenceError::InvalidMatrixDims(
                "output root differs from settlement".into(),
            ));
        }
        let mut out = Vec::with_capacity(m * n);
        let q128 = Q5 as u128;
        let half_q = (PTJ1_Q5 / 2) as i128;
        let delta128 = handle.delta as i128;
        for r in 0..m {
            let au_row: Vec<u64> = if let Some(pre) = &handle.au_mask_q5 {
                pre[r * n..(r + 1) * n].to_vec()
            } else {
                let mut au = vec![0u128; n];
                for di in 0..d {
                    let av = handle.a_mat[r * d + di] as u128;
                    let u_row = &self.hint_u[di * n..(di + 1) * n];
                    for c in 0..n {
                        au[c] += av * (u_row[c] as u128);
                    }
                }
                au.into_iter().map(|v| (v % q128) as u64).collect()
            };
            for c in 0..n {
                let au_mod = au_row[c];
                let y = masked_y_q5[r * n + c];
                let diff = if y >= au_mod {
                    y - au_mod
                } else {
                    y + Q5 - au_mod
                };
                let centered = if (diff as i128) > half_q {
                    (diff as i128) - (Q5 as i128)
                } else {
                    diff as i128
                };
                out.push(round_div_i128(centered, delta128));
            }
        }
        Ok(out)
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

pub(crate) fn sha256_matrix_node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    sha256_parts(&[PTJ1_NODE_DOMAIN, l, r])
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

pub(crate) fn merkle_path_bytes(levels: &[Vec<[u8; 32]>], index: usize) -> Vec<u8> {
    let depth = levels.len().saturating_sub(1);
    let mut out = Vec::with_capacity(depth * 32);
    for (d, level) in levels.iter().take(depth).enumerate() {
        out.extend_from_slice(&level[(index >> d) ^ 1]);
    }
    out
}

pub(crate) fn compute_rows_merkle_root(public_b_i40: &[u8], k_cols: usize) -> [u8; 32] {
    let leaves: Vec<_> = public_b_i40
        .chunks_exact(5 * k_cols)
        .enumerate()
        .map(|(i, row)| sha256_parts(&[PTJ1_ROW_DOMAIN, &(i as u32).to_le_bytes(), row]))
        .collect();
    build_merkle_tree(&leaves, sha256_matrix_node)
        .last()
        .unwrap()[0]
}

pub(crate) fn compute_output_merkle_root(vals: &[u64], n: usize) -> [u8; 32] {
    let leaves: Vec<_> = vals
        .iter()
        .enumerate()
        .map(|(i, v)| {
            sha256_parts(&[
                PTJ1_OUTPUT_DOMAIN,
                &((i / n) as u32).to_le_bytes(),
                &((i % n) as u32).to_le_bytes(),
                &v.to_le_bytes(),
            ])
        })
        .collect();
    build_merkle_tree(&leaves, sha256_matrix_node)
        .last()
        .unwrap()[0]
}

#[inline(always)]
pub(crate) fn signed_i40(b: &[u8]) -> i64 {
    decode_signed_i40(b)
}

/// Exact `PTQ1_0` column inner product modulo `Q5`, delegated to `hfhss-wire::col_dispute`.
pub fn ptj1_dot_q5(row_i40: &[u8], column_packed: &[u8]) -> u64 {
    dot_ptq1_column_mod_q5(row_i40, column_packed)
}

#[cfg(test)]
#[path = "../tests/bonsai_column/mod.rs"]
pub(crate) mod bonsai_column;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn everyday80_is_default_and_rejects_below_q4_floor() {
        assert_eq!(SecurityTier::default(), SecurityTier::Everyday80);
        assert_eq!(SecurityTier::Everyday80.thin_lwe_dim_q5(), 1536);
        assert_eq!(SecurityTier::Everyday80.thin_lwe_dim_q4(), 1216);
        assert_eq!(SecurityTier::Standard128.thin_lwe_dim_q5(), 2560);
        let ev = SecurityTier::Everyday80.stream_profile().params();
        assert_eq!((ev.n, ev.q_bits, ev.z_bits, ev.ell), (2048, 58, 8, 8));
        assert_eq!(ev.upload_bytes_per_row(), 118_784);

        let worker = Ptq1MatrixWorker::new(1, 128)
            .unwrap()
            .with_weight_tiles(bonsai_column::packed_weights())
            .unwrap();
        assert!(ThinClientHint::precompute_with_policy(&worker, 1215, false).is_err());
        assert!(ThinClientHint::precompute_with_policy(&worker, 64, true).is_ok());
    }

    fn stream_activations(lp: &StreamLayerParams, salt: usize) -> Vec<i8> {
        let amp = lp.x_abs_max().min(4).max(1) as i8;
        (0..PTJ1_K)
            .map(|i| (((i * 13 + salt) % (2 * amp as usize + 1)) as i8) - amp)
            .collect()
    }

    fn assert_exact_product(worker: &Ptq1MatrixWorker, x: &[i8], got: &[i64]) {
        let w = worker.decode_int_weights().unwrap();
        for c in 0..128 {
            let expected: i64 = (0..PTJ1_K)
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
    fn thin_client_hint_split_pad_and_settled_cert_roundtrip() {
        let worker = Ptq1MatrixWorker::new(2, 128)
            .unwrap()
            .with_weight_tiles(bonsai_column::packed_weights())
            .unwrap();
        let mut hint = ThinClientHint::precompute_with_policy(&worker, 64, true).unwrap();
        let verifier = StageSettledVerifier::precompute(0, [2; 32], &worker).unwrap();
        let x: Vec<i8> = (0..2 * PTJ1_K)
            .map(|i| (((i * 29) % 63) as i8) - 31)
            .collect();
        let pad = hint.precompute_pad(2).unwrap();
        let (masked, handle) = hint.encrypt_with_pad(pad, &x).unwrap();
        let (y_q5, z_wrap) = worker.eval_q5_with_wrap(&masked.public_b_i40, 2).unwrap();
        let cert = verifier
            .certify_output(&masked.public_b_i40, &y_q5, &z_wrap, 2)
            .unwrap();
        let clear = hint.unmask(&handle, &cert).unwrap();

        let w = worker.decode_int_weights().unwrap();
        for r in 0..2 {
            for c in 0..128 {
                let expected: i64 = (0..PTJ1_K)
                    .map(|k| i64::from(x[r * PTJ1_K + k]) * i64::from(w[k * 128 + c]))
                    .sum();
                assert_eq!(clear[r * 128 + c], expected);
            }
        }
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
        let worker_mmap = Ptq1MatrixWorker::from_mmap(1, PTJ1_K as u32, 128, &wpath).unwrap();
        assert!(worker_mmap.is_mmap());
        assert_eq!(
            worker_owned.weight_root().unwrap(),
            worker_mmap.weight_root().unwrap()
        );

        // 3. DRGSKT02 signed zero-weight ModelSketchBundle: write, load twice (a sketch retires on
        //    its first failure), reject a cheat with 0 sk reads, then recover exact X * W.
        let crs = [0x5Au8; 32];
        let sk = SigningKey::from_bytes(&[0x33; 32]);
        let bundle = ModelSketchBundle::build(
            1,
            SecurityTier::Everyday80,
            Some(params),
            &crs,
            1,
            [0x11; 32],
            &[worker_mmap.clone()],
            Some(&sk),
        )
        .unwrap();
        let spath = dir.path().join("model.sketch");
        assert!(bundle.write_file(&spath).unwrap() > 0);
        assert!(ModelSketchBundle::load_file(&spath, false).is_err(), "test ring refused as production");
        let cheat_bundle = ModelSketchBundle::load_file(&spath, true).unwrap();
        let loaded = ModelSketchBundle::load_file(&spath, true).unwrap();
        assert_eq!(loaded.manifest_root, worker_mmap.weight_root().unwrap());
        let mut flipped = std::fs::read(&spath).unwrap();
        *flipped.last_mut().unwrap() ^= 1;
        let bad_path = dir.path().join("bad.sketch");
        std::fs::write(&bad_path, flipped).unwrap();
        assert!(ModelSketchBundle::load_file(&bad_path, true).is_err(), "signature covers the body");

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

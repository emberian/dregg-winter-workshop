// SPDX-License-Identifier: AGPL-3.0-or-later
//! SIMD-accelerated Method-of-Four-Russians (`3^4 = 81` LUT) Ternary MatMul Sumcheck with
//! `Standard128` (`>= 128`-bit PQ) `OuterLab71` Norm-1 Ring-SIS PCS Openings, Exact `PTQ1_0` `f16`
//! Group-128 Scales, and 1-Uniform VRF (`TurboSHAKE256`) Integer Inverse-CDF Sampling over
//! `Fp61` / `B61Ext5 = GF(p61)[X] / (X^5 - X - 5)` (`|E| ~ 2^304.94`).
//!
//! ## Architecture
//! 1. **Packed 4-Trit-Per-Byte Weights + Exact `f16` Group-128 Scales ([`PackedFourRussiansTernary`]):**
//!    Groups every 4 consecutive rows `(4m, 4m+1, 4m+2, 4m+3)` of a ternary projection
//!    `T in {-1, 0, +1}^{N x K}` into one base-3 byte index in `0..=80` (`2.0 bits/weight`),
//!    preserving exact dyadic integer group-128 `f16` scales `M_{r, g} = s_{r, g} * 2^24`
//!    (`|M_{r, g}| < 2^40 < P61/2`) from `raw_blocks[off + 26..off + 28]` in [`from_ptq1_0_blocks`],
//!    committed once under `Standard128` `OuterLab71` `ColumnKind::Ternary` (`tier1_muls == 0`) in
//!    [`WeightCommitment`].
//! 2. **Hoisted-LUT Four-Russians `W~(r_2, k)` Streaming Pass ([`eval_w_mle_four_russians`]):**
//!    Builds the `81`-entry `B61Ext5` LUT strictly ONCE per 4-row strip outside the column-tile
//!    loop (`0` redundant LUT rebuilds across column tiles; scaled `PTQ1_0` groups build once per
//!    `(strip, group)` over 128-column L1-resident tiles) and streams packed bytes using 7-strip
//!    lazy `u64` SIMD accumulation (`AVX2` / `AArch64 NEON` / portable).
//! 3. **Cryptographically Sound MatMul Sumcheck (`>= 128`-bit PQ):**
//!    - Binds `x_vec` against `x_commit` and `y_vec` against `y_commit` (checking exact
//!      `initial_claim == Y~(r_1, r_2)` and `eval_x == X~(r_1, r_3)`).
//!    - Transmits explicit `(q_i(0), q_i(1), q_i(2))` per round and enforces `q_i(0) + q_i(1) == claim_i`
//!      (non-tautological `RoundSumMismatch` check).
//!    - Authenticates `eval_w == W~(r_2, r_3)` against `WeightCommitment` via a real `Standard128`
//!      `OuterLab71` `ColumnKind::Ternary` PCS opening (plus an exact degree-3 `(r, g)` scale-product
//!      sumcheck binding `M_{r, g}` when `PTQ1_0` `f16` scales are present).
//! 4. **Non-Manipulable 1-Uniform VRF (`TurboSHAKE256`) Integer Inverse-CDF Sampling ([`VrfInverseCdfProof`]):**
//!    Hashes `(client_nonce, server_nonce, transcript_root, prob_root, total_mass, step_index)` into
//!    `u_t in [0, total_mass)`, enforces `total_mass > 0`, and verifies a boundary Merkle opening at
//!    `vocab_size - 1` proving every out-of-vocab padding leaf `vocab_size..padded_size` carries
//!    exact `0` mass with canonical zero-padding hashes.
//! 5. **`T`-Token Batched Prefill over a Joint `dsig-whir` Weight Checkpoint ([`whir`]):** one
//!    sumcheck per projection of a prefill block, every weight claim of the block opened by a
//!    single transparent WHIR opening of [`WhirModelCheckpoint`] (or by an open-weight auditor with
//!    no opening at all), and activations either shipped or committed with zero-knowledge WHIR.
//!    The `OuterLab71` path above stays for the homomorphic MPC callers.

mod registered;
pub mod segmented;
pub mod whir;

pub use whir::{
    prove_batched_prefill_four_russians_whir, verify_batched_prefill_four_russians_open_weight,
    verify_batched_prefill_four_russians_whir, ActivationBinding, ActivationOpening, BatchedPrefillProof,
    BatchedProjectionProof, PrefillProjection, TableLayout, TableSlot, WeightAuth, WhirCheckpointPublic,
    WhirModelCheckpoint,
};

use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

use dark_3pc_core::par::{par_chunks_mut, par_map};
pub use dark_nonlin::turboshake::turboshake256;
use dsig_field::keccak::TurboShake256;
use dsig_field::poly::{eq_eval as dsig_eq_eval, eq_table as dsig_eq_table};
use dsig_field::transcript::Transcript as DsigTranscript;
use dsig_lattice_pcs::commit::OuterLab71Commitment;
use dsig_lattice_pcs::params::{OuterLab71Params, ColumnKind};
use dsig_lattice_pcs::prover::OuterLab71Proof;
use dsig_lattice_pcs::ring71::SecurityTier as OuterLab71SecurityTier;
use dsig_lattice_pcs::ternary_bonsai::{CompactTernaryState, PackedTernaryTile};
use dsig_lattice_pcs::verifier::verify_open;
use hfhss_benches::{add_p61, reduce_p61_u128, sub_p61};
pub use hfhss_benches::{B61Ext5, Fp, P61};

use crate::hadamard::BonsaiPacked;

pub use crate::fast_lm_head::{decode_ptq1_trit_block, PTQ1_0_BLOCK_BYTES, PTQ1_0_BLOCK_ELEMS};
/// Exact inverse shift `2^-24` converting exact dyadic `f16 * 2^24` integer scales back to float.
pub const PTQ1_0_SCALE_INV_SHIFT_F64: f64 = 1.0 / 16_777_216.0;
/// Exclusive magnitude bound on exact `f16 * 2^24` group scales (`|M| <= 2047 * 2^29 < 2^40`).
pub const PTQ1_0_SCALE_ABS_BOUND: u64 = 1 << 40;

/// Minimum `OuterLab71` variable count (`2^12 = 4,096` scalars).
const MIN_OUTERLAB_VARS: usize = 12;
/// Maximum variables per `OuterLab71` tile (`2^24 = 16,777,216` trits/tile; larger matrices split across
/// active tiles sharing one `OuterLab71Params` instance).
const MAX_OUTERLAB_TILE_VARS: usize = 24;
/// Exact multiplicative inverse of `6` modulo `P61 = 2^61 - 2^54 + 1` (for degree-3 interpolation).
const INV_6_FP: Fp = Fp::new(6).inverse();

/// Convert any finite IEEE-754 `f16` (`u16` bits) to its EXACT dyadic integer `round(s * 2^24)`
/// (`0` rounding error for EVERY finite subnormal and normal `f16`, `|M| <= 2047 * 2^29 < 2^40`).
/// Rejects `NaN` and `±Inf`.
#[inline]
pub fn f16_to_exact_dyadic_i64(bits: u16) -> Result<i64, SumcheckVerifyError> {
    let sign = (bits >> 15) & 1;
    let exp = (bits >> 10) & 0x1F;
    let frac = bits & 0x3FF;
    if exp == 0x1F {
        return Err(SumcheckVerifyError::InvalidShape(format!(
            "non-finite f16 PTQ1_0 scale bits {bits:#06x}"
        )));
    }
    let mag: i64 = if exp == 0 {
        i64::from(frac)
    } else {
        i64::from(1024 + frac) << u32::from(exp - 1)
    };
    Ok(if sign == 1 { -mag } else { mag })
}

/// Exact inverse conversion of `f16_to_exact_dyadic_i64(bits)` back to `f64` (`(M as f64) * 2^-24`).
#[inline]
pub fn dyadic_scale_i64_to_f64(m: i64) -> f64 {
    (m as f64) * PTQ1_0_SCALE_INV_SHIFT_F64
}

/// Number of rows grouped per Four-Russians strip (`3^4 = 81` LUT entries).
pub const FOUR_RUSSIANS_STRIP_ROWS: usize = 4;
/// Number of precomputed linear combinations per 4-row strip (`3^4 = 81`).
pub const FOUR_RUSSIANS_LUT_SIZE: usize = 81;
/// Column tile width keeping `512 * 40 B = 20 KiB` accumulators + `3.24 KiB` LUT inside L1 cache.
const COL_TILE: usize = 512;
/// Strip-batch size for huge matrices (`strips > 8192`) so hoisted LUTs stay bounded in L2/L3.
const HOISTED_LUT_STRIP_BATCH: usize = 1792; // 256 * 7 strips (~5.8 MiB)
/// Maximum strips added into `u64` accumulators before a `P61` fold:
/// `acc_prev < P61` + `7 * (P61 - 1)` `< 8 * P61 < 2^64` (strictly overflow-free!).
const LAZY_STRIPS_PER_REDUCE: usize = 7;
const MASK61: u64 = (1u64 << 61) - 1;

// =================================================================================================
// Typed Verification Errors
// =================================================================================================

/// Structured error returned by Four-Russians sumcheck, stapled window, and VRF inverse-CDF verifiers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SumcheckVerifyError {
    InvalidShape(String),
    WeightCommitmentMismatch,
    ActivationCommitmentMismatch,
    OutputCommitmentMismatch,
    InitialClaimMismatch,
    RoundSumMismatch { round: usize },
    FinalEvaluationMismatch,
    WeightOpeningMismatch,
    ActivationOpeningMismatch,
    VrfServerCommitMismatch,
    VrfUniformMismatch,
    VrfCdfBoundViolation { c_lo: u64, c_hi: u64, u_t: u64 },
    VrfMerkleRootMismatch,
    VrfZeroProbabilityToken,
    VrfTotalMassMismatch,
    VrfPathLengthMismatch,
    VrfPaddingMassNonZero,
    VrfOverflow,
    /// The proof omits its `PTQ1_0` group-scale table and the verifier holds no table for that
    /// `scale_commit`.
    ScaleTableUnavailable,
}

impl std::fmt::Display for SumcheckVerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for SumcheckVerifyError {}

// =================================================================================================
// Global Cached `Standard128` `OuterLab71` Parameters (Setup Once per `tile_vars`)
// =================================================================================================

fn outerlab_crs_seed() -> [u8; 32] {
    static SEED: OnceLock<[u8; 32]> = OnceLock::new();
    *SEED.get_or_init(|| {
        let mut out = [0u8; 32];
        turboshake256(b"dww/4r-outerlab-std128-crs/v1", 0x1F, &mut out);
        out
    })
}

fn get_outerlab_norm1_params(tile_vars: usize) -> Result<Arc<OuterLab71Params>, SumcheckVerifyError> {
    static CACHE: OnceLock<Mutex<HashMap<usize, Arc<OuterLab71Params>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(p) = cache.lock().unwrap_or_else(|e| e.into_inner()).get(&tile_vars) {
        return Ok(Arc::clone(p));
    }
    let built = OuterLab71Params::setup_norm1_for_tier(
        tile_vars,
        OuterLab71SecurityTier::Standard128,
        outerlab_crs_seed(),
    )
    .ok_or_else(|| {
        SumcheckVerifyError::InvalidShape(format!(
            "unsupported OuterLab71 Standard128 norm1 tile_vars={tile_vars}"
        ))
    })?;
    let arc = Arc::new(built);
    let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
    Ok(Arc::clone(guard.entry(tile_vars).or_insert_with(|| Arc::clone(&arc))))
}

fn outerlab_tile_geometry(rows: usize, cols: usize) -> (usize, usize, usize, usize, usize) {
    let log_n = log2_ceil(rows);
    let log_k = log2_ceil(cols);
    let total_vars = (log_n + log_k).max(MIN_OUTERLAB_VARS);
    let tile_vars = total_vars.min(MAX_OUTERLAB_TILE_VARS);
    let tile_cap = 1usize << tile_vars;
    let active_scalars = rows.saturating_mul(1usize << log_k);
    let active_tiles = active_scalars.div_ceil(tile_cap).max(1);
    (log_n, log_k, total_vars, tile_vars, active_tiles)
}

fn deterministic_outerlab_blinder(rows: usize, cols: usize, tile_idx: usize) -> [u8; 32] {
    const LABEL: &[u8; 27] = b"dww/4r-outerlab-blinder/v1\0";
    let mut inp = [0u8; 51];
    inp[..27].copy_from_slice(LABEL);
    inp[27..35].copy_from_slice(&(rows as u64).to_le_bytes());
    inp[35..43].copy_from_slice(&(cols as u64).to_le_bytes());
    inp[43..51].copy_from_slice(&(tile_idx as u64).to_le_bytes());
    let mut out = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut out);
    out
}

/// Compute the deterministic `WeightCommitment.root` binding shape, `OuterLab71` `Standard128` tile
/// roots, and optional `PTQ1_0` group-128 scale commitment.
pub fn compute_outerlab_weight_root(
    rows: usize,
    cols: usize,
    total_vars: usize,
    tile_vars: usize,
    active_tiles: usize,
    outerlab_roots_wire: &[Vec<u8>],
    scale_commit: Option<[u8; 32]>,
) -> [u8; 32] {
    let extra: usize = outerlab_roots_wire.iter().map(|r| 4 + r.len()).sum();
    let mut inp = Vec::with_capacity(96 + extra);
    inp.extend_from_slice(b"dww/4r-outerlab-wcommit/v2");
    inp.extend_from_slice(&(rows as u64).to_le_bytes());
    inp.extend_from_slice(&(cols as u64).to_le_bytes());
    inp.extend_from_slice(&(total_vars as u64).to_le_bytes());
    inp.extend_from_slice(&(tile_vars as u64).to_le_bytes());
    inp.extend_from_slice(&(active_tiles as u64).to_le_bytes());
    inp.extend_from_slice(&(outerlab_roots_wire.len() as u64).to_le_bytes());
    for rw in outerlab_roots_wire {
        inp.extend_from_slice(&(rw.len() as u32).to_le_bytes());
        inp.extend_from_slice(rw);
    }
    match scale_commit {
        Some(sc) => {
            inp.push(1u8);
            inp.extend_from_slice(&sc);
        }
        None => inp.push(0u8),
    }
    let mut out = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut out);
    out
}

// =================================================================================================
// Fast `P61` Lazy Reduction & `B61Ext5` Helpers
// =================================================================================================

#[inline(always)]
fn reduce_p61_lt_8p(x: u64) -> u64 {
    let q = x >> 61;
    let r = (x & MASK61) + (q << 54) - q;
    if r >= P61 { r - P61 } else { r }
}

#[inline(always)]
fn ext5_add_limbs(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
    [
        add_p61(a[0], b[0]),
        add_p61(a[1], b[1]),
        add_p61(a[2], b[2]),
        add_p61(a[3], b[3]),
        add_p61(a[4], b[4]),
    ]
}

#[inline(always)]
fn ext5_sub_limbs(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
    [
        sub_p61(a[0], b[0]),
        sub_p61(a[1], b[1]),
        sub_p61(a[2], b[2]),
        sub_p61(a[3], b[3]),
        sub_p61(a[4], b[4]),
    ]
}

#[inline(always)]
fn ext5_to_bytes(e: B61Ext5) -> [u8; 40] {
    let limbs = e.to_raw_u64s();
    let mut out = [0u8; 40];
    for i in 0..5 {
        out[8 * i..8 * i + 8].copy_from_slice(&limbs[i].to_le_bytes());
    }
    out
}

/// Convert a signed `i64` activation or dot-product scalar into canonical `Fp` (`Fp61`).
#[inline(always)]
pub fn fp_from_i64(v: i64) -> Fp {
    Fp::from_i64(v)
}

/// Convert an arbitrary `i128` into canonical `Fp` (`Fp61`).
#[inline(always)]
pub fn fp_from_i128(v: i128) -> Fp {
    let r = reduce_p61_u128(v.unsigned_abs());
    let c = if v < 0 && r != 0 { P61 - r } else { r };
    Fp::from_canonical(c).expect("reduced mod P61")
}

/// Convert a canonical `Fp` element back into centered signed `i64` in `[-(P61-1)/2, +(P61-1)/2]`.
#[inline(always)]
pub fn fp_to_centered_i64(v: Fp) -> i64 {
    let raw = v.value();
    if raw > P61 / 2 {
        -((P61 - raw) as i64)
    } else {
        raw as i64
    }
}

// =================================================================================================
// Domain-Separated TurboSHAKE256 Fiat-Shamir Transcript
// =================================================================================================

/// Running `TurboSHAKE256` Fiat-Shamir sponge transcript for Four-Russians sumchecks and stapled proofs.
#[derive(Clone, Debug)]
pub struct FourRussiansTranscript {
    state: [u8; 32],
    counter: u64,
}

impl FourRussiansTranscript {
    pub fn new(domain: &[u8]) -> Self {
        let mut state = [0u8; 32];
        let mut buf = Vec::with_capacity(24 + domain.len());
        buf.extend_from_slice(b"dww/4r-sumcheck/v2");
        buf.extend_from_slice(&(domain.len() as u32).to_le_bytes());
        buf.extend_from_slice(domain);
        turboshake256(&buf, 0x1F, &mut state);
        Self { state, counter: 0 }
    }

    pub fn absorb_bytes(&mut self, tag: &[u8], data: &[u8]) {
        let mut buf = Vec::with_capacity(44 + tag.len() + data.len());
        buf.extend_from_slice(&self.state);
        buf.extend_from_slice(&(tag.len() as u32).to_le_bytes());
        buf.extend_from_slice(tag);
        buf.extend_from_slice(&(data.len() as u64).to_le_bytes());
        buf.extend_from_slice(data);
        turboshake256(&buf, 0x1F, &mut self.state);
    }

    pub fn absorb_u64(&mut self, tag: &[u8], v: u64) {
        self.absorb_bytes(tag, &v.to_le_bytes());
    }

    pub fn absorb_ext5(&mut self, tag: &[u8], e: B61Ext5) {
        self.absorb_bytes(tag, &ext5_to_bytes(e));
    }

    /// Squeeze one canonical `B61Ext5` challenge via rejection-free 128-bit reduction (`bias < 2^-67`).
    pub fn challenge_ext5(&mut self, label: &[u8]) -> B61Ext5 {
        let ctr = self.counter;
        self.counter += 1;
        let mut inp = Vec::with_capacity(48 + label.len());
        inp.extend_from_slice(&self.state);
        inp.extend_from_slice(&(label.len() as u32).to_le_bytes());
        inp.extend_from_slice(label);
        inp.extend_from_slice(&ctr.to_le_bytes());
        let mut raw = [0u8; 80];
        turboshake256(&inp, 0x1F, &mut raw);
        let mut limbs = [0u64; 5];
        for i in 0..5 {
            let w = u128::from_le_bytes(raw[16 * i..16 * i + 16].try_into().unwrap());
            limbs[i] = reduce_p61_u128(w);
        }
        self.absorb_bytes(b"chal", &raw);
        B61Ext5::from_raw_u64s(limbs).expect("canonical P61 limbs")
    }

    pub fn challenge_vec(&mut self, label: &[u8], n: usize) -> Vec<B61Ext5> {
        (0..n).map(|_| self.challenge_ext5(label)).collect()
    }

    pub fn digest(&self) -> [u8; 32] {
        self.state
    }
}

// =================================================================================================
// Packed 4-Trit-Per-Byte Ternary Weights + `Standard128` `OuterLab71` Commitment State
// =================================================================================================

/// Static commitment binding a [`PackedFourRussiansTernary`] weight matrix (`Standard128` `OuterLab71`
/// `ColumnKind::Ternary` tile roots + optional `PTQ1_0` group-128 scale commitment + shape).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightCommitment {
    pub rows: usize,
    pub cols: usize,
    pub root: [u8; 32],
}

struct CachedOuterLabWeightState {
    params: Arc<OuterLab71Params>,
    tile_states: Vec<CompactTernaryState>,
    tile_roots_wire: Vec<Vec<u8>>,
    scale_commit: Option<[u8; 32]>,
    weight_commit_root: [u8; 32],
}

/// Ternary weight matrix `T in {-1, 0, +1}^{rows x cols}` packed 4 rows per byte (`0..=80` base-3
/// index), laid out strip-major (`strips x cols`), with optional exact `PTQ1_0` `f16` group-128
/// dyadic integer scales (`M_{r, g} = s_{r, g} * 2^24`) and cached `Standard128` `OuterLab71` state.
///
/// All fields are private so the invariant `packed[i] in 0..=80` (plus the shape / scale-table /
/// cached commitment coherence) is established only by the validating constructors and preserved by
/// the cache-invalidating mutators [`Self::set_trit`] / [`Self::set_group_scale_i64`].
/// External callers read geometry and packed codes through [`Self::rows`], [`Self::cols`],
/// [`Self::strips`], [`Self::packed`], [`Self::group_scales_i64`], and [`Self::group_scales_fp`].
pub struct PackedFourRussiansTernary {
    rows: usize,
    cols: usize,
    strips: usize,
    /// `packed[m * cols + k] in 0..=80` encodes `(T[4m, k], T[4m+1, k], T[4m+2, k], T[4m+3, k])`.
    packed: Vec<u8>,
    /// Optional row-major `(rows x (cols / 128))` exact `f16 * 2^24` integer group scales.
    group_scales_i64: Option<Vec<i64>>,
    /// Matching `Fp61` representation of `group_scales_i64`.
    group_scales_fp: Option<Vec<Fp>>,
    outerlab_cache: OnceLock<Arc<CachedOuterLabWeightState>>,
}

impl Clone for PackedFourRussiansTernary {
    fn clone(&self) -> Self {
        let outerlab_cache = OnceLock::new();
        if let Some(cached) = self.outerlab_cache.get() {
            let _ = outerlab_cache.set(Arc::clone(cached));
        }
        Self {
            rows: self.rows,
            cols: self.cols,
            strips: self.strips,
            packed: self.packed.clone(),
            group_scales_i64: self.group_scales_i64.clone(),
            group_scales_fp: self.group_scales_fp.clone(),
            outerlab_cache,
        }
    }
}

impl std::fmt::Debug for PackedFourRussiansTernary {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PackedFourRussiansTernary")
            .field("rows", &self.rows)
            .field("cols", &self.cols)
            .field("strips", &self.strips)
            .field("has_group_scales", &self.group_scales_i64.is_some())
            .finish()
    }
}

/// Encode 4 signed trits in `{-1, 0, +1}` into one base-3 byte in `0..=80`.
#[inline(always)]
pub fn encode_4_trits(t0: i8, t1: i8, t2: i8, t3: i8) -> u8 {
    debug_assert!((-1..=1).contains(&t0) && (-1..=1).contains(&t1) && (-1..=1).contains(&t2) && (-1..=1).contains(&t3));
    ((t0 + 1) + 3 * (t1 + 1) + 9 * (t2 + 1) + 27 * (t3 + 1)) as u8
}

/// Decode one base-3 byte in `0..=80` back into 4 signed trits in `{-1, 0, +1}`.
#[inline(always)]
pub fn decode_4_trits(code: u8) -> [i8; 4] {
    debug_assert!(code < 81);
    let mut v = code;
    let t0 = (v % 3) as i8 - 1;
    v /= 3;
    let t1 = (v % 3) as i8 - 1;
    v /= 3;
    let t2 = (v % 3) as i8 - 1;
    v /= 3;
    let t3 = (v % 3) as i8 - 1;
    [t0, t1, t2, t3]
}

// Fill the final row-major strip buffer directly. A task handles several
// consecutive strips so the scheduler sees fewer claims and allocations.
// Even the last, shorter task contains only whole strips.
fn pack_strips(strips: usize, cols: usize, fill: impl Fn(usize, &mut [u8]) + Sync) -> Vec<u8> {
    const TILE: usize = 8;
    let mut packed = vec![0u8; strips * cols];
    par_chunks_mut(&mut packed, strips.min(TILE) * cols, |tile, dst| {
        for (j, strip) in dst.chunks_exact_mut(cols).enumerate() {
            fill(tile * TILE + j, strip);
        }
    });
    packed
}

impl PackedFourRussiansTernary {
    /// Pack a row-major dense unscaled ternary matrix `trits[r * cols + k] in {-1, 0, +1}`.
    pub fn from_trits(rows: usize, cols: usize, trits: &[i8]) -> Result<Self, SumcheckVerifyError> {
        if rows == 0 || cols == 0 || trits.len() != rows.saturating_mul(cols) {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "trits len {} != {} x {}",
                trits.len(),
                rows,
                cols
            )));
        }
        if let Some(&bad) = trits.iter().find(|&&v| !(-1..=1).contains(&v)) {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "non-ternary weight {bad} outside {{-1, 0, +1}}"
            )));
        }
        let strips = rows.div_ceil(FOUR_RUSSIANS_STRIP_ROWS);
        let packed = pack_strips(strips, cols, |m, out| {
            let r0 = 4 * m;
            for k in 0..cols {
                let t0 = trits[r0 * cols + k];
                let t1 = if r0 + 1 < rows { trits[(r0 + 1) * cols + k] } else { 0 };
                let t2 = if r0 + 2 < rows { trits[(r0 + 2) * cols + k] } else { 0 };
                let t3 = if r0 + 3 < rows { trits[(r0 + 3) * cols + k] } else { 0 };
                out[k] = encode_4_trits(t0, t1, t2, t3);
            }
        });
        Ok(Self {
            rows,
            cols,
            strips,
            packed,
            group_scales_i64: None,
            group_scales_fp: None,
            outerlab_cache: OnceLock::new(),
        })
    }

    /// Pack dense trits together with explicit per-128-column integer group scales (`rows x (cols/128)`).
    pub fn from_trits_with_group128_scales(
        rows: usize,
        cols: usize,
        trits: &[i8],
        group_scales_i64: Vec<i64>,
    ) -> Result<Self, SumcheckVerifyError> {
        if cols % PTQ1_0_BLOCK_ELEMS != 0 {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "group-128 scales require cols % 128 == 0 (got cols={cols})"
            )));
        }
        let num_groups = cols / PTQ1_0_BLOCK_ELEMS;
        if group_scales_i64.len() != rows.saturating_mul(num_groups) {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "group_scales len {} != {} x {}",
                group_scales_i64.len(),
                rows,
                num_groups
            )));
        }
        if let Some(&bad) = group_scales_i64.iter().find(|&&s| s.unsigned_abs() >= PTQ1_0_SCALE_ABS_BOUND) {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "group scale {bad} outside |M| < 2^40 (not an f16 * 2^24 dyadic)"
            )));
        }
        let mut base = Self::from_trits(rows, cols, trits)?;
        let scales_fp: Vec<Fp> = group_scales_i64.iter().map(|&s| fp_from_i64(s)).collect();
        base.group_scales_i64 = Some(group_scales_i64);
        base.group_scales_fp = Some(scales_fp);
        Ok(base)
    }

    /// Pack directly from raw GGUF `PTQ1_0` block bytes (`rows` output rows x `cols` inputs,
    /// `cols % 128 == 0`), parsing BOTH the 26-byte base-3 trits AND the trailing 2-byte `f16`
    /// group-128 scale `raw_blocks[off + 26..off + 28]` (`F1.1d`)!
    pub fn from_ptq1_0_blocks(
        rows: usize,
        cols: usize,
        raw_blocks: &[u8],
    ) -> Result<Self, SumcheckVerifyError> {
        if rows == 0 || cols == 0 || cols % PTQ1_0_BLOCK_ELEMS != 0 {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "PTQ1_0 shape {} x {} requires cols % 128 == 0",
                rows, cols
            )));
        }
        let blocks_per_row = cols / PTQ1_0_BLOCK_ELEMS;
        let expected = rows.checked_mul(blocks_per_row)
            .and_then(|n| n.checked_mul(PTQ1_0_BLOCK_BYTES))
            .ok_or_else(|| SumcheckVerifyError::InvalidShape("PTQ1_0 byte length overflow".into()))?;
        if raw_blocks.len() != expected {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "PTQ1_0 byte length {} != expected {}",
                raw_blocks.len(),
                expected
            )));
        }
        let row_bytes = blocks_per_row * PTQ1_0_BLOCK_BYTES;

        // Parse & validate ALL `f16` group-128 scales from `raw_blocks[off + 26..off + 28]`.
        let mut group_scales_i64 = Vec::with_capacity(rows * blocks_per_row);
        let mut group_scales_fp = Vec::with_capacity(rows * blocks_per_row);
        for r in 0..rows {
            for b in 0..blocks_per_row {
                let off = r * row_bytes + b * PTQ1_0_BLOCK_BYTES;
                let bits = u16::from_le_bytes([raw_blocks[off + 26], raw_blocks[off + 27]]);
                let m = f16_to_exact_dyadic_i64(bits)?;
                group_scales_i64.push(m);
                group_scales_fp.push(fp_from_i64(m));
            }
        }

        let strips = rows.div_ceil(FOUR_RUSSIANS_STRIP_ROWS);
        let packed = pack_strips(strips, cols, |m, out| {
            let r0 = 4 * m;
            let mut blk_trits = [[0i8; PTQ1_0_BLOCK_ELEMS]; 4];
            for b in 0..blocks_per_row {
                for s in 0..4 {
                    if r0 + s < rows {
                        let off = (r0 + s) * row_bytes + b * PTQ1_0_BLOCK_BYTES;
                        decode_ptq1_trit_block(&raw_blocks[off..off + 26], &mut blk_trits[s]);
                    } else {
                        blk_trits[s].fill(0);
                    }
                }
                let k0 = b * PTQ1_0_BLOCK_ELEMS;
                for j in 0..PTQ1_0_BLOCK_ELEMS {
                    out[k0 + j] = encode_4_trits(
                        blk_trits[0][j],
                        blk_trits[1][j],
                        blk_trits[2][j],
                        blk_trits[3][j],
                    );
                }
            }
        });
        Ok(Self {
            rows,
            cols,
            strips,
            packed,
            group_scales_i64: Some(group_scales_i64),
            group_scales_fp: Some(group_scales_fp),
            outerlab_cache: OnceLock::new(),
        })
    }

    /// Pack directly from a 2-bit MLX/Bonsai [`BonsaiPacked`] ternary weight view, preserving its
    /// row-major group-128 `f16` scales EXACTLY (`M = s * 2^24` straight from the `f16` bits).
    ///
    /// Rejects (structured [`SumcheckVerifyError::InvalidShape`], never a silent unscaled fallback):
    /// any scale layout other than row-major group-128 (`cols % 128 != 0` or
    /// `scales.len() != rows * cols / 128`), and any non-finite (`NaN` / `±Inf`) scale.
    pub fn from_bonsai_packed(bp: &BonsaiPacked<'_>) -> Result<Self, SumcheckVerifyError> {
        const _: () = assert!(crate::hadamard::GROUP == PTQ1_0_BLOCK_ELEMS);
        if bp.rows == 0 || bp.cols == 0 || bp.cols % PTQ1_0_BLOCK_ELEMS != 0 {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "BonsaiPacked {} x {}: only row-major group-{PTQ1_0_BLOCK_ELEMS} layouts are supported",
                bp.rows, bp.cols
            )));
        }
        let num_groups = bp.cols / PTQ1_0_BLOCK_ELEMS;
        let expected_scales = bp.rows.checked_mul(num_groups).ok_or_else(|| {
            SumcheckVerifyError::InvalidShape("BonsaiPacked scales length overflow".into())
        })?;
        if bp.scales.len() != expected_scales {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "BonsaiPacked scales len {} != {} x {} (group size != {PTQ1_0_BLOCK_ELEMS})",
                bp.scales.len(),
                bp.rows,
                num_groups
            )));
        }
        let scales_i64: Vec<i64> = bp
            .scales
            .iter()
            .map(|&bits| f16_to_exact_dyadic_i64(bits))
            .collect::<Result<_, _>>()?;
        let (trits, _scales_f32) = bp.ternary().map_err(SumcheckVerifyError::InvalidShape)?;
        Self::from_trits_with_group128_scales(bp.rows, bp.cols, &trits, scales_i64)
    }

    /// Number of output rows `N`.
    #[inline]
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// Number of input columns `K`.
    #[inline]
    pub fn cols(&self) -> usize {
        self.cols
    }

    /// Number of 4-row strips `ceil(rows / 4)`.
    #[inline]
    pub fn strips(&self) -> usize {
        self.strips
    }

    /// Read-only strip-major packed codes (`strips x cols`, every byte in `0..=80`).
    #[inline]
    pub fn packed(&self) -> &[u8] {
        &self.packed
    }

    /// Read-only row-major `(rows x (cols / 128))` exact `f16 * 2^24` group scales, if any.
    #[inline]
    pub fn group_scales_i64(&self) -> Option<&[i64]> {
        self.group_scales_i64.as_deref()
    }

    /// Read-only `Fp61` image of [`Self::group_scales_i64`], if any.
    #[inline]
    pub fn group_scales_fp(&self) -> Option<&[Fp]> {
        self.group_scales_fp.as_deref()
    }

    #[inline]
    pub fn has_group_scales(&self) -> bool {
        self.group_scales_fp.is_some()
    }

    #[inline]
    pub fn num_groups(&self) -> usize {
        if self.group_scales_fp.is_some() {
            self.cols / PTQ1_0_BLOCK_ELEMS
        } else {
            0
        }
    }

    /// Read single signed trit `T[row, col] in {-1, 0, +1}`.
    #[inline]
    pub fn get_trit(&self, row: usize, col: usize) -> i8 {
        debug_assert!(row < self.rows && col < self.cols);
        decode_4_trits(self.packed[(row / 4) * self.cols + col])[row & 3]
    }

    /// Read effective weight `W[row, col] = T[row, col] * M[row, col/128]` (or `T[row, col]` if unscaled) in `Fp`.
    #[inline]
    pub fn get_effective_weight_fp(&self, row: usize, col: usize) -> Fp {
        let t = self.get_trit(row, col);
        if t == 0 {
            return Fp::ZERO;
        }
        match &self.group_scales_fp {
            Some(sc) => {
                let g = col / PTQ1_0_BLOCK_ELEMS;
                let m = sc[row * (self.cols / PTQ1_0_BLOCK_ELEMS) + g];
                if t == 1 { m } else { -m }
            }
            None => if t == 1 { Fp::ONE } else { -Fp::ONE },
        }
    }

    /// Mutate a single trit `T[row, col]` and invalidate the cached `OuterLab71` commitment.
    pub fn set_trit(&mut self, row: usize, col: usize, val: i8) {
        assert!(row < self.rows && col < self.cols && (-1..=1).contains(&val));
        let idx = (row / 4) * self.cols + col;
        let mut t = decode_4_trits(self.packed[idx]);
        t[row & 3] = val;
        self.packed[idx] = encode_4_trits(t[0], t[1], t[2], t[3]);
        self.outerlab_cache = OnceLock::new();
    }

    /// Mutate one group-128 scale `M[row, group]` and invalidate the cached `OuterLab71` commitment.
    /// Reject out-of-range or absent scales before changing either view or cache.
    pub fn set_group_scale_i64(
        &mut self, row: usize, group: usize, val: i64,
    ) -> Result<(), SumcheckVerifyError> {
        let groups = self.cols / PTQ1_0_BLOCK_ELEMS;
        if row >= self.rows || group >= groups || val.unsigned_abs() >= PTQ1_0_SCALE_ABS_BOUND {
            return Err(SumcheckVerifyError::InvalidShape("invalid scale coordinate or magnitude".into()));
        }
        let (Some(si), Some(sf)) = (&mut self.group_scales_i64, &mut self.group_scales_fp) else {
            return Err(SumcheckVerifyError::ScaleTableUnavailable);
        };
        let idx = row * groups + group;
        si[idx] = val;
        sf[idx] = fp_from_i64(val);
        self.outerlab_cache = OnceLock::new();
        Ok(())
    }

    /// Lazily build and cache the `Standard128` `OuterLab71` `ColumnKind::Ternary` commitment state ONCE.
    fn outerlab_state(&self) -> Result<&Arc<CachedOuterLabWeightState>, SumcheckVerifyError> {
        if let Some(existing) = self.outerlab_cache.get() {
            return Ok(existing);
        }
        self.initialize_outerlab(None)
    }

    /// Populate an unshared candidate. Authenticate the ordered model
    /// commitment against the local registration before use.
    pub fn restore_outerlab_rows(&mut self, input: &mut &[u8]) -> Result<(), SumcheckVerifyError> {
        if self.outerlab_cache.get().is_some() {
            return Err(SumcheckVerifyError::WeightOpeningMismatch);
        }
        self.initialize_outerlab(Some(input))?;
        Ok(())
    }

    pub fn append_outerlab_rows(&self, out: &mut Vec<u8>) -> Result<(), SumcheckVerifyError> {
        let st = self.outerlab_state()?;
        for tile in &st.tile_states {
            out.extend_from_slice(&tile.rows_bytes(&st.params));
        }
        Ok(())
    }

    fn initialize_outerlab(&self, mut input: Option<&mut &[u8]>) -> Result<&Arc<CachedOuterLabWeightState>, SumcheckVerifyError> {
        let (_log_n, log_k, total_vars, tile_vars, active_tiles) =
            outerlab_tile_geometry(self.rows, self.cols);
        let params = get_outerlab_norm1_params(tile_vars)?;
        let tile_cap = 1usize << tile_vars;
        let num_rings = tile_cap / 64;
        let cols_pad = 1usize << log_k;
        let lut: [[i8; 4]; 81] = std::array::from_fn(|c| decode_4_trits(c as u8));

        let mut tile_states = Vec::with_capacity(active_tiles);
        let mut tile_roots_wire = Vec::with_capacity(active_tiles);

        for t_idx in 0..active_tiles {
            let start_idx = t_idx * tile_cap;
            let end_idx = start_idx + tile_cap;
            let r_lo = start_idx >> log_k;
            let r_hi = ((end_idx - 1) >> log_k).min(self.rows - 1);

            let mut pos_words = vec![0u64; num_rings];
            let mut neg_words = vec![0u64; num_rings];
            for r in r_lo..=r_hi {
                let strip_row = &self.packed[(r / 4) * self.cols..(r / 4 + 1) * self.cols];
                let lane = r & 3;
                let row_base = r * cols_pad;
                for k in 0..self.cols {
                    let g_idx = row_base + k;
                    if g_idx < start_idx || g_idx >= end_idx {
                        continue;
                    }
                    let t = lut[strip_row[k] as usize][lane];
                    if t != 0 {
                        let local = g_idx - start_idx;
                        let w = local >> 6;
                        let bit = 1u64 << (local & 63);
                        if t == 1 {
                            pos_words[w] |= bit;
                        } else {
                            neg_words[w] |= bit;
                        }
                    }
                }
            }
            let tile = PackedTernaryTile {
                rows: 1,
                cols: tile_cap,
                num_rings_padded: num_rings,
                pos_words,
                neg_words,
            };
            let blinder = deterministic_outerlab_blinder(self.rows, self.cols, t_idx);
            let st = if let Some(rows) = input.as_deref_mut() {
                let len = CompactTernaryState::checkpoint_len(&params);
                let (head, rest) = rows.split_at_checked(len)
                    .ok_or(SumcheckVerifyError::WeightOpeningMismatch)?;
                *rows = rest;
                CompactTernaryState::restore_from_rows(&params, tile, blinder, head)
            } else {
                CompactTernaryState::commit(&params, tile, blinder)
            }.ok_or(SumcheckVerifyError::WeightOpeningMismatch)?;
            tile_roots_wire.push(st.root().to_wire_bytes());
            tile_states.push(st);
        }

        let scale_commit = self.group_scales_fp.as_ref().map(|sc| {
            commit_fp_matrix(b"dww/4r-scales/v1", self.rows, self.cols / PTQ1_0_BLOCK_ELEMS, sc)
        });
        let weight_commit_root = compute_outerlab_weight_root(
            self.rows,
            self.cols,
            total_vars,
            tile_vars,
            active_tiles,
            &tile_roots_wire,
            scale_commit,
        );
        let built = Arc::new(CachedOuterLabWeightState {
            params,
            tile_states,
            tile_roots_wire,
            scale_commit,
            weight_commit_root,
        });
        let _ = self.outerlab_cache.set(built);
        Ok(self.outerlab_cache.get().expect("outerlab_cache populated"))
    }

    /// Compute (and cache) the deterministic `Standard128` `OuterLab71` [`WeightCommitment`].
    pub fn commitment(&self) -> WeightCommitment {
        let st = self.outerlab_state().expect("valid OuterLab71 Standard128 geometry");
        WeightCommitment {
            rows: self.rows,
            cols: self.cols,
            root: st.weight_commit_root,
        }
    }

    /// Exact cleartext integer GEMV `y = W * x` in `i128` applying exact `PTQ1_0` `f16` group-128
    /// scales (`M_{r, g} = s_{r, g} * 2^24`) when present, or unscaled ternary trits otherwise.
    pub fn cleartext_gemv_i128(&self, x: &[i64]) -> Vec<i128> {
        assert_eq!(x.len(), self.cols);
        let lut: [[i8; 4]; 81] = std::array::from_fn(|c| decode_4_trits(c as u8));
        if let Some(ref scales) = self.group_scales_i64 {
            let num_groups = self.cols / PTQ1_0_BLOCK_ELEMS;
            const STRIP_CHUNK: usize = 32;
            let chunks = self.strips.div_ceil(STRIP_CHUNK);
            let parts: Vec<Vec<i128>> = par_map(chunks, |ci| {
                let m0 = ci * STRIP_CHUNK;
                let m1 = (m0 + STRIP_CHUNK).min(self.strips);
                let mut out = Vec::with_capacity((m1 - m0) * 4);
                for m in m0..m1 {
                    let row_bytes = &self.packed[m * self.cols..(m + 1) * self.cols];
                    let r0 = 4 * m;
                    let (mut a0, mut a1, mut a2, mut a3) = (0i128, 0i128, 0i128, 0i128);
                    for g in 0..num_groups {
                        let k0 = g * PTQ1_0_BLOCK_ELEMS;
                        let (mut g0, mut g1, mut g2, mut g3) = (0i64, 0i64, 0i64, 0i64);
                        for (&code, &xv) in
                            row_bytes[k0..k0 + PTQ1_0_BLOCK_ELEMS].iter().zip(x[k0..k0 + PTQ1_0_BLOCK_ELEMS].iter())
                        {
                            let t = lut[code as usize];
                            g0 += (t[0] as i64) * xv;
                            g1 += (t[1] as i64) * xv;
                            g2 += (t[2] as i64) * xv;
                            g3 += (t[3] as i64) * xv;
                        }
                        a0 += i128::from(g0) * i128::from(scales[r0 * num_groups + g]);
                        if r0 + 1 < self.rows {
                            a1 += i128::from(g1) * i128::from(scales[(r0 + 1) * num_groups + g]);
                        }
                        if r0 + 2 < self.rows {
                            a2 += i128::from(g2) * i128::from(scales[(r0 + 2) * num_groups + g]);
                        }
                        if r0 + 3 < self.rows {
                            a3 += i128::from(g3) * i128::from(scales[(r0 + 3) * num_groups + g]);
                        }
                    }
                    out.push(a0);
                    if r0 + 1 < self.rows { out.push(a1); }
                    if r0 + 2 < self.rows { out.push(a2); }
                    if r0 + 3 < self.rows { out.push(a3); }
                }
                out
            });
            parts.into_iter().flatten().collect()
        } else {
            self.cleartext_gemv_i64(x).into_iter().map(i128::from).collect()
        }
    }

    /// Exact cleartext batched GEMM `Y = W * X` in `i128` (`t_tok x rows`), applying `f16` scales.
    pub fn cleartext_gemm_i128(&self, x_rows: &[i64], t_tok: usize) -> Vec<i128> {
        assert_eq!(x_rows.len(), t_tok * self.cols);
        let mut y = Vec::with_capacity(t_tok * self.rows);
        for t in 0..t_tok {
            y.extend_from_slice(&self.cleartext_gemv_i128(&x_rows[t * self.cols..(t + 1) * self.cols]));
        }
        y
    }

    /// Fast cleartext integer ternary GEMV `y = W * x` (`x: &[i64]`, returns `Vec<i64>`).
    /// Applies `f16` group-128 scales when present (exact for typical magnitudes; use
    /// [`Self::cleartext_gemv_i128`] for full 128-bit range).
    pub fn cleartext_gemv_i64(&self, x: &[i64]) -> Vec<i64> {
        if self.group_scales_i64.is_some() {
            return self.cleartext_gemv_i128(x).into_iter().map(|v| v as i64).collect();
        }
        assert_eq!(x.len(), self.cols);
        let lut: [[i8; 4]; 81] = std::array::from_fn(|c| decode_4_trits(c as u8));
        const STRIP_CHUNK: usize = 32;
        let chunks = self.strips.div_ceil(STRIP_CHUNK);
        let parts: Vec<Vec<i64>> = par_map(chunks, |ci| {
            let m0 = ci * STRIP_CHUNK;
            let m1 = (m0 + STRIP_CHUNK).min(self.strips);
            let mut out = Vec::with_capacity((m1 - m0) * 4);
            for m in m0..m1 {
                let row_bytes = &self.packed[m * self.cols..(m + 1) * self.cols];
                let (mut a0, mut a1, mut a2, mut a3) = (0i64, 0i64, 0i64, 0i64);
                for (&code, &xv) in row_bytes.iter().zip(x.iter()) {
                    let t = lut[code as usize];
                    a0 += (t[0] as i64) * xv;
                    a1 += (t[1] as i64) * xv;
                    a2 += (t[2] as i64) * xv;
                    a3 += (t[3] as i64) * xv;
                }
                let r0 = 4 * m;
                out.push(a0);
                if r0 + 1 < self.rows { out.push(a1); }
                if r0 + 2 < self.rows { out.push(a2); }
                if r0 + 3 < self.rows { out.push(a3); }
            }
            out
        });
        parts.into_iter().flatten().collect()
    }

    /// Cleartext batched ternary GEMM `Y = W * X` (`X` is `t_tok x cols` row-major, returns `t_tok x rows`).
    pub fn cleartext_gemm_i64(&self, x_rows: &[i64], t_tok: usize) -> Vec<i64> {
        assert_eq!(x_rows.len(), t_tok * self.cols);
        let mut y = Vec::with_capacity(t_tok * self.rows);
        for t in 0..t_tok {
            y.extend_from_slice(&self.cleartext_gemv_i64(&x_rows[t * self.cols..(t + 1) * self.cols]));
        }
        y
    }
}

// =================================================================================================
// Multilinear Equality Table `eq(r, x)` & Hoisted-LUT Four-Russians `W~(r_2, k)` Kernel
// =================================================================================================

/// Expand the multilinear equality table `eq(r, i) = prod_b ((1 - r_b)(1 - i_b) + r_b * i_b)`
/// for `i = 0 .. (1 << r.len())` (LSB-first indexing: bit `b` of `i` matches `r[b]`).
pub fn eq_evals(r: &[B61Ext5]) -> Vec<B61Ext5> {
    assert!(r.len() < usize::BITS as usize, "equality table too large");
    let mut table = vec![B61Ext5::ZERO; 1usize << r.len()];
    table[0] = B61Ext5::ONE;
    for (bit, &ri) in r.iter().enumerate() {
        let (lo, hi) = table.split_at_mut(1usize << bit);
        for (v, next) in lo.iter_mut().zip(hi) {
            // v * (1 - ri) = v - v * ri. Reuse the high branch product.
            *next = *v * ri;
            *v = *v - *next;
        }
    }
    table
}

/// Evaluate the `81`-entry Four-Russians lookup table for 4 `B61Ext5` row weights `(e0, e1, e2, e3)`
/// using **80 `Ext5` additions/subtractions and ZERO multiplications**.
#[inline]
pub fn build_four_russians_lut(
    e0: [u64; 5],
    e1: [u64; 5],
    e2: [u64; 5],
    e3: [u64; 5],
) -> [[u64; 5]; FOUR_RUSSIANS_LUT_SIZE] {
    let mut lut = [[0u64; 5]; FOUR_RUSSIANS_LUT_SIZE];
    let zero = [0u64; 5];
    lut[0] = ext5_sub_limbs(zero, e0);
    lut[1] = zero;
    lut[2] = e0;

    for i in 0..3 {
        let mid = lut[i];
        lut[3 + i] = mid;
        lut[i] = ext5_sub_limbs(mid, e1);
        lut[6 + i] = ext5_add_limbs(mid, e1);
    }

    for i in 0..9 {
        let mid = lut[i];
        lut[9 + i] = mid;
        lut[i] = ext5_sub_limbs(mid, e2);
        lut[18 + i] = ext5_add_limbs(mid, e2);
    }

    for i in 0..27 {
        let mid = lut[i];
        lut[27 + i] = mid;
        lut[i] = ext5_sub_limbs(mid, e3);
        lut[54 + i] = ext5_add_limbs(mid, e3);
    }
    lut
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn accum_strip_avx2(acc: &mut [[u64; 5]], row_bytes: &[u8], lut: &[[u64; 5]; 81]) {
    use std::arch::x86_64::{_mm256_add_epi64, _mm256_loadu_si256, _mm256_storeu_si256};
    debug_assert_eq!(acc.len(), row_bytes.len());
    for (dst, &code) in acc.iter_mut().zip(row_bytes.iter()) {
        let src = &lut[code as usize];
        let a = _mm256_loadu_si256(dst.as_ptr() as *const _);
        let b = _mm256_loadu_si256(src.as_ptr() as *const _);
        let s = _mm256_add_epi64(a, b);
        _mm256_storeu_si256(dst.as_mut_ptr() as *mut _, s);
        dst[4] = dst[4].wrapping_add(src[4]);
    }
}

#[cfg(target_arch = "aarch64")]
#[inline]
unsafe fn accum_strip_neon(acc: &mut [[u64; 5]], row_bytes: &[u8], lut: &[[u64; 5]; 81]) {
    use std::arch::aarch64::{vaddq_u64, vld1q_u64, vst1q_u64};
    debug_assert_eq!(acc.len(), row_bytes.len());
    for (dst, &code) in acc.iter_mut().zip(row_bytes.iter()) {
        let src = &lut[code as usize];
        let a01 = vld1q_u64(dst.as_ptr());
        let b01 = vld1q_u64(src.as_ptr());
        vst1q_u64(dst.as_mut_ptr(), vaddq_u64(a01, b01));
        let a23 = vld1q_u64(dst.as_ptr().add(2));
        let b23 = vld1q_u64(src.as_ptr().add(2));
        vst1q_u64(dst.as_mut_ptr().add(2), vaddq_u64(a23, b23));
        dst[4] = dst[4].wrapping_add(src[4]);
    }
}

#[cfg(any(test, not(target_arch = "aarch64")))]
#[inline]
fn accum_strip_portable(acc: &mut [[u64; 5]], row_bytes: &[u8], lut: &[[u64; 5]; 81]) {
    debug_assert_eq!(acc.len(), row_bytes.len());
    for (dst, &code) in acc.iter_mut().zip(row_bytes.iter()) {
        let src = &lut[code as usize];
        dst[0] = dst[0].wrapping_add(src[0]);
        dst[1] = dst[1].wrapping_add(src[1]);
        dst[2] = dst[2].wrapping_add(src[2]);
        dst[3] = dst[3].wrapping_add(src[3]);
        dst[4] = dst[4].wrapping_add(src[4]);
    }
}

#[inline(always)]
fn accum_strip_dispatch(
    acc: &mut [[u64; 5]],
    row_slice: &[u8],
    lut: &[[u64; 5]; 81],
    #[cfg(target_arch = "x86_64")] use_avx2: bool,
) {
    debug_assert!(
        row_slice.iter().all(|&c| (c as usize) < FOUR_RUSSIANS_LUT_SIZE),
        "packed Four-Russians code outside 0..=80"
    );
    #[cfg(target_arch = "x86_64")]
    {
        if use_avx2 {
            unsafe { accum_strip_avx2(acc, row_slice, lut) };
        } else {
            accum_strip_portable(acc, row_slice, lut);
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        unsafe { accum_strip_neon(acc, row_slice, lut) };
    }
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        accum_strip_portable(acc, row_slice, lut);
    }
}

/// Active SIMD backend label for diagnostics and benchmarks.
pub fn four_russians_simd_backend() -> &'static str {
    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx2") {
            return "x86_64-avx2";
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        return "aarch64-neon";
    }
    #[allow(unreachable_code)]
    "portable"
}

/// Evaluate `g(k) = W~(r_2, k) = sum_{j=0}^{N-1} eq(r_2, j) * W[j, k]` for all `k in 0..K`:
/// - For unscaled ternary matrices: hoists [`build_four_russians_lut`] strictly OUTSIDE the
///   column-tile loop (`1x` per 4-row strip across all column tiles, `0` field multiplications!).
/// - For `PTQ1_0` group-128 scaled matrices: folds `eq(r_2, j) * M[j, g]` into the 4-row strip LUT
///   once per `(strip, 128-col group)` and streams all `128` columns in L1 cache.
pub fn eval_w_mle_four_russians(w: &PackedFourRussiansTernary, eq_r2: &[B61Ext5]) -> Vec<B61Ext5> {
    assert!(eq_r2.len() >= w.rows, "eq(r_2) table len {} < rows {}", eq_r2.len(), w.rows);
    let cols = w.cols;
    let strips = w.strips;

    #[cfg(target_arch = "x86_64")]
    let use_avx2 = std::is_x86_feature_detected!("avx2");

    if let Some(ref scales_fp) = w.group_scales_fp {
        // Scaled PTQ1_0 path: each 128-column group shares one scale per row; parallelize across groups.
        let num_groups = cols / PTQ1_0_BLOCK_ELEMS;
        let group_results: Vec<Vec<B61Ext5>> = par_map(num_groups, |g| {
            let k0 = g * PTQ1_0_BLOCK_ELEMS;
            let k1 = k0 + PTQ1_0_BLOCK_ELEMS;
            let mut acc = vec![[0u64; 5]; PTQ1_0_BLOCK_ELEMS];
            let mut s = 0usize;
            while s < strips {
                let batch_end = (s + LAZY_STRIPS_PER_REDUCE).min(strips);
                for m in s..batch_end {
                    let r0 = 4 * m;
                    let e0 = if r0 < w.rows {
                        eq_r2[r0].mul_base(scales_fp[r0 * num_groups + g]).to_raw_u64s()
                    } else {
                        [0u64; 5]
                    };
                    let e1 = if r0 + 1 < w.rows {
                        eq_r2[r0 + 1].mul_base(scales_fp[(r0 + 1) * num_groups + g]).to_raw_u64s()
                    } else {
                        [0u64; 5]
                    };
                    let e2 = if r0 + 2 < w.rows {
                        eq_r2[r0 + 2].mul_base(scales_fp[(r0 + 2) * num_groups + g]).to_raw_u64s()
                    } else {
                        [0u64; 5]
                    };
                    let e3 = if r0 + 3 < w.rows {
                        eq_r2[r0 + 3].mul_base(scales_fp[(r0 + 3) * num_groups + g]).to_raw_u64s()
                    } else {
                        [0u64; 5]
                    };
                    let lut = build_four_russians_lut(e0, e1, e2, e3);
                    let row_slice = &w.packed[m * cols + k0..m * cols + k1];
                    accum_strip_dispatch(
                        &mut acc,
                        row_slice,
                        &lut,
                        #[cfg(target_arch = "x86_64")]
                        use_avx2,
                    );
                }
                for a in &mut acc {
                    a[0] = reduce_p61_lt_8p(a[0]);
                    a[1] = reduce_p61_lt_8p(a[1]);
                    a[2] = reduce_p61_lt_8p(a[2]);
                    a[3] = reduce_p61_lt_8p(a[3]);
                    a[4] = reduce_p61_lt_8p(a[4]);
                }
                s = batch_end;
            }
            acc.into_iter()
                .map(|a| B61Ext5::from_raw_u64s(a).expect("canonical P61 limbs"))
                .collect()
        });
        let mut out = Vec::with_capacity(cols);
        for gr in group_results {
            out.extend(gr);
        }
        return out;
    }

    // Unscaled ternary path: hoist `build_four_russians_lut` OUTSIDE the column-tile loop!
    let eq_raw: Vec<[u64; 5]> = (0..strips * 4)
        .map(|r| if r < w.rows { eq_r2[r].to_raw_u64s() } else { [0u64; 5] })
        .collect();

    let num_tiles = cols.div_ceil(COL_TILE);
    let mut tile_accs: Vec<Vec<[u64; 5]>> = (0..num_tiles)
        .map(|ti| {
            let k0 = ti * COL_TILE;
            let k1 = (k0 + COL_TILE).min(cols);
            vec![[0u64; 5]; k1 - k0]
        })
        .collect();

    let mut strip_base = 0usize;
    while strip_base < strips {
        let strip_end = (strip_base + HOISTED_LUT_STRIP_BATCH).min(strips);
        let batch_strips = strip_end - strip_base;
        // Precompute EVERY strip's 81-entry LUT ONCE for this strip batch (outside all tiles!).
        let luts: Vec<[[u64; 5]; FOUR_RUSSIANS_LUT_SIZE]> = par_map(batch_strips, |off| {
            let m = strip_base + off;
            build_four_russians_lut(
                eq_raw[4 * m],
                eq_raw[4 * m + 1],
                eq_raw[4 * m + 2],
                eq_raw[4 * m + 3],
            )
        });

        let updated: Vec<Vec<[u64; 5]>> = par_map(num_tiles, |ti| {
            let k0 = ti * COL_TILE;
            let k1 = (k0 + COL_TILE).min(cols);
            let mut acc = tile_accs[ti].clone();
            let mut off = 0usize;
            while off < batch_strips {
                let sub_end = (off + LAZY_STRIPS_PER_REDUCE).min(batch_strips);
                for j in off..sub_end {
                    let m = strip_base + j;
                    let row_slice = &w.packed[m * cols + k0..m * cols + k1];
                    accum_strip_dispatch(
                        &mut acc,
                        row_slice,
                        &luts[j],
                        #[cfg(target_arch = "x86_64")]
                        use_avx2,
                    );
                }
                for a in &mut acc {
                    a[0] = reduce_p61_lt_8p(a[0]);
                    a[1] = reduce_p61_lt_8p(a[1]);
                    a[2] = reduce_p61_lt_8p(a[2]);
                    a[3] = reduce_p61_lt_8p(a[3]);
                    a[4] = reduce_p61_lt_8p(a[4]);
                }
                off = sub_end;
            }
            acc
        });
        tile_accs = updated;
        strip_base = strip_end;
    }

    let mut out = Vec::with_capacity(cols);
    for acc in tile_accs {
        out.extend(
            acc.into_iter()
                .map(|a| B61Ext5::from_raw_u64s(a).expect("canonical P61 limbs")),
        );
    }
    out
}

/// Scalar reference `g(k) = sum_{j=0}^{N-1} eq(r_2, j) * W[j, k]` for bit-exact differential tests.
pub fn eval_w_mle_scalar_reference(w: &PackedFourRussiansTernary, eq_r2: &[B61Ext5]) -> Vec<B61Ext5> {
    let mut out = vec![B61Ext5::ZERO; w.cols];
    for r in 0..w.rows {
        let er = eq_r2[r];
        for k in 0..w.cols {
            let w_fp = w.get_effective_weight_fp(r, k);
            if w_fp != Fp::ZERO {
                out[k] = out[k] + er.mul_base(w_fp);
            }
        }
    }
    out
}

/// Evaluate `W~(r_2, r_3) = sum_k g(k) * eq(r_3, k)` using Four-Russians.
pub fn eval_w_mle_point(w: &PackedFourRussiansTernary, r2: &[B61Ext5], r3: &[B61Ext5]) -> B61Ext5 {
    let eq2 = eq_evals(r2);
    let g = eval_w_mle_four_russians(w, &eq2);
    let eq3 = eq_evals(r3);
    g.iter()
        .zip(eq3.iter())
        .fold(B61Ext5::ZERO, |acc, (&gk, &ek)| acc + gk * ek)
}

// =================================================================================================
// Thaler MatMul Sumcheck + `Standard128` `OuterLab71` Weight PCS Opening (`F1.1a`)
// =================================================================================================

// Keep the canonical little-endian representation independent of host
// layout. Eight rate blocks amortize absorption without staging a full matrix.
fn absorb_le_words<T>(hash: &mut TurboShake256, values: &[T], encode: impl Fn(&T) -> [u8; 8]) {
    let mut buf = [0u8; 8 * dsig_field::keccak::RATE];
    for chunk in values.chunks(buf.len() / 8) {
        let bytes = &mut buf[..chunk.len() * 8];
        for (dst, value) in bytes.chunks_exact_mut(8).zip(chunk) {
            dst.copy_from_slice(&encode(value));
        }
        hash.absorb(bytes);
    }
}

/// Commit to an `Fp61` matrix/vector slice (`rows x cols`) using `TurboSHAKE256`.
pub fn commit_fp_matrix(tag: &[u8], rows: usize, cols: usize, data: &[Fp]) -> [u8; 32] {
    assert_eq!(data.len(), rows * cols);
    let mut hash = TurboShake256::new(0x1F);
    hash.absorb(tag).absorb_u64(rows as u64).absorb_u64(cols as u64);
    absorb_le_words(&mut hash, data, |x| x.value().to_le_bytes());
    hash.digest32()
}

/// Degree-3 `(r, g)` scale-product sumcheck reducing `W~(r_2, r_3) = sum_{r, g} eq(r_2, r)
/// eq(r_{3,hi}, g) * M[r, g] * T(r, g, r_{3,lo})` to a pure norm-1 ternary evaluation `eval_t`
/// opened under `Standard128` `OuterLab71` `ColumnKind::Ternary` and a scale evaluation `eval_m`
/// verified against `scale_commit`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScaleSumcheckOpening {
    pub num_groups: usize,
    pub round_polys: Vec<[B61Ext5; 4]>,
    pub eval_m: B61Ext5,
    pub eval_t: B61Ext5,
    pub scale_commit: [u8; 32],
    pub scales_fp: Vec<Fp>,
}

/// `Standard128` (`>= 128`-bit PQ) `OuterLab71` `ColumnKind::Ternary` PCS opening authenticating
/// `eval_w == W~(r_2, r_3)` against `WeightCommitment.root`!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightPcsOpening {
    pub total_vars: usize,
    pub tile_vars: usize,
    pub active_tiles: usize,
    pub outerlab_roots_wire: Vec<Vec<u8>>,
    pub tile_evals: Vec<B61Ext5>,
    pub outerlab_proofs_wire: Vec<Vec<u8>>,
    pub scale_opening: Option<ScaleSumcheckOpening>,
}

impl WeightPcsOpening {
    pub fn wire_bytes(&self) -> usize {
        let roots_b: usize = self.outerlab_roots_wire.iter().map(|v| 4 + v.len()).sum();
        let evals_b = self.tile_evals.len() * 40;
        let proofs_b: usize = self.outerlab_proofs_wire.iter().map(|v| 4 + v.len()).sum();
        let scale_b = self.scale_opening.as_ref().map_or(1, |s| {
            1 + 8 + s.round_polys.len() * 160 + 80 + 32 + s.scales_fp.len() * 8
        });
        24 + roots_b + evals_b + proofs_b + scale_b
    }
}

/// Cryptographically sound Thaler MatMul sumcheck proof for `Y = W * X` over `Fp61` / `B61Ext5`
/// with authenticated `x_vec`/`y_vec` commitments, non-tautological `(q0, q1, q2)` round checks,
/// and a `Standard128` `OuterLab71` `ColumnKind::Ternary` PCS opening on `WeightCommitment`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FourRussiansMatMulProof {
    pub t_tok: usize,
    pub rows: usize,
    pub cols: usize,
    pub weight_commit: WeightCommitment,
    pub x_commit: [u8; 32],
    pub y_commit: [u8; 32],
    /// Opened input activation matrix `X` (`t_tok x cols`), verified against `x_commit`.
    pub x_vec: Vec<Fp>,
    /// Opened output activation matrix `Y` (`t_tok x rows`), verified against `y_commit`.
    pub y_vec: Vec<Fp>,
    /// Initial claimed evaluation `Y~(r_1, r_2)`.
    pub initial_claim: B61Ext5,
    /// `log2(K_pad)` round polynomials `(q_i(0), q_i(1), q_i(2))` (explicit `q_i(1)` checked!).
    pub round_polys: Vec<(B61Ext5, B61Ext5, B61Ext5)>,
    /// Final claimed MLE evaluation `X~(r_1, r_3)`.
    pub eval_x: B61Ext5,
    /// Final claimed MLE evaluation `W~(r_2, r_3)`.
    pub eval_w: B61Ext5,
    /// Real `Standard128` `OuterLab71` PCS opening authenticating `eval_w` against `weight_commit.root`.
    pub weight_opening: WeightPcsOpening,
}

impl FourRussiansMatMulProof {
    /// Serialized proof size in bytes.
    pub fn proof_bytes(&self) -> usize {
        3 * 32
            + 40
            + 120 * self.round_polys.len()
            + 80
            + 8 * (self.x_vec.len() + self.y_vec.len())
            + self.weight_opening.wire_bytes()
    }
}

#[inline]
fn eval_deg2_at(q0: B61Ext5, q1: B61Ext5, q2: B61Ext5, r: B61Ext5) -> B61Ext5 {
    let one = B61Ext5::ONE;
    let two = B61Ext5::from_u64(2);
    let inv2 = Fp::INV_2;
    let l0 = ((r - one) * (r - two)).mul_base(inv2);
    let l1 = B61Ext5::ZERO - (r * (r - two));
    let l2 = (r * (r - one)).mul_base(inv2);
    q0 * l0 + q1 * l1 + q2 * l2
}

#[inline]
fn eval_deg3_at(p: [B61Ext5; 4], r: B61Ext5) -> B61Ext5 {
    let one = B61Ext5::ONE;
    let two = B61Ext5::from_u64(2);
    let three = B61Ext5::from_u64(3);
    let r1 = r - one;
    let r2 = r - two;
    let r3 = r - three;
    let l0 = B61Ext5::ZERO - (r1 * r2 * r3).mul_base(INV_6_FP);
    let l1 = (r * r2 * r3).mul_base(Fp::INV_2);
    let l2 = B61Ext5::ZERO - (r * r1 * r3).mul_base(Fp::INV_2);
    let l3 = (r * r1 * r2).mul_base(INV_6_FP);
    p[0] * l0 + p[1] * l1 + p[2] * l2 + p[3] * l3
}

/// Compute `log2(n.next_power_of_two())` (returns `0` for `n <= 1`).
#[inline]
fn log2_ceil(n: usize) -> usize {
    if n <= 1 {
        0
    } else {
        n.next_power_of_two().trailing_zeros() as usize
    }
}

fn bind_x_rows(x: &[Fp], t_tok: usize, cols: usize, r1: &[B61Ext5]) -> Vec<B61Ext5> {
    let k_pad = cols.next_power_of_two();
    let mut f = vec![B61Ext5::ZERO; k_pad];
    if t_tok == 1 {
        for k in 0..cols {
            f[k] = B61Ext5::from_base(x[k]);
        }
        return f;
    }
    let eq1 = eq_evals(r1);
    for t in 0..t_tok {
        let et = eq1[t];
        let row = &x[t * cols..(t + 1) * cols];
        for k in 0..cols {
            f[k] = f[k] + et.mul_base(row[k]);
        }
    }
    f
}

fn eval_y_mle(y: &[Fp], t_tok: usize, rows: usize, r1: &[B61Ext5], r2: &[B61Ext5]) -> B61Ext5 {
    let eq1 = if t_tok <= 1 { vec![B61Ext5::ONE] } else { eq_evals(r1) };
    let eq2 = eq_evals(r2);
    let mut total = B61Ext5::ZERO;
    for t in 0..t_tok {
        let row = &y[t * rows..(t + 1) * rows];
        let mut inner = B61Ext5::ZERO;
        for j in 0..rows {
            inner = inner + eq2[j].mul_base(row[j]);
        }
        total = total + eq1[t] * inner;
    }
    total
}

fn eval_x_mle(x: &[Fp], t_tok: usize, cols: usize, r1: &[B61Ext5], r3: &[B61Ext5]) -> B61Ext5 {
    let eq3 = eq_evals(r3);
    let fx = bind_x_rows(x, t_tok, cols, r1);
    fx.iter()
        .zip(eq3.iter())
        .fold(B61Ext5::ZERO, |acc, (&fk, &ek)| acc + fk * ek)
}

fn eval_scale_mle(
    scales_fp: &[Fp],
    rows: usize,
    num_groups: usize,
    r_r: &[B61Ext5],
    r_g: &[B61Ext5],
) -> B61Ext5 {
    let eq_r = if r_r.is_empty() { vec![B61Ext5::ONE] } else { eq_evals(r_r) };
    let eq_g = if r_g.is_empty() { vec![B61Ext5::ONE] } else { eq_evals(r_g) };
    let mut total = B61Ext5::ZERO;
    for r in 0..rows {
        let row = &scales_fp[r * num_groups..(r + 1) * num_groups];
        let mut inner = B61Ext5::ZERO;
        for g in 0..num_groups {
            inner = inner + eq_g[g].mul_base(row[g]);
        }
        total = total + eq_r[r] * inner;
    }
    total
}

fn dsig_eq_eval_opt(a: &[B61Ext5], b: &[B61Ext5]) -> B61Ext5 {
    if a.is_empty() && b.is_empty() {
        B61Ext5::ONE
    } else {
        dsig_eq_eval(a, b)
    }
}

fn prove_weight_pcs_opening(
    transcript: &mut FourRussiansTranscript,
    w: &PackedFourRussiansTernary,
    r2: &[B61Ext5],
    r3: &[B61Ext5],
    eval_w: B61Ext5,
    ship_scales: bool,
) -> Result<WeightPcsOpening, SumcheckVerifyError> {
    let outerlab = w.outerlab_state()?;
    let (log_n, log_k, total_vars, tile_vars, active_tiles) = outerlab_tile_geometry(w.rows, w.cols);

    // Build point for pure norm-1 ternary trit table `T` (either directly `[r3, r2]` if unscaled,
    // or reduced via exact degree-3 `(r, g)` scale-product sumcheck if `PTQ1_0` scaled!).
    let (mut point_t, expected_t_eval, scale_opening) = if let Some(ref scales_fp) = w.group_scales_fp {
        let num_groups = w.cols / PTQ1_0_BLOCK_ELEMS;
        let log_g = log2_ceil(num_groups);
        let g_pad = 1usize << log_g;
        let n_pad = 1usize << log_n;
        let u_pad = n_pad * g_pad;
        let num_rounds = log_g + log_n;
        let r3_lo = &r3[..7];
        let r3_hi = &r3[7..];
        let eq_lo = eq_evals(r3_lo);
        let eq_hi = if r3_hi.is_empty() { vec![B61Ext5::ONE] } else { eq_evals(r3_hi) };
        let eq_r2 = if r2.is_empty() { vec![B61Ext5::ONE] } else { eq_evals(r2) };

        // Build E(r, g) over the FULL boolean hypercube `{0..n_pad} x {0..g_pad}` so that folding
        // yields `e_tab[0] == eq(r3_hi, r_g) * eq(r2, r_r)` even for non-power-of-two `(rows, num_groups)`!
        // `m_tab` is 0 outside `r < rows, g < num_groups`, so the sum over the hypercube is identical.
        let mut e_tab = vec![B61Ext5::ZERO; u_pad];
        let mut m_tab = vec![B61Ext5::ZERO; u_pad];
        let mut t_tab = vec![B61Ext5::ZERO; u_pad];
        for r in 0..n_pad {
            let er = eq_r2[r];
            for g in 0..g_pad {
                e_tab[(r << log_g) | g] = er * eq_hi[g];
            }
        }
        let lut: [[i8; 4]; 81] = std::array::from_fn(|c| decode_4_trits(c as u8));
        for r in 0..w.rows {
            let strip_row = &w.packed[(r / 4) * w.cols..(r / 4 + 1) * w.cols];
            let lane = r & 3;
            for g in 0..num_groups {
                let u = (r << log_g) | g;
                m_tab[u] = B61Ext5::from_base(scales_fp[r * num_groups + g]);
                let k0 = g * PTQ1_0_BLOCK_ELEMS;
                let mut acc = B61Ext5::ZERO;
                for j in 0..PTQ1_0_BLOCK_ELEMS {
                    match lut[strip_row[k0 + j] as usize][lane] {
                        1 => acc = acc + eq_lo[j],
                        -1 => acc = acc - eq_lo[j],
                        _ => {}
                    }
                }
                t_tab[u] = acc;
            }
        }

        let scale_commit = outerlab.scale_commit.expect("scaled matrix has scale_commit");
        transcript.absorb_bytes(b"scale_commit", &scale_commit);
        transcript.absorb_u64(b"scale_groups", num_groups as u64);

        let mut round_polys = Vec::with_capacity(num_rounds);
        let mut r_u = Vec::with_capacity(num_rounds);
        let mut cur_len = u_pad;
        for _ in 0..num_rounds {
            let half = cur_len / 2;
            let (mut p0, mut p1, mut p2, mut p3) =
                (B61Ext5::ZERO, B61Ext5::ZERO, B61Ext5::ZERO, B61Ext5::ZERO);
            for b in 0..half {
                let (e0, e1) = (e_tab[2 * b], e_tab[2 * b + 1]);
                let (m0, m1) = (m_tab[2 * b], m_tab[2 * b + 1]);
                let (t0, t1) = (t_tab[2 * b], t_tab[2 * b + 1]);
                let de = e1 - e0;
                let dm = m1 - m0;
                let dt = t1 - t0;
                let e2 = e1 + de;
                let m2 = m1 + dm;
                let t2 = t1 + dt;
                let e3 = e2 + de;
                let m3 = m2 + dm;
                let t3 = t2 + dt;
                p0 = p0 + e0 * m0 * t0;
                p1 = p1 + e1 * m1 * t1;
                p2 = p2 + e2 * m2 * t2;
                p3 = p3 + e3 * m3 * t3;
            }
            let poly = [p0, p1, p2, p3];
            for c in poly {
                transcript.absorb_ext5(b"sp", c);
            }
            let r_i = transcript.challenge_ext5(b"r_scale");
            round_polys.push(poly);
            r_u.push(r_i);
            for b in 0..half {
                let (e0, e1) = (e_tab[2 * b], e_tab[2 * b + 1]);
                let (m0, m1) = (m_tab[2 * b], m_tab[2 * b + 1]);
                let (t0, t1) = (t_tab[2 * b], t_tab[2 * b + 1]);
                e_tab[b] = e0 + (e1 - e0) * r_i;
                m_tab[b] = m0 + (m1 - m0) * r_i;
                t_tab[b] = t0 + (t1 - t0) * r_i;
            }
            cur_len = half;
        }
        let eval_m = m_tab[0];
        let eval_t = t_tab[0];
        transcript.absorb_ext5(b"eval_m", eval_m);
        transcript.absorb_ext5(b"eval_t", eval_t);

        let mut pt = Vec::with_capacity(total_vars);
        pt.extend_from_slice(r3_lo);
        pt.extend_from_slice(&r_u[..log_g]);
        pt.extend_from_slice(&r_u[log_g..]);
        pt.resize(total_vars, B61Ext5::ZERO);
        (
            pt,
            eval_t,
            Some(ScaleSumcheckOpening {
                num_groups,
                round_polys,
                eval_m,
                eval_t,
                scale_commit,
                // The transcript binds scale_commit. Replay resolves scales
                // locally, so never allocate the table in that transport.
                scales_fp: if ship_scales { scales_fp.clone() } else { Vec::new() },
            }),
        )
    } else {
        let mut pt = Vec::with_capacity(total_vars);
        pt.extend_from_slice(r3);
        pt.extend_from_slice(r2);
        pt.resize(total_vars, B61Ext5::ZERO);
        (pt, eval_w, None)
    };

    debug_assert_eq!(point_t.len(), total_vars);
    let _ = log_k;
    let lo_pt = &point_t[..tile_vars];
    let hi_pt = &point_t[tile_vars..];
    let hi_eq = if hi_pt.is_empty() {
        vec![B61Ext5::ONE]
    } else {
        dsig_eq_table(hi_pt)
    };

    // Bind OuterLab71 PCS opening transcript to the exact current FourRussiansTranscript digest.
    let tr_seed = transcript.digest();
    let mut outerlab_tr = DsigTranscript::new(b"dww/4r-outerlab-open/v2");
    outerlab_tr.absorb(b"4r-state", &tr_seed);
    outerlab_tr.absorb_ext(b"4r-point", &point_t);
    outerlab_tr.absorb_ext(b"4r-claim", &[expected_t_eval]);

    // prove_open already evaluates the packed trits at lo_pt. Reuse that
    // claim instead of folding the same values in a separate dense pass.
    let mut tile_evals = Vec::with_capacity(active_tiles);
    let mut outerlab_proofs_wire = Vec::with_capacity(active_tiles);
    for (t_idx, tile) in outerlab.tile_states.iter().enumerate() {
        outerlab_tr.absorb(b"4r-tile", &(t_idx as u64).to_le_bytes());
        let (v, pf) = tile.open(&outerlab.params, lo_pt, &mut outerlab_tr)
            .map_err(|_| SumcheckVerifyError::WeightOpeningMismatch)?;
        tile_evals.push(v);
        outerlab_proofs_wire.push(pf.to_bytes());
    }
    let combined: B61Ext5 = tile_evals
        .iter()
        .zip(hi_eq.iter())
        .fold(B61Ext5::ZERO, |acc, (&ev, &h)| acc + h * ev);
    if combined != expected_t_eval {
        return Err(SumcheckVerifyError::WeightOpeningMismatch);
    }

    point_t.clear();
    // Chain the OuterLab71 PCS opening into the outer FourRussiansTranscript so VRF binds it too!
    transcript.absorb_bytes(b"outerlab_done", &outerlab_tr.challenge_bytes32());

    Ok(WeightPcsOpening {
        total_vars,
        tile_vars,
        active_tiles,
        outerlab_roots_wire: outerlab.tile_roots_wire.clone(),
        tile_evals,
        outerlab_proofs_wire,
        scale_opening,
    })
}

/// Verifier-held `PTQ1_0` group-scale tables, keyed by `scale_commit`.
///
/// A matmul proof may omit `ScaleSumcheckOpening::scales_fp` (it is `rows * cols / 128` scalars,
/// ~125 MB per token across a 2B model) when the verifier already holds the tables. An
/// implementation must return only a table `t` with
/// `commit_fp_matrix(b"dww/4r-scales/v1", rows, groups, t) == scale_commit`; the verifier trusts
/// that contract and skips re-hashing the table.
pub trait ScaleTableSource {
    fn scales_for(&self, scale_commit: &[u8; 32]) -> Option<&[Fp]>;
}

/// [`ScaleTableSource`] built from packed weights; computes each table's commitment on insert.
#[derive(Clone, Debug, Default)]
pub struct ScaleTables {
    tables: HashMap<[u8; 32], Arc<Vec<Fp>>>,
}

impl ScaleTables {
    pub fn new() -> Self {
        Self::default()
    }

    /// Record `w`'s group-scale table (no-op for unscaled matrices). Returns its `scale_commit`.
    pub fn insert_from_packed(&mut self, w: &PackedFourRussiansTernary) -> Option<[u8; 32]> {
        let scales = w.group_scales_fp.as_ref()?;
        let commit = commit_fp_matrix(b"dww/4r-scales/v1", w.rows, w.num_groups(), scales);
        self.tables.entry(commit).or_insert_with(|| Arc::new(scales.clone()));
        Some(commit)
    }

    pub fn len(&self) -> usize {
        self.tables.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tables.is_empty()
    }
}

impl ScaleTableSource for ScaleTables {
    fn scales_for(&self, scale_commit: &[u8; 32]) -> Option<&[Fp]> {
        self.tables.get(scale_commit).map(|t| t.as_slice())
    }
}

impl FourRussiansMatMulProof {
    /// Drop the shipped group-scale table; the verifier must then supply it through a
    /// [`ScaleTableSource`]. The transcript absorbs only `scale_commit`, so this changes no
    /// challenge and no other proof byte.
    pub fn elide_scale_table(&mut self) {
        if let Some(so) = self.weight_opening.scale_opening.as_mut() {
            so.scales_fp = Vec::new();
        }
    }

    /// Whether the group-scale table travels inside this proof.
    pub fn ships_scale_table(&self) -> bool {
        self.weight_opening
            .scale_opening
            .as_ref()
            .is_some_and(|so| !so.scales_fp.is_empty())
    }
}

fn verify_weight_pcs_opening(
    transcript: &mut FourRussiansTranscript,
    proof: &FourRussiansMatMulProof,
    r2: &[B61Ext5],
    r3: &[B61Ext5],
    scale_source: Option<&dyn ScaleTableSource>,
) -> Result<(), SumcheckVerifyError> {
    let wo = &proof.weight_opening;
    let (log_n, log_k, exp_total_vars, exp_tile_vars, exp_active_tiles) =
        outerlab_tile_geometry(proof.rows, proof.cols);
    if wo.total_vars != exp_total_vars
        || wo.tile_vars != exp_tile_vars
        || wo.active_tiles != exp_active_tiles
        || wo.outerlab_roots_wire.len() != exp_active_tiles
        || wo.tile_evals.len() != exp_active_tiles
        || wo.outerlab_proofs_wire.len() != exp_active_tiles
    {
        return Err(SumcheckVerifyError::WeightOpeningMismatch);
    }

    // 1. Authenticate `outerlab_roots_wire` + optional `scale_commit` against `proof.weight_commit.root`!
    let scale_commit = wo.scale_opening.as_ref().map(|s| s.scale_commit);
    let recomputed_w_root = compute_outerlab_weight_root(
        proof.rows,
        proof.cols,
        wo.total_vars,
        wo.tile_vars,
        wo.active_tiles,
        &wo.outerlab_roots_wire,
        scale_commit,
    );
    if recomputed_w_root != proof.weight_commit.root {
        return Err(SumcheckVerifyError::WeightCommitmentMismatch);
    }

    // 2. If scaled PTQ1_0, verify the exact degree-3 scale-product sumcheck and scale commitment.
    let (point_t, expected_t_eval) = if let Some(ref so) = wo.scale_opening {
        if proof.cols % PTQ1_0_BLOCK_ELEMS != 0 {
            return Err(SumcheckVerifyError::WeightOpeningMismatch);
        }
        let num_groups = proof.cols / PTQ1_0_BLOCK_ELEMS;
        let log_g = log2_ceil(num_groups);
        let num_rounds = log_g + log_n;
        let expected = proof.rows.checked_mul(num_groups).ok_or(SumcheckVerifyError::WeightOpeningMismatch)?;
        if so.num_groups != num_groups || so.round_polys.len() != num_rounds || log_k < 7
            || (!so.scales_fp.is_empty() && so.scales_fp.len() != expected)
        {
            return Err(SumcheckVerifyError::WeightOpeningMismatch);
        }
        let scales_fp: &[Fp] = if so.scales_fp.is_empty() {
            scale_source
                .and_then(|src| src.scales_for(&so.scale_commit))
                .ok_or(SumcheckVerifyError::ScaleTableUnavailable)?
        } else {
            let recomputed_sc =
                commit_fp_matrix(b"dww/4r-scales/v1", proof.rows, num_groups, &so.scales_fp);
            if recomputed_sc != so.scale_commit {
                return Err(SumcheckVerifyError::WeightCommitmentMismatch);
            }
            &so.scales_fp
        };
        if scales_fp.len() != expected {
            return Err(SumcheckVerifyError::WeightOpeningMismatch);
        }
        transcript.absorb_bytes(b"scale_commit", &so.scale_commit);
        transcript.absorb_u64(b"scale_groups", num_groups as u64);

        let mut claim = proof.eval_w;
        let mut r_u = Vec::with_capacity(num_rounds);
        for (round, &poly) in so.round_polys.iter().enumerate() {
            if poly[0] + poly[1] != claim {
                return Err(SumcheckVerifyError::RoundSumMismatch {
                    round: proof.round_polys.len() + round,
                });
            }
            for c in poly {
                transcript.absorb_ext5(b"sp", c);
            }
            let r_i = transcript.challenge_ext5(b"r_scale");
            claim = eval_deg3_at(poly, r_i);
            r_u.push(r_i);
        }
        transcript.absorb_ext5(b"eval_m", so.eval_m);
        transcript.absorb_ext5(b"eval_t", so.eval_t);

        let r_g = &r_u[..log_g];
        let r_r = &r_u[log_g..];
        let r3_lo = &r3[..7];
        let r3_hi = &r3[7..];
        let eq_e = dsig_eq_eval_opt(r3_hi, r_g) * dsig_eq_eval_opt(r2, r_r);
        if claim != eq_e * so.eval_m * so.eval_t {
            return Err(SumcheckVerifyError::WeightOpeningMismatch);
        }
        let expected_m = eval_scale_mle(scales_fp, proof.rows, num_groups, r_r, r_g);
        if so.eval_m != expected_m {
            return Err(SumcheckVerifyError::WeightOpeningMismatch);
        }
        let mut pt = Vec::with_capacity(exp_total_vars);
        pt.extend_from_slice(r3_lo);
        pt.extend_from_slice(r_g);
        pt.extend_from_slice(r_r);
        pt.resize(exp_total_vars, B61Ext5::ZERO);
        (pt, so.eval_t)
    } else {
        let mut pt = Vec::with_capacity(exp_total_vars);
        pt.extend_from_slice(r3);
        pt.extend_from_slice(r2);
        pt.resize(exp_total_vars, B61Ext5::ZERO);
        (pt, proof.eval_w)
    };

    // 3. Verify `Standard128` `OuterLab71` `ColumnKind::Ternary` PCS opening for every active tile!
    let params = get_outerlab_norm1_params(exp_tile_vars)?;
    let lo_pt = &point_t[..exp_tile_vars];
    let hi_pt = &point_t[exp_tile_vars..];
    let hi_eq = if hi_pt.is_empty() {
        vec![B61Ext5::ONE]
    } else {
        dsig_eq_table(hi_pt)
    };
    let combined: B61Ext5 = wo
        .tile_evals
        .iter()
        .zip(hi_eq.iter())
        .fold(B61Ext5::ZERO, |acc, (&ev, &h)| acc + h * ev);
    if combined != expected_t_eval {
        return Err(SumcheckVerifyError::WeightOpeningMismatch);
    }

    let tr_seed = transcript.digest();
    let mut outerlab_tr = DsigTranscript::new(b"dww/4r-outerlab-open/v2");
    outerlab_tr.absorb(b"4r-state", &tr_seed);
    outerlab_tr.absorb_ext(b"4r-point", &point_t);
    outerlab_tr.absorb_ext(b"4r-claim", &[expected_t_eval]);

    for t_idx in 0..exp_active_tiles {
        outerlab_tr.absorb(b"4r-tile", &(t_idx as u64).to_le_bytes());
        let root = OuterLab71Commitment::from_wire_bytes(params.shape.kappa_0, &wo.outerlab_roots_wire[t_idx])
            .ok_or(SumcheckVerifyError::WeightOpeningMismatch)?;
        let pf = OuterLab71Proof::from_bytes(&params, ColumnKind::Ternary, &wo.outerlab_proofs_wire[t_idx])
            .ok_or(SumcheckVerifyError::WeightOpeningMismatch)?;
        verify_open(
            &params,
            &root,
            lo_pt,
            wo.tile_evals[t_idx],
            ColumnKind::Ternary,
            None,
            &pf,
            &mut outerlab_tr,
        )
        .map_err(|_| SumcheckVerifyError::WeightOpeningMismatch)?;
    }
    transcript.absorb_bytes(b"outerlab_done", &outerlab_tr.challenge_bytes32());
    Ok(())
}

/// Canonical activation commitment domain shared by `x_commit` and `y_commit` so direct
/// inter-layer chaining holds iff `prev.y_commit == next.x_commit`.
pub const ACTIVATION_COMMIT_DOMAIN: &[u8] = b"dww/4r-act/v1";

/// Prove `Y = W * X` over `Fp61` using hoisted-LUT Method-of-Four-Russians `W~(r_2, k)`,
/// `log2(K)` inner Thaler sumcheck rounds over `B61Ext5`, and a real `Standard128` `OuterLab71`
/// `ColumnKind::Ternary` PCS opening authenticating `eval_w` against `weight_commit`!
pub fn prove_matmul_sumcheck(
    transcript: &mut FourRussiansTranscript,
    w: &PackedFourRussiansTernary,
    weight_commit: WeightCommitment,
    x: &[Fp],
    y: &[Fp],
    t_tok: usize,
) -> Result<FourRussiansMatMulProof, SumcheckVerifyError> {
    prove_matmul_to(transcript, w, weight_commit, x, ProjectionOutput::Audit(y), t_tok)
}

/// Identical proof transcript for whole-pass replay. The caller must supply
/// the original input at verification and resolve scales through a trusted
/// [`ScaleTableSource`]. This transport moves Y and never copies X or scales.
pub fn prove_matmul_sumcheck_for_replay(
    transcript: &mut FourRussiansTranscript,
    w: &PackedFourRussiansTernary,
    weight_commit: WeightCommitment,
    x: &[Fp],
    y: Vec<Fp>,
    t_tok: usize,
) -> Result<FourRussiansMatMulProof, SumcheckVerifyError> {
    prove_matmul_to(transcript, w, weight_commit, x, ProjectionOutput::Replay(y), t_tok)
}

enum ProjectionOutput<'a> {
    Audit(&'a [Fp]),
    Replay(Vec<Fp>),
}

fn prove_matmul_to(
    transcript: &mut FourRussiansTranscript,
    w: &PackedFourRussiansTernary,
    weight_commit: WeightCommitment,
    x: &[Fp],
    output: ProjectionOutput<'_>,
    t_tok: usize,
) -> Result<FourRussiansMatMulProof, SumcheckVerifyError> {
    let y: &[Fp] = match &output {
        ProjectionOutput::Audit(y) => y,
        ProjectionOutput::Replay(y) => y,
    };
    if t_tok == 0 || x.len() != t_tok * w.cols || y.len() != t_tok * w.rows {
        return Err(SumcheckVerifyError::InvalidShape(format!(
            "prove_matmul_sumcheck shape mismatch: T={t_tok}, W={}x{}, X={}, Y={}",
            w.rows,
            w.cols,
            x.len(),
            y.len()
        )));
    }
    if weight_commit != w.commitment() {
        return Err(SumcheckVerifyError::WeightCommitmentMismatch);
    }
    let x_commit = commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, t_tok, w.cols, x);
    let y_commit = commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, t_tok, w.rows, y);

    transcript.absorb_u64(b"t_tok", t_tok as u64);
    transcript.absorb_u64(b"rows", w.rows as u64);
    transcript.absorb_u64(b"cols", w.cols as u64);
    transcript.absorb_bytes(b"w_root", &weight_commit.root);
    transcript.absorb_bytes(b"x_commit", &x_commit);
    transcript.absorb_bytes(b"y_commit", &y_commit);

    let log_t = log2_ceil(t_tok);
    let log_n = log2_ceil(w.rows);
    let log_k = log2_ceil(w.cols);
    let r1 = transcript.challenge_vec(b"r1", log_t);
    let r2 = transcript.challenge_vec(b"r2", log_n);

    // Step 1: Bind X -> f(k) = X~(r_1, k).
    let mut f = bind_x_rows(x, t_tok, w.cols, &r1);

    // Step 2: Bind W in ONE hoisted-LUT Four-Russians streaming pass -> g(k) = W~(r_2, k).
    let eq2 = eq_evals(&r2);
    let g_unpadded = eval_w_mle_four_russians(w, &eq2);
    let k_pad = w.cols.next_power_of_two();
    let mut g = Vec::with_capacity(k_pad);
    g.extend_from_slice(&g_unpadded);
    g.resize(k_pad, B61Ext5::ZERO);

    let initial_claim = eval_y_mle(y, t_tok, w.rows, &r1, &r2);
    transcript.absorb_ext5(b"init_claim", initial_claim);

    // Step 3: log2(K) inner product-sumcheck rounds with explicit (q0, q1, q2)!
    let mut round_polys = Vec::with_capacity(log_k);
    let mut r3 = Vec::with_capacity(log_k);
    let mut cur_len = k_pad;
    for _round in 0..log_k {
        let half = cur_len / 2;
        let mut q0 = B61Ext5::ZERO;
        let mut q1 = B61Ext5::ZERO;
        let mut q2 = B61Ext5::ZERO;
        for b in 0..half {
            let f0 = f[2 * b];
            let f1 = f[2 * b + 1];
            let g0 = g[2 * b];
            let g1 = g[2 * b + 1];
            q0 = q0 + f0 * g0;
            q1 = q1 + f1 * g1;
            let f2 = f1 + f1 - f0;
            let g2 = g1 + g1 - g0;
            q2 = q2 + f2 * g2;
        }
        transcript.absorb_ext5(b"q0", q0);
        transcript.absorb_ext5(b"q1", q1);
        transcript.absorb_ext5(b"q2", q2);
        let r_i = transcript.challenge_ext5(b"r3_i");
        round_polys.push((q0, q1, q2));
        r3.push(r_i);
        for b in 0..half {
            let f0 = f[2 * b];
            let f1 = f[2 * b + 1];
            let g0 = g[2 * b];
            let g1 = g[2 * b + 1];
            f[b] = f0 + (f1 - f0) * r_i;
            g[b] = g0 + (g1 - g0) * r_i;
        }
        cur_len = half;
    }

    let eval_x = f[0];
    let eval_w = g[0];
    transcript.absorb_ext5(b"eval_x", eval_x);
    transcript.absorb_ext5(b"eval_w", eval_w);

    // Step 4: Real `Standard128` `OuterLab71` PCS opening authenticating `eval_w` against `weight_commit`!
    let weight_opening = prove_weight_pcs_opening(
        transcript, w, &r2, &r3, eval_w, matches!(output, ProjectionOutput::Audit(_)),
    )?;
    let (x_vec, y_vec) = match output {
        ProjectionOutput::Audit(y) => (x.to_vec(), y.to_vec()),
        ProjectionOutput::Replay(y) => (Vec::new(), y),
    };

    Ok(FourRussiansMatMulProof {
        t_tok,
        rows: w.rows,
        cols: w.cols,
        weight_commit,
        x_commit,
        y_commit,
        x_vec,
        y_vec,
        initial_claim,
        round_polys,
        eval_x,
        eval_w,
        weight_opening,
    })
}

/// Cryptographically sound thin-client verifier for a [`FourRussiansMatMulProof`] (`>= 128`-bit PQ):
/// 1. Authenticates `x_vec` against `x_commit` and `y_vec` against `y_commit`.
/// 2. Re-derives `(r1, r2)` and verifies `initial_claim == Y~(r1, r2)` (eliminating unbound claims).
/// 3. Verifies EVERY sumcheck round's explicit `q0 + q1 == claim` (non-tautological!) and folding.
/// 4. Verifies `claim == eval_x * eval_w` AND `eval_x == X~(r1, r3)`.
/// 5. Verifies the `Standard128` `OuterLab71` `ColumnKind::Ternary` PCS opening (+ scale sumcheck if
///    `PTQ1_0` scaled) authenticating `eval_w == W~(r2, r3)` against `proof.weight_commit.root`!
pub fn verify_matmul_sumcheck_transcript(
    transcript: &mut FourRussiansTranscript,
    proof: &FourRussiansMatMulProof,
) -> Result<(Vec<B61Ext5>, Vec<B61Ext5>, Vec<B61Ext5>), SumcheckVerifyError> {
    verify_matmul_sumcheck_transcript_with_scales(transcript, proof, None)
}

/// [`verify_matmul_sumcheck_transcript`] that resolves an omitted group-scale table from
/// `scale_source` (see [`FourRussiansMatMulProof::elide_scale_table`]).
pub fn verify_matmul_sumcheck_transcript_with_scales(
    transcript: &mut FourRussiansTranscript,
    proof: &FourRussiansMatMulProof,
    scale_source: Option<&dyn ScaleTableSource>,
) -> Result<(Vec<B61Ext5>, Vec<B61Ext5>, Vec<B61Ext5>), SumcheckVerifyError> {
    if proof.t_tok == 0
        || proof.rows == 0
        || proof.cols == 0
        || proof.weight_commit.rows != proof.rows
        || proof.weight_commit.cols != proof.cols
        || proof.x_vec.len() != proof.t_tok.saturating_mul(proof.cols)
        || proof.y_vec.len() != proof.t_tok.saturating_mul(proof.rows)
    {
        return Err(SumcheckVerifyError::InvalidShape("invalid proof shape".into()));
    }
    if commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, proof.t_tok, proof.cols, &proof.x_vec) != proof.x_commit {
        return Err(SumcheckVerifyError::ActivationCommitmentMismatch);
    }
    if commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, proof.t_tok, proof.rows, &proof.y_vec) != proof.y_commit {
        return Err(SumcheckVerifyError::OutputCommitmentMismatch);
    }

    transcript.absorb_u64(b"t_tok", proof.t_tok as u64);
    transcript.absorb_u64(b"rows", proof.rows as u64);
    transcript.absorb_u64(b"cols", proof.cols as u64);
    transcript.absorb_bytes(b"w_root", &proof.weight_commit.root);
    transcript.absorb_bytes(b"x_commit", &proof.x_commit);
    transcript.absorb_bytes(b"y_commit", &proof.y_commit);

    let log_t = log2_ceil(proof.t_tok);
    let log_n = log2_ceil(proof.rows);
    let log_k = log2_ceil(proof.cols);
    if proof.round_polys.len() != log_k {
        return Err(SumcheckVerifyError::InvalidShape(format!(
            "round_polys len {} != log_k {}",
            proof.round_polys.len(),
            log_k
        )));
    }

    let r1 = transcript.challenge_vec(b"r1", log_t);
    let r2 = transcript.challenge_vec(b"r2", log_n);

    // Bind `initial_claim` directly to verified `y_vec` (committed under `y_commit`)!
    let expected_init = eval_y_mle(&proof.y_vec, proof.t_tok, proof.rows, &r1, &r2);
    if proof.initial_claim != expected_init {
        return Err(SumcheckVerifyError::InitialClaimMismatch);
    }
    transcript.absorb_ext5(b"init_claim", proof.initial_claim);

    let mut claim = proof.initial_claim;
    let mut r3 = Vec::with_capacity(log_k);
    for (round, &(q0, q1, q2)) in proof.round_polys.iter().enumerate() {
        // Explicit non-tautological check over prover-supplied `(q0, q1)`!
        if q0 + q1 != claim {
            return Err(SumcheckVerifyError::RoundSumMismatch { round });
        }
        transcript.absorb_ext5(b"q0", q0);
        transcript.absorb_ext5(b"q1", q1);
        transcript.absorb_ext5(b"q2", q2);
        let r_i = transcript.challenge_ext5(b"r3_i");
        claim = eval_deg2_at(q0, q1, q2, r_i);
        r3.push(r_i);
    }

    transcript.absorb_ext5(b"eval_x", proof.eval_x);
    transcript.absorb_ext5(b"eval_w", proof.eval_w);

    if claim != proof.eval_x * proof.eval_w {
        return Err(SumcheckVerifyError::FinalEvaluationMismatch);
    }
    // Bind `eval_x` directly to verified `x_vec` (committed under `x_commit`)!
    let expected_x = eval_x_mle(&proof.x_vec, proof.t_tok, proof.cols, &r1, &r3);
    if proof.eval_x != expected_x {
        return Err(SumcheckVerifyError::ActivationOpeningMismatch);
    }
    // Authenticate `eval_w == W~(r2, r3)` against `weight_commit.root` via `Standard128` `OuterLab71`!
    verify_weight_pcs_opening(transcript, proof, &r2, &r3, scale_source)?;

    Ok((r1, r2, r3))
}

/// Full auditor verification of a [`FourRussiansMatMulProof`] against concrete weight matrix `w`,
/// input activations `x`, and claimed outputs `y` (in addition to full `OuterLab71` PCS verification).
pub fn verify_matmul_sumcheck(
    transcript: &mut FourRussiansTranscript,
    proof: &FourRussiansMatMulProof,
    w: &PackedFourRussiansTernary,
    expected_weight_commit: WeightCommitment,
    x: &[Fp],
    y: &[Fp],
) -> Result<(), SumcheckVerifyError> {
    if proof.t_tok == 0
        || proof.rows != w.rows
        || proof.cols != w.cols
        || x.len() != proof.t_tok * w.cols
        || y.len() != proof.t_tok * w.rows
    {
        return Err(SumcheckVerifyError::InvalidShape("verifier shape mismatch".into()));
    }
    if proof.weight_commit != expected_weight_commit || w.commitment() != expected_weight_commit {
        return Err(SumcheckVerifyError::WeightCommitmentMismatch);
    }
    let x_commit = commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, proof.t_tok, w.cols, x);
    if proof.x_commit != x_commit || proof.x_vec != x {
        return Err(SumcheckVerifyError::ActivationCommitmentMismatch);
    }
    let y_commit = commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, proof.t_tok, w.rows, y);
    if proof.y_commit != y_commit || proof.y_vec != y {
        return Err(SumcheckVerifyError::OutputCommitmentMismatch);
    }

    // `w` is the auditor's own matrix, so it also supplies an elided group-scale table.
    let mut own_scales = ScaleTables::new();
    own_scales.insert_from_packed(w);
    let (_r1, r2, r3) =
        verify_matmul_sumcheck_transcript_with_scales(transcript, proof, Some(&own_scales))?;

    let expected_w = eval_w_mle_point(w, &r2, &r3);
    if proof.eval_w != expected_w {
        return Err(SumcheckVerifyError::WeightOpeningMismatch);
    }

    Ok(())
}

// =================================================================================================
// Non-Manipulable 1-Uniform VRF (`TurboSHAKE256`) Integer Inverse-CDF Token-Sampling Verification
// =================================================================================================

/// Pre-committed server VRF seed (`server_commit = TurboSHAKE256("dww/vrf-server-commit/v1", server_nonce)`),
/// binding the server BEFORE logits exist so it cannot reroll `server_nonce` to fish for tokens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VrfServerCommitment(pub [u8; 32]);

impl VrfServerCommitment {
    pub fn commit(server_nonce: &[u8; 32]) -> Self {
        let mut inp = [0u8; 56];
        inp[..24].copy_from_slice(b"dww/vrf-server-commit/v1");
        inp[24..].copy_from_slice(server_nonce);
        let mut out = [0u8; 32];
        turboshake256(&inp, 0x1F, &mut out);
        Self(out)
    }

    pub fn verify_opening(&self, server_nonce: &[u8; 32]) -> bool {
        Self::commit(server_nonce) == *self
    }
}

/// Derive **ONE** exact zero-bias uniform integer `u_t in [0, total_mass)` from **1** `TurboSHAKE256`
/// VRF call binding `(client_nonce, server_nonce, transcript_root, prob_root, total_mass, step_index)`
/// (`F1.1b`: hashing `prob_root` and `total_mass` directly into `u_t` prevents post-draw tree shaping!).
pub fn derive_vrf_uniform_u64(
    client_nonce: &[u8; 32],
    server_nonce: &[u8; 32],
    transcript_root: &[u8; 32],
    prob_root: &[u8; 32],
    step_index: u64,
    total_mass: u64,
) -> Result<u64, SumcheckVerifyError> {
    if total_mass == 0 || total_mass >= (1u64 << 63) {
        return Err(SumcheckVerifyError::VrfTotalMassMismatch);
    }
    let m = total_mass as u128;
    let limit = u128::MAX - ((u128::MAX % m + 1) % m);
    let mut inp = [0u8; 172];
    inp[..20].copy_from_slice(b"dww/vrf-inv-cdf/v2\0\0");
    inp[20..52].copy_from_slice(client_nonce);
    inp[52..84].copy_from_slice(server_nonce);
    inp[84..116].copy_from_slice(transcript_root);
    inp[116..148].copy_from_slice(prob_root);
    inp[148..156].copy_from_slice(&total_mass.to_le_bytes());
    inp[156..164].copy_from_slice(&step_index.to_le_bytes());

    let mut ctr = 0u64;
    loop {
        inp[164..172].copy_from_slice(&ctr.to_le_bytes());
        let mut raw = [0u8; 16];
        turboshake256(&inp, 0x1F, &mut raw);
        let draw = u128::from_le_bytes(raw);
        if draw <= limit {
            return Ok((draw % m) as u64);
        }
        ctr += 1;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SumNode {
    sum: u64,
    hash: [u8; 32],
}

#[inline]
fn hash_prob_leaf(idx: usize, p_v: u64) -> [u8; 32] {
    let mut inp = [0u8; 32];
    inp[..16].copy_from_slice(b"dww/cdf-leaf/v1\0");
    inp[16..24].copy_from_slice(&(idx as u64).to_le_bytes());
    inp[24..32].copy_from_slice(&p_v.to_le_bytes());
    let mut out = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut out);
    out
}

/// Canonical domain-separated zero-mass padding leaf hash for out-of-vocab leaves `i >= vocab_size`.
#[inline]
fn hash_zero_pad_leaf() -> [u8; 32] {
    static Z0: OnceLock<[u8; 32]> = OnceLock::new();
    *Z0.get_or_init(|| {
        let mut out = [0u8; 32];
        turboshake256(b"dww/cdf-pad-zero/v1", 0x1F, &mut out);
        out
    })
}

#[inline]
fn hash_prob_node(sum_l: u64, hash_l: &[u8; 32], sum_r: u64, hash_r: &[u8; 32]) -> [u8; 32] {
    let mut inp = [0u8; 96];
    inp[..16].copy_from_slice(b"dww/cdf-node/v1\0");
    inp[16..24].copy_from_slice(&sum_l.to_le_bytes());
    inp[24..56].copy_from_slice(hash_l);
    inp[56..64].copy_from_slice(&sum_r.to_le_bytes());
    inp[64..96].copy_from_slice(hash_r);
    let mut out = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut out);
    out
}

/// Canonical root hash of a complete zero-mass padding subtree of height `level` (`2^level` leaves).
fn zero_pad_subtree_hash(level: usize) -> [u8; 32] {
    let mut h = hash_zero_pad_leaf();
    for _ in 0..level {
        h = hash_prob_node(0, &h, 0, &h);
    }
    h
}

/// `TurboSHAKE256` Merkle Sum Tree committing non-negative integer probabilities `p_0..p_{V-1}`
/// (with canonical zero-mass padding leaves for `V..padded_size`) and proving exact prefix sums
/// `C_lo = sum_{v < y_t} p_v` and `C_hi = sum_{v <= y_t} p_v` in `O(log V)`.
#[derive(Clone, Debug)]
pub struct ProbMerkleSumTree {
    pub vocab_size: usize,
    pub padded_size: usize,
    pub depth: usize,
    levels: Vec<Vec<SumNode>>,
}

impl ProbMerkleSumTree {
    /// Build a Merkle Sum Tree over integer probabilities `probs[0..V]` (`0 < sum < 2^63`).
    pub fn build(probs: &[u64]) -> Result<Self, SumcheckVerifyError> {
        if probs.is_empty() {
            return Err(SumcheckVerifyError::InvalidShape("empty probability vector".into()));
        }
        let vocab_size = probs.len();
        let padded_size = vocab_size.next_power_of_two();
        let depth = padded_size.trailing_zeros() as usize;
        let zero_pad_leaf = hash_zero_pad_leaf();

        const LEAF_CHUNK: usize = 4096;
        let active_chunks = vocab_size.div_ceil(LEAF_CHUNK);
        let leaf_chunks: Vec<Vec<SumNode>> = par_map(active_chunks, |ci| {
            let start = ci * LEAF_CHUNK;
            let end = (start + LEAF_CHUNK).min(vocab_size);
            (start..end)
                .map(|i| SumNode { sum: probs[i], hash: hash_prob_leaf(i, probs[i]) })
                .collect()
        });
        let mut cur: Vec<SumNode> = Vec::with_capacity(padded_size);
        for ch in leaf_chunks {
            cur.extend(ch);
        }
        cur.resize(padded_size, SumNode { sum: 0, hash: zero_pad_leaf });

        let mut levels = Vec::with_capacity(depth + 1);
        levels.push(cur);

        for _ in 0..depth {
            let prev = levels.last().unwrap();
            let pairs = prev.len() / 2;
            let mut next = Vec::with_capacity(pairs);
            for i in 0..pairs {
                let l = prev[2 * i];
                let r = prev[2 * i + 1];
                let sum = l.sum.checked_add(r.sum).ok_or(SumcheckVerifyError::VrfOverflow)?;
                if sum >= (1u64 << 63) {
                    return Err(SumcheckVerifyError::VrfOverflow);
                }
                next.push(SumNode { sum, hash: hash_prob_node(l.sum, &l.hash, r.sum, &r.hash) });
            }
            levels.push(next);
        }

        let total = levels[depth][0].sum;
        if total == 0 {
            return Err(SumcheckVerifyError::VrfTotalMassMismatch);
        }
        Ok(Self { vocab_size, padded_size, depth, levels })
    }

    pub fn root(&self) -> [u8; 32] {
        self.levels[self.depth][0].hash
    }

    pub fn total_mass(&self) -> u64 {
        self.levels[self.depth][0].sum
    }

    pub fn sample_by_tree(&self, u_t: u64) -> Result<(usize, u64, u64), SumcheckVerifyError> {
        let total = self.total_mass();
        if u_t >= total {
            return Err(SumcheckVerifyError::VrfCdfBoundViolation { c_lo: 0, c_hi: total, u_t });
        }
        let mut idx = 0usize;
        let mut rem = u_t;
        let mut c_lo = 0u64;
        for lvl in (1..=self.depth).rev() {
            let left = self.levels[lvl - 1][2 * idx];
            if rem < left.sum {
                idx *= 2;
            } else {
                rem -= left.sum;
                c_lo += left.sum;
                idx = 2 * idx + 1;
            }
        }
        let p_y = self.levels[0][idx].sum;
        if p_y == 0 || idx >= self.vocab_size {
            return Err(SumcheckVerifyError::VrfZeroProbabilityToken);
        }
        Ok((idx, c_lo, c_lo + p_y))
    }

    pub fn open_path(&self, y_t: usize) -> Result<(u64, Vec<(u64, [u8; 32])>), SumcheckVerifyError> {
        if y_t >= self.vocab_size {
            return Err(SumcheckVerifyError::InvalidShape("token index out of vocab range".into()));
        }
        let p_y = self.levels[0][y_t].sum;
        let mut idx = y_t;
        let mut siblings = Vec::with_capacity(self.depth);
        for lvl in 0..self.depth {
            let sib = self.levels[lvl][idx ^ 1];
            siblings.push((sib.sum, sib.hash));
            idx >>= 1;
        }
        Ok((p_y, siblings))
    }
}

/// Boundary Merkle opening of leaf `vocab_size - 1` proving every out-of-vocab padding leaf
/// `vocab_size..padded_size` carries EXACT `0` mass (`F1.1b`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VrfPaddingBoundaryOpening {
    pub last_token_prob: u64,
    pub merkle_siblings: Vec<(u64, [u8; 32])>,
}

/// Succinct 1-Uniform VRF (`TurboSHAKE256`) Integer Inverse-CDF Token-Sampling Proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VrfInverseCdfProof {
    pub vocab_size: usize,
    pub step_index: u64,
    pub client_nonce: [u8; 32],
    pub server_commit: VrfServerCommitment,
    pub server_nonce: [u8; 32],
    pub transcript_root: [u8; 32],
    pub prob_root: [u8; 32],
    pub total_mass: u64,
    pub u_t: u64,
    pub token_id: usize,
    pub token_prob: u64,
    pub c_lo: u64,
    pub c_hi: u64,
    pub merkle_siblings: Vec<(u64, [u8; 32])>,
    /// Required whenever `vocab_size < vocab_size.next_power_of_two()` to prove `0` padding mass.
    pub boundary_opening: Option<VrfPaddingBoundaryOpening>,
}

impl VrfInverseCdfProof {
    pub fn proof_bytes(&self) -> usize {
        let bound_b = self
            .boundary_opening
            .as_ref()
            .map_or(1, |b| 1 + 8 + 40 * b.merkle_siblings.len());
        4 * 32 + 5 * 8 + 40 * self.merkle_siblings.len() + bound_b
    }
}

/// Produce a non-manipulable 1-uniform VRF (`TurboSHAKE256`) integer inverse-CDF sampling proof.
pub fn prove_vrf_inverse_cdf(
    tree: &ProbMerkleSumTree,
    client_nonce: [u8; 32],
    server_commit: VrfServerCommitment,
    server_nonce: [u8; 32],
    transcript_root: [u8; 32],
    step_index: u64,
) -> Result<VrfInverseCdfProof, SumcheckVerifyError> {
    if !server_commit.verify_opening(&server_nonce) {
        return Err(SumcheckVerifyError::VrfServerCommitMismatch);
    }
    let prob_root = tree.root();
    let total_mass = tree.total_mass();
    let u_t = derive_vrf_uniform_u64(
        &client_nonce,
        &server_nonce,
        &transcript_root,
        &prob_root,
        step_index,
        total_mass,
    )?;
    let (token_id, c_lo, c_hi) = tree.sample_by_tree(u_t)?;
    let (token_prob, merkle_siblings) = tree.open_path(token_id)?;
    let boundary_opening = if tree.vocab_size < tree.padded_size {
        let (last_token_prob, boundary_sibs) = tree.open_path(tree.vocab_size - 1)?;
        Some(VrfPaddingBoundaryOpening {
            last_token_prob,
            merkle_siblings: boundary_sibs,
        })
    } else {
        None
    };
    debug_assert_eq!(c_hi - c_lo, token_prob);
    Ok(VrfInverseCdfProof {
        vocab_size: tree.vocab_size,
        step_index,
        client_nonce,
        server_commit,
        server_nonce,
        transcript_root,
        prob_root,
        total_mass,
        u_t,
        token_id,
        token_prob,
        c_lo,
        c_hi,
        merkle_siblings,
        boundary_opening,
    })
}

/// Verify a [`VrfInverseCdfProof`] in `O(log V)` time, enforcing `(prob_root, total_mass)`
/// binding in `u_t`, `total_mass > 0`, and exact `0` mass on all padding leaves `vocab_size..padded_size`.
pub fn verify_vrf_inverse_cdf(
    proof: &VrfInverseCdfProof,
    expected_client_nonce: [u8; 32],
    expected_server_commit: VrfServerCommitment,
    expected_transcript_root: [u8; 32],
    expected_prob_root: [u8; 32],
    expected_total_mass: u64,
    expected_step_index: u64,
) -> Result<(), SumcheckVerifyError> {
    if proof.vocab_size == 0 || proof.token_id >= proof.vocab_size {
        return Err(SumcheckVerifyError::InvalidShape("token_id out of range".into()));
    }
    if proof.client_nonce != expected_client_nonce
        || proof.step_index != expected_step_index
        || proof.transcript_root != expected_transcript_root
    {
        return Err(SumcheckVerifyError::VrfUniformMismatch);
    }
    if proof.server_commit != expected_server_commit
        || !expected_server_commit.verify_opening(&proof.server_nonce)
    {
        return Err(SumcheckVerifyError::VrfServerCommitMismatch);
    }
    if expected_total_mass == 0
        || proof.total_mass != expected_total_mass
        || proof.total_mass >= (1u64 << 63)
    {
        return Err(SumcheckVerifyError::VrfTotalMassMismatch);
    }
    if proof.prob_root != expected_prob_root {
        return Err(SumcheckVerifyError::VrfMerkleRootMismatch);
    }
    if proof.token_prob == 0 {
        return Err(SumcheckVerifyError::VrfZeroProbabilityToken);
    }
    let padded_size = proof.vocab_size.next_power_of_two();
    let expected_depth = padded_size.trailing_zeros() as usize;
    if proof.merkle_siblings.len() != expected_depth {
        return Err(SumcheckVerifyError::VrfPathLengthMismatch);
    }

    // 1. Re-derive the single VRF uniform draw bound to `(prob_root, total_mass)`!
    let u_t = derive_vrf_uniform_u64(
        &proof.client_nonce,
        &proof.server_nonce,
        &proof.transcript_root,
        &proof.prob_root,
        proof.step_index,
        proof.total_mass,
    )?;
    if proof.u_t != u_t {
        return Err(SumcheckVerifyError::VrfUniformMismatch);
    }

    // 2. Verify exact `0` mass on every out-of-vocab padding leaf `[vocab_size, padded_size)`!
    if proof.vocab_size < padded_size {
        let Some(ref bo) = proof.boundary_opening else {
            return Err(SumcheckVerifyError::VrfPaddingMassNonZero);
        };
        if bo.merkle_siblings.len() != expected_depth {
            return Err(SumcheckVerifyError::VrfPathLengthMismatch);
        }
        let mut b_sum = bo.last_token_prob;
        let mut b_hash = hash_prob_leaf(proof.vocab_size - 1, bo.last_token_prob);
        let mut b_idx = proof.vocab_size - 1;
        for (lvl, &(sib_sum, sib_hash)) in bo.merkle_siblings.iter().enumerate() {
            let is_right = (b_idx & 1) == 1;
            let (sum_l, hash_l, sum_r, hash_r) = if is_right {
                (sib_sum, sib_hash, b_sum, b_hash)
            } else {
                // Every right sibling of leaf `vocab_size - 1` covers a dyadic chunk of
                // `[vocab_size, padded_size)` and MUST carry exact 0 mass and canonical zero hash!
                if sib_sum != 0 || sib_hash != zero_pad_subtree_hash(lvl) {
                    return Err(SumcheckVerifyError::VrfPaddingMassNonZero);
                }
                (b_sum, b_hash, 0u64, sib_hash)
            };
            b_sum = sum_l.checked_add(sum_r).ok_or(SumcheckVerifyError::VrfOverflow)?;
            if b_sum >= (1u64 << 63) {
                return Err(SumcheckVerifyError::VrfOverflow);
            }
            b_hash = hash_prob_node(sum_l, &hash_l, sum_r, &hash_r);
            b_idx >>= 1;
        }
        if b_hash != expected_prob_root {
            return Err(SumcheckVerifyError::VrfMerkleRootMismatch);
        }
        if b_sum != expected_total_mass {
            return Err(SumcheckVerifyError::VrfTotalMassMismatch);
        }
    } else if proof.boundary_opening.is_some() {
        return Err(SumcheckVerifyError::VrfPathLengthMismatch);
    }

    // 3. Walk the Merkle Sum Tree path from leaf `token_id` to root.
    let mut cur_sum = proof.token_prob;
    let mut cur_hash = hash_prob_leaf(proof.token_id, proof.token_prob);
    let mut c_lo = 0u64;
    let mut c_tail = 0u64;
    let mut idx = proof.token_id;

    for &(sib_sum, sib_hash) in &proof.merkle_siblings {
        let is_right = (idx & 1) == 1;
        let (sum_l, hash_l, sum_r, hash_r) = if is_right {
            c_lo = c_lo.checked_add(sib_sum).ok_or(SumcheckVerifyError::VrfOverflow)?;
            (sib_sum, sib_hash, cur_sum, cur_hash)
        } else {
            c_tail = c_tail.checked_add(sib_sum).ok_or(SumcheckVerifyError::VrfOverflow)?;
            (cur_sum, cur_hash, sib_sum, sib_hash)
        };
        cur_sum = sum_l.checked_add(sum_r).ok_or(SumcheckVerifyError::VrfOverflow)?;
        if cur_sum >= (1u64 << 63) {
            return Err(SumcheckVerifyError::VrfOverflow);
        }
        cur_hash = hash_prob_node(sum_l, &hash_l, sum_r, &hash_r);
        idx >>= 1;
    }

    if cur_hash != expected_prob_root {
        return Err(SumcheckVerifyError::VrfMerkleRootMismatch);
    }
    let c_hi = c_lo.checked_add(proof.token_prob).ok_or(SumcheckVerifyError::VrfOverflow)?;
    let check_tot = c_hi.checked_add(c_tail).ok_or(SumcheckVerifyError::VrfOverflow)?;
    if cur_sum != expected_total_mass || check_tot != expected_total_mass {
        return Err(SumcheckVerifyError::VrfTotalMassMismatch);
    }
    if proof.c_lo != c_lo || proof.c_hi != c_hi || !(c_lo <= u_t && u_t < c_hi) {
        return Err(SumcheckVerifyError::VrfCdfBoundViolation { c_lo, c_hi, u_t });
    }
    Ok(())
}

// =================================================================================================
// Stapled Multi-Layer / Window Prover & Verifier (MatMuls + 1-Uniform VRF Inverse-CDF)
// =================================================================================================

/// One ternary projection step inside a stapled layer/window proof.
pub struct StapledProjWitness<'a> {
    pub weight: &'a PackedFourRussiansTernary,
    pub weight_commit: WeightCommitment,
    pub x: &'a [Fp],
    pub y: &'a [Fp],
    pub t_tok: usize,
}

/// Complete stapled proof covering a sequence of ternary projections across a layer/window
/// chained into a final 1-uniform VRF (`TurboSHAKE256`) integer inverse-CDF token sample.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StapledWindowProof {
    pub projections: Vec<FourRussiansMatMulProof>,
    pub vrf_sample: VrfInverseCdfProof,
}

impl StapledWindowProof {
    pub fn total_proof_bytes(&self) -> usize {
        self.projections.iter().map(FourRussiansMatMulProof::proof_bytes).sum::<usize>()
            + self.vrf_sample.proof_bytes()
    }
}

/// Prove a window of ternary linear projections stapled to a final 1-uniform VRF inverse-CDF sample.
pub fn prove_stapled_window(
    domain: &[u8],
    layers: &[StapledProjWitness<'_>],
    prob_tree: &ProbMerkleSumTree,
    client_nonce: [u8; 32],
    server_commit: VrfServerCommitment,
    server_nonce: [u8; 32],
    step_index: u64,
) -> Result<StapledWindowProof, SumcheckVerifyError> {
    let mut tr = FourRussiansTranscript::new(domain);
    let mut projections = Vec::with_capacity(layers.len());
    for layer in layers {
        let p = prove_matmul_sumcheck(&mut tr, layer.weight, layer.weight_commit, layer.x, layer.y, layer.t_tok)?;
        projections.push(p);
    }
    let transcript_root = tr.digest();
    let vrf_sample = prove_vrf_inverse_cdf(
        prob_tree,
        client_nonce,
        server_commit,
        server_nonce,
        transcript_root,
        step_index,
    )?;
    Ok(StapledWindowProof { projections, vrf_sample })
}

/// Verify a [`StapledWindowProof`]: checks every chained Four-Russians MatMul sumcheck + `OuterLab71`
/// `Standard128` opening, inter-layer `y_commit -> x_commit` chaining when consecutive projections
/// match in shape, and the transcript-bound 1-uniform VRF integer inverse-CDF sampling proof.
pub fn verify_stapled_window(
    domain: &[u8],
    proof: &StapledWindowProof,
    layers: &[StapledProjWitness<'_>],
    expected_client_nonce: [u8; 32],
    expected_server_commit: VrfServerCommitment,
    expected_prob_root: [u8; 32],
    expected_total_mass: u64,
    expected_step_index: u64,
) -> Result<(), SumcheckVerifyError> {
    if proof.projections.len() != layers.len() {
        return Err(SumcheckVerifyError::InvalidShape("projection count mismatch".into()));
    }
    let mut tr = FourRussiansTranscript::new(domain);
    for (idx, (p, layer)) in proof.projections.iter().zip(layers.iter()).enumerate() {
        verify_matmul_sumcheck(&mut tr, p, layer.weight, layer.weight_commit, layer.x, layer.y)?;
        if idx > 0 {
            let prev = &proof.projections[idx - 1];
            if prev.rows == p.cols && prev.t_tok == p.t_tok && prev.y_commit != p.x_commit {
                return Err(SumcheckVerifyError::ActivationCommitmentMismatch);
            }
        }
    }
    let transcript_root = tr.digest();
    verify_vrf_inverse_cdf(
        &proof.vrf_sample,
        expected_client_nonce,
        expected_server_commit,
        transcript_root,
        expected_prob_root,
        expected_total_mass,
        expected_step_index,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    fn synth_trits(rows: usize, cols: usize, seed: u64) -> Vec<i8> {
        let mut s = seed ^ 0x9e37_79b9_7f4a_7c15;
        let mut out = Vec::with_capacity(rows * cols);
        for _ in 0..(rows * cols) {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            out.push(((s >> 33) % 3) as i8 - 1);
        }
        out
    }

    fn synth_activations(len: usize, seed: u64) -> Vec<i64> {
        let mut s = seed ^ 0xbf58_476d_1ce4_e5b9;
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
            out.push((((s >> 32) & 0xFFFF) as i64) - 32768);
        }
        out
    }

    #[test]
    fn direct_strip_packing_matches_row_major_codes() {
        // Partial strips, complete tiles and partial tiles with multiple scales.
        for rows in [1usize, 3, 4, 5, 31, 32, 33, 67] {
            let cols = 3 * PTQ1_0_BLOCK_ELEMS;
            let mut raw = vec![0u8; rows * 3 * PTQ1_0_BLOCK_BYTES];
            let mut dense = vec![0i8; rows * cols];
            for (i, block) in raw.chunks_exact_mut(PTQ1_0_BLOCK_BYTES).enumerate() {
                for (j, byte) in block[..26].iter_mut().enumerate() {
                    *byte = (37 * i + 13 * j) as u8;
                }
                block[26..].copy_from_slice(&(0x3400 + i as u16).to_le_bytes());
                let mut decoded = [0i8; PTQ1_0_BLOCK_ELEMS];
                decode_ptq1_trit_block(&block[..26], &mut decoded);
                let start = i * PTQ1_0_BLOCK_ELEMS;
                dense[start..start + PTQ1_0_BLOCK_ELEMS].copy_from_slice(&decoded);
            }
            let mut expected = Vec::new();
            for start in (0..rows).step_by(4) {
                for k in 0..cols {
                    let trit = |j: usize| dense.get((start + j) * cols + k).copied().unwrap_or(0);
                    expected.push(encode_4_trits(trit(0), trit(1), trit(2), trit(3)));
                }
            }
            let ptq = PackedFourRussiansTernary::from_ptq1_0_blocks(rows, cols, &raw).unwrap();
            let plain = PackedFourRussiansTernary::from_trits(rows, cols, &dense).unwrap();
            assert_eq!(ptq.packed(), expected.as_slice());
            assert_eq!(plain.packed(), expected.as_slice());
        }
        assert!(PackedFourRussiansTernary::from_ptq1_0_blocks(usize::MAX, 256, &[]).is_err());
    }

    #[test]
    fn direct_eq_evals_matches_lsb_product() {
        let mut point = vec![B61Ext5::ZERO, B61Ext5::ONE];
        point.extend(FourRussiansTranscript::new(b"eq-table").challenge_vec(b"r", 8));
        for n in 0..=point.len() {
            let table = eq_evals(&point[..n]);
            assert_eq!(table.len(), 1usize << n);
            for (index, value) in table.iter().enumerate() {
                let mut expected = B61Ext5::ONE;
                for (bit, &ri) in point[..n].iter().enumerate() {
                    let factor = if index & (1 << bit) == 0 { B61Ext5::ONE - ri } else { ri };
                    expected = expected * factor;
                }
                assert_eq!(*value, expected);
            }
        }
    }

    #[test]
    fn compact_outerlab_tile_matches_dense_opening() {
        use std::mem::size_of_val;
        use dsig_field::poly::mle_eval_base;

        // Partial final word, multiple rows of Ring71 limbs, trailing zero padding.
        let params = get_outerlab_norm1_params(12).unwrap();
        let trits = synth_trits(37, 103, 13);
        let tile = PackedTernaryTile::from_trits_padded(37, 103, &trits, 12).unwrap();
        use dsig_lattice_pcs::ternary_bonsai::commit_ternary_packed;
        use dsig_lattice_pcs::prover::prove_open;
        let (state, stats) = commit_ternary_packed(&params, &tile, [0x71; 32]);
        let before = stats.prover_state_bytes + size_of_val(tile.pos_words.as_slice())
            + size_of_val(tile.neg_words.as_slice()) + size_of_val(state.root.0.as_slice());
        let cache = CompactTernaryState::commit(&params, tile.clone(), [0x71; 32]).unwrap();
        assert_eq!(cache.root(), &state.root);
        let after = cache.payload_bytes();
        assert!(before - after >= 4096 * 8 + 64 * 70 * 8);
        eprintln!("OuterLab71 retained tile vector payload {before} -> {after} B");
        let point = FourRussiansTranscript::new(b"cache-test").challenge_vec(b"pt", 12);
        let mut direct = DsigTranscript::new(b"cache-opening");
        let (expected, proof) = prove_open(&params, &state, &point, &mut direct).unwrap();
        assert_eq!(mle_eval_base(&state.evals, &point), expected);
        let expected_digest = direct.challenge_bytes32();
        for _ in 0..2 {
            let mut tr = DsigTranscript::new(b"cache-opening");
            let (claim, opened) = cache.open(&params, &point, &mut tr).unwrap();
            assert_eq!(claim, expected);
            assert!(opened.to_bytes() == proof.to_bytes());
            assert_eq!(tr.challenge_bytes32(), expected_digest);
            verify_open(&params, cache.root(), &point, claim, ColumnKind::Ternary, None, &opened,
                &mut DsigTranscript::new(b"cache-opening")).unwrap();
            assert_eq!(cache.payload_bytes(), after);
        }
        let mut bad = tile;
        bad.pos_words[0] |= 1;
        bad.neg_words[0] |= 1;
        assert!(CompactTernaryState::commit(&params, bad, [0x71; 32]).is_none());
    }

    #[test]
    fn four_russians_lut_and_simd_streaming_matches_scalar_reference() {
        let (rows, cols) = (259, 643);
        let trits = synth_trits(rows, cols, 11);
        let w = PackedFourRussiansTernary::from_trits(rows, cols, &trits).unwrap();

        let mut tr = FourRussiansTranscript::new(b"test-parity");
        let r2 = tr.challenge_vec(b"r2", log2_ceil(rows));
        let eq2 = eq_evals(&r2);

        let fast = eval_w_mle_four_russians(&w, &eq2);
        let reference = eval_w_mle_scalar_reference(&w, &eq2);
        assert_eq!(fast, reference, "Four-Russians SIMD MLE must match scalar reference bit-for-bit");

        let lut = build_four_russians_lut(
            eq2[0].to_raw_u64s(),
            eq2[1].to_raw_u64s(),
            eq2[2].to_raw_u64s(),
            eq2[3].to_raw_u64s(),
        );
        let mut acc_p = vec![[0u64; 5]; cols];
        accum_strip_portable(&mut acc_p, &w.packed()[..cols], &lut);
        for k in 0..cols {
            let expected = lut[w.packed()[k] as usize];
            assert_eq!(acc_p[k], expected);
        }
        assert_eq!(w.rows(), rows);
        assert_eq!(w.cols(), cols);
        assert_eq!(w.strips(), rows.div_ceil(FOUR_RUSSIANS_STRIP_ROWS));
        assert!(w.packed().iter().all(|&c| (c as usize) < FOUR_RUSSIANS_LUT_SIZE));
    }

    #[test]
    fn ptq1_0_f16_group128_scales_applied_and_proved_via_outerlab() {
        let (rows, cols) = (17, 256); // 2 PTQ1_0 blocks per row
        let blocks_per_row = cols / PTQ1_0_BLOCK_ELEMS;
        let mut raw = vec![0u8; rows * blocks_per_row * PTQ1_0_BLOCK_BYTES];
        // Diverse finite f16 scales: 0.25 (0x3400), 1.0 (0x3C00), 1.5 (0x3E00), -0.5 (0xB800), 3.75 (0x4380)
        let f16_palette: [u16; 5] = [0x3400, 0x3C00, 0x3E00, 0xB800, 0x4380];
        let mut s = 0x1234_5678_9abc_def0u64;
        for r in 0..rows {
            for b in 0..blocks_per_row {
                let off = (r * blocks_per_row + b) * PTQ1_0_BLOCK_BYTES;
                for byte in &mut raw[off..off + 26] {
                    s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
                    *byte = (s >> 40) as u8;
                }
                let f16_bits = f16_palette[(r * 3 + b) % f16_palette.len()];
                raw[off + 26..off + 28].copy_from_slice(&f16_bits.to_le_bytes());
            }
        }
        let w_ptq = PackedFourRussiansTernary::from_ptq1_0_blocks(rows, cols, &raw).unwrap();
        assert!(w_ptq.has_group_scales());

        // Reference decode trits + scales independently and check exact parity!
        let mut dense = vec![0i8; rows * cols];
        let mut ref_scales = Vec::with_capacity(rows * blocks_per_row);
        let mut buf = [0i8; PTQ1_0_BLOCK_ELEMS];
        for r in 0..rows {
            for b in 0..blocks_per_row {
                let off = (r * blocks_per_row + b) * PTQ1_0_BLOCK_BYTES;
                decode_ptq1_trit_block(&raw[off..off + 26], &mut buf);
                dense[r * cols + b * PTQ1_0_BLOCK_ELEMS..r * cols + (b + 1) * PTQ1_0_BLOCK_ELEMS]
                    .copy_from_slice(&buf);
                let f16_bits = u16::from_le_bytes([raw[off + 26], raw[off + 27]]);
                ref_scales.push(f16_to_exact_dyadic_i64(f16_bits).unwrap());
            }
        }
        let w_ref =
            PackedFourRussiansTernary::from_trits_with_group128_scales(rows, cols, &dense, ref_scales)
                .unwrap();
        assert_eq!(w_ptq.packed(), w_ref.packed());
        assert_eq!(w_ptq.group_scales_i64(), w_ref.group_scales_i64());
        assert_eq!(w_ptq.commitment(), w_ref.commitment());

        // Check Four-Russians scaled MLE matches scalar reference bit-for-bit!
        let mut tr_par = FourRussiansTranscript::new(b"scaled-parity");
        let r2 = tr_par.challenge_vec(b"r2", log2_ceil(rows));
        let eq2 = eq_evals(&r2);
        assert_eq!(
            eval_w_mle_four_russians(&w_ptq, &eq2),
            eval_w_mle_scalar_reference(&w_ptq, &eq2)
        );

        // Full Standard128 OuterLab71 prove + thin-client verify (without passing `w_ptq`!) on scaled PTQ1_0!
        let x_i64 = synth_activations(cols, 555);
        let y_i128 = w_ptq.cleartext_gemv_i128(&x_i64);
        let x_fp: Vec<Fp> = x_i64.iter().map(|&v| fp_from_i64(v)).collect();
        let y_fp: Vec<Fp> = y_i128.iter().map(|&v| fp_from_i128(v)).collect();
        let wc = w_ptq.commitment();
        let mut pt = FourRussiansTranscript::new(b"ptq-scaled");
        let proof = prove_matmul_sumcheck(&mut pt, &w_ptq, wc, &x_fp, &y_fp, 1).unwrap();
        assert!(proof.weight_opening.scale_opening.is_some());
        let mut vt = FourRussiansTranscript::new(b"ptq-scaled");
        verify_matmul_sumcheck_transcript(&mut vt, &proof).unwrap();

        for len in [rows * blocks_per_row - 1, rows * blocks_per_row + 1] {
            let mut wrong = proof.clone();
            wrong.weight_opening.scale_opening.as_mut().unwrap().scales_fp.resize(len, Fp::ZERO);
            let mut vt = FourRussiansTranscript::new(b"ptq-scaled");
            assert!(matches!(
                verify_matmul_sumcheck_transcript(&mut vt, &wrong),
                Err(SumcheckVerifyError::WeightOpeningMismatch)
            ));
        }
        let mut editable = w_ref;
        let prior = editable.group_scales_i64().unwrap().to_vec();
        for (row, group, value) in [(0, 2, 1), (rows, 0, 1), (0, 0, i64::MIN),
            (0, 0, 1i64 << 40), (0, 0, -(1i64 << 40))] {
            assert!(editable.set_group_scale_i64(row, group, value).is_err());
            assert_eq!(editable.group_scales_i64().unwrap(), prior.as_slice());
            assert_eq!(editable.commitment(), wc);
        }
        editable.set_group_scale_i64(0, 0, -1).unwrap();
        assert_eq!(editable.group_scales_fp().unwrap()[0], fp_from_i64(-1));
        assert_ne!(editable.commitment(), wc);
        let mut unscaled = PackedFourRussiansTernary::from_trits(rows, cols, &dense).unwrap();
        assert_eq!(unscaled.set_group_scale_i64(0, 0, 1), Err(SumcheckVerifyError::ScaleTableUnavailable));

        // Changing 1 f16 scale byte changes commitment AND breaks verification!
        let mut raw_mut = raw.clone();
        raw_mut[26] ^= 1;
        let w_mut = PackedFourRussiansTernary::from_ptq1_0_blocks(rows, cols, &raw_mut).unwrap();
        assert_ne!(w_mut.commitment(), wc, "mutating 1 f16 scale byte MUST change WeightCommitment");
        assert_ne!(w_mut.cleartext_gemv_i128(&x_i64), y_i128, "f16 scale MUST affect matmul output");
    }

    #[test]
    fn from_bonsai_packed_valid_and_rejects_bad_group_or_non_finite_scales() {
        let (rows, cols) = (4usize, 256usize);
        let num_groups = cols / PTQ1_0_BLOCK_ELEMS; // 2 groups/row (128 wide)
        let mut trits = vec![0i8; rows * cols];
        let mut words = vec![0u32; rows * cols / 16];
        for r in 0..rows {
            for c in 0..cols {
                let t = ((r * 5 + c * 3) % 3) as i8 - 1;
                trits[r * cols + c] = t;
                let code = (t + 1) as u32;
                let idx = r * cols + c;
                words[idx / 16] |= code << (2 * (idx % 16));
            }
        }
        // Valid finite f16 scales: 1.0 (0x3C00), -0.5 (0xB800), 0.25 (0x3400), -0.0 (0x8000).
        let valid_scales = vec![0x3C00u16, 0xB800, 0x3400, 0x8000, 0x3C00, 0x3400, 0xB800, 0x3C00];
        let valid_biases: Vec<u16> = valid_scales.iter().map(|&s| s ^ 0x8000).collect();
        let bp_ok = BonsaiPacked {
            rows,
            cols,
            words: &words,
            scales: &valid_scales,
            biases: &valid_biases,
        };
        let w_bp = PackedFourRussiansTernary::from_bonsai_packed(&bp_ok).unwrap();
        let ref_scales: Vec<i64> = valid_scales
            .iter()
            .map(|&bits| f16_to_exact_dyadic_i64(bits).unwrap())
            .collect();
        let w_ref = PackedFourRussiansTernary::from_trits_with_group128_scales(
            rows, cols, &trits, ref_scales,
        )
        .unwrap();
        assert_eq!(w_bp.packed(), w_ref.packed());
        assert_eq!(w_bp.group_scales_i64(), w_ref.group_scales_i64());
        assert_eq!(w_bp.commitment(), w_ref.commitment());

        // 1. Group size != 128 (`cols = 64` not a multiple of 128) -> InvalidShape, no panic.
        let bad_cols_words = vec![0x5555_5555u32; rows * 64 / 16];
        let bad_cols_scales = vec![0x3C00u16; rows];
        let bad_cols_biases: Vec<u16> = bad_cols_scales.iter().map(|&s| s ^ 0x8000).collect();
        let bp_bad_cols = BonsaiPacked {
            rows,
            cols: 64,
            words: &bad_cols_words,
            scales: &bad_cols_scales,
            biases: &bad_cols_biases,
        };
        assert!(matches!(
            PackedFourRussiansTernary::from_bonsai_packed(&bp_bad_cols),
            Err(SumcheckVerifyError::InvalidShape(_))
        ));

        // 2. Group size != 128 (`cols = 256`, but scales provided at 64-wide granularity) -> InvalidShape.
        let g64_scales = vec![0x3C00u16; rows * (cols / 64)];
        let g64_biases: Vec<u16> = g64_scales.iter().map(|&s| s ^ 0x8000).collect();
        let bp_g64 = BonsaiPacked {
            rows,
            cols,
            words: &words,
            scales: &g64_scales,
            biases: &g64_biases,
        };
        assert!(matches!(
            PackedFourRussiansTernary::from_bonsai_packed(&bp_g64),
            Err(SumcheckVerifyError::InvalidShape(_))
        ));

        // 3. Non-finite f16 scales (NaN, +Inf, -Inf) -> InvalidShape (never coerced to 0).
        for bad_f16 in [0x7E00u16, 0x7FFF, 0x7C00, 0xFC00] {
            let mut nonfinite_scales = valid_scales.clone();
            nonfinite_scales[3] = bad_f16;
            let nonfinite_biases: Vec<u16> = nonfinite_scales.iter().map(|&s| s ^ 0x8000).collect();
            let bp_nf = BonsaiPacked {
                rows,
                cols,
                words: &words,
                scales: &nonfinite_scales,
                biases: &nonfinite_biases,
            };
            assert!(
                matches!(
                    PackedFourRussiansTernary::from_bonsai_packed(&bp_nf),
                    Err(SumcheckVerifyError::InvalidShape(_))
                ),
                "non-finite f16 scale {bad_f16:#06x} must be rejected"
            );
        }
        let _ = num_groups;
    }

    #[test]
    fn matmul_sumcheck_outerlab_pcs_roundtrip_all_zero_exploit_and_tamper_refusal() {
        let (rows, cols, t_tok) = (131, 257, 3);
        let trits = synth_trits(rows, cols, 99);
        let w = PackedFourRussiansTernary::from_trits(rows, cols, &trits).unwrap();
        let w_commit = w.commitment();
        let x_i64 = synth_activations(t_tok * cols, 123);
        let y_i64 = w.cleartext_gemm_i64(&x_i64, t_tok);
        let x_fp: Vec<Fp> = x_i64.iter().map(|&v| fp_from_i64(v)).collect();
        let y_fp: Vec<Fp> = y_i64.iter().map(|&v| fp_from_i64(v)).collect();

        // 1. Honest prove + thin-client verify (Standard128 OuterLab71 PCS) + full auditor verify pass.
        let mut pt = FourRussiansTranscript::new(b"matmul-test");
        let proof = prove_matmul_sumcheck(&mut pt, &w, w_commit, &x_fp, &y_fp, t_tok).unwrap();
        let mut vt_thin = FourRussiansTranscript::new(b"matmul-test");
        verify_matmul_sumcheck_transcript(&mut vt_thin, &proof).unwrap();
        let mut vt = FourRussiansTranscript::new(b"matmul-test");
        verify_matmul_sumcheck(&mut vt, &proof, &w, w_commit, &x_fp, &y_fp).unwrap();

        // 2. NEGATIVE F1.1a (All-zero 0-FLOP exploit proof) -> MUST BE REJECTED!
        let log_k = log2_ceil(cols);
        let all_zero_forge = FourRussiansMatMulProof {
            t_tok,
            rows,
            cols,
            weight_commit: w_commit,
            x_commit: [0u8; 32],
            y_commit: [0u8; 32],
            x_vec: vec![Fp::ZERO; t_tok * cols],
            y_vec: vec![Fp::ZERO; t_tok * rows],
            initial_claim: B61Ext5::ZERO,
            round_polys: vec![(B61Ext5::ZERO, B61Ext5::ZERO, B61Ext5::ZERO); log_k],
            eval_x: B61Ext5::ZERO,
            eval_w: B61Ext5::ZERO,
            weight_opening: WeightPcsOpening {
                total_vars: proof.weight_opening.total_vars,
                tile_vars: proof.weight_opening.tile_vars,
                active_tiles: proof.weight_opening.active_tiles,
                outerlab_roots_wire: proof.weight_opening.outerlab_roots_wire.clone(),
                tile_evals: vec![B61Ext5::ZERO; proof.weight_opening.active_tiles],
                outerlab_proofs_wire: vec![Vec::new(); proof.weight_opening.active_tiles],
                scale_opening: None,
            },
        };
        let mut vt_zero = FourRussiansTranscript::new(b"matmul-test");
        assert!(
            verify_matmul_sumcheck_transcript(&mut vt_zero, &all_zero_forge).is_err(),
            "F1.1a all-zero 0-FLOP proof MUST be rejected"
        );

        // 2b. Subtle all-zero exploit with valid x_commit & y_commit for zero vectors, trying to
        //     pass `eval_w = ZERO` without opening the real committed weights -> MUST BE REJECTED!
        let zero_x = vec![Fp::ZERO; t_tok * cols];
        let zero_y = vec![Fp::ZERO; t_tok * rows];
        let mut zero_xy_forge = all_zero_forge;
        zero_xy_forge.x_commit = commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, t_tok, cols, &zero_x);
        zero_xy_forge.y_commit = commit_fp_matrix(ACTIVATION_COMMIT_DOMAIN, t_tok, rows, &zero_y);
        let mut vt_zero2 = FourRussiansTranscript::new(b"matmul-test");
        assert_eq!(
            verify_matmul_sumcheck_transcript(&mut vt_zero2, &zero_xy_forge),
            Err(SumcheckVerifyError::WeightOpeningMismatch),
            "F1.1a zero-vector proof with forged OuterLab71 opening MUST fail WeightOpeningMismatch"
        );

        // 3. NEGATIVE F1.1a (Non-tautological RoundSumMismatch is reachable and enforced!)
        let mut bad_round = proof.clone();
        bad_round.round_polys[0].1 = bad_round.round_polys[0].1 + B61Ext5::ONE;
        let mut vt_round = FourRussiansTranscript::new(b"matmul-test");
        assert_eq!(
            verify_matmul_sumcheck_transcript(&mut vt_round, &bad_round),
            Err(SumcheckVerifyError::RoundSumMismatch { round: 0 })
        );

        // 4. 1-trit weight tamper -> refused!
        let mut w_bad = w.clone();
        let orig = w_bad.get_trit(73, 191);
        w_bad.set_trit(73, 191, if orig == 1 { -1 } else { orig + 1 });
        let mut vt2 = FourRussiansTranscript::new(b"matmul-test");
        assert_eq!(
            verify_matmul_sumcheck(&mut vt2, &proof, &w_bad, w_commit, &x_fp, &y_fp),
            Err(SumcheckVerifyError::WeightCommitmentMismatch)
        );
        let bad_commit = w_bad.commitment();
        let mut pt_bad = FourRussiansTranscript::new(b"matmul-test");
        let bad_proof = prove_matmul_sumcheck(&mut pt_bad, &w_bad, bad_commit, &x_fp, &y_fp, t_tok).unwrap();
        let mut vt3 = FourRussiansTranscript::new(b"matmul-test");
        assert!(matches!(
            verify_matmul_sumcheck_transcript(&mut vt3, &bad_proof),
            Err(SumcheckVerifyError::RoundSumMismatch { .. } | SumcheckVerifyError::FinalEvaluationMismatch)
        ));

        // 5. 1-entry activation tamper -> refused!
        let mut x_bad = x_fp.clone();
        x_bad[cols + 42] = Fp::new(add_p61(x_bad[cols + 42].value(), 1));
        let mut pt_xbad = FourRussiansTranscript::new(b"matmul-test");
        let proof_xbad = prove_matmul_sumcheck(&mut pt_xbad, &w, w_commit, &x_bad, &y_fp, t_tok).unwrap();
        let mut vt5 = FourRussiansTranscript::new(b"matmul-test");
        assert!(matches!(
            verify_matmul_sumcheck_transcript(&mut vt5, &proof_xbad),
            Err(SumcheckVerifyError::RoundSumMismatch { .. } | SumcheckVerifyError::FinalEvaluationMismatch)
        ));

        // 6. 1-entry output tamper -> refused!
        let mut y_bad = y_fp.clone();
        y_bad[rows + 17] = Fp::new(add_p61(y_bad[rows + 17].value(), 1));
        let mut pt_ybad = FourRussiansTranscript::new(b"matmul-test");
        let proof_ybad = prove_matmul_sumcheck(&mut pt_ybad, &w, w_commit, &x_fp, &y_bad, t_tok).unwrap();
        let mut vt6 = FourRussiansTranscript::new(b"matmul-test");
        assert!(matches!(
            verify_matmul_sumcheck_transcript(&mut vt6, &proof_ybad),
            Err(SumcheckVerifyError::RoundSumMismatch { .. } | SumcheckVerifyError::FinalEvaluationMismatch)
        ));
    }

    #[test]
    fn vrf_inverse_cdf_248320_vocab_reroll_prob_root_binding_and_zero_padding_proof() {
        let vocab = 248_320usize;
        let mut probs = vec![1u64; vocab];
        for i in 0..32 {
            probs[i * 7717 % vocab] = 1_000_000 / (i as u64 + 1);
        }
        probs[0] = 0;

        let t_build = Instant::now();
        let tree = ProbMerkleSumTree::build(&probs).unwrap();
        let build_ms = t_build.elapsed().as_secs_f64() * 1e3;

        let client_nonce = [0xAAu8; 32];
        let server_nonce = [0x55u8; 32];
        let server_commit = VrfServerCommitment::commit(&server_nonce);
        let transcript_root = [0x33u8; 32];
        let step_index = 42u64;

        let t_prove = Instant::now();
        let proof = prove_vrf_inverse_cdf(
            &tree,
            client_nonce,
            server_commit,
            server_nonce,
            transcript_root,
            step_index,
        )
        .unwrap();
        let prove_us = t_prove.elapsed().as_secs_f64() * 1e6;
        assert!(
            proof.boundary_opening.is_some(),
            "non-power-of-two vocab V=248,320 MUST carry zero-padding boundary opening"
        );

        let t_ver = Instant::now();
        verify_vrf_inverse_cdf(
            &proof,
            client_nonce,
            server_commit,
            transcript_root,
            tree.root(),
            tree.total_mass(),
            step_index,
        )
        .unwrap();
        let ver_us = t_ver.elapsed().as_secs_f64() * 1e6;

        let naive_lo: u64 = probs[..proof.token_id].iter().sum();
        let naive_hi = naive_lo + probs[proof.token_id];
        assert_eq!(proof.c_lo, naive_lo);
        assert_eq!(proof.c_hi, naive_hi);
        assert!(naive_lo <= proof.u_t && proof.u_t < naive_hi);
        eprintln!(
            "1-uniform VRF inverse-CDF (V = {vocab}): tree_build = {build_ms:.2} ms, \
             prove = {prove_us:.1} us, verify = {ver_us:.1} us, proof_bytes = {} B",
            proof.proof_bytes(),
        );

        // Negative 1: prob_root and total_mass are directly hashed into derive_vrf_uniform_u64 (`F1.1b`).
        let mut alt_root = tree.root();
        alt_root[0] ^= 1;
        let u_orig = derive_vrf_uniform_u64(
            &client_nonce,
            &server_nonce,
            &transcript_root,
            &tree.root(),
            step_index,
            tree.total_mass(),
        )
        .unwrap();
        let u_alt = derive_vrf_uniform_u64(
            &client_nonce,
            &server_nonce,
            &transcript_root,
            &alt_root,
            step_index,
            tree.total_mass(),
        )
        .unwrap();
        assert_ne!(u_orig, u_alt, "changing prob_root MUST change derived u_t");

        // Negative 2: Omitting boundary_opening on non-power-of-two vocab -> VrfPaddingMassNonZero!
        let mut no_bound = proof.clone();
        no_bound.boundary_opening = None;
        assert_eq!(
            verify_vrf_inverse_cdf(
                &no_bound,
                client_nonce,
                server_commit,
                transcript_root,
                tree.root(),
                tree.total_mass(),
                step_index,
            ),
            Err(SumcheckVerifyError::VrfPaddingMassNonZero)
        );

        // Negative 3 (`F1.1b`): Adversary parks non-zero probability mass in out-of-vocab padding leaf
        // `5` (`vocab_size = 5, padded_size = 8`) -> MUST be rejected with VrfPaddingMassNonZero!
        let forged_padded = ProbMerkleSumTree::build(&[50, 10, 10, 10, 10, 900, 0, 0]).unwrap();
        let forged_u = derive_vrf_uniform_u64(
            &client_nonce,
            &server_nonce,
            &transcript_root,
            &forged_padded.root(),
            0,
            forged_padded.total_mass(),
        )
        .unwrap();
        // Force a valid leaf opening at token 0 (if forged_u fell elsewhere, pick a step_index landing in leaf 0..5).
        let (good_step, tok_id, c_lo, c_hi, u_hit) = (0u64..1000)
            .find_map(|st| {
                let u = derive_vrf_uniform_u64(
                    &client_nonce,
                    &server_nonce,
                    &transcript_root,
                    &forged_padded.root(),
                    st,
                    forged_padded.total_mass(),
                )
                .ok()?;
                let (tid, lo, hi) = forged_padded.sample_by_tree(u).ok()?;
                (tid < 5).then_some((st, tid, lo, hi, u))
            })
            .expect("find draw landing in [0..5)");
        let _ = forged_u;
        let (tok_p, tok_sibs) = forged_padded.open_path(tok_id).unwrap();
        let (last_p, last_sibs) = forged_padded.open_path(4).unwrap();
        let forged_pad_proof = VrfInverseCdfProof {
            vocab_size: 5, // Claim vocab_size=5 while hiding 900 mass in padding leaf 5!
            step_index: good_step,
            client_nonce,
            server_commit,
            server_nonce,
            transcript_root,
            prob_root: forged_padded.root(),
            total_mass: forged_padded.total_mass(),
            u_t: u_hit,
            token_id: tok_id,
            token_prob: tok_p,
            c_lo,
            c_hi,
            merkle_siblings: tok_sibs,
            boundary_opening: Some(VrfPaddingBoundaryOpening {
                last_token_prob: last_p,
                merkle_siblings: last_sibs,
            }),
        };
        assert_eq!(
            verify_vrf_inverse_cdf(
                &forged_pad_proof,
                client_nonce,
                server_commit,
                transcript_root,
                forged_padded.root(),
                forged_padded.total_mass(),
                good_step,
            ),
            Err(SumcheckVerifyError::VrfPaddingMassNonZero),
            "non-zero probability mass in out-of-vocab padding leaves MUST be rejected"
        );

        // Negative 4: Server rerolls server_nonce -> VrfServerCommitMismatch!
        let mut rerolled_nonce = server_nonce;
        rerolled_nonce[0] ^= 1;
        let rerolled_commit = VrfServerCommitment::commit(&rerolled_nonce);
        let rerolled_proof = prove_vrf_inverse_cdf(
            &tree,
            client_nonce,
            rerolled_commit,
            rerolled_nonce,
            transcript_root,
            step_index,
        )
        .unwrap();
        assert_eq!(
            verify_vrf_inverse_cdf(
                &rerolled_proof,
                client_nonce,
                server_commit,
                transcript_root,
                tree.root(),
                tree.total_mass(),
                step_index,
            ),
            Err(SumcheckVerifyError::VrfServerCommitMismatch)
        );
    }

    #[test]
    fn stapled_window_proof_end_to_end_and_tamper_checks() {
        let w1 = PackedFourRussiansTernary::from_trits(128, 256, &synth_trits(128, 256, 1)).unwrap();
        let w2 = PackedFourRussiansTernary::from_trits(256, 128, &synth_trits(256, 128, 2)).unwrap();
        let c1 = w1.commitment();
        let c2 = w2.commitment();

        let x1_i64 = synth_activations(256, 7);
        let y1_i64 = w1.cleartext_gemv_i64(&x1_i64);
        let y2_i64 = w2.cleartext_gemv_i64(&y1_i64);
        let x1_fp: Vec<Fp> = x1_i64.iter().map(|&v| fp_from_i64(v)).collect();
        let y1_fp: Vec<Fp> = y1_i64.iter().map(|&v| fp_from_i64(v)).collect();
        let y2_fp: Vec<Fp> = y2_i64.iter().map(|&v| fp_from_i64(v)).collect();

        let layers = [
            StapledProjWitness { weight: &w1, weight_commit: c1, x: &x1_fp, y: &y1_fp, t_tok: 1 },
            StapledProjWitness { weight: &w2, weight_commit: c2, x: &y1_fp, y: &y2_fp, t_tok: 1 },
        ];
        let probs: Vec<u64> = (0..1024).map(|i| (i as u64 * 17 % 97) + 1).collect();
        let tree = ProbMerkleSumTree::build(&probs).unwrap();
        let client_nonce = [0x11u8; 32];
        let server_nonce = [0x22u8; 32];
        let server_commit = VrfServerCommitment::commit(&server_nonce);

        let proof = prove_stapled_window(
            b"bonsai-window",
            &layers,
            &tree,
            client_nonce,
            server_commit,
            server_nonce,
            9,
        )
        .unwrap();
        verify_stapled_window(
            b"bonsai-window",
            &proof,
            &layers,
            client_nonce,
            server_commit,
            tree.root(),
            tree.total_mass(),
            9,
        )
        .unwrap();

        assert_eq!(
            verify_stapled_window(
                b"bonsai-window",
                &proof,
                &layers,
                client_nonce,
                server_commit,
                tree.root(),
                tree.total_mass(),
                10,
            ),
            Err(SumcheckVerifyError::VrfUniformMismatch)
        );
    }

    #[test]
    fn microbench_four_russians_sumcheck_vs_cleartext_ternary_gemv() {
        let shapes = [
            ("Bonsai-2B attn (2048 x 2048)", 2048usize, 2048usize),
            ("Bonsai-2B MLP  (6144 x 2048)", 6144usize, 2048usize),
        ];
        eprintln!(
            "=== Four-Russians 3^4=81 Hoisted-LUT Ternary Sumcheck + Standard128 OuterLab71 vs Cleartext GEMV (backend: {}) ===",
            four_russians_simd_backend()
        );
        for (name, rows, cols) in shapes {
            let trits = synth_trits(rows, cols, (rows as u64) ^ ((cols as u64) << 16));
            let w = PackedFourRussiansTernary::from_trits(rows, cols, &trits).unwrap();
            let w_commit = w.commitment();
            let x_i64 = synth_activations(cols, 777);
            let x_fp: Vec<Fp> = x_i64.iter().map(|&v| fp_from_i64(v)).collect();

            let y_i64 = w.cleartext_gemv_i64(&x_i64);
            let t0 = Instant::now();
            let y_chk = w.cleartext_gemv_i64(&x_i64);
            std::hint::black_box(y_chk[0]);
            let gemv_ms = t0.elapsed().as_secs_f64() * 1e3;

            let y_fp: Vec<Fp> = y_i64.iter().map(|&v| fp_from_i64(v)).collect();
            let t1 = Instant::now();
            let mut tr = FourRussiansTranscript::new(b"bench");
            let proof = prove_matmul_sumcheck(&mut tr, &w, w_commit, &x_fp, &y_fp, 1).unwrap();
            let prove_ms = t1.elapsed().as_secs_f64() * 1e3;

            let t2 = Instant::now();
            let mut tr_v = FourRussiansTranscript::new(b"bench");
            verify_matmul_sumcheck_transcript(&mut tr_v, &proof).unwrap();
            let verify_ms = t2.elapsed().as_secs_f64() * 1e3;

            eprintln!(
                "  {name:<32} | GEMV = {:>6.2} ms | 4R+OuterLab71 prove = {:>7.2} ms | verify = {:>6.2} ms | proof = {} B",
                gemv_ms,
                prove_ms,
                verify_ms,
                proof.proof_bytes(),
            );
        }
    }
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! SIMD-accelerated Method-of-Four-Russians (`3^4 = 81` LUT) Ternary MatMul Sumcheck and
//! 1-Uniform VRF (`TurboSHAKE256`) Integer Inverse-CDF Stapled Layer/Window Prover over
//! `Fp61` / `B61Ext5 = GF(p61)[X] / (X^5 - X - 5)` (`|E| ~ 2^304.94`, `> 128`-bit PQ soundness).
//!
//! ## Architecture
//! 1. **Packed 4-Trit-Per-Byte Weights ([`PackedFourRussiansTernary`]):**
//!    Groups every 4 consecutive rows `(4m, 4m+1, 4m+2, 4m+3)` of a ternary projection
//!    `W in {-1, 0, +1}^{N x K}` into one base-3 byte index in `0..=80`:
//!    `code = (w0 + 1) + 3*(w1 + 1) + 9*(w2 + 1) + 27*(w3 + 1)` (`2.0 bits/weight`), with direct
//!    lossless loaders from GGUF `PTQ1_0` blocks ([`crate::fast_lm_head::decode_ptq1_trit_block`]),
//!    2-bit [`crate::hadamard::BonsaiPacked`] words, and dense `&[i8]` trit arrays, authenticated by
//!    a `TurboSHAKE256` strip Merkle root ([`WeightCommitment`]).
//! 2. **Zero-Multiplication Four-Russians `W~(r_2, k)` Streaming Pass ([`eval_w_mle_four_russians`]):**
//!    For each 4-row strip `m`, precomputes all `3^4 = 81` `B61Ext5` linear combinations of
//!    `(eq(r_2, 4m), ..., eq(r_2, 4m+3))` in `80` additions/subtractions (`3.24 KiB`, 100% L1-resident,
//!    **zero field multiplications**), then streams the packed byte strip across column tiles using
//!    7-strip lazy `u64` SIMD accumulation (`AVX2` `_mm256_add_epi64` / `AArch64 NEON` `vaddq_u64` /
//!    portable fallback) with zero `u64` overflow (`8 * (P61 - 1) < 2^64`) and one branchless
//!    `P61` reduction every 28 rows.
//! 3. **Thaler MatMul Sumcheck (`log2(K)` rounds, `80 B/round`):**
//!    Proves `Y = W * X` (`T >= 1` tokens, including `T = 1` GEMV `y = W * x`) over `Fp61` via
//!    `Y~(r_1, r_2) = sum_{k < K} X~(r_1, k) * W~(r_2, k)` bound to a domain-separated `TurboSHAKE256`
//!    Fiat-Shamir transcript (`~1.1 KB` proof for `K = 5,120`, soundness error `<= 2*log2(K) / p61^5 < 2^-299`).
//! 4. **1-Uniform VRF (`TurboSHAKE256`) Integer Inverse-CDF Sampling ([`VrfInverseCdfProof`]):**
//!    Replaces `V = 248,320` per-vocab Gumbel PRFs with **EXACTLY ONE** `TurboSHAKE256` VRF draw
//!    `u_t in [0, S)` bound to `(client_nonce, server_nonce, transcript_root, step_index)` and a
//!    pre-committed `server_commit = TurboSHAKE256("dww/vrf-server-commit/v1", server_nonce)`,
//!    verified via an `O(log V)` `TurboSHAKE256` Merkle Sum Tree (`~760 B` for `V = 248,320`)
//!    proving `sum_{v < y_t} p_v <= u_t < sum_{v <= y_t} p_v` with zero reroll freedom.

use dark_3pc_core::par::par_map;
use dark_nonlin::turboshake::turboshake256;
use hfhss_benches::{add_p61, reduce_p61_u128, sub_p61, B61Ext5, Fp, P61};

use crate::hadamard::BonsaiPacked;

/// Number of weights per GGUF `PTQ1_0` block (`128` signed trits in `{-1, 0, +1}`).
pub const PTQ1_0_BLOCK_ELEMS: usize = 128;
/// Encoded byte length of one GGUF `PTQ1_0` block (`26` base-3 trit bytes + `2` `f16` scale bytes).
pub const PTQ1_0_BLOCK_BYTES: usize = 28;

/// Decode one 26-byte GGUF `PTQ1_0` base-3 trit block into `128` signed trits in `{-1, 0, +1}`.
#[inline]
pub fn decode_ptq1_trit_block(packed: &[u8], out: &mut [i8; PTQ1_0_BLOCK_ELEMS]) {
    const POWERS: [u8; 5] = [1, 3, 9, 27, 81];
    let mut idx = 0usize;
    for (strip, planes) in [(&packed[..16], 5usize), (&packed[16..24], 5), (&packed[24..26], 4)] {
        for &power in &POWERS[..planes] {
            for &b in strip {
                let digit = b.wrapping_mul(power);
                out[idx] = (((u16::from(digit) * 3) >> 8) as i16 - 1) as i8;
                idx += 1;
            }
        }
    }
    debug_assert_eq!(idx, PTQ1_0_BLOCK_ELEMS);
}

/// Number of rows grouped per Four-Russians strip (`3^4 = 81` LUT entries).
pub const FOUR_RUSSIANS_STRIP_ROWS: usize = 4;
/// Number of precomputed linear combinations per 4-row strip (`3^4 = 81`).
pub const FOUR_RUSSIANS_LUT_SIZE: usize = 81;
/// Column tile width keeping `512 * 40 B = 20 KiB` accumulators + `3.24 KiB` LUT inside L1 cache.
const COL_TILE: usize = 512;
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
    VrfOverflow,
}

impl std::fmt::Display for SumcheckVerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for SumcheckVerifyError {}

// =================================================================================================
// Fast `P61` Lazy Reduction & `B61Ext5` Helpers
// =================================================================================================

/// Exact branchless-friendly reduction modulo `P61 = 2^61 - 2^54 + 1` for any `x < 8 * P61 < 2^64`.
///
/// Proof: `x = q * 2^61 + lo` with `0 <= q <= 7` and `0 <= lo < 2^61`. Since `2^61 == 2^54 - 1 (mod P61)`,
/// `r = lo + (q << 54) - q <= (2^61 - 1) + 7 * 2^54 - 7 = 135 * 2^54 - 8 < 254 * 2^54 + 2 = 2 * P61`,
/// so one conditional subtraction yields the canonical residue in `[0, P61)`.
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
        buf.extend_from_slice(b"dww/4r-sumcheck/v1");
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
        // Advance transcript state so subsequent squeezes are chained.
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
// Packed 4-Trit-Per-Byte Ternary Weights (`0..=80` Base-3 Index) & Commitment
// =================================================================================================

/// `TurboSHAKE256` Merkle commitment binding a [`PackedFourRussiansTernary`] weight matrix & its shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightCommitment {
    pub rows: usize,
    pub cols: usize,
    pub root: [u8; 32],
}

/// Ternary weight matrix `W in {-1, 0, +1}^{rows x cols}` packed 4 rows per byte (`0..=80` base-3 index),
/// laid out strip-major (`strips x cols`, where `strips = ceil(rows / 4)`).
#[derive(Clone, Debug)]
pub struct PackedFourRussiansTernary {
    pub rows: usize,
    pub cols: usize,
    pub strips: usize,
    /// `packed[m * cols + k] in 0..=80` encodes `(W[4m, k], W[4m+1, k], W[4m+2, k], W[4m+3, k])`.
    pub packed: Vec<u8>,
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

impl PackedFourRussiansTernary {
    /// Pack a row-major dense ternary matrix `trits[r * cols + k] in {-1, 0, +1}` (`rows x cols`).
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
        let strip_vecs: Vec<Vec<u8>> = par_map(strips, |m| {
            let r0 = 4 * m;
            let mut out = vec![0u8; cols];
            for k in 0..cols {
                let t0 = trits[r0 * cols + k];
                let t1 = if r0 + 1 < rows { trits[(r0 + 1) * cols + k] } else { 0 };
                let t2 = if r0 + 2 < rows { trits[(r0 + 2) * cols + k] } else { 0 };
                let t3 = if r0 + 3 < rows { trits[(r0 + 3) * cols + k] } else { 0 };
                out[k] = encode_4_trits(t0, t1, t2, t3);
            }
            out
        });
        let mut packed = Vec::with_capacity(strips * cols);
        for sv in strip_vecs {
            packed.extend_from_slice(&sv);
        }
        Ok(Self { rows, cols, strips, packed })
    }

    /// Pack directly from raw GGUF `PTQ1_0` block bytes (`rows` output rows x `cols` inputs,
    /// `cols % 128 == 0`, each 128-weight block = 26 base-3 trit bytes + 2 `f16` scale bytes).
    pub fn from_ptq1_0_blocks(rows: usize, cols: usize, raw_blocks: &[u8]) -> Result<Self, SumcheckVerifyError> {
        if rows == 0 || cols == 0 || cols % PTQ1_0_BLOCK_ELEMS != 0 {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "PTQ1_0 shape {} x {} requires cols % 128 == 0",
                rows, cols
            )));
        }
        let blocks_per_row = cols / PTQ1_0_BLOCK_ELEMS;
        let expected = rows * blocks_per_row * PTQ1_0_BLOCK_BYTES;
        if raw_blocks.len() != expected {
            return Err(SumcheckVerifyError::InvalidShape(format!(
                "PTQ1_0 byte length {} != expected {}",
                raw_blocks.len(),
                expected
            )));
        }
        let row_bytes = blocks_per_row * PTQ1_0_BLOCK_BYTES;
        let strips = rows.div_ceil(FOUR_RUSSIANS_STRIP_ROWS);
        let strip_vecs: Vec<Vec<u8>> = par_map(strips, |m| {
            let r0 = 4 * m;
            let mut out = vec![0u8; cols];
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
            out
        });
        let mut packed = Vec::with_capacity(strips * cols);
        for sv in strip_vecs {
            packed.extend_from_slice(&sv);
        }
        Ok(Self { rows, cols, strips, packed })
    }

    /// Pack directly from a 2-bit MLX/Bonsai [`BonsaiPacked`] ternary weight view.
    pub fn from_bonsai_packed(bp: &BonsaiPacked<'_>) -> Result<Self, SumcheckVerifyError> {
        let (trits, _scales) = bp.ternary().map_err(SumcheckVerifyError::InvalidShape)?;
        Self::from_trits(bp.rows, bp.cols, &trits)
    }

    /// Read single signed trit `W[row, col] in {-1, 0, +1}`.
    #[inline]
    pub fn get_trit(&self, row: usize, col: usize) -> i8 {
        debug_assert!(row < self.rows && col < self.cols);
        decode_4_trits(self.packed[(row / 4) * self.cols + col])[row & 3]
    }

    /// Mutate a single trit `W[row, col]` (useful for negative 1-trit tamper tests).
    pub fn set_trit(&mut self, row: usize, col: usize, val: i8) {
        assert!(row < self.rows && col < self.cols && (-1..=1).contains(&val));
        let idx = (row / 4) * self.cols + col;
        let mut t = decode_4_trits(self.packed[idx]);
        t[row & 3] = val;
        self.packed[idx] = encode_4_trits(t[0], t[1], t[2], t[3]);
    }

    /// Compute the deterministic `TurboSHAKE256` Merkle commitment over all 4-row packed strips.
    pub fn commitment(&self) -> WeightCommitment {
        let mut leaves: Vec<[u8; 32]> = par_map(self.strips, |m| {
            let strip = &self.packed[m * self.cols..(m + 1) * self.cols];
            let mut inp = Vec::with_capacity(32 + strip.len());
            inp.extend_from_slice(b"dww/4r-wstrip/v1");
            inp.extend_from_slice(&(m as u64).to_le_bytes());
            inp.extend_from_slice(&(self.cols as u64).to_le_bytes());
            inp.extend_from_slice(strip);
            let mut h = [0u8; 32];
            turboshake256(&inp, 0x1F, &mut h);
            h
        });
        let root = merkle_root_ts256(b"dww/4r-wnode/v1", &mut leaves);
        WeightCommitment { rows: self.rows, cols: self.cols, root }
    }

    /// Fast cleartext integer ternary GEMV `y = W * x` (`x: &[i64]` of len `cols`, returns `Vec<i64>`
    /// of len `rows`) over the exact same packed 4-trit-per-byte layout for apples-to-apples timing.
    pub fn cleartext_gemv_i64(&self, x: &[i64]) -> Vec<i64> {
        assert_eq!(x.len(), self.cols);
        // Precompute static 81x4 i8 decode LUT once on the stack (324 bytes, L1 hot).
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

fn merkle_root_ts256(node_tag: &[u8], level: &mut Vec<[u8; 32]>) -> [u8; 32] {
    if level.is_empty() {
        let mut h = [0u8; 32];
        turboshake256(node_tag, 0x1F, &mut h);
        return h;
    }
    while level.len() > 1 {
        let pairs = level.len().div_ceil(2);
        let next: Vec<[u8; 32]> = (0..pairs)
            .map(|i| {
                let left = level[2 * i];
                let right = if 2 * i + 1 < level.len() { level[2 * i + 1] } else { [0u8; 32] };
                let mut inp = Vec::with_capacity(node_tag.len() + 64);
                inp.extend_from_slice(node_tag);
                inp.extend_from_slice(&left);
                inp.extend_from_slice(&right);
                let mut h = [0u8; 32];
                turboshake256(&inp, 0x1F, &mut h);
                h
            })
            .collect();
        *level = next;
    }
    level[0]
}

// =================================================================================================
// Multilinear Equality Table `eq(r, x)` & Zero-Multiplication Four-Russians `W~(r_2, k)` Kernel
// =================================================================================================

/// Expand the multilinear equality table `eq(r, i) = prod_b ((1 - r_b)(1 - i_b) + r_b * i_b)`
/// for `i = 0 .. (1 << r.len())` (LSB-first indexing: bit `b` of `i` matches `r[b]`).
pub fn eq_evals(r: &[B61Ext5]) -> Vec<B61Ext5> {
    let mut table = vec![B61Ext5::ONE];
    for &ri in r {
        let one_minus_r = B61Ext5::ONE - ri;
        let prev_len = table.len();
        let mut next = vec![B61Ext5::ZERO; prev_len * 2];
        for i in 0..prev_len {
            let v = table[i];
            next[i] = v * one_minus_r;
            next[i + prev_len] = v * ri;
        }
        table = next;
    }
    table
}

/// Evaluate the `81`-entry Four-Russians lookup table for 4 `B61Ext5` row weights `(e0, e1, e2, e3)`
/// using **80 `Ext5` additions/subtractions and ZERO multiplications**.
#[inline]
pub fn build_four_russians_lut(e0: [u64; 5], e1: [u64; 5], e2: [u64; 5], e3: [u64; 5]) -> [[u64; 5]; FOUR_RUSSIANS_LUT_SIZE] {
    let mut lut = [[0u64; 5]; FOUR_RUSSIANS_LUT_SIZE];
    // Stage 0 (t0 in {-1, 0, +1}): indices 0, 1, 2
    let zero = [0u64; 5];
    lut[0] = ext5_sub_limbs(zero, e0);
    lut[1] = zero;
    lut[2] = e0;

    // Stage 1 (t1 in {-1, 0, +1}): stride 3 -> indices 0..9
    for i in 0..3 {
        let mid = lut[i];
        lut[3 + i] = mid;
        lut[i] = ext5_sub_limbs(mid, e1);
        lut[6 + i] = ext5_add_limbs(mid, e1);
    }

    // Stage 2 (t2 in {-1, 0, +1}): stride 9 -> indices 0..27
    for i in 0..9 {
        let mid = lut[i];
        lut[9 + i] = mid;
        lut[i] = ext5_sub_limbs(mid, e2);
        lut[18 + i] = ext5_add_limbs(mid, e2);
    }

    // Stage 3 (t3 in {-1, 0, +1}): stride 27 -> indices 0..81
    for i in 0..27 {
        let mid = lut[i];
        lut[27 + i] = mid;
        lut[i] = ext5_sub_limbs(mid, e3);
        lut[54 + i] = ext5_add_limbs(mid, e3);
    }
    lut
}

/// SIMD-accelerated unreduced `u64` limb addition `acc[k][0..5] += lut[row_bytes[k]][0..5]`
/// over a column tile (`<= 7` strips between reductions guarantees `< 8 * P61 < 2^64`).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn accum_strip_avx2(acc: &mut [[u64; 5]], row_bytes: &[u8], lut: &[[u64; 5]; 81]) {
    use std::arch::x86_64::{_mm256_add_epi64, _mm256_loadu_si256, _mm256_storeu_si256};
    debug_assert_eq!(acc.len(), row_bytes.len());
    for (dst, &code) in acc.iter_mut().zip(row_bytes.iter()) {
        let src = lut.get_unchecked(code as usize);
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
        let src = lut.get_unchecked(code as usize);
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

/// Evaluate `g(k) = W~(r_2, k) = sum_{j=0}^{N-1} eq(r_2, j) * W[j, k]` for all `k in 0..K`
/// in **ONE streaming pass over `W` with ZERO field multiplications** (pure `3^4 = 81` LUT
/// lookup + SIMD `u64` limb additions + lazy `P61` reduction every 7 strips = 28 rows).
pub fn eval_w_mle_four_russians(w: &PackedFourRussiansTernary, eq_r2: &[B61Ext5]) -> Vec<B61Ext5> {
    assert!(eq_r2.len() >= w.rows, "eq(r_2) table len {} < rows {}", eq_r2.len(), w.rows);
    let cols = w.cols;
    let strips = w.strips;

    // Extract raw `[u64; 5]` row weights once (padded with zeros to `4 * strips`).
    let eq_raw: Vec<[u64; 5]> = (0..strips * 4)
        .map(|r| if r < w.rows { eq_r2[r].to_raw_u64s() } else { [0u64; 5] })
        .collect();

    #[cfg(target_arch = "x86_64")]
    let use_avx2 = std::is_x86_feature_detected!("avx2");

    let num_tiles = cols.div_ceil(COL_TILE);
    let tile_results: Vec<Vec<B61Ext5>> = par_map(num_tiles, |ti| {
        let k0 = ti * COL_TILE;
        let k1 = (k0 + COL_TILE).min(cols);
        let tw = k1 - k0;
        let mut acc = vec![[0u64; 5]; tw];
        let mut s = 0usize;
        while s < strips {
            let batch_end = (s + LAZY_STRIPS_PER_REDUCE).min(strips);
            for m in s..batch_end {
                let lut = build_four_russians_lut(
                    eq_raw[4 * m],
                    eq_raw[4 * m + 1],
                    eq_raw[4 * m + 2],
                    eq_raw[4 * m + 3],
                );
                let row_slice = &w.packed[m * cols + k0..m * cols + k1];
                #[cfg(target_arch = "x86_64")]
                {
                    if use_avx2 {
                        unsafe { accum_strip_avx2(&mut acc, row_slice, &lut) };
                    } else {
                        accum_strip_portable(&mut acc, row_slice, &lut);
                    }
                }
                #[cfg(target_arch = "aarch64")]
                {
                    unsafe { accum_strip_neon(&mut acc, row_slice, &lut) };
                }
                #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
                {
                    accum_strip_portable(&mut acc, row_slice, &lut);
                }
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
    for t in tile_results {
        out.extend(t);
    }
    out
}

/// Scalar reference `g(k) = sum_{j=0}^{N-1} eq(r_2, j) * W[j, k]` for bit-exact differential tests.
pub fn eval_w_mle_scalar_reference(w: &PackedFourRussiansTernary, eq_r2: &[B61Ext5]) -> Vec<B61Ext5> {
    let mut out = vec![B61Ext5::ZERO; w.cols];
    for r in 0..w.rows {
        let er = eq_r2[r];
        for k in 0..w.cols {
            match w.get_trit(r, k) {
                1 => out[k] = out[k] + er,
                -1 => out[k] = out[k] - er,
                _ => {}
            }
        }
    }
    out
}

/// Evaluate `W~(r_2, r_3) = sum_k g(k) * eq(r_3, k)` using Four-Russians (`0` muls in the `O(NK)` pass).
pub fn eval_w_mle_point(w: &PackedFourRussiansTernary, r2: &[B61Ext5], r3: &[B61Ext5]) -> B61Ext5 {
    let eq2 = eq_evals(r2);
    let g = eval_w_mle_four_russians(w, &eq2);
    let eq3 = eq_evals(r3);
    g.iter()
        .zip(eq3.iter())
        .fold(B61Ext5::ZERO, |acc, (&gk, &ek)| acc + gk * ek)
}

// =================================================================================================
// Thaler MatMul Sumcheck Over `Fp61` / `B61Ext5` (`log2 K` Inner Rounds)
// =================================================================================================

/// Commit to an `Fp61` matrix/vector slice (`t_tok x width`) using `TurboSHAKE256`.
pub fn commit_fp_matrix(tag: &[u8], rows: usize, cols: usize, data: &[Fp]) -> [u8; 32] {
    assert_eq!(data.len(), rows * cols);
    let mut inp = Vec::with_capacity(tag.len() + 16 + 8 * data.len());
    inp.extend_from_slice(tag);
    inp.extend_from_slice(&(rows as u64).to_le_bytes());
    inp.extend_from_slice(&(cols as u64).to_le_bytes());
    for &x in data {
        inp.extend_from_slice(&x.value().to_le_bytes());
    }
    let mut h = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut h);
    h
}

/// Succinct Thaler MatMul sumcheck proof for `Y = W * X` (`W in {-1, 0, +1}^{N x K}`,
/// `X in Fp61^{T x K}`, `Y in Fp61^{T x N}`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FourRussiansMatMulProof {
    pub t_tok: usize,
    pub rows: usize,
    pub cols: usize,
    pub weight_commit: WeightCommitment,
    pub x_commit: [u8; 32],
    pub y_commit: [u8; 32],
    /// Initial claimed evaluation `Y~(r_1, r_2)`.
    pub initial_claim: B61Ext5,
    /// `log2(K_pad)` round polynomials, compressed as `(q_i(0), q_i(2))` (`80 B/round`; `q_i(1) = claim_i - q_i(0)`).
    pub round_polys: Vec<(B61Ext5, B61Ext5)>,
    /// Final claimed MLE evaluation `X~(r_1, r_3)`.
    pub eval_x: B61Ext5,
    /// Final claimed MLE evaluation `W~(r_2, r_3)`.
    pub eval_w: B61Ext5,
}

impl FourRussiansMatMulProof {
    /// Serialized proof size in bytes (`3 * 32 + 40 + 80 * rounds + 80`).
    pub fn proof_bytes(&self) -> usize {
        3 * 32 + 40 + 80 * self.round_polys.len() + 80
    }
}

/// Evaluate quadratic polynomial `q(t)` at `t = r` given `(q(0), q(1), q(2))`:
/// `q(r) = q(0) * (r - 1)(r - 2)/2 - q(1) * r(r - 2) + q(2) * r(r - 1)/2`.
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

/// Compute `log2(n.next_power_of_two())` (returns `0` for `n <= 1`).
#[inline]
fn log2_ceil(n: usize) -> usize {
    if n <= 1 {
        0
    } else {
        n.next_power_of_two().trailing_zeros() as usize
    }
}

/// Evaluate `f(k) = X~(r_1, k) = sum_{t=0}^{T-1} eq(r_1, t) * X[t, k]` padded to `k_pad = K.next_power_of_two()`.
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

/// Evaluate `Y~(r_1, r_2) = sum_{t, j} eq(r_1, t) * eq(r_2, j) * Y[t, j]`.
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

/// Prove `Y = W * X` over `Fp61` using zero-multiplication Method-of-Four-Russians `W~(r_2, k)`
/// + `log2(K)` inner Thaler sumcheck rounds over `B61Ext5`.
pub fn prove_matmul_sumcheck(
    transcript: &mut FourRussiansTranscript,
    w: &PackedFourRussiansTernary,
    weight_commit: WeightCommitment,
    x: &[Fp],
    y: &[Fp],
    t_tok: usize,
) -> Result<FourRussiansMatMulProof, SumcheckVerifyError> {
    if t_tok == 0 || x.len() != t_tok * w.cols || y.len() != t_tok * w.rows {
        return Err(SumcheckVerifyError::InvalidShape(format!(
            "prove_matmul_sumcheck shape mismatch: T={t_tok}, W={}x{}, X={}, Y={}",
            w.rows,
            w.cols,
            x.len(),
            y.len()
        )));
    }
    if weight_commit.rows != w.rows || weight_commit.cols != w.cols {
        return Err(SumcheckVerifyError::WeightCommitmentMismatch);
    }
    let x_commit = commit_fp_matrix(b"dww/4r-x/v1", t_tok, w.cols, x);
    let y_commit = commit_fp_matrix(b"dww/4r-y/v1", t_tok, w.rows, y);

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

    // Step 1: Bind X in L2/L1 SRAM -> f(k) = X~(r_1, k).
    let mut f = bind_x_rows(x, t_tok, w.cols, &r1);

    // Step 2: Bind W in ONE streaming pass with ZERO multiplications -> g(k) = W~(r_2, k).
    let eq2 = eq_evals(&r2);
    let g_unpadded = eval_w_mle_four_russians(w, &eq2);
    let k_pad = w.cols.next_power_of_two();
    let mut g = Vec::with_capacity(k_pad);
    g.extend_from_slice(&g_unpadded);
    g.resize(k_pad, B61Ext5::ZERO);

    let initial_claim = eval_y_mle(y, t_tok, w.rows, &r1, &r2);
    transcript.absorb_ext5(b"init_claim", initial_claim);

    // Step 3: log2(K) inner product-sumcheck rounds over f(k) * g(k).
    let mut round_polys = Vec::with_capacity(log_k);
    let mut cur_len = k_pad;
    for _round in 0..log_k {
        let half = cur_len / 2;
        let mut q0 = B61Ext5::ZERO;
        let mut q2 = B61Ext5::ZERO;
        for b in 0..half {
            let f0 = f[2 * b];
            let f1 = f[2 * b + 1];
            let g0 = g[2 * b];
            let g1 = g[2 * b + 1];
            q0 = q0 + f0 * g0;
            // f(2) = 2*f1 - f0, g(2) = 2*g1 - g0
            let f2 = f1 + f1 - f0;
            let g2 = g1 + g1 - g0;
            q2 = q2 + f2 * g2;
        }
        transcript.absorb_ext5(b"q0", q0);
        transcript.absorb_ext5(b"q2", q2);
        let r_i = transcript.challenge_ext5(b"r3_i");
        round_polys.push((q0, q2));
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

    Ok(FourRussiansMatMulProof {
        t_tok,
        rows: w.rows,
        cols: w.cols,
        weight_commit,
        x_commit,
        y_commit,
        initial_claim,
        round_polys,
        eval_x,
        eval_w,
    })
}

/// Verify a [`FourRussiansMatMulProof`] against the committed ternary weight matrix `w`,
/// input activations `x`, and claimed outputs `y`.
///
/// Checks:
/// 1. Weight commitment (`w.commitment()`), activation commitment, and output commitment;
/// 2. Initial claim `Y~(r_1, r_2)`;
/// 3. All `log2(K)` sumcheck round consistency checks `q_i(0) + q_i(1) == claim_i` and
///    folding `claim_{i+1} = q_i(r_{3,i})`;
/// 4. Final product relation `claim_{log K} == eval_x * eval_w`;
/// 5. Exact multilinear openings `eval_x == X~(r_1, r_3)` and `eval_w == W~(r_2, r_3)`.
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
    let x_commit = commit_fp_matrix(b"dww/4r-x/v1", proof.t_tok, w.cols, x);
    if proof.x_commit != x_commit {
        return Err(SumcheckVerifyError::ActivationCommitmentMismatch);
    }
    let y_commit = commit_fp_matrix(b"dww/4r-y/v1", proof.t_tok, w.rows, y);
    if proof.y_commit != y_commit {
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

    let expected_init = eval_y_mle(y, proof.t_tok, proof.rows, &r1, &r2);
    if proof.initial_claim != expected_init {
        return Err(SumcheckVerifyError::InitialClaimMismatch);
    }
    transcript.absorb_ext5(b"init_claim", proof.initial_claim);

    let mut claim = proof.initial_claim;
    let mut r3 = Vec::with_capacity(log_k);
    for (round, &(q0, q2)) in proof.round_polys.iter().enumerate() {
        let q1 = claim - q0;
        if q0 + q1 != claim {
            return Err(SumcheckVerifyError::RoundSumMismatch { round });
        }
        transcript.absorb_ext5(b"q0", q0);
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

    // Verify `eval_x == X~(r_1, r_3)` and `eval_w == W~(r_2, r_3)`.
    // Note: in `prove_matmul_sumcheck`, round 0 folds index LSB (`2*b` vs `2*b+1`), so `r3` is in LSB-first order!
    let eq3 = eq_evals(&r3);
    let fx = bind_x_rows(x, proof.t_tok, proof.cols, &r1);
    let expected_x = fx
        .iter()
        .zip(eq3.iter())
        .fold(B61Ext5::ZERO, |acc, (&fk, &ek)| acc + fk * ek);
    if proof.eval_x != expected_x {
        return Err(SumcheckVerifyError::ActivationOpeningMismatch);
    }

    let expected_w = eval_w_mle_point(w, &r2, &r3);
    if proof.eval_w != expected_w {
        return Err(SumcheckVerifyError::WeightOpeningMismatch);
    }

    Ok(())
}

// =================================================================================================
// 1-Uniform VRF (`TurboSHAKE256`) Integer Inverse-CDF Token-Sampling Verification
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
/// VRF call (zero per-vocab PRFs, replacing `248,320` Gumbel PRFs!).
///
/// Rejection threshold is `u128::MAX - (u128::MAX % total_mass)` (reject rate `< 2^-64` for
/// `total_mass < 2^64`, so 1 single Keccak-p[1600, 12] permutation succeeds with probability `> 1 - 2^-64`).
pub fn derive_vrf_uniform_u64(
    client_nonce: &[u8; 32],
    server_nonce: &[u8; 32],
    transcript_root: &[u8; 32],
    step_index: u64,
    total_mass: u64,
) -> Result<u64, SumcheckVerifyError> {
    if total_mass == 0 {
        return Err(SumcheckVerifyError::VrfTotalMassMismatch);
    }
    let m = total_mass as u128;
    let limit = u128::MAX - ((u128::MAX % m + 1) % m);
    let mut inp = [0u8; 132];
    inp[..20].copy_from_slice(b"dww/vrf-inv-cdf/v1\0\0");
    inp[20..52].copy_from_slice(client_nonce);
    inp[52..84].copy_from_slice(server_nonce);
    inp[84..116].copy_from_slice(transcript_root);
    inp[116..124].copy_from_slice(&step_index.to_le_bytes());

    let mut ctr = 0u64;
    loop {
        inp[124..132].copy_from_slice(&ctr.to_le_bytes());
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

/// `TurboSHAKE256` Merkle Sum Tree committing non-negative integer probabilities `p_0..p_{V-1}`
/// and proving exact prefix sums `C_lo = sum_{v < y_t} p_v` and `C_hi = sum_{v <= y_t} p_v`
/// in `O(log V)` (`18 * 40 B = 720 B` for `V = 248,320`).
#[derive(Clone, Debug)]
pub struct ProbMerkleSumTree {
    pub vocab_size: usize,
    pub padded_size: usize,
    pub depth: usize,
    /// Heap-like levels: `levels[0]` = padded leaves, `levels[depth]` = `[root]`.
    levels: Vec<Vec<SumNode>>,
}

impl ProbMerkleSumTree {
    /// Build a Merkle Sum Tree over integer probabilities `probs[0..V]` (`sum < 2^63`).
    pub fn build(probs: &[u64]) -> Result<Self, SumcheckVerifyError> {
        if probs.is_empty() {
            return Err(SumcheckVerifyError::InvalidShape("empty probability vector".into()));
        }
        let vocab_size = probs.len();
        let padded_size = vocab_size.next_power_of_two();
        let depth = padded_size.trailing_zeros() as usize;

        // Parallel leaf hashing over chunks.
        const LEAF_CHUNK: usize = 4096;
        let num_chunks = padded_size.div_ceil(LEAF_CHUNK);
        let leaf_chunks: Vec<Vec<SumNode>> = par_map(num_chunks, |ci| {
            let start = ci * LEAF_CHUNK;
            let end = (start + LEAF_CHUNK).min(padded_size);
            (start..end)
                .map(|i| {
                    let p = if i < vocab_size { probs[i] } else { 0 };
                    SumNode { sum: p, hash: hash_prob_leaf(i, p) }
                })
                .collect()
        });
        let mut cur: Vec<SumNode> = Vec::with_capacity(padded_size);
        for ch in leaf_chunks {
            cur.extend(ch);
        }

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

    /// Find the unique token `y_t` with `sum_{v < y_t} p_v <= u_t < sum_{v <= y_t} p_v` in `O(log V)`
    /// by descending the Merkle Sum Tree!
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

    /// Extract the `depth`-element Merkle Sum Path for token `y_t`.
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

/// Succinct 1-Uniform VRF (`TurboSHAKE256`) Integer Inverse-CDF Token-Sampling Proof (`~850 B` for `V = 248,320`).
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
    /// The single derived uniform integer `u_t in [0, total_mass)`.
    pub u_t: u64,
    /// Selected token index `y_t in 0..vocab_size`.
    pub token_id: usize,
    /// Non-zero integer probability mass `p_{y_t} > 0`.
    pub token_prob: u64,
    /// Exact prefix sum `sum_{v < y_t} p_v`.
    pub c_lo: u64,
    /// Exact inclusive prefix sum `sum_{v <= y_t} p_v = c_lo + token_prob`.
    pub c_hi: u64,
    /// Sibling `(sum, hash)` nodes from leaf level `0` to `depth - 1`.
    pub merkle_siblings: Vec<(u64, [u8; 32])>,
}

impl VrfInverseCdfProof {
    /// Serialized proof size in bytes.
    pub fn proof_bytes(&self) -> usize {
        4 * 32 + 5 * 8 + 40 * self.merkle_siblings.len()
    }
}

/// Produce a 1-uniform VRF (`TurboSHAKE256`) integer inverse-CDF sampling proof over `tree`.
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
    let total_mass = tree.total_mass();
    let u_t = derive_vrf_uniform_u64(&client_nonce, &server_nonce, &transcript_root, step_index, total_mass)?;
    let (token_id, c_lo, c_hi) = tree.sample_by_tree(u_t)?;
    let (token_prob, merkle_siblings) = tree.open_path(token_id)?;
    debug_assert_eq!(c_hi - c_lo, token_prob);
    Ok(VrfInverseCdfProof {
        vocab_size: tree.vocab_size,
        step_index,
        client_nonce,
        server_commit,
        server_nonce,
        transcript_root,
        prob_root: tree.root(),
        total_mass,
        u_t,
        token_id,
        token_prob,
        c_lo,
        c_hi,
        merkle_siblings,
    })
}

/// Verify a [`VrfInverseCdfProof`] in `O(log V)` time (`< 20 us` for `V = 248,320`, `1` single `TurboSHAKE256`
/// VRF call, `0` per-vocab PRFs!).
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
    if proof.server_commit != expected_server_commit || !expected_server_commit.verify_opening(&proof.server_nonce) {
        return Err(SumcheckVerifyError::VrfServerCommitMismatch);
    }
    if proof.total_mass != expected_total_mass || proof.total_mass == 0 || proof.total_mass >= (1u64 << 63) {
        return Err(SumcheckVerifyError::VrfTotalMassMismatch);
    }
    if proof.prob_root != expected_prob_root {
        return Err(SumcheckVerifyError::VrfMerkleRootMismatch);
    }
    if proof.token_prob == 0 {
        return Err(SumcheckVerifyError::VrfZeroProbabilityToken);
    }
    let expected_depth = proof.vocab_size.next_power_of_two().trailing_zeros() as usize;
    if proof.merkle_siblings.len() != expected_depth {
        return Err(SumcheckVerifyError::VrfPathLengthMismatch);
    }

    // Re-derive the single VRF uniform draw (1 TurboSHAKE256 call, 0 per-vocab PRFs).
    let u_t = derive_vrf_uniform_u64(
        &proof.client_nonce,
        &proof.server_nonce,
        &proof.transcript_root,
        proof.step_index,
        proof.total_mass,
    )?;
    if proof.u_t != u_t {
        return Err(SumcheckVerifyError::VrfUniformMismatch);
    }

    // Walk the Merkle Sum Tree path from leaf `token_id` to root, simultaneously recomputing
    // exact prefix sum `c_lo = sum_{v < y_t} p_v`, tail sum `c_tail = sum_{v > y_t} p_v`, total sum, and root hash.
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

/// Prove a window of ternary linear projections stapled to a final 1-uniform VRF inverse-CDF sample
/// under ONE unified `TurboSHAKE256` transcript (`transcript_root` binds all prior layers into `u_t`).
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

/// Verify a [`StapledWindowProof`]: checks every chained Four-Russians MatMul sumcheck and the
/// transcript-bound 1-uniform VRF integer inverse-CDF sampling proof.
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
    for (p, layer) in proof.projections.iter().zip(layers.iter()) {
        verify_matmul_sumcheck(&mut tr, p, layer.weight, layer.weight_commit, layer.x, layer.y)?;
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
    fn four_russians_lut_and_simd_streaming_matches_scalar_reference() {
        // Non-power-of-2 dimensions exercising partial strips (rows % 4 != 0) and partial column tiles.
        let (rows, cols) = (259, 643);
        let trits = synth_trits(rows, cols, 11);
        let w = PackedFourRussiansTernary::from_trits(rows, cols, &trits).unwrap();

        let mut tr = FourRussiansTranscript::new(b"test-parity");
        let r2 = tr.challenge_vec(b"r2", log2_ceil(rows));
        let eq2 = eq_evals(&r2);

        let fast = eval_w_mle_four_russians(&w, &eq2);
        let reference = eval_w_mle_scalar_reference(&w, &eq2);
        assert_eq!(fast, reference, "Four-Russians SIMD MLE must match scalar reference bit-for-bit");

        // Also cross-check portable accumulator against the active SIMD kernel on a single strip.
        let lut = build_four_russians_lut(eq2[0].to_raw_u64s(), eq2[1].to_raw_u64s(), eq2[2].to_raw_u64s(), eq2[3].to_raw_u64s());
        let mut acc_p = vec![[0u64; 5]; cols];
        accum_strip_portable(&mut acc_p, &w.packed[..cols], &lut);
        for k in 0..cols {
            let expected = lut[w.packed[k] as usize];
            assert_eq!(acc_p[k], expected);
        }
    }

    #[test]
    fn ptq1_0_block_loader_matches_dense_trit_packing() {
        let (rows, cols) = (17, 256); // 2 PTQ1_0 blocks per row
        let blocks_per_row = cols / PTQ1_0_BLOCK_ELEMS;
        let mut raw = vec![0u8; rows * blocks_per_row * PTQ1_0_BLOCK_BYTES];
        let mut s = 0x1234_5678_9abc_def0u64;
        for b in raw.iter_mut() {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
            *b = (s >> 40) as u8;
        }
        let w_ptq = PackedFourRussiansTernary::from_ptq1_0_blocks(rows, cols, &raw).unwrap();
        // Reference decode via decode_ptq1_trit_block
        let mut dense = vec![0i8; rows * cols];
        let mut buf = [0i8; PTQ1_0_BLOCK_ELEMS];
        for r in 0..rows {
            for b in 0..blocks_per_row {
                let off = (r * blocks_per_row + b) * PTQ1_0_BLOCK_BYTES;
                decode_ptq1_trit_block(&raw[off..off + 26], &mut buf);
                dense[r * cols + b * PTQ1_0_BLOCK_ELEMS..r * cols + (b + 1) * PTQ1_0_BLOCK_ELEMS]
                    .copy_from_slice(&buf);
            }
        }
        let w_dense = PackedFourRussiansTernary::from_trits(rows, cols, &dense).unwrap();
        assert_eq!(w_ptq.packed, w_dense.packed);
        assert_eq!(w_ptq.commitment(), w_dense.commitment());
    }

    #[test]
    fn matmul_sumcheck_roundtrip_and_1trit_and_activation_tamper_refusal() {
        let (rows, cols, t_tok) = (131, 257, 3);
        let trits = synth_trits(rows, cols, 99);
        let w = PackedFourRussiansTernary::from_trits(rows, cols, &trits).unwrap();
        let w_commit = w.commitment();
        let x_i64 = synth_activations(t_tok * cols, 123);
        let y_i64 = w.cleartext_gemm_i64(&x_i64, t_tok);
        let x_fp: Vec<Fp> = x_i64.iter().map(|&v| fp_from_i64(v)).collect();
        let y_fp: Vec<Fp> = y_i64.iter().map(|&v| fp_from_i64(v)).collect();

        // 1. Honest prove + verify passes.
        let mut pt = FourRussiansTranscript::new(b"matmul-test");
        let proof = prove_matmul_sumcheck(&mut pt, &w, w_commit, &x_fp, &y_fp, t_tok).unwrap();
        let mut vt = FourRussiansTranscript::new(b"matmul-test");
        verify_matmul_sumcheck(&mut vt, &proof, &w, w_commit, &x_fp, &y_fp).unwrap();

        // 2. 1-trit weight tamper: flip ONE single trit in `W` -> refused!
        let mut w_bad = w.clone();
        let orig = w_bad.get_trit(73, 191);
        w_bad.set_trit(73, 191, if orig == 1 { -1 } else { orig + 1 });
        // (a) Against original weight commitment -> WeightCommitmentMismatch.
        let mut vt2 = FourRussiansTranscript::new(b"matmul-test");
        assert_eq!(
            verify_matmul_sumcheck(&mut vt2, &proof, &w_bad, w_commit, &x_fp, &y_fp),
            Err(SumcheckVerifyError::WeightCommitmentMismatch)
        );
        // (b) Even if adversary updates commitment to `w_bad` but tries to prove the old `y_fp` -> fails!
        let bad_commit = w_bad.commitment();
        let mut pt_bad = FourRussiansTranscript::new(b"matmul-test");
        let bad_proof = prove_matmul_sumcheck(&mut pt_bad, &w_bad, bad_commit, &x_fp, &y_fp, t_tok).unwrap();
        let mut vt3 = FourRussiansTranscript::new(b"matmul-test");
        assert!(
            matches!(
                verify_matmul_sumcheck(&mut vt3, &bad_proof, &w_bad, bad_commit, &x_fp, &y_fp),
                Err(SumcheckVerifyError::FinalEvaluationMismatch | SumcheckVerifyError::RoundSumMismatch { .. })
            ),
            "1-trit weight tamper with wrong Y must be rejected"
        );

        // 3. 1-entry activation tamper -> refused!
        let mut x_bad = x_fp.clone();
        x_bad[cols + 42] = Fp::new(add_p61(x_bad[cols + 42].value(), 1));
        let mut vt4 = FourRussiansTranscript::new(b"matmul-test");
        assert_eq!(
            verify_matmul_sumcheck(&mut vt4, &proof, &w, w_commit, &x_bad, &y_fp),
            Err(SumcheckVerifyError::ActivationCommitmentMismatch)
        );
        let mut pt_xbad = FourRussiansTranscript::new(b"matmul-test");
        let proof_xbad = prove_matmul_sumcheck(&mut pt_xbad, &w, w_commit, &x_bad, &y_fp, t_tok).unwrap();
        let mut vt5 = FourRussiansTranscript::new(b"matmul-test");
        assert!(
            matches!(
                verify_matmul_sumcheck(&mut vt5, &proof_xbad, &w, w_commit, &x_bad, &y_fp),
                Err(SumcheckVerifyError::FinalEvaluationMismatch)
            ),
            "1-entry activation tamper with stale Y must be rejected"
        );

        // 4. 1-entry output tamper -> refused!
        let mut y_bad = y_fp.clone();
        y_bad[rows + 17] = Fp::new(add_p61(y_bad[rows + 17].value(), 1));
        let mut pt_ybad = FourRussiansTranscript::new(b"matmul-test");
        let proof_ybad = prove_matmul_sumcheck(&mut pt_ybad, &w, w_commit, &x_fp, &y_bad, t_tok).unwrap();
        let mut vt6 = FourRussiansTranscript::new(b"matmul-test");
        assert!(
            matches!(
                verify_matmul_sumcheck(&mut vt6, &proof_ybad, &w, w_commit, &x_fp, &y_bad),
                Err(SumcheckVerifyError::FinalEvaluationMismatch)
            ),
            "1-entry output tamper must be rejected"
        );
    }

    #[test]
    fn vrf_inverse_cdf_248320_vocab_and_reroll_refusal() {
        // Exact Bonsai-27B vocabulary size `V = 248,320` with sparse + dense non-negative integer probabilities.
        let vocab = 248_320usize;
        let mut probs = vec![1u64; vocab];
        // Realistic peaked mass on top-32 tokens plus long tail.
        for i in 0..32 {
            probs[i * 7717 % vocab] = 1_000_000 / (i as u64 + 1);
        }
        probs[0] = 0; // Include zero-probability tokens to verify they are never selected.

        let t_build = Instant::now();
        let tree = ProbMerkleSumTree::build(&probs).unwrap();
        let build_ms = t_build.elapsed().as_secs_f64() * 1e3;

        let client_nonce = [0xAAu8; 32];
        let server_nonce = [0x55u8; 32];
        let server_commit = VrfServerCommitment::commit(&server_nonce);
        let transcript_root = [0x33u8; 32];
        let step_index = 42u64;

        let t_prove = Instant::now();
        let proof = prove_vrf_inverse_cdf(&tree, client_nonce, server_commit, server_nonce, transcript_root, step_index).unwrap();
        let prove_us = t_prove.elapsed().as_secs_f64() * 1e6;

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

        // Cross-check exact integer prefix sums against naive linear scan.
        let naive_lo: u64 = probs[..proof.token_id].iter().sum();
        let naive_hi = naive_lo + probs[proof.token_id];
        assert_eq!(proof.c_lo, naive_lo);
        assert_eq!(proof.c_hi, naive_hi);
        assert!(naive_lo <= proof.u_t && proof.u_t < naive_hi);
        eprintln!(
            "1-uniform VRF inverse-CDF (V = {vocab}, 1 TurboSHAKE256 PRF vs 248,320 Gumbel PRFs): \
             tree_build = {build_ms:.2} ms, prove = {prove_us:.1} us, verify = {ver_us:.1} us, \
             proof_bytes = {} B, token_id = {}, c_lo = {}, u_t = {}, c_hi = {}",
            proof.proof_bytes(),
            proof.token_id,
            proof.c_lo,
            proof.u_t,
            proof.c_hi,
        );

        // Negative 1: Server tries to reroll `server_nonce` to fish for a different token -> refused!
        let mut rerolled_nonce = server_nonce;
        rerolled_nonce[0] ^= 1;
        let rerolled_commit = VrfServerCommitment::commit(&rerolled_nonce);
        let rerolled_proof =
            prove_vrf_inverse_cdf(&tree, client_nonce, rerolled_commit, rerolled_nonce, transcript_root, step_index).unwrap();
        assert_eq!(
            verify_vrf_inverse_cdf(
                &rerolled_proof,
                client_nonce,
                server_commit, // Original pre-committed server_commit!
                transcript_root,
                tree.root(),
                tree.total_mass(),
                step_index,
            ),
            Err(SumcheckVerifyError::VrfServerCommitMismatch)
        );

        // Negative 2: Adversary picks adjacent token `token_id + 1` with valid Merkle opening -> CDF bound refused!
        let alt_tok = (proof.token_id + 1) % vocab;
        let (alt_p, alt_sibs) = tree.open_path(alt_tok).unwrap();
        let alt_lo: u64 = probs[..alt_tok].iter().sum();
        let mut swapped = proof.clone();
        swapped.token_id = alt_tok;
        swapped.token_prob = alt_p;
        swapped.c_lo = alt_lo;
        swapped.c_hi = alt_lo + alt_p;
        swapped.merkle_siblings = alt_sibs;
        assert!(matches!(
            verify_vrf_inverse_cdf(
                &swapped,
                client_nonce,
                server_commit,
                transcript_root,
                tree.root(),
                tree.total_mass(),
                step_index,
            ),
            Err(SumcheckVerifyError::VrfCdfBoundViolation { .. })
        ));

        // Negative 3: Adversary tampers with a sibling prefix sum -> Merkle root mismatch!
        let mut forged_sib = proof.clone();
        forged_sib.merkle_siblings[0].0 += 1;
        assert_eq!(
            verify_vrf_inverse_cdf(
                &forged_sib,
                client_nonce,
                server_commit,
                transcript_root,
                tree.root(),
                tree.total_mass(),
                step_index,
            ),
            Err(SumcheckVerifyError::VrfMerkleRootMismatch)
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

        let proof = prove_stapled_window(b"bonsai-window", &layers, &tree, client_nonce, server_commit, server_nonce, 9).unwrap();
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

        // Changing step_index breaks VRF verification.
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

    /// Microbenchmark comparing Method-of-Four-Russians (`3^4 = 81` LUT, `0` muls) MatMul sumcheck
    /// proving time against cleartext packed ternary GEMV on Bonsai-2B (`2048 x 2048`, `6144 x 2048`)
    /// and Bonsai-27B (`5120 x 5120`, `17408 x 5120`) projections.
    #[test]
    fn microbench_four_russians_sumcheck_vs_cleartext_ternary_gemv() {
        let shapes = [
            ("Bonsai-2B attn (2048 x 2048)", 2048usize, 2048usize),
            ("Bonsai-2B MLP  (6144 x 2048)", 6144usize, 2048usize),
            ("Bonsai-27B attn (5120 x 5120)", 5120usize, 5120usize),
            ("Bonsai-27B MLP  (17408 x 5120)", 17408usize, 5120usize),
        ];
        eprintln!("=== Four-Russians 3^4=81 Ternary Sumcheck vs Cleartext GEMV (backend: {}) ===", four_russians_simd_backend());
        for (name, rows, cols) in shapes {
            let trits = synth_trits(rows, cols, (rows as u64) ^ ((cols as u64) << 16));
            let w = PackedFourRussiansTernary::from_trits(rows, cols, &trits).unwrap();
            let w_commit = w.commitment();
            let x_i64 = synth_activations(cols, 777);
            let x_fp: Vec<Fp> = x_i64.iter().map(|&v| fp_from_i64(v)).collect();

            // Warmup + measure cleartext ternary GEMV
            let y_i64 = w.cleartext_gemv_i64(&x_i64);
            let iters = if rows * cols <= 16_000_000 { 5 } else { 3 };
            let t0 = Instant::now();
            for _ in 0..iters {
                let y = w.cleartext_gemv_i64(&x_i64);
                std::hint::black_box(y[0]);
            }
            let gemv_ms = t0.elapsed().as_secs_f64() * 1e3 / iters as f64;

            let y_fp: Vec<Fp> = y_i64.iter().map(|&v| fp_from_i64(v)).collect();
            // Warmup + measure Four-Russians sumcheck prover
            let mut tr_w = FourRussiansTranscript::new(b"bench");
            let proof = prove_matmul_sumcheck(&mut tr_w, &w, w_commit, &x_fp, &y_fp, 1).unwrap();
            let t1 = Instant::now();
            for _ in 0..iters {
                let mut tr = FourRussiansTranscript::new(b"bench");
                let p = prove_matmul_sumcheck(&mut tr, &w, w_commit, &x_fp, &y_fp, 1).unwrap();
                std::hint::black_box(p.eval_w);
            }
            let prove_ms = t1.elapsed().as_secs_f64() * 1e3 / iters as f64;

            // Verify soundness once on the produced proof.
            let mut tr_v = FourRussiansTranscript::new(b"bench");
            verify_matmul_sumcheck(&mut tr_v, &proof, &w, w_commit, &x_fp, &y_fp).unwrap();

            let ratio = prove_ms / gemv_ms.max(1e-6);
            eprintln!(
                "  {name:<32} | cleartext GEMV = {:>6.2} ms | 4R sumcheck prove = {:>6.2} ms | ratio = {:>4.2}x | proof = {} B",
                gemv_ms,
                prove_ms,
                ratio,
                proof.proof_bytes(),
            );
        }
    }
}

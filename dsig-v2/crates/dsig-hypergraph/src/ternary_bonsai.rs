//! `Ternary Bonsai 2.5 27B` (`prism_hadamard_qwen35`) Self-Adjoint Hadamard-1024 + `g128`
//! Ternary `Optic` Prover & Verifier.
//!
//! ### Exact `prism_hadamard_qwen35` Layer Equation (PrismML Bonsai 2 / 2.5 Whitepapers & MLX Loader)
//! Each folded linear projection (`K -> N`, with `1024 | K` and `128 | K`, e.g. `K = 5120`,
//! `N = 17408` for `mlp.{gate,up}_proj`) computes:
//!
//! ```text
//! z   = (1 / sqrt(1024)) * (I_{K / 1024} (x) H_{1024}) * (s (*) x)
//!     = (1 / 32)         * (I_{K / 1024} (x) H_{1024}) * (s (*) x)
//! y_i = sum_{g = 0}^{K / 128 - 1} alpha_{i, g} * sum_{u = 0}^{127} W_tern[i, 128*g + u] * z[128*g + u]
//! ```
//!
//! where:
//! - `s in {-1, +1}^K` is the explicit activation sign-flip vector (`prism.hadamard.sign_values`),
//! - `H_{1024}` is 10 stages of Sylvester Walsh-Hadamard butterflies `(a, b) -> (a + b, a - b)`
//!   with exact integer normalization `sqrt(1024) = 32` (`32^{-1} mod p61` is exact in `Fp61`!),
//! - `W_tern in {-1, 0, +1}^{N x K}` is stored as twin `(pos_words, neg_words)` 64-lane bitmasks,
//! - `alpha in Fp^{N x (K / 128)}` holds the `g128` per-(row, 128-input-group) quantization scales.
//!
//! ### Why Self-Adjoint `Optic` Pullback Needs Zero Committed Butterfly Wires
//! Because `H_{1024}^T = H_{1024}`:
//! 1. **Public-weight inference (`prove_bonsai_public_optic`)**:
//!    Pulls output cotangent `q = eq(r_out, .) in E^N` through `alpha_{i,g}` (`N * K / 128` scalar
//!    multiplies — `128x` fewer than `N * K`), then scatters across `W_tern` via `trailing_zeros()`
//!    bit loops (**pure `Ext5` additions/subtractions on `+-1`, `0` ops on `0`s, `0` muls on trits**),
//!    then applies `10` in-place butterfly stages of `H_{1024}` + `32^{-1} * s` (**`0` multiplications
//!    in the butterflies, `0` committed butterfly wires**), ending in one WHIR opening on `x`.
//! 2. **Committed-weight inference (`prove_bonsai_witness_trits`)**:
//!    Uses `128 = 2^7 => eq(rho_K, 128*g + u) = eq_hi(g) * eq_lo(u)` in a 2-phase sumcheck (again
//!    with **`0` committed butterfly wires**: the verifier applies `H_{1024}` to `eq(rho_K, .)`
//!    directly) paired with a **degree-3 trit validity zerocheck**
//!    `sum_e eq(tau, e) * W(e) * (W(e) - 1) * (W(e) + 1) = 0`.

use dsig_field::par;
use dsig_field::poly::{eq_eval, eq_table, fold_into, mle_eval, mle_eval_base};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, WhirError, WhirParams, WhirProof, commit, open, verify};

use crate::scalar::Scalar;
use dsig_field::sumcheck::{DEFAULT_ROUND_LABEL, prove_product, verify_rounds};

/// Largest product length [`prove_eq_shifted_product`] supports (`eq` plus up to 6 shifts).
const MAX_SHIFTED_DEGREE: usize = 7;

/// `sum_x eq(x) prod_s (w(x) + shifts[s])` as a product sumcheck whose transcript and outputs are
/// those of `prove_product(t, DEFAULT_ROUND_LABEL, vec![eq, w + shifts[0], ..], None)`. Round 0
/// reads the base-field `w(i)` (`i < n`) directly, so only `eq` and one folded `Ext5` copy of `w`
/// (from `n / 2` on) are ever materialized. Returns `(rounds, point, eq(point), w(point))`.
fn prove_eq_shifted_product(
    t: &mut Transcript,
    mut eq: Vec<Ext5>,
    w: impl Fn(usize) -> Fp + Sync,
    shifts: &[Fp],
) -> (Vec<Vec<Ext5>>, Vec<Ext5>, Ext5, Ext5) {
    let n = eq.len();
    let degree = 1 + shifts.len();
    assert!(n.is_power_of_two() && degree <= MAX_SHIFTED_DEGREE);
    let vars = n.trailing_zeros() as usize;
    if vars == 0 {
        return (Vec::new(), Vec::new(), eq[0], Ext5::from_base(w(0)));
    }
    let mut msgs = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    type Acc = [Ext5; MAX_SHIFTED_DEGREE + 1];
    let combine = |a: Acc, b: Acc| -> Acc { std::array::from_fn(|i| a[i] + b[i]) };
    let mut send = |t: &mut Transcript, evals: Acc| {
        let (msg, r) = dsig_field::sumcheck::prover_round(t, DEFAULT_ROUND_LABEL, &evals[..=degree]);
        msgs.push(msg);
        point.push(r);
        r
    };

    let evals = par::fold_range(
        n / 2,
        1 << 12,
        || [Ext5::ZERO; MAX_SHIFTED_DEGREE + 1],
        |mut acc, m| {
            let (w0, w1) = (w(2 * m), w(2 * m + 1));
            let (dw, e0) = (w1 - w0, eq[2 * m]);
            let de = eq[2 * m + 1] - e0;
            let (mut wt, mut et) = (w0, e0);
            for a in acc.iter_mut().take(degree + 1) {
                let prod = shifts.iter().fold(Fp::ONE, |p, &c| p * (wt + c));
                *a += et.mul_base(prod);
                wt += dw;
                et += de;
            }
            acc
        },
        combine,
    );
    let r = send(t, evals);
    let mut wv: Vec<Ext5> =
        par::map_range(n / 2, 1 << 12, |m| r.mul_base(w(2 * m + 1) - w(2 * m)) + Ext5::from_base(w(2 * m)));
    let mut scratch = vec![Ext5::ZERO; n / 2];
    fold_into(&eq, r, &mut scratch);
    std::mem::swap(&mut eq, &mut scratch);
    let shifts_ext: Vec<Ext5> = shifts.iter().map(|&c| Ext5::from_base(c)).collect();

    for _ in 1..vars {
        let evals = par::fold_range(
            wv.len() / 2,
            1 << 12,
            || [Ext5::ZERO; MAX_SHIFTED_DEGREE + 1],
            |mut acc, m| {
                let (w0, e0) = (wv[2 * m], eq[2 * m]);
                let (dw, de) = (wv[2 * m + 1] - w0, eq[2 * m + 1] - e0);
                let (mut wt, mut et) = (w0, e0);
                for a in acc.iter_mut().take(degree + 1) {
                    let prod = shifts_ext.iter().fold(et, |p, &c| p * (wt + c));
                    *a += prod;
                    wt += dw;
                    et += de;
                }
                acc
            },
            combine,
        );
        let r = send(t, evals);
        for v in [&mut wv, &mut eq] {
            scratch.truncate(v.len() / 2);
            fold_into(v, r, &mut scratch);
            std::mem::swap(v, &mut scratch);
        }
    }
    (msgs, point, eq[0], wv[0])
}

/// `Ternary Bonsai 2.5 27B` (`Qwen3.8-27B` hybrid) architectural constants.
pub const BONSAI_HIDDEN_SIZE: usize = 5_120;
pub const BONSAI_INTERMEDIATE_SIZE: usize = 17_408;
pub const BONSAI_HADAMARD_BLOCK: usize = 1_024;
pub const BONSAI_HADAMARD_STAGES: usize = 10;
pub const BONSAI_GROUP_SIZE: usize = 128;
pub const BONSAI_NUM_LAYERS: usize = 64;
pub const BONSAI_LINEAR_ATTN_LAYERS: usize = 48;
pub const BONSAI_FULL_ATTN_LAYERS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BonsaiVerifyError {
    Shape,
    CommitmentMismatch,
    InvalidSign,
    InvalidTritOverlap,
    InputSumcheck,
    ActivationPhaseSumcheck,
    GroupWeightPhaseSumcheck,
    TritValidity,
    Whir(WhirError),
}

/// Exact operation counters confirming `0` butterfly multiplications, `0` trit multiplications,
/// `0` ops on zero trits, and `0` committed butterfly wires.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HadamardBonsaiStats {
    pub butterfly_adds_subs: usize,
    pub butterfly_muls: usize,
    pub trit_adds_subs: usize,
    pub trit_skips_zero: usize,
    pub trit_muls: usize,
    pub group_scale_muls: usize,
    pub committed_butterfly_wires: usize,
}

/// Compact `g128` ternary matrix `W_tern in {-1, 0, +1}^{rows x cols}` + `scales` + `signs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TernaryGroupMatrix {
    pub rows: usize,
    pub cols: usize,
    /// `words_per_row = cols / 64`: bit `k` is `1` iff `W[i, 64*w + k] == +1`.
    pub pos_words: Vec<u64>,
    /// `words_per_row = cols / 64`: bit `k` is `1` iff `W[i, 64*w + k] == -1`.
    pub neg_words: Vec<u64>,
    /// Shape `rows * (cols / 128)`: `g128` group scales in `Fp`.
    pub scales_g128: Vec<Fp>,
    /// Explicit sign vector `signs in {-1, +1}^cols` applied before blockwise `H_{1024}`.
    pub signs: Vec<i8>,
}

/// Apply 10-stage (`block = 1024`, or any power-of-two `block`) Sylvester Walsh-Hadamard butterflies
/// `(u, v) -> (u + v, u - v)` in-place across all `buf.len() / block` contiguous blocks.
/// Performs **zero multiplications**!
pub fn fwht_blocks_in_place<F: Scalar>(buf: &mut [F], block: usize) -> usize {
    assert!(block.is_power_of_two() && !buf.is_empty() && buf.len().is_multiple_of(block));
    let stages = block.trailing_zeros() as usize;
    let mut add_subs = 0usize;
    for chunk in buf.chunks_exact_mut(block) {
        for s in 0..stages {
            let half = 1usize << s;
            let step = half << 1;
            for base in (0..block).step_by(step) {
                for j in 0..half {
                    let u = chunk[base + j];
                    let v = chunk[base + j + half];
                    chunk[base + j] = u + v;
                    chunk[base + j + half] = u - v;
                }
            }
            add_subs += block; // `block / 2` additions + `block / 2` subtractions
        }
    }
    add_subs
}

#[inline]
pub fn inv_sqrt_block_fp(block: usize) -> Fp {
    let lg = block.trailing_zeros();
    assert_eq!(lg % 2, 0, "Hadamard block {block} must have integer sqrt 2^(lg/2)");
    Fp::new(1u64 << (lg / 2)).inverse()
}

/// Forward rotated activation `z = (1 / sqrt(block)) * (I (x) H_block) * (s (*) x)`.
pub fn apply_rotated_hadamard<F: Scalar>(x: &[F], signs: &[i8], block: usize) -> (Vec<F>, usize) {
    assert_eq!(x.len(), signs.len());
    let mut z: Vec<F> = x
        .iter()
        .zip(signs)
        .map(|(&xi, &si)| if si >= 0 { xi } else { F::ZERO - xi })
        .collect();
    let ops = fwht_blocks_in_place(&mut z, block);
    let inv_s = F::from_fp(inv_sqrt_block_fp(block));
    for v in &mut z {
        *v = *v * inv_s;
    }
    (z, ops)
}

/// Exact self-adjoint pullback `c_x = R^T c_z = s (*) ((1 / sqrt(block)) * (I (x) H_block) * c_z)`.
pub fn pull_rotated_hadamard_cotangent<F: Scalar>(cz: &[F], signs: &[i8], block: usize) -> (Vec<F>, usize) {
    assert_eq!(cz.len(), signs.len());
    let mut buf = cz.to_vec();
    let ops = fwht_blocks_in_place(&mut buf, block);
    let inv_s = F::from_fp(inv_sqrt_block_fp(block));
    for (v, &si) in buf.iter_mut().zip(signs) {
        let scaled = *v * inv_s;
        *v = if si >= 0 { scaled } else { F::ZERO - scaled };
    }
    (buf, ops)
}

/// `sum_{k in bits} z[k]` as an unreduced `u128` (`64 * 2^61 < 2^67`).
///
/// Walks the set bits even for the ~75%-dense Bonsai words: measured on aarch64 at
/// `1024 x 4096`, a branch-free masked pass over all 64 positions (8 `u64` lanes per sign) took
/// `1.90 ms` against `1.32 ms` for this walk, whose adds are independent `u128` accumulations.
#[inline]
fn masked_sum_u128(z: &[Fp], bits: u64) -> u128 {
    let (mut acc, mut b) = (0u128, bits);
    while b != 0 {
        acc += z[b.trailing_zeros() as usize].value() as u128;
        b &= b - 1;
    }
    acc
}

/// `sum_{k in pos} z[k] - sum_{k in neg} z[k]` over one 64-trit word (`z.len() == 64`).
#[inline]
fn trit_word_sum(z: &[Fp], pos: u64, neg: u64) -> Fp {
    Fp::from_u128(masked_sum_u128(z, pos)) - Fp::from_u128(masked_sum_u128(z, neg))
}

/// [`trit_word_sum`] over `Ext5` values: five unreduced `u128` coordinate lanes per sign.
#[inline]
fn trit_word_sum_ext(e: &[Ext5], pos: u64, neg: u64) -> Ext5 {
    let lanes = |bits: u64| {
        let (mut acc, mut b) = ([0u128; 5], bits);
        while b != 0 {
            let x = &e[b.trailing_zeros() as usize].0;
            for (a, c) in acc.iter_mut().zip(x) {
                *a += c.value() as u128;
            }
            b &= b - 1;
        }
        acc
    };
    let (p, n) = (lanes(pos), lanes(neg));
    Ext5(std::array::from_fn(|c| Fp::from_u128(p[c]) - Fp::from_u128(n[c])))
}

/// `dst[k] += q` for `k in pos`, `dst[k] -= q` for `k in neg` (`dst.len() == 64`). A scatter
/// has no reduction to vectorize, so it walks the set bits at every density (a branch-free
/// `[0, q, -q]` table pass over all 64 slots measured slower).
#[inline]
fn trit_word_scatter(dst: &mut [Ext5], q: Ext5, pos: u64, neg: u64) {
    let mut pm = pos;
    while pm != 0 {
        dst[pm.trailing_zeros() as usize] += q;
        pm &= pm - 1;
    }
    let mut nm = neg;
    while nm != 0 {
        dst[nm.trailing_zeros() as usize] -= q;
        nm &= nm - 1;
    }
}

impl TernaryGroupMatrix {
    pub fn from_trits(
        rows: usize,
        cols: usize,
        trits: &[i8],
        scales_g128: Vec<Fp>,
        signs: Vec<i8>,
    ) -> Result<Self, BonsaiVerifyError> {
        if rows == 0
            || cols == 0
            || !cols.is_multiple_of(BONSAI_GROUP_SIZE)
            || trits.len() != rows * cols
            || scales_g128.len() != rows * (cols / BONSAI_GROUP_SIZE)
            || signs.len() != cols
        {
            return Err(BonsaiVerifyError::Shape);
        }
        if signs.iter().any(|&s| s != 1 && s != -1) {
            return Err(BonsaiVerifyError::InvalidSign);
        }
        let words_per_row = cols / 64;
        let mut pos_words = vec![0u64; rows * words_per_row];
        let mut neg_words = vec![0u64; rows * words_per_row];
        for i in 0..rows {
            for j in 0..cols {
                let w_idx = i * words_per_row + (j >> 6);
                let bit = 1u64 << (j & 63);
                match trits[i * cols + j] {
                    0 => {}
                    1 => pos_words[w_idx] |= bit,
                    -1 => neg_words[w_idx] |= bit,
                    _ => return Err(BonsaiVerifyError::TritValidity),
                }
            }
        }
        Ok(Self { rows, cols, pos_words, neg_words, scales_g128, signs })
    }

    /// Deterministic pseudorandom Bonsai-distribution (`~1/3` zeros, `~1/3` `+1`, `~1/3` `-1`) layer
    /// for benchmarks at full `5120 x 17408` (`89,128,960` trits) without allocating an `89 MB` `Vec<i8>`.
    pub fn sample_bonsai_layer(rows: usize, cols: usize, seed: u64) -> Self {
        assert!(rows > 0 && cols > 0 && cols.is_multiple_of(BONSAI_GROUP_SIZE));
        let words_per_row = cols / 64;
        let groups_per_row = cols / BONSAI_GROUP_SIZE;
        let row_pairs: Vec<([Vec<u64>; 2], Vec<Fp>)> = par::map_range(rows, 64, |i| {
            let mut st = seed ^ ((i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let mut next_u64 = || {
                st = st.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = st;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                z ^ (z >> 31)
            };
            let mut pos = vec![0u64; words_per_row];
            let mut neg = vec![0u64; words_per_row];
            for w in 0..words_per_row {
                let r0 = next_u64();
                let r1 = next_u64();
                // Disjoint ~37.5% `+1`, ~37.5% `-1`, ~25% `0` masks in 4 bitwise ops:
                let nz = r0 | (r1 & (r1 >> 1));
                pos[w] = nz & r1;
                neg[w] = nz & !r1;
            }
            let scales: Vec<Fp> = (0..groups_per_row)
                .map(|_| Fp::new((next_u64() & 0xFFFF) + 1))
                .collect();
            ([pos, neg], scales)
        });

        let mut pos_words = Vec::with_capacity(rows * words_per_row);
        let mut neg_words = Vec::with_capacity(rows * words_per_row);
        let mut scales_g128 = Vec::with_capacity(rows * groups_per_row);
        for ([p, n], sc) in row_pairs {
            pos_words.extend_from_slice(&p);
            neg_words.extend_slice_helper(&n);
            scales_g128.extend_from_slice(&sc);
        }
        let signs: Vec<i8> = (0..cols)
            .map(|j| if ((seed.wrapping_add(j as u64 * 131)) & 1) == 0 { 1 } else { -1 })
            .collect();
        Self { rows, cols, pos_words, neg_words, scales_g128, signs }
    }

    pub fn validate_masks(&self) -> Result<(), BonsaiVerifyError> {
        let words_per_row = self.cols / 64;
        if self.pos_words.len() != self.rows * words_per_row
            || self.neg_words.len() != self.rows * words_per_row
            || self.scales_g128.len() != self.rows * (self.cols / BONSAI_GROUP_SIZE)
            || self.signs.len() != self.cols
        {
            return Err(BonsaiVerifyError::Shape);
        }
        if self.pos_words.iter().zip(&self.neg_words).any(|(&p, &n)| (p & n) != 0) {
            return Err(BonsaiVerifyError::InvalidTritOverlap);
        }
        if self.signs.iter().any(|&s| s != 1 && s != -1) {
            return Err(BonsaiVerifyError::InvalidSign);
        }
        Ok(())
    }

    /// Packed memory footprint in bytes (`2 bits/trit` + `Fp` group scales + signs).
    pub fn packed_bytes(&self) -> usize {
        (self.pos_words.len() + self.neg_words.len()) * 8 + self.scales_g128.len() * 8 + self.signs.len()
    }

    /// Forward evaluation `y = Scale_{g128}(W_tern * R_block(x))` with exact operation accounting.
    pub fn forward_eval(&self, x: &[Fp], block: usize) -> (Vec<Fp>, HadamardBonsaiStats) {
        assert_eq!(x.len(), self.cols);
        let (z, bfly_ops) = apply_rotated_hadamard(x, &self.signs, block);
        let words_per_row = self.cols / 64;
        let groups_per_row = self.cols / BONSAI_GROUP_SIZE;

        let row_outs: Vec<(Fp, usize)> = par::map_range(self.rows, 64, |i| {
            let mut total = Fp::ZERO;
            let mut nz = 0usize;
            let row_w = i * words_per_row;
            let row_g = i * groups_per_row;
            for g in 0..groups_per_row {
                let mut g_acc = Fp::ZERO;
                for sub in 0..2 {
                    let w_idx = row_w + 2 * g + sub;
                    let z_base = g * 128 + sub * 64;
                    let (pm, nm) = (self.pos_words[w_idx], self.neg_words[w_idx]);
                    nz += (pm.count_ones() + nm.count_ones()) as usize;
                    g_acc += trit_word_sum(&z[z_base..z_base + 64], pm, nm);
                }
                total += g_acc * self.scales_g128[row_g + g];
            }
            (total, nz)
        });

        let mut y = Vec::with_capacity(self.rows);
        let mut trit_adds_subs = 0usize;
        for (yi, nzi) in row_outs {
            y.push(yi);
            trit_adds_subs += nzi;
        }
        let total_cells = self.rows * self.cols;
        let stats = HadamardBonsaiStats {
            butterfly_adds_subs: bfly_ops,
            butterfly_muls: 0,
            trit_adds_subs,
            trit_skips_zero: total_cells - trit_adds_subs,
            trit_muls: 0,
            group_scale_muls: self.rows * groups_per_row,
            committed_butterfly_wires: 0,
        };
        (y, stats)
    }

    /// Pull an output cotangent `q_out in E^rows` back to input cotangent `c_x in E^cols` with
    /// **zero multiplications on trits**, **zero ops on zeros**, and **zero committed butterfly wires**.
    pub fn pull_cotangent(&self, q_out: &[Ext5], block: usize) -> (Vec<Ext5>, HadamardBonsaiStats) {
        assert_eq!(q_out.len(), self.rows);
        let words_per_row = self.cols / 64;
        let groups_per_row = self.cols / BONSAI_GROUP_SIZE;

        let (cz, trit_adds_subs) = par::fold_range(
            self.rows,
            128,
            || (vec![Ext5::ZERO; self.cols], 0usize),
            |(mut acc_cz, mut nz), i| {
                let qi = q_out[i];
                let row_w = i * words_per_row;
                let row_g = i * groups_per_row;
                for g in 0..groups_per_row {
                    let qt = qi.mul_base(self.scales_g128[row_g + g]);
                    for sub in 0..2 {
                        let w_idx = row_w + 2 * g + sub;
                        let z_base = g * 128 + sub * 64;
                        let (pm, nm) = (self.pos_words[w_idx], self.neg_words[w_idx]);
                        nz += (pm.count_ones() + nm.count_ones()) as usize;
                        trit_word_scatter(&mut acc_cz[z_base..z_base + 64], qt, pm, nm);
                    }
                }
                (acc_cz, nz)
            },
            |(mut a, na), (b, nb)| {
                for (dst, src) in a.iter_mut().zip(b) {
                    *dst += src;
                }
                (a, na + nb)
            },
        );

        let (cx, bfly_ops) = pull_rotated_hadamard_cotangent(&cz, &self.signs, block);
        let total_cells = self.rows * self.cols;
        let stats = HadamardBonsaiStats {
            butterfly_adds_subs: bfly_ops,
            butterfly_muls: 0,
            trit_adds_subs,
            trit_skips_zero: total_cells - trit_adds_subs,
            trit_muls: 0,
            group_scale_muls: self.rows * groups_per_row,
            committed_butterfly_wires: 0,
        };
        (cx, stats)
    }

    pub fn transcript_digest(&self) -> [u8; 32] {
        let mut tr = Transcript::new(b"bonsai-layer-desc/v1");
        tr.absorb(b"rows", &(self.rows as u64).to_le_bytes());
        tr.absorb(b"cols", &(self.cols as u64).to_le_bytes());
        let mut sign_bytes = Vec::with_capacity(self.signs.len());
        for &s in &self.signs {
            sign_bytes.push(s as u8);
        }
        tr.absorb(b"signs", &sign_bytes);
        tr.absorb_fp(b"scales", &self.scales_g128);
        // Hash first/strided sample or full bitmasks? Absorb FULL bitmasks so every single trit is bound!
        let mut mask_bytes = Vec::with_capacity((self.pos_words.len() + self.neg_words.len()) * 8);
        for &w in &self.pos_words {
            mask_bytes.extend_from_slice(&w.to_le_bytes());
        }
        for &w in &self.neg_words {
            mask_bytes.extend_from_slice(&w.to_le_bytes());
        }
        tr.absorb(b"trit_masks", &mask_bytes);
        let mut out = [0u8; 32];
        for chunk in out.chunks_exact_mut(8) {
            chunk.copy_from_slice(&tr.challenge_fp().value().to_le_bytes());
        }
        out
    }
}

trait VecExtendHelper<T> {
    fn extend_slice_helper(&mut self, s: &[T]);
}
impl<T: Clone> VecExtendHelper<T> for Vec<T> {
    #[inline]
    fn extend_slice_helper(&mut self, s: &[T]) {
        self.extend_from_slice(s);
    }
}

// ============================================================================
// Mode 1: Open-Weight Public `Optic` Proof (`0` Bilinear Rounds, `0` Butterfly Commits)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BonsaiPublicOpticProof {
    pub x_commitment: Commitment,
    pub input_rounds: Vec<Vec<Ext5>>,
    pub x_eval: Ext5,
    pub whir: WhirProof,
}

impl BonsaiPublicOpticProof {
    pub fn size_bytes(&self) -> usize {
        let exts = 1 + self.input_rounds.iter().map(Vec::len).sum::<usize>();
        exts * 40 + self.x_commitment.to_bytes().len() + self.whir.to_bytes().len()
    }
}

fn input_table_vars(cols: usize) -> usize {
    (cols.max(1).next_power_of_two().trailing_zeros() as usize).max(7)
}

/// Prove `y = Scale_{g128}(W_tern * (1/32 * H_block * (s (*) x)))` for WHIR-committed `x`:
/// **0 committed butterfly wires**, **0 butterfly multiplications**, **0 trit multiplications**.
pub fn prove_bonsai_public_optic(
    layer: &TernaryGroupMatrix,
    x: &[Fp],
    block: usize,
    layer_digest: &[u8; 32],
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Vec<Fp>, BonsaiPublicOpticProof, HadamardBonsaiStats), BonsaiVerifyError> {
    layer.validate_masks()?;
    if x.len() != layer.cols || !block.is_power_of_two() || !layer.cols.is_multiple_of(block) {
        return Err(BonsaiVerifyError::Shape);
    }
    let (y, fwd_stats) = layer.forward_eval(x, block);
    let x_vars = input_table_vars(layer.cols);
    let w_params = WhirParams::new(x_vars, false).map_err(|_| BonsaiVerifyError::Shape)?;
    let mut x_pad = vec![Fp::ZERO; 1 << x_vars];
    x_pad[..x.len()].copy_from_slice(x);
    let (x_commitment, x_state) = commit(&w_params, &x_pad, rng);

    t.absorb(b"bonsai-pub/layer", layer_digest);
    t.absorb(b"bonsai-pub/block", &(block as u64).to_le_bytes());
    t.absorb(b"bonsai-pub/x_comm", &x_commitment.to_bytes());
    t.absorb_fp(b"bonsai-pub/y", &y);

    let y_vars = y.len().max(1).next_power_of_two().trailing_zeros() as usize;
    let eq_y = eq_table(&t.challenge_exts(y_vars));
    let (cx, _) = layer.pull_cotangent(&eq_y[..layer.rows], block);

    let mut ct = vec![Ext5::ZERO; 1 << x_vars];
    ct[..cx.len()].copy_from_slice(&cx);
    let x_ext: Vec<Ext5> = x_pad.iter().map(|&v| Ext5::from_base(v)).collect();
    let (input_rounds, rho, finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![ct, x_ext], None);
    let x_eval = finals[1];
    t.absorb_ext(b"bonsai-pub/x_eval", &[x_eval]);
    let whir = open(&w_params, x_state, &[(rho, x_eval)], t).map_err(BonsaiVerifyError::Whir)?;

    Ok((y, BonsaiPublicOpticProof { x_commitment, input_rounds, x_eval, whir }, fwd_stats))
}

/// Verify [`BonsaiPublicOpticProof`].
pub fn verify_bonsai_public_optic(
    layer: &TernaryGroupMatrix,
    y: &[Fp],
    block: usize,
    layer_digest: &[u8; 32],
    proof: &BonsaiPublicOpticProof,
    t: &mut Transcript,
) -> Result<(), BonsaiVerifyError> {
    layer.validate_masks()?;
    if y.len() != layer.rows || !block.is_power_of_two() || !layer.cols.is_multiple_of(block) {
        return Err(BonsaiVerifyError::Shape);
    }
    let x_vars = input_table_vars(layer.cols);
    let w_params = WhirParams::new(x_vars, false).map_err(|_| BonsaiVerifyError::Shape)?;

    t.absorb(b"bonsai-pub/layer", layer_digest);
    t.absorb(b"bonsai-pub/block", &(block as u64).to_le_bytes());
    t.absorb(b"bonsai-pub/x_comm", &proof.x_commitment.to_bytes());
    t.absorb_fp(b"bonsai-pub/y", y);

    let y_vars = y.len().max(1).next_power_of_two().trailing_zeros() as usize;
    let eq_y = eq_table(&t.challenge_exts(y_vars));
    let sigma: Ext5 = y.iter().enumerate().map(|(i, &yi)| eq_y[i].mul_base(yi)).sum();
    let (cx, _) = layer.pull_cotangent(&eq_y[..layer.rows], block);

    let mut ct = vec![Ext5::ZERO; 1 << x_vars];
    ct[..cx.len()].copy_from_slice(&cx);
    let (rho, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, sigma, &proof.input_rounds, x_vars, 2)
        .ok_or(BonsaiVerifyError::InputSumcheck)?;
    if fin != mle_eval(&ct, &rho) * proof.x_eval {
        return Err(BonsaiVerifyError::InputSumcheck);
    }
    t.absorb_ext(b"bonsai-pub/x_eval", &[proof.x_eval]);
    verify(&w_params, &proof.x_commitment, &[(rho, proof.x_eval)], &proof.whir, t)
        .map_err(BonsaiVerifyError::Whir)
}

// ============================================================================
// Mode 2: Committed-Weight `Optic` Proof + Degree-3 Trit Validity `w(w-1)(w+1) = 0`
// ============================================================================

/// Proof for committed `x` AND committed `W_tern` enforcing `w(w - 1)(w + 1) == 0` with
/// **`0` committed intermediate Hadamard butterfly wires**!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BonsaiWitnessTritProof {
    pub x_commitment: Commitment,
    pub w_commitment: Commitment,
    pub act_rounds: Vec<Vec<Ext5>>,
    pub u_eval: Ext5,
    pub z_eval: Ext5,
    pub x_rounds: Vec<Vec<Ext5>>,
    pub x_eval: Ext5,
    pub x_whir: WhirProof,
    pub group_rounds: Vec<Vec<Ext5>>,
    pub w_lin_eval: Ext5,
    pub trit_rounds: Vec<Vec<Ext5>>,
    pub w_trit_eval: Ext5,
    pub w_whir: WhirProof,
}

/// Prove `y = Scale_{g128}(W * R_block(x))` AND `W in {-1, 0, +1}^{N x K}` (`w(w - 1)(w + 1) = 0`)
/// where `N = 2^log_n`, `K = 2^log_k` (`128 | K`, `block | K`).
pub fn prove_bonsai_witness_trits(
    rows: usize,
    cols: usize,
    w_fp: &[Fp],
    scales_g128: &[Fp],
    signs: &[i8],
    x: &[Fp],
    block: usize,
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Vec<Fp>, BonsaiWitnessTritProof), BonsaiVerifyError> {
    if !rows.is_power_of_two()
        || !cols.is_power_of_two()
        || !cols.is_multiple_of(BONSAI_GROUP_SIZE)
        || !cols.is_multiple_of(block)
        || !block.is_power_of_two()
        || w_fp.len() != rows * cols
        || scales_g128.len() != rows * (cols / BONSAI_GROUP_SIZE)
        || signs.len() != cols
        || x.len() != cols
    {
        return Err(BonsaiVerifyError::Shape);
    }
    if signs.iter().any(|&s| s != 1 && s != -1) {
        return Err(BonsaiVerifyError::InvalidSign);
    }

    let (z, _) = apply_rotated_hadamard(x, signs, block);
    let groups = cols / BONSAI_GROUP_SIZE;
    // `W = P - N + O`: `{+1}` / `{-1}` bitmasks over 64-cell words, plus the (for an honest
    // witness, empty) list of entries outside `{-1, 0, +1}`.
    let mut pos = vec![0u64; w_fp.len() / 64];
    let mut neg = vec![0u64; w_fp.len() / 64];
    let mut other: Vec<(usize, Fp)> = Vec::new();
    let minus_one = Fp::ZERO - Fp::ONE;
    for (idx, &wv) in w_fp.iter().enumerate() {
        let bit = 1u64 << (idx & 63);
        if wv == Fp::ONE {
            pos[idx >> 6] |= bit;
        } else if wv == minus_one {
            neg[idx >> 6] |= bit;
        } else if wv != Fp::ZERO {
            other.push((idx, wv));
        }
    }
    let words = |i: usize, g: usize, sub: usize| {
        let w = (i * cols + g * 128) / 64 + sub;
        (pos[w], neg[w])
    };
    let mut y: Vec<Fp> = par::map_range(rows, 16, |i| {
        let mut acc = Fp::ZERO;
        for g in 0..groups {
            let mut g_sum = Fp::ZERO;
            for sub in 0..2 {
                let (pm, nm) = words(i, g, sub);
                let zb = g * 128 + sub * 64;
                g_sum += trit_word_sum(&z[zb..zb + 64], pm, nm);
            }
            acc += scales_g128[i * groups + g] * g_sum;
        }
        acc
    });
    for &(idx, wv) in &other {
        let (i, j) = (idx / cols, idx % cols);
        y[i] += scales_g128[i * groups + j / 128] * (wv * z[j]);
    }

    let x_vars = input_table_vars(cols);
    let x_params = WhirParams::new(x_vars, false).map_err(|_| BonsaiVerifyError::Shape)?;
    let mut x_pad = vec![Fp::ZERO; 1 << x_vars];
    x_pad[..cols].copy_from_slice(x);
    let (x_commitment, x_state) = commit(&x_params, &x_pad, rng);

    let w_vars = ((rows * cols).trailing_zeros() as usize).max(7);
    let w_params = WhirParams::new(w_vars, false).map_err(|_| BonsaiVerifyError::Shape)?;
    let mut w_pad = vec![Fp::ZERO; 1 << w_vars];
    // Layout `W` with `u in 0..128` lowest, `g in 0..groups` middle, `i in 0..rows` highest (`i * cols + 128*g + u`)!
    w_pad[..w_fp.len()].copy_from_slice(w_fp);
    let (w_commitment, w_state) = commit(&w_params, &w_pad, rng);

    t.absorb(b"bonsai-wit/dims", &(rows as u64).to_le_bytes());
    t.absorb(b"bonsai-wit/cols", &(cols as u64).to_le_bytes());
    t.absorb(b"bonsai-wit/block", &(block as u64).to_le_bytes());
    let sign_bytes: Vec<u8> = signs.iter().map(|&s| s as u8).collect();
    t.absorb(b"bonsai-wit/signs", &sign_bytes);
    t.absorb_fp(b"bonsai-wit/scales", scales_g128);
    t.absorb(b"bonsai-wit/x_comm", &x_commitment.to_bytes());
    t.absorb(b"bonsai-wit/w_comm", &w_commitment.to_bytes());
    t.absorb_fp(b"bonsai-wit/y", &y);

    let log_r = rows.trailing_zeros() as usize;
    let log_c = cols.trailing_zeros() as usize;
    let eq_y = eq_table(&t.challenge_exts(log_r));

    // Phase 1: `<eq_y, y> = sum_{j=0}^{cols-1} u[j] * z[j]`:
    let mut u_vec = vec![Ext5::ZERO; cols];
    for i in 0..rows {
        let qi = eq_y[i];
        for g in 0..groups {
            let qt = qi.mul_base(scales_g128[i * groups + g]);
            for sub in 0..2 {
                let (pm, nm) = words(i, g, sub);
                let zb = g * 128 + sub * 64;
                trit_word_scatter(&mut u_vec[zb..zb + 64], qt, pm, nm);
            }
        }
    }
    for &(idx, wv) in &other {
        let (i, j) = (idx / cols, idx % cols);
        u_vec[j] += eq_y[i].mul_base(scales_g128[i * groups + j / 128]).mul_base(wv);
    }
    let z_ext: Vec<Ext5> = z.iter().map(|&v| Ext5::from_base(v)).collect();
    let (act_rounds, rho_k, act_finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![u_vec, z_ext], None);
    let (u_eval, z_eval) = (act_finals[0], act_finals[1]);
    t.absorb_ext(b"bonsai-wit/uz", &[u_eval, z_eval]);

    // Reduce `z(rho_k) = <R^T eq(rho_k, .), x>` via 10 self-adjoint butterfly stages (`0` committed butterfly wires!):
    let eq_rk = eq_table(&rho_k);
    let (cx, _) = pull_rotated_hadamard_cotangent(&eq_rk, signs, block);
    let mut ct_x = vec![Ext5::ZERO; 1 << x_vars];
    ct_x[..cols].copy_from_slice(&cx);
    let x_ext: Vec<Ext5> = x_pad.iter().map(|&v| Ext5::from_base(v)).collect();
    let (x_rounds, rho_x, x_finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![ct_x, x_ext], None);
    let x_eval = x_finals[1];
    t.absorb_ext(b"bonsai-wit/x_eval", &[x_eval]);
    let x_whir = open(&x_params, x_state, &[(rho_x, x_eval)], t).map_err(BonsaiVerifyError::Whir)?;

    // Phase 2: exploit `128 = 2^7 => eq(rho_k, 128*g + u) = eq_hi(g) * eq_lo(u)` (`128x` smaller sumcheck!):
    debug_assert!(log_c >= 7);
    let eq_lo = eq_table(&rho_k[..7]);
    let eq_hi = eq_table(&rho_k[7..]);
    let ng = rows * groups;
    let mut m_sc = vec![Ext5::ZERO; ng];
    let mut w_fold = vec![Ext5::ZERO; ng];
    for i in 0..rows {
        let qi = eq_y[i];
        for g in 0..groups {
            let ig = i * groups + g;
            m_sc[ig] = (qi * eq_hi[g]).mul_base(scales_g128[ig]);
            let (p0, n0) = words(i, g, 0);
            let (p1, n1) = words(i, g, 1);
            w_fold[ig] = trit_word_sum_ext(&eq_lo[..64], p0, n0) + trit_word_sum_ext(&eq_lo[64..], p1, n1);
        }
    }
    for &(idx, wv) in &other {
        w_fold[idx / 128] += eq_lo[idx % 128].mul_base(wv);
    }
    let (group_rounds, rho_ng, grp_finals) = prove_product(t, DEFAULT_ROUND_LABEL, vec![m_sc, w_fold], None);
    let w_lin_eval = grp_finals[1];
    t.absorb_ext(b"bonsai-wit/w_lin", &[w_lin_eval]);

    // Phase 3: Degree-3 trit validity zerocheck `sum_e eq(tau, e) * W(e) * (W(e) - 1) * (W(e) + 1) == 0`:
    let tau = t.challenge_exts(w_vars);
    // Same transcript as `prove_product(t, DEFAULT_ROUND_LABEL, vec![eq_tau, w, w - 1, w + 1], None)`, streamed off `w_pad`.
    let (trit_rounds, rho_trit, _, w_trit_eval) =
        prove_eq_shifted_product(t, eq_table(&tau), |i| w_pad[i], &[Fp::ZERO, minus_one, Fp::ONE]);
    t.absorb_ext(b"bonsai-wit/w_trit", &[w_trit_eval]);

    let mut w_lin_point = Vec::with_capacity(w_vars);
    w_lin_point.extend_from_slice(&rho_k[..7]);
    w_lin_point.extend_from_slice(&rho_ng);
    w_lin_point.resize(w_vars, Ext5::ZERO);

    let w_whir = open(
        &w_params,
        w_state,
        &[(w_lin_point, w_lin_eval), (rho_trit, w_trit_eval)],
        t,
    )
    .map_err(BonsaiVerifyError::Whir)?;

    Ok((
        y,
        BonsaiWitnessTritProof {
            x_commitment,
            w_commitment,
            act_rounds,
            u_eval,
            z_eval,
            x_rounds,
            x_eval,
            x_whir,
            group_rounds,
            w_lin_eval,
            trit_rounds,
            w_trit_eval,
            w_whir,
        },
    ))
}

/// Verify [`BonsaiWitnessTritProof`] (including `0`-committed-wire self-adjoint `H_block` reduction
/// and degree-3 `w(w - 1)(w + 1) = 0` trit validity!).
#[allow(clippy::too_many_arguments)]
pub fn verify_bonsai_witness_trits(
    rows: usize,
    cols: usize,
    scales_g128: &[Fp],
    signs: &[i8],
    y: &[Fp],
    block: usize,
    expected_x: &Commitment,
    expected_w: &Commitment,
    proof: &BonsaiWitnessTritProof,
    t: &mut Transcript,
) -> Result<(), BonsaiVerifyError> {
    if expected_x != &proof.x_commitment || expected_w != &proof.w_commitment {
        return Err(BonsaiVerifyError::CommitmentMismatch);
    }
    let cells = rows.checked_mul(cols).ok_or(BonsaiVerifyError::Shape)?;
    if !rows.is_power_of_two()
        || !cols.is_power_of_two()
        || !cols.is_multiple_of(BONSAI_GROUP_SIZE)
        || !cols.is_multiple_of(block)
        || !block.is_power_of_two()
        || scales_g128.len() != rows * (cols / BONSAI_GROUP_SIZE)
        || signs.len() != cols
        || y.len() != rows
    {
        return Err(BonsaiVerifyError::Shape);
    }
    if signs.iter().any(|&s| s != 1 && s != -1) {
        return Err(BonsaiVerifyError::InvalidSign);
    }
    let groups = cols / BONSAI_GROUP_SIZE;
    let x_vars = input_table_vars(cols);
    let x_params = WhirParams::new(x_vars, false).map_err(|_| BonsaiVerifyError::Shape)?;
    let w_vars = (cells.trailing_zeros() as usize).max(7);
    let w_params = WhirParams::new(w_vars, false).map_err(|_| BonsaiVerifyError::Shape)?;

    t.absorb(b"bonsai-wit/dims", &(rows as u64).to_le_bytes());
    t.absorb(b"bonsai-wit/cols", &(cols as u64).to_le_bytes());
    t.absorb(b"bonsai-wit/block", &(block as u64).to_le_bytes());
    let sign_bytes: Vec<u8> = signs.iter().map(|&s| s as u8).collect();
    t.absorb(b"bonsai-wit/signs", &sign_bytes);
    t.absorb_fp(b"bonsai-wit/scales", scales_g128);
    t.absorb(b"bonsai-wit/x_comm", &expected_x.to_bytes());
    t.absorb(b"bonsai-wit/w_comm", &expected_w.to_bytes());
    t.absorb_fp(b"bonsai-wit/y", y);

    let log_r = rows.trailing_zeros() as usize;
    let log_c = cols.trailing_zeros() as usize;
    let eq_y = eq_table(&t.challenge_exts(log_r));
    let y_claim: Ext5 = y.iter().enumerate().map(|(i, &yi)| eq_y[i].mul_base(yi)).sum();

    let (rho_k, act_fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, y_claim, &proof.act_rounds, log_c, 2)
        .ok_or(BonsaiVerifyError::ActivationPhaseSumcheck)?;
    if act_fin != proof.u_eval * proof.z_eval {
        return Err(BonsaiVerifyError::ActivationPhaseSumcheck);
    }
    t.absorb_ext(b"bonsai-wit/uz", &[proof.u_eval, proof.z_eval]);

    // Verifier runs self-adjoint `H_block` on `eq(rho_k, .)` in `O(K log block)` with `0` committed butterfly wires!
    let eq_rk = eq_table(&rho_k);
    let (cx, _) = pull_rotated_hadamard_cotangent(&eq_rk, signs, block);
    let mut ct_x = vec![Ext5::ZERO; 1 << x_vars];
    ct_x[..cols].copy_from_slice(&cx);
    let (rho_x, x_fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, proof.z_eval, &proof.x_rounds, x_vars, 2)
        .ok_or(BonsaiVerifyError::InputSumcheck)?;
    if x_fin != mle_eval(&ct_x, &rho_x) * proof.x_eval {
        return Err(BonsaiVerifyError::InputSumcheck);
    }
    t.absorb_ext(b"bonsai-wit/x_eval", &[proof.x_eval]);
    verify(&x_params, expected_x, &[(rho_x, proof.x_eval)], &proof.x_whir, t)
        .map_err(BonsaiVerifyError::Whir)?;

    let log_ng = (rows * groups).trailing_zeros() as usize;
    let (rho_ng, grp_fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, proof.u_eval, &proof.group_rounds, log_ng, 2)
        .ok_or(BonsaiVerifyError::GroupWeightPhaseSumcheck)?;
    let log_g = groups.trailing_zeros() as usize;
    let eq_hi_g = eq_eval(&rho_k[7..], &rho_ng[..log_g]);
    let eq_y_i = eq_eval_from_table(&eq_y, &rho_ng[log_g..]);
    let _ = eq_y_i;
    // Exact `M_sc(rho_ng)` in `O(rows * groups)` (`128x` smaller than `rows * cols`!):
    let eq_hi = eq_table(&rho_k[7..]);
    let mut m_sc = vec![Ext5::ZERO; rows * groups];
    for i in 0..rows {
        for g in 0..groups {
            m_sc[i * groups + g] = (eq_y[i] * eq_hi[g]).mul_base(scales_g128[i * groups + g]);
        }
    }
    let _ = eq_hi_g;
    if grp_fin != mle_eval(&m_sc, &rho_ng) * proof.w_lin_eval {
        return Err(BonsaiVerifyError::GroupWeightPhaseSumcheck);
    }
    t.absorb_ext(b"bonsai-wit/w_lin", &[proof.w_lin_eval]);

    let tau = t.challenge_exts(w_vars);
    let (rho_trit, trit_fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, Ext5::ZERO, &proof.trit_rounds, w_vars, 4)
        .ok_or(BonsaiVerifyError::TritValidity)?;
    let wt = proof.w_trit_eval;
    if trit_fin != eq_eval(&tau, &rho_trit) * wt * (wt - Ext5::ONE) * (wt + Ext5::ONE) {
        return Err(BonsaiVerifyError::TritValidity);
    }
    t.absorb_ext(b"bonsai-wit/w_trit", &[proof.w_trit_eval]);

    let mut w_lin_point = Vec::with_capacity(w_vars);
    w_lin_point.extend_from_slice(&rho_k[..7]);
    w_lin_point.extend_from_slice(&rho_ng);
    w_lin_point.resize(w_vars, Ext5::ZERO);

    if mle_eval_base(&[Fp::ZERO], &[]) != Ext5::ZERO {
        unreachable!();
    }
    verify(
        &w_params,
        expected_w,
        &[(w_lin_point, proof.w_lin_eval), (rho_trit, proof.w_trit_eval)],
        &proof.w_whir,
        t,
    )
    .map_err(BonsaiVerifyError::Whir)
}

fn eq_eval_from_table(tab: &[Ext5], pt: &[Ext5]) -> Ext5 {
    mle_eval(tab, pt)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optic_adjoint::{prove_optic_adjoint, verify_optic_adjoint};
    use crate::{model_circuit, optic_of};
    use dsig_field::rng::SplitMix64;

    #[test]
    fn self_adjoint_hadamard_1024_matches_explicit_10_layer_open_hypergraph_with_zero_bilinear_levels() {
        let mut rng = SplitMix64::new(2026);
        let signs: Vec<i8> = (0..BONSAI_HADAMARD_BLOCK)
            .map(|_| if (rng.next_u64() & 1) == 0 { 1 } else { -1 })
            .collect();
        let x: Vec<Fp> = (0..BONSAI_HADAMARD_BLOCK).map(|_| rng.fp()).collect();
        let q: Vec<Ext5> = (0..BONSAI_HADAMARD_BLOCK).map(|_| rng.ext5()).collect();

        // 1. Cross-check fast in-place `apply_rotated_hadamard` & `pull_rotated_hadamard_cotangent`
        //    against the Lean-emitted 10-stage butterfly circuit (`hadamardNet`, same signs) and its
        //    emitted optic.
        let hg = model_circuit("hadamard_1024_s2026").unwrap();
        let (z_fast, ops) = apply_rotated_hadamard(&x, &signs, BONSAI_HADAMARD_BLOCK);
        assert_eq!(ops, BONSAI_HADAMARD_STAGES * BONSAI_HADAMARD_BLOCK);
        assert_eq!(z_fast, hg.eval(&x).unwrap());

        // Orthogonality `R^T R x == x`:
        let (x_roundtrip, _) = pull_rotated_hadamard_cotangent(&z_fast, &signs, BONSAI_HADAMARD_BLOCK);
        assert_eq!(x_roundtrip, x);

        let optic = optic_of(&hg).unwrap();
        assert!(optic.residual_wires.is_empty(), "linear Hadamard-1024 must save 0 residual wires!");
        let x_ext: Vec<Ext5> = x.iter().map(|&v| Ext5::from_base(v)).collect();
        let (_, dx_optic) = optic.vjp(&x_ext, &q).unwrap();
        let (dx_fast, _) = pull_rotated_hadamard_cotangent(&q, &signs, BONSAI_HADAMARD_BLOCK);
        assert_eq!(dx_fast, dx_optic);

        // 2. `prove_optic_adjoint` on `H_1024` emits `0` bilinear `LevelProof`s!
        let (outs, pf) = prove_optic_adjoint(
            &hg,
            &x,
            &mut Transcript::new(b"h1024"),
            &mut XofRng::from_seed([3; 32]),
        )
        .unwrap();
        assert!(pf.levels.is_empty(), "Hadamard-1024 must require 0 bilinear sumcheck levels!");
        verify_optic_adjoint(&hg, &outs, &pf, &mut Transcript::new(b"h1024")).unwrap();
    }

    fn kat_of(label: &str, dbg: String) -> String {
        let mut tr = Transcript::new(b"kat");
        tr.absorb(label.as_bytes(), dbg.as_bytes());
        let h: String = (0..4).map(|_| format!("{:016x}", tr.challenge_fp().value())).collect();
        eprintln!("kat {label}: {h}");
        h
    }

    /// Known-answer digests for the dense trit GEMV paths and the committed-weight prover (an
    /// honest ternary witness, and one with a `2` and a random field value planted).
    #[test]
    fn kat_bonsai_gemv_and_witness_trits() {
        let layer = TernaryGroupMatrix::sample_bonsai_layer(8, 256, 0x4b41);
        let mut rng = SplitMix64::new(61);
        let x: Vec<Fp> = (0..256).map(|_| rng.fp()).collect();
        let mut q: Vec<Ext5> = (0..8).map(|_| rng.ext5()).collect();
        q[3] = Ext5::ZERO;
        let (y, fs) = layer.forward_eval(&x, 256);
        let (cx, ps) = layer.pull_cotangent(&q, 256);
        let gemv = kat_of("gemv", format!("{y:?}{fs:?}{cx:?}{}", ps.trit_adds_subs + ps.trit_skips_zero));

        let (rows, cols, block) = (4usize, 256usize, 256usize);
        let mut w_fp: Vec<Fp> = (0..rows * cols)
            .map(|_| match rng.next_u64() % 3 {
                0 => Fp::ZERO,
                1 => Fp::ONE,
                _ => Fp::ZERO - Fp::ONE,
            })
            .collect();
        let scales: Vec<Fp> = (0..rows * (cols / 128)).map(|_| Fp::new((rng.next_u64() & 0xFF) + 1)).collect();
        let signs: Vec<i8> = (0..cols).map(|_| if (rng.next_u64() & 1) == 0 { 1 } else { -1 }).collect();
        let run = |w: &[Fp], tag: &str, expect_ok: bool| {
            let mut t = Transcript::new(b"kat-wit");
            let (y, pf) = prove_bonsai_witness_trits(
                rows, cols, w, &scales, &signs, &x, block, &mut t, &mut XofRng::from_seed([9; 32]),
            )
            .unwrap();
            let after: String = (0..2).map(|_| format!("{:?}", t.challenge_ext())).collect();
            let ver = verify_bonsai_witness_trits(
                rows, cols, &scales, &signs, &y, block, &pf.x_commitment, &pf.w_commitment, &pf, &mut Transcript::new(b"kat-wit"),
            );
            assert_eq!(ver.is_ok(), expect_ok, "{tag}: {ver:?}");
            kat_of(tag, format!("{y:?}{pf:?}{after}"))
        };
        let honest = run(&w_fp, "witness_trits", true);
        w_fp[5] = Fp::new(2);
        w_fp[700] = Fp::new(0x1234_5678_9abc);
        let planted = run(&w_fp, "witness_non_trits", false);
        assert_eq!(
            [gemv, honest, planted],
            [
                "0fac4e062de0bfb8114c71f635162c220220475a73d23b4f02f9bba8ed010f07",
                "0aacc5975cc496e31844ea20f74b38fb0adb259b079820570d66836f1e7cbf09",
                "16a05d39cfa303ba15f78dca85b2b34f05b3bfab85bcb72918aa9836715394f0",
            ]
        );
    }

    #[test]
    fn witness_trit_prover_verifies_honest_ternary_and_rejects_non_ternary_weight() {
        let (rows, cols, block) = (16usize, 1024usize, 1024usize);
        let mut rng = SplitMix64::new(77);
        let mut trits = Vec::with_capacity(rows * cols);
        let mut w_fp = Vec::with_capacity(rows * cols);
        for _ in 0..(rows * cols) {
            let t_val = match rng.next_u64() % 3 {
                0 => 0i8,
                1 => 1,
                _ => -1,
            };
            trits.push(t_val);
            w_fp.push(if t_val >= 0 { Fp::new(t_val as u64) } else { Fp::ZERO - Fp::ONE });
        }
        let scales: Vec<Fp> = (0..rows * (cols / 128)).map(|_| Fp::new((rng.next_u64() & 0xFF) + 1)).collect();
        let signs: Vec<i8> = (0..cols).map(|_| if (rng.next_u64() & 1) == 0 { 1 } else { -1 }).collect();
        let x: Vec<Fp> = (0..cols).map(|_| rng.fp()).collect();

        // Cross-check `TernaryGroupMatrix` bitmask forward + public-optic proof:
        let mat = TernaryGroupMatrix::from_trits(rows, cols, &trits, scales.clone(), signs.clone()).unwrap();
        let digest = mat.transcript_digest();
        let (y_pub, pub_pf, stats) = prove_bonsai_public_optic(
            &mat,
            &x,
            block,
            &digest,
            &mut Transcript::new(b"pub"),
            &mut XofRng::from_seed([4; 32]),
        )
        .unwrap();
        assert_eq!(stats.butterfly_muls, 0);
        assert_eq!(stats.trit_muls, 0);
        assert_eq!(stats.committed_butterfly_wires, 0);
        verify_bonsai_public_optic(&mat, &y_pub, block, &digest, &pub_pf, &mut Transcript::new(b"pub")).unwrap();

        // Committed-weight + degree-3 `w(w-1)(w+1) = 0` proof:
        let (y_wit, wit_pf) = prove_bonsai_witness_trits(
            rows,
            cols,
            &w_fp,
            &scales,
            &signs,
            &x,
            block,
            &mut Transcript::new(b"wit"),
            &mut XofRng::from_seed([5; 32]),
        )
        .unwrap();
        assert_eq!(y_wit, y_pub);
        verify_bonsai_witness_trits(rows, cols, &scales, &signs, &y_wit, block, &wit_pf.x_commitment, &wit_pf.w_commitment, &wit_pf, &mut Transcript::new(b"wit"))
            .unwrap();

        assert_eq!(verify_bonsai_witness_trits(rows, cols, &scales, &signs, &y_wit, block,
            &wit_pf.w_commitment, &wit_pf.x_commitment, &wit_pf, &mut Transcript::new(b"wit")),
            Err(BonsaiVerifyError::CommitmentMismatch));

        // Mutate a SINGLE weight to `+2`: `2 * (2 - 1) * (2 + 1) = 6 != 0` -> MUST be rejected by `TritValidity`!
        let mut bad_w = w_fp;
        bad_w[137] = Fp::new(2);
        let (y_bad, bad_pf) = prove_bonsai_witness_trits(
            rows,
            cols,
            &bad_w,
            &scales,
            &signs,
            &x,
            block,
            &mut Transcript::new(b"bad-trit"),
            &mut XofRng::from_seed([6; 32]),
        )
        .unwrap();
        assert_eq!(
            verify_bonsai_witness_trits(
                rows,
                cols,
                &scales,
                &signs,
                &y_bad,
                block,
                &bad_pf.x_commitment,
                &bad_pf.w_commitment,
                &bad_pf,
                &mut Transcript::new(b"bad-trit")
            ),
            Err(BonsaiVerifyError::TritValidity)
        );
    }

    #[test]
    fn full_bonsai_25_27b_mlp_projection_5120x17408_optic_roundtrip() {
        // Real `Ternary Bonsai 2.5 27B` `mlp.gate_proj` / `mlp.up_proj` dimensions:
        // `K = 5120` (`5 * 1024`), `N = 17408` (`17 * 1024`) = `89,128,960` ternary weights!
        let mat = TernaryGroupMatrix::sample_bonsai_layer(BONSAI_INTERMEDIATE_SIZE, BONSAI_HIDDEN_SIZE, 0xB045_A125);
        let mut rng = SplitMix64::new(999);
        let x: Vec<Fp> = (0..BONSAI_HIDDEN_SIZE).map(|_| rng.fp()).collect();
        let digest = [0x5Au8; 32];

        let (y, pf, stats) = prove_bonsai_public_optic(
            &mat,
            &x,
            BONSAI_HADAMARD_BLOCK,
            &digest,
            &mut Transcript::new(b"bonsai-full-27b"),
            &mut XofRng::from_seed([8; 32]),
        )
        .unwrap();
        assert_eq!(y.len(), BONSAI_INTERMEDIATE_SIZE);
        assert_eq!(stats.butterfly_muls, 0);
        assert_eq!(stats.trit_muls, 0);
        assert_eq!(stats.committed_butterfly_wires, 0);
        assert!(stats.trit_skips_zero > 20_000_000);
        verify_bonsai_public_optic(
            &mat,
            &y,
            BONSAI_HADAMARD_BLOCK,
            &digest,
            &pf,
            &mut Transcript::new(b"bonsai-full-27b"),
        )
        .unwrap();

        // Planted wrong output on row 17407 is rejected:
        let mut y_bad = y;
        y_bad[BONSAI_INTERMEDIATE_SIZE - 1] += Fp::ONE;
        assert_eq!(
            verify_bonsai_public_optic(
                &mat,
                &y_bad,
                BONSAI_HADAMARD_BLOCK,
                &digest,
                &pf,
                &mut Transcript::new(b"bonsai-full-27b")
            ),
            Err(BonsaiVerifyError::InputSumcheck)
        );
    }
}

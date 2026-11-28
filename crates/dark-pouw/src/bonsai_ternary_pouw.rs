// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Five-plane `Dark-PoUW` for ternary-basis weights (`Ternary Bonsai` g128 format) under a
//! `d_LWE = 2048` Matrix-LWE over the exact RNS modulus `Q5 = 251 * 241 * 239 * 233 * 229` (`2^39.49`).
//!
//! - **Weights.** A Bonsai projection stores `W = t * s`: ternary codes `t in {-1, 0, 1}` in a blockwise
//!   Hadamard basis and one FP16 scale per `(output row, 128-input group)`. The group scales vary by about
//!   `+-15%` inside a row and are not rank one, so they cannot be moved to the activation side. [`IntWeight`]
//!   keeps them as small integer ratios: `W_int[k, n] = t[n, k] * q[n, g]` with
//!   `q = round(s[n, g] / mean_g s[n, g] * lq)` and a per-column float scale `mean_g s[n, g] / lq` applied
//!   after decryption. `lq = 1` is the pure-ternary case.
//! - **Rotation.** The activation-side transform `x -> H_1024 (signs * x)` is linear, so each custodian applies
//!   it to its own additive share ([`signed_fwht_fp61`]): no communication and no multiplications.
//! - **Encryption.** `B = A * S + Delta * X + E mod Q5`, `A` expanded from a public seed, `S = S_0 + S_1 + S_2`
//!   with ternary shares, three independent noise draws (`|e| <= 3`). A key refuses more than [`SAMPLE_CAP5`]
//!   rows. Core-SVP (`spikes/compact_mlwe_lwe_estimate.py` with `q = Q5`, `n = 2048`, `m <= 2^16`):
//!   `beta = 494`, 144 bits classical, 131 bits quantum.
//! - **Planes.** The miner works on the five residue planes of `B` and `W_int`, which are exactly
//!   `Z_{Q5} ~= prod GF(p_t)`: CRT of the five plane products is `B * W_int mod Q5`, all that decryption needs.
//!   Stacking several projections that read the same activation (`[W_gate | W_up]`) into one weight makes the
//!   encryption, `seed_a` expansion, commitment and left-operand packing happen once.
//! - **Settlement.** Five byte planes cannot pin the integer product (`|B W| ~ 2^57`). The miner also returns
//!   the lift `Z` with `B * W = Y5 + Q5 * Z` over `Z` (from one `i64` high-limb GEMM, [`lift_quotient`]); the
//!   public check [`settle_q5_lift`] range-checks `B`, `Y5`, `Z` and runs Freivalds for that identity modulo
//!   `p61` (one `B61Ext5` probe) and `M61` (three probes). All terms stay below `p61 * M61 / 2`, so passing
//!   both pins the integer identity and hence `Y5 = B * W mod Q5`.
//! - **Decryption.** Custodian `p` holds the offline hint `U_p = S_p * W_int` and turns the `T` active rows of
//!   `Y5` into a share of `Delta * X W + E W`; the generic joint rounding ([`JointRoundParams`]) yields `Fp61`
//!   shares of `X W`. `Delta` is the smallest power of two whose Bernstein tail bound on `|E W| >= Delta / 4`,
//!   unioned over all decrypted entries, is below `2^-64` for the actual column norms of `W_int`.

use crate::cheater::solve_plane_honest;
use crate::compact_mlwe::{noise_stream, sample_noise, SampleCapExceeded};
use crate::field::Prime;
use crate::par::par_map;
use crate::pouw::{DigestMode, Dims, Header, Job, TranscriptMode};
use crate::proof_freivalds::{prove_winning_tile, verify_winning_tile, WinningTileProof, M61};
use crate::subring_ct_pt::JointRoundParams;
use crate::xof::{ds, BatchCounter, Digest, FieldStream, SeedSource, Ts};
use hfhss_benches::{add_p61, reduce_p61_u128, B61Ext5, P61};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

pub const PRIMES5: [u32; 5] = [251, 241, 239, 233, 229];
pub const Q5: u64 = 251 * 241 * 239 * 233 * 229; // 771,400,770,593 (~2^39.489)
pub const H5: u64 = (Q5 - 1) / 2;
pub const D_LWE5: usize = 2048;
pub const SAMPLE_CAP5: u64 = 1 << 16;
pub const HADAMARD_BLOCK: usize = 1024;
pub const GROUP: usize = 128;
pub const TILE_R5: usize = 128;
/// Largest admissible per-call decryption failure probability (`log2`, union over all entries).
pub const DEC5_FAIL_LOG2_MAX: f64 = -64.0;
/// High-limb shift of the miner's quotient lift (`B = B_hi * 2^LIFT_SHIFT + B_lo`).
pub const LIFT_SHIFT: u32 = 8;

pub fn primes5() -> Vec<Prime> {
    PRIMES5.iter().map(|&p| Prime::new(p)).collect()
}

/// Exact CRT `Z_{Q5} ~= prod_t GF(p_t)` with precomputed idempotents `c_t = (Q5 / p_t) * ((Q5 / p_t)^{-1} mod p_t)`.
#[derive(Clone, Debug)]
pub struct Crt5 {
    coef: [u64; 5],
}

impl Default for Crt5 {
    fn default() -> Self {
        Self::new()
    }
}

impl Crt5 {
    pub fn new() -> Self {
        let coef = std::array::from_fn(|t| {
            let p = PRIMES5[t] as u64;
            let m = Q5 / p;
            let inv = (1..p).find(|&x| (m % p) * x % p == 1).expect("coprime");
            ((m as u128 * inv as u128) % Q5 as u128) as u64
        });
        Self { coef }
    }

    /// Centered representative in `(-H5, H5]` of the unique `x mod Q5` with `x = res[t] mod p_t`.
    #[inline]
    pub fn reconstruct_centered(&self, res: &[u32; 5]) -> i64 {
        // `sum_t res_t * c_t < 5 * 251 * 2^39.5 < 2^51`: exact in `u64`.
        let s = res.iter().zip(&self.coef).fold(0u64, |acc, (&r, &c)| acc + (r as u64) * c) % Q5;
        if s > H5 { s as i64 - Q5 as i64 } else { s as i64 }
    }
}

// ---------------------------------------------------------------------------------------------------------
// Rotation
// ---------------------------------------------------------------------------------------------------------

#[inline]
fn sub_p61_local(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P61 - b }
}

/// In-place `x <- H_block (signs * x)` over `Fp61` (unnormalized Sylvester order), blockwise along `x`.
/// Linear, so applying it to every custodian's additive share yields shares of the rotated vector.
pub fn signed_fwht_fp61(x: &mut [u64], signs: &[i8], block: usize) {
    assert!(block.is_power_of_two() && x.len() % block == 0 && signs.len() == x.len());
    for (v, &s) in x.iter_mut().zip(signs) {
        if s < 0 && *v != 0 {
            *v = P61 - *v;
        }
    }
    for blk in x.chunks_exact_mut(block) {
        let mut h = 1;
        while h < block {
            for base in (0..block).step_by(2 * h) {
                for i in base..base + h {
                    let (a, b) = (blk[i], blk[i + h]);
                    blk[i] = add_p61(a, b);
                    blk[i + h] = sub_p61_local(a, b);
                }
            }
            h *= 2;
        }
    }
}

/// In-place `x <- H_block (signs * x) / sqrt(block)` in `f32` (the Bonsai runtime rotation).
pub fn signed_fwht_f32(x: &mut [f32], signs: &[i8], block: usize) {
    assert!(block.is_power_of_two() && x.len() % block == 0 && signs.len() == x.len());
    for (v, &s) in x.iter_mut().zip(signs) {
        if s < 0 {
            *v = -*v;
        }
    }
    let norm = 1.0 / (block as f32).sqrt();
    for blk in x.chunks_exact_mut(block) {
        let mut h = 1;
        while h < block {
            for base in (0..block).step_by(2 * h) {
                for i in base..base + h {
                    let (a, b) = (blk[i], blk[i + h]);
                    blk[i] = a + b;
                    blk[i + h] = a - b;
                }
            }
            h *= 2;
        }
        for v in blk.iter_mut() {
            *v *= norm;
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// Weights
// ---------------------------------------------------------------------------------------------------------

#[inline]
pub fn f16_to_f32(h: u16) -> f32 {
    let sign = ((h >> 15) as u32) << 31;
    let exp = ((h >> 10) & 0x1f) as u32;
    let man = (h & 0x3ff) as u32;
    let bits = if exp == 0 {
        if man == 0 {
            sign
        } else {
            let mut e = 127 - 15 + 1;
            let mut m = man;
            while m & 0x400 == 0 {
                m <<= 1;
                e -= 1;
            }
            sign | ((e as u32) << 23) | ((m & 0x3ff) << 13)
        }
    } else if exp == 31 {
        sign | 0x7f80_0000 | (man << 13)
    } else {
        sign | ((exp + 127 - 15) << 23) | (man << 13)
    };
    f32::from_bits(bits)
}

/// One Bonsai MLX affine-2-bit projection exactly as stored: `rows x cols` (output x input), 16 codes per
/// `u32` word (lane `j` = bits `2j..2j+2`), FP16 `scales` and `biases` per `(row, 128-group)`.
pub struct BonsaiPacked<'a> {
    pub rows: usize,
    pub cols: usize,
    pub words: &'a [u32],
    pub scales: &'a [u16],
    pub biases: &'a [u16],
}

impl BonsaiPacked<'_> {
    /// Ternary codes `t = q - 1` (row-major `rows x cols`) and `f32` group scales; rejects anything that is not
    /// exactly ternary (`code 3`, or `bias != -scale`).
    pub fn ternary(&self) -> Result<(Vec<i8>, Vec<f32>), String> {
        let (n, k) = (self.rows, self.cols);
        if k % GROUP != 0 || self.words.len() != n * k / 16 || self.scales.len() != n * k / GROUP || self.biases.len() != self.scales.len() {
            return Err("Bonsai tensor shapes do not match".into());
        }
        for (&s, &b) in self.scales.iter().zip(self.biases) {
            if s ^ 0x8000 != b && !(s & 0x7fff == 0 && b & 0x7fff == 0) {
                return Err("bias != -scale: not a ternary affine block".into());
            }
        }
        let rows = par_map(n, |r| {
            let mut out = vec![0i8; k];
            for (w, &word) in self.words[r * k / 16..(r + 1) * k / 16].iter().enumerate() {
                for lane in 0..16 {
                    out[16 * w + lane] = ((word >> (2 * lane)) & 3) as i8 - 1;
                }
            }
            out
        });
        let codes = rows.concat();
        if codes.iter().any(|&c| c > 1) {
            return Err("code 3 present: not ternary".into());
        }
        Ok((codes, self.scales.iter().map(|&h| f16_to_f32(h)).collect()))
    }
}

/// Integer weight `W_int in [-127, 127]^{K x N}` (row-major, input-major) with per-column float scales.
#[derive(Clone)]
pub struct IntWeight {
    pub name: String,
    pub k: usize,
    pub n: usize,
    pub w: Vec<i8>,
    pub col_scale: Vec<f32>,
    pub lq: u32,
    /// Exact `max_n sum_k W[k, n]^2`, `max |W|` and `max_n sum_k |W[k, n]|`.
    pub col_l2sq_max: u64,
    pub wmax: u32,
    pub col_l1_max: u64,
    /// Mean relative error of the integer group scale `|lq_ratio - s / mean_s|` (diagnostic).
    pub scale_rel_err_rms: f64,
}

impl IntWeight {
    /// `W_int[k, n] = t[n, k] * q[n, g]`, `q = clamp(round(s[n, g] / mean_g s[n, g] * lq), 1, 127)`.
    pub fn from_ternary(name: &str, codes_nk: &[i8], scales: &[f32], n: usize, k: usize, lq: u32) -> Self {
        assert!(lq >= 1 && lq <= 100);
        let groups = k / GROUP;
        assert_eq!(codes_nk.len(), n * k);
        assert_eq!(scales.len(), n * groups);
        let mut q = vec![0i8; n * groups];
        let mut col_scale = vec![0f32; n];
        let mut err2 = 0f64;
        for r in 0..n {
            let row = &scales[r * groups..(r + 1) * groups];
            let mean = row.iter().map(|&s| s as f64).sum::<f64>() / groups as f64;
            col_scale[r] = (mean / lq as f64) as f32;
            for (g, &s) in row.iter().enumerate() {
                let ratio = if mean > 0.0 { s as f64 / mean } else { 0.0 };
                let qi = (ratio * lq as f64).round().clamp(1.0, 127.0);
                err2 += (qi / lq as f64 - ratio).powi(2);
                q[r * groups + g] = qi as i8;
            }
        }
        // Transpose to input-major `K x N`.
        let w_rows = par_map(k, |kk| {
            let g = kk / GROUP;
            (0..n).map(|r| codes_nk[r * k + kk] * q[r * groups + g]).collect::<Vec<i8>>()
        });
        let w = w_rows.concat();
        let mut iw = Self {
            name: name.to_string(), k, n, w, col_scale, lq, col_l2sq_max: 0, wmax: 0, col_l1_max: 0,
            scale_rel_err_rms: (err2 / (n * groups) as f64).sqrt(),
        };
        iw.recompute_norms();
        iw
    }

    fn recompute_norms(&mut self) {
        let (k, n) = (self.k, self.n);
        let mut l2 = vec![0u64; n];
        let mut l1 = vec![0u64; n];
        let mut wmax = 0u32;
        for kk in 0..k {
            for (j, &v) in self.w[kk * n..(kk + 1) * n].iter().enumerate() {
                let a = v.unsigned_abs() as u64;
                l2[j] += a * a;
                l1[j] += a;
                wmax = wmax.max(a as u32);
            }
        }
        self.col_l2sq_max = l2.into_iter().max().unwrap_or(0);
        self.col_l1_max = l1.into_iter().max().unwrap_or(0);
        self.wmax = wmax;
    }

    /// Column concatenation `[W_a | W_b | ...]` of weights that read the same activation.
    pub fn hstack(name: &str, parts: &[&IntWeight]) -> Self {
        let k = parts[0].k;
        assert!(parts.iter().all(|p| p.k == k));
        let n: usize = parts.iter().map(|p| p.n).sum();
        let mut w = Vec::with_capacity(k * n);
        for kk in 0..k {
            for p in parts {
                w.extend_from_slice(&p.w[kk * p.n..(kk + 1) * p.n]);
            }
        }
        let col_scale = parts.iter().flat_map(|p| p.col_scale.iter().copied()).collect();
        let err = (parts.iter().map(|p| p.scale_rel_err_rms.powi(2) * p.n as f64).sum::<f64>() / n as f64).sqrt();
        let mut iw = Self {
            name: name.to_string(), k, n, w, col_scale, lq: parts[0].lq, col_l2sq_max: 0, wmax: 0, col_l1_max: 0,
            scale_rel_err_rms: err,
        };
        iw.recompute_norms();
        iw
    }

    /// The five residue planes `W_int mod p_t` (`K x N` bytes each).
    pub fn residue_planes(&self, primes: &[Prime]) -> Vec<Vec<u8>> {
        par_map(primes.len(), |t| self.w.iter().map(|&v| primes[t].from_i64(v as i64) as u8).collect())
    }
}

// ---------------------------------------------------------------------------------------------------------
// Exact blocked integer GEMM (`i32 x i32 -> i64`)
// ---------------------------------------------------------------------------------------------------------

const GEMM_TB: usize = 32;
const GEMM_NB: usize = 256;

/// `C[t][j] = sum_k A[t][k] * W[k][j]` exactly in `i64` for `A` given transposed (`at` is `kdim x t`).
/// The caller guarantees `kdim * max|a| * max|w| < 2^63`.
pub fn gemm_at_w_i64<W: Copy + Into<i32> + Sync>(at: &[i32], t: usize, kdim: usize, w: &[W], n: usize) -> Vec<i64> {
    assert_eq!(at.len(), kdim * t);
    assert_eq!(w.len(), kdim * n);
    let (tb_cnt, nb_cnt) = (t.div_ceil(GEMM_TB), n.div_ceil(GEMM_NB));
    let blocks = par_map(tb_cnt * nb_cnt, |blk| {
        let (tb, nb) = (blk / nb_cnt, blk % nb_cnt);
        let (t0, t1) = (tb * GEMM_TB, ((tb + 1) * GEMM_TB).min(t));
        let (n0, n1) = (nb * GEMM_NB, ((nb + 1) * GEMM_NB).min(n));
        let (tl, nl) = (t1 - t0, n1 - n0);
        let mut acc = vec![0i64; tl * nl];
        let mut wrow = vec![0i32; nl];
        for kk in 0..kdim {
            for (dst, &src) in wrow.iter_mut().zip(&w[kk * n + n0..kk * n + n1]) {
                *dst = src.into();
            }
            let arow = &at[kk * t + t0..kk * t + t1];
            for (tt, &a) in arow.iter().enumerate() {
                if a == 0 {
                    continue;
                }
                let a = a as i64;
                for (c, &wv) in acc[tt * nl..(tt + 1) * nl].iter_mut().zip(&wrow) {
                    *c += a * (wv as i64);
                }
            }
        }
        acc
    });
    let mut out = vec![0i64; t * n];
    for (blk, acc) in blocks.into_iter().enumerate() {
        let (tb, nb) = (blk / nb_cnt, blk % nb_cnt);
        let (t0, n0) = (tb * GEMM_TB, nb * GEMM_NB);
        let nl = (n - n0).min(GEMM_NB);
        for (tt, row) in acc.chunks_exact(nl).enumerate() {
            out[(t0 + tt) * n + n0..(t0 + tt) * n + n0 + nl].copy_from_slice(row);
        }
    }
    out
}

fn transpose_i32(a: &[i32], rows: usize, cols: usize) -> Vec<i32> {
    let mut out = vec![0i32; rows * cols];
    for r in 0..rows {
        for c in 0..cols {
            out[c * rows + r] = a[r * cols + c];
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------------------
// Matrix-LWE over `Q5`
// ---------------------------------------------------------------------------------------------------------

/// Three custodian ternary shares `S_p in {-1, 0, 1}^{D_LWE5 x K}` of one key, its batch counter and sample budget.
pub struct Mlwe5Key {
    pub k: usize,
    pub shares: [Vec<i8>; 3],
    batches: BatchCounter,
    rows_used: AtomicU64,
}

impl Mlwe5Key {
    /// Dealer keygen: each share coordinate is `-1` / `+1` w.p. `1/6` each, else `0` (`Var(s) = 1` summed).
    pub fn keygen_3custodian(k: usize, seeds: &SeedSource) -> Self {
        let seed = seeds.draw(b"mlwe5/keygen");
        let shares = std::array::from_fn(|party| {
            par_map(D_LWE5, |d| {
                let mut h = Ts::new(ds::KEYGEN);
                h.absorb(&seed).absorb(b"mlwe5_sk").absorb_u32(party as u32).absorb_u32(d as u32);
                let mut st = h.reader();
                (0..k).map(|_| match st.next_mod(6) { 0 => -1i8, 1 => 1i8, _ => 0i8 }).collect::<Vec<i8>>()
            })
            .concat()
        });
        Self { k, shares, batches: BatchCounter::default(), rows_used: AtomicU64::new(0) }
    }

    pub fn rows_used(&self) -> u64 {
        self.rows_used.load(Ordering::SeqCst)
    }

    pub fn batches_issued(&self) -> u64 {
        self.batches.issued()
    }

    /// 3-custodian encryption of additive integer shares (`sum_p m_shares[idx][p] = X[idx]`, `X` row-major
    /// `t_tok x K`). Custodian `p` forms `A * S_p + Delta * m_p + e_p mod Q5` with its own noise seed; the
    /// three bodies are summed. Takes the next batch index and charges `t_tok` rows against [`SAMPLE_CAP5`]
    /// before any work. Returns the ciphertext and the per-custodian wall-clock in milliseconds.
    pub fn encrypt_3custodian_shares(
        &self,
        m_shares: &[[i128; 3]],
        t_tok: usize,
        jr: &JointRoundParams,
        seeds: &SeedSource,
    ) -> Result<(Mlwe5Ct, [f64; 3]), SampleCapExceeded> {
        let k = self.k;
        assert_eq!(m_shares.len(), t_tok * k);
        assert_eq!(jr.q, Q5);
        let req = t_tok as u64;
        self.rows_used
            .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |used| used.checked_add(req).filter(|&n| n <= SAMPLE_CAP5))
            .map_err(|used| SampleCapExceeded { requested_rows: req, rows_used: used, cap: SAMPLE_CAP5 })?;
        let (seed_a, seed_e, batch) = (seeds.draw(b"mlwe5/seed_a"), seeds.draw3(b"mlwe5/seed_e"), self.batches.next());
        let a_mat = expand_a5(&seed_a, batch, t_tok);
        let (a_lo_t, a_hi_t) = split_a_transposed(&a_mat, t_tok);
        let delta = jr.delta() as i128;
        let mut body = vec![0u64; t_tok * k];
        let mut party_ms = [0f64; 3];
        for (p, share) in self.shares.iter().enumerate() {
            let tp = Instant::now();
            // `|A_limb S_p| <= 2048 * 2^20 < 2^31` per limb.
            let lo = gemm_at_w_i64(&a_lo_t, t_tok, D_LWE5, share, k);
            let hi = gemm_at_w_i64(&a_hi_t, t_tok, D_LWE5, share, k);
            let rows = par_map(t_tok, |t| {
                let mut st = noise_stream(&seed_e[p], p, &seed_a, batch, t);
                (0..k)
                    .map(|col| {
                        let idx = t * k + col;
                        let as_p = (hi[idx] as i128) * (1i128 << 20) + lo[idx] as i128;
                        let e_p = sample_noise(&mut st) as i128;
                        (as_p + delta * m_shares[idx][p] + e_p).rem_euclid(Q5 as i128) as u64
                    })
                    .collect::<Vec<u64>>()
            });
            for (dst, src) in body.iter_mut().zip(rows.concat()) {
                *dst = (*dst + src) % Q5;
            }
            party_ms[p] = tp.elapsed().as_secs_f64() * 1e3;
        }
        Ok((Mlwe5Ct { t_tok, k, seed_a, batch, b_body: body }, party_ms))
    }
}

/// Public `A in Z_{Q5}^{t_tok x D_LWE5}` of batch `batch`.
pub fn expand_a5(seed_a: &Digest, batch: u64, t_tok: usize) -> Vec<u64> {
    par_map(t_tok, |t| {
        let mut ha = Ts::new(ds::KEYGEN);
        ha.absorb(seed_a).absorb(b"mlwe5_a").absorb_u64(batch).absorb_u32(t as u32);
        let mut st = ha.reader();
        (0..D_LWE5).map(|_| st.next_below(Q5)).collect::<Vec<u64>>()
    })
    .concat()
}

/// `A = A_hi * 2^20 + A_lo` (`A_lo, A_hi < 2^20`), both transposed to `D_LWE5 x t_tok`.
fn split_a_transposed(a: &[u64], t_tok: usize) -> (Vec<i32>, Vec<i32>) {
    let lo: Vec<i32> = a.iter().map(|&v| (v & 0xF_FFFF) as i32).collect();
    let hi: Vec<i32> = a.iter().map(|&v| (v >> 20) as i32).collect();
    (transpose_i32(&lo, t_tok, D_LWE5), transpose_i32(&hi, t_tok, D_LWE5))
}

#[derive(Clone)]
pub struct Mlwe5Ct {
    pub t_tok: usize,
    pub k: usize,
    pub seed_a: Digest,
    pub batch: u64,
    pub b_body: Vec<u64>, // t_tok x k in [0, Q5)
}

impl Mlwe5Ct {
    /// `5` bytes per entry (`Q5 < 2^40`) plus `seed_a` and the batch index.
    pub fn wan_upload_bytes(&self) -> usize {
        32 + 8 + 5 * self.b_body.len()
    }

    pub fn centered(&self) -> Vec<i64> {
        self.b_body.iter().map(|&v| if v > H5 { v as i64 - Q5 as i64 } else { v as i64 }).collect()
    }

    /// Residue planes of the centered body zero-padded to `m_pad = ceil(T / pad) * pad` rows.
    pub fn planes_for_miner(&self, pad_multiple: usize, primes: &[Prime]) -> (Vec<Vec<u8>>, usize) {
        let m_pad = self.t_tok.div_ceil(pad_multiple) * pad_multiple;
        let bc = self.centered();
        let planes = par_map(primes.len(), |t| {
            let mut pl = vec![0u8; m_pad * self.k];
            for (dst, &v) in pl.iter_mut().zip(&bc) {
                *dst = primes[t].from_i64(v) as u8;
            }
            pl
        });
        (planes, m_pad)
    }
}

/// Offline custodian hint `U_p = S_p * W_int in Z^{D_LWE5 x N}` (`|U_p| <= K * 127 < 2^23`, exact `i32`).
pub struct Hint5 {
    pub n: usize,
    pub u: Vec<i32>,
}

impl Hint5 {
    pub fn precompute(key: &Mlwe5Key, p: usize, w: &IntWeight) -> Self {
        assert_eq!(key.k, w.k);
        let s_t: Vec<i32> = transpose_i32(&key.shares[p].iter().map(|&v| v as i32).collect::<Vec<_>>(), D_LWE5, w.k);
        let u64s = gemm_at_w_i64(&s_t, D_LWE5, w.k, &w.w, w.n);
        Self { n: w.n, u: u64s.into_iter().map(|v| v as i32).collect() }
    }

    pub fn bytes(&self) -> usize {
        4 * self.u.len()
    }
}

/// Bernstein bound (`log2`) on `Pr[|sum_k w_k e_k| >= tau]` for independent zero-mean `e_k` with
/// `Var(e) = 3/4`, `|e| <= 3` (three custodians' `+-1 w.p. 1/8` draws) and `sum w_k^2 = l2sq`, `|w_k| <= wmax`.
pub fn bernstein_tail_log2(l2sq: u64, wmax: u32, tau: f64) -> f64 {
    let v = 0.75 * l2sq as f64;
    let b = 3.0 * wmax as f64;
    1.0 - tau * tau / (2.0 * (v + b * tau / 3.0)) / std::f64::consts::LN_2
}

/// Public decryption plan of one projection: rounding parameters, failure bound and the largest admissible
/// `||X_t||_2` (Cauchy-Schwarz: `|X_t . W_n| <= ||X_t||_2 * sqrt(col_l2sq_max)` keeps every message in window).
#[derive(Clone, Copy, Debug)]
pub struct Dec5Plan {
    pub jr: JointRoundParams,
    pub fail_log2: f64,
    pub msg_abs_max: i64,
    pub x_l2_max: f64,
}

impl Dec5Plan {
    pub fn for_weight(w: &IntWeight, entries: usize) -> Self {
        for db in 4..=36u32 {
            let tau = ((1u64 << db) / 4 - 1) as f64;
            let fail = bernstein_tail_log2(w.col_l2sq_max, w.wmax, tau) + (entries.max(1) as f64).log2();
            if fail <= DEC5_FAIL_LOG2_MAX {
                let delta = 1u64 << db;
                let window = (H5 - delta / 2) / delta;
                let bias = window / 2;
                let jr = JointRoundParams::new(Q5, db, bias);
                let msg_abs_max = (-jr.msg_min()).min(jr.msg_max()) - 1;
                let x_l2_max = msg_abs_max as f64 / (w.col_l2sq_max as f64).sqrt();
                return Self { jr, fail_log2: fail, msg_abs_max, x_l2_max };
            }
        }
        panic!("no Delta <= 2^36 meets the 2^-64 decryption failure budget for {}", w.name);
    }
}

/// Release-mode guard: the union failure bound of a decryption of `entries` entries under this plan.
pub fn assert_dec5_budget(plan: &Dec5Plan, w: &IntWeight, entries: usize) {
    let tau = (plan.jr.delta() / 4 - 1) as f64;
    let fail = bernstein_tail_log2(w.col_l2sq_max, w.wmax, tau) + (entries.max(1) as f64).log2();
    assert!(fail <= DEC5_FAIL_LOG2_MAX, "decryption failure bound 2^{fail:.1} > 2^{DEC5_FAIL_LOG2_MAX} for {}", w.name);
}

/// 3-custodian distributed decryption of the `T` active rows `Y5` (centered, `T x N`) into `Fp61` shares of
/// `X * W_int`. Returns the shares and the per-custodian `A * U_p` wall-clock (ms) plus the joint-rounding time.
pub fn distributed_decrypt5(
    ct: &Mlwe5Ct,
    hints: &[Hint5; 3],
    y5_active: &[i64],
    w: &IntWeight,
    plan: &Dec5Plan,
    seeds: &SeedSource,
) -> (Vec<[u64; 3]>, [f64; 3], f64) {
    let (t_tok, n) = (ct.t_tok, w.n);
    assert_eq!(y5_active.len(), t_tok * n);
    assert!(hints.iter().all(|h| h.n == n));
    assert_dec5_budget(plan, w, t_tok * n);
    let jr = plan.jr;
    let a_mat = expand_a5(&ct.seed_a, ct.batch, t_tok);
    let (a_lo_t, a_hi_t) = split_a_transposed(&a_mat, t_tok);
    let mut neg_au: Vec<Vec<u64>> = Vec::with_capacity(3);
    let mut party_ms = [0f64; 3];
    for (p, hint) in hints.iter().enumerate() {
        let tp = Instant::now();
        // `|A_limb U_p| <= 2048 * 2^20 * 2^23 = 2^54`.
        let lo = gemm_at_w_i64(&a_lo_t, t_tok, D_LWE5, &hint.u, n);
        let hi = gemm_at_w_i64(&a_hi_t, t_tok, D_LWE5, &hint.u, n);
        neg_au.push(par_map(t_tok * n, |idx| {
            let au = (hi[idx] as i128) * (1i128 << 20) + lo[idx] as i128;
            (-au).rem_euclid(Q5 as i128) as u64
        }));
        party_ms[p] = tp.elapsed().as_secs_f64() * 1e3;
    }
    let tr = Instant::now();
    let mask_seed = {
        let base = seeds.draw(b"mlwe5/dec-mask");
        let mut h = Ts::new(ds::NOISE);
        h.absorb(&base).absorb(b"mlwe5/dec-mask").absorb(&ct.seed_a).absorb_u64(ct.batch);
        h.digest()
    };
    let len = t_tok * n;
    let out = par_map(len.div_ceil(64), |blk| {
        let (start, end) = (blk * 64, ((blk + 1) * 64).min(len));
        let mut hq = Ts::new(ds::NOISE);
        hq.absorb(&mask_seed).absorb(b"mlwe5_dist_q_blk").absorb_u64(blk as u64);
        let mut stq: FieldStream = hq.reader();
        let mut hp = Ts::new(ds::NOISE);
        hp.absorb(&mask_seed).absorb(b"mlwe5_dist_po2_blk").absorb_u64(blk as u64);
        let mut stp = hp.reader();
        (start..end)
            .map(|idx| {
                let y = y5_active[idx].rem_euclid(Q5 as i64) as u64;
                let u_arr = [jr.offset_share0((y + neg_au[0][idx]) % Q5), neg_au[1][idx], neg_au[2][idx]];
                jr.round_entry(idx, u_arr, &mut stq, &mut stp)
            })
            .collect::<Vec<_>>()
    })
    .concat();
    (out, party_ms, tr.elapsed().as_secs_f64() * 1e3)
}

// ---------------------------------------------------------------------------------------------------------
// Quotient lift and public settlement
// ---------------------------------------------------------------------------------------------------------

/// Miner-side lift: the integer `Z` with `B_c * W = Y5 + Q5 * Z`, from one high-limb `i64` GEMM
/// `B_hi * W` (`B_c = B_hi * 2^LIFT_SHIFT + B_lo`, `0 <= B_lo < 2^LIFT_SHIFT`): the dropped term satisfies
/// `|B_lo W| < 2^LIFT_SHIFT * ||W_n||_1 < Q5 / 2`, so rounding recovers `Z` exactly.
pub fn lift_quotient(b_c: &[i64], t_tok: usize, w: &IntWeight, y5: &[i64]) -> Vec<i32> {
    let (k, n) = (w.k, w.n);
    assert_eq!(b_c.len(), t_tok * k);
    assert_eq!(y5.len(), t_tok * n);
    let slack = (1u64 << LIFT_SHIFT) * w.col_l1_max;
    assert!(2 * slack < H5, "lift slack {slack} too close to Q5 / 2");
    let b_hi: Vec<i32> = b_c.iter().map(|&v| (v >> LIFT_SHIFT) as i32).collect();
    let b_hi_t = transpose_i32(&b_hi, t_tok, k);
    let y_hi = gemm_at_w_i64(&b_hi_t, t_tok, k, &w.w, n);
    par_map(t_tok * n, |idx| {
        let approx = (y_hi[idx] as i128) << LIFT_SHIFT;
        let diff = approx - y5[idx] as i128;
        let z = (diff + (diff.signum() * (Q5 as i128) / 2)) / (Q5 as i128);
        let resid = diff - z * Q5 as i128;
        assert!(resid.unsigned_abs() <= slack as u128, "plane outputs inconsistent with B * W");
        z as i32
    })
}

#[inline]
fn reduce_m61_u128(x: u128) -> u64 {
    let m = M61 as u128;
    let y = (x & m) + (x >> 61);
    let z = ((y & m) + (y >> 61)) as u64;
    if z >= M61 { z - M61 } else { z }
}

#[inline]
fn add_m61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 { s - M61 } else { s }
}

#[inline]
fn sub_mod(a: u64, b: u64, p: u64) -> u64 {
    if a >= b { a - b } else { a + p - b }
}

/// `W * v` over `B61Ext5` (`v` length `N`) for signed `W` (`K x N`): positive and negative parts accumulate
/// separately in `u128` limbs, 64 terms at a time.
fn w_times_ext5(w: &IntWeight, v: &[B61Ext5]) -> Vec<B61Ext5> {
    let n = w.n;
    par_map(w.k, |kk| {
        let row = &w.w[kk * n..(kk + 1) * n];
        let mut tot = [0u64; 5];
        for (rc, vc) in row.chunks(64).zip(v.chunks(64)) {
            let (mut pos, mut neg) = ([0u128; 5], [0u128; 5]);
            for (&s, vx) in rc.iter().zip(vc) {
                let a = s.unsigned_abs() as u128;
                let acc = if s >= 0 { &mut pos } else { &mut neg };
                for (dst, &limb) in acc.iter_mut().zip(&vx.0) {
                    *dst += a * limb as u128;
                }
            }
            for l in 0..5 {
                tot[l] = add_p61(tot[l], sub_mod(reduce_p61_u128(pos[l]), reduce_p61_u128(neg[l]), P61));
            }
        }
        B61Ext5(tot)
    })
}

fn w_times_m61x3(w: &IntWeight, v: &[[u64; 3]]) -> Vec<[u64; 3]> {
    let n = w.n;
    par_map(w.k, |kk| {
        let row = &w.w[kk * n..(kk + 1) * n];
        let mut tot = [0u64; 3];
        for (rc, vc) in row.chunks(64).zip(v.chunks(64)) {
            let (mut pos, mut neg) = ([0u128; 3], [0u128; 3]);
            for (&s, vx) in rc.iter().zip(vc) {
                let a = s.unsigned_abs() as u128;
                let acc = if s >= 0 { &mut pos } else { &mut neg };
                for (dst, &limb) in acc.iter_mut().zip(vx) {
                    *dst += a * limb as u128;
                }
            }
            for l in 0..3 {
                tot[l] = add_m61(tot[l], sub_mod(reduce_m61_u128(pos[l]), reduce_m61_u128(neg[l]), M61));
            }
        }
        tot
    })
}

#[inline]
fn res_p(v: i128, p: u64) -> u64 {
    v.rem_euclid(p as i128) as u64
}

/// Public settlement of `Y5 = B_c * W mod Q5` via the integer identity `B_c * W = Y5 + Q5 * Z`.
/// Hard range checks: `|B_c|, |Y5| <= H5`, `|Z| <= z_max`; then Freivalds modulo `p61` (one `B61Ext5`
/// probe) and `M61` (three probes) under challenges hashed from `context_bind`, the dims and all of `(Y5, Z)`.
pub fn settle_q5_lift(b_c: &[i64], w: &IntWeight, y5: &[i64], z: &[i32], t_tok: usize, context_bind: &Digest) -> bool {
    let (k, n) = (w.k, w.n);
    if b_c.len() != t_tok * k || y5.len() != t_tok * n || z.len() != t_tok * n || w.w.len() != k * n {
        return false;
    }
    if w.w.iter().any(|&v| v == i8::MIN) || b_c.iter().any(|&v| v.unsigned_abs() > H5) || y5.iter().any(|&v| v.unsigned_abs() > H5) {
        return false;
    }
    // `|B_c W| <= H5 * ||W_n||_1`; the identity bounds `|Z| <= (H5 * l1 + H5) / Q5 + 1`.
    let z_max = ((H5 as u128) * (w.col_l1_max as u128 + 1) / (Q5 as u128) + 1) as u64;
    if z.iter().any(|&v| v.unsigned_abs() as u64 > z_max) {
        return false;
    }
    let total_bound = (H5 as u128) * (w.col_l1_max as u128) + (H5 as u128) + (Q5 as u128) * (z_max as u128);
    if total_bound.checked_mul(2).is_none_or(|b| b >= (P61 as u128) * (M61 as u128)) {
        return false;
    }
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/q5-lift-settlement/v1").absorb(context_bind);
    h.absorb_u64(t_tok as u64).absorb_u64(k as u64).absorb_u64(n as u64).absorb_u64(Q5).absorb_u64(z_max);
    let mut buf = Vec::with_capacity(12 * 512);
    for (yc, zc) in y5.chunks(512).zip(z.chunks(512)) {
        buf.clear();
        for (&yv, &zv) in yc.iter().zip(zc) {
            buf.extend_from_slice(&yv.to_le_bytes());
            buf.extend_from_slice(&zv.to_le_bytes());
        }
        h.absorb(&buf);
    }
    let mut rd = h.reader();
    let v_p: Vec<B61Ext5> = (0..n).map(|_| B61Ext5(std::array::from_fn(|_| rd.next_below(P61)))).collect();
    let v_m: Vec<[u64; 3]> = (0..n).map(|_| std::array::from_fn(|_| rd.next_below(M61))).collect();

    let wv_p = w_times_ext5(w, &v_p);
    let wv_m = w_times_m61x3(w, &v_m);
    let rows_ok = par_map(t_tok, |t| {
        let (mut lhs_p, mut rhs_p) = (B61Ext5::ZERO, B61Ext5::ZERO);
        let (mut lhs_m, mut rhs_m) = ([0u64; 3], [0u64; 3]);
        for (kk, &b) in b_c[t * k..(t + 1) * k].iter().enumerate() {
            lhs_p = lhs_p.add(wv_p[kk].scale_base(res_p(b as i128, P61)));
            let bm = res_p(b as i128, M61) as u128;
            for l in 0..3 {
                lhs_m[l] = add_m61(lhs_m[l], reduce_m61_u128(bm * wv_m[kk][l] as u128));
            }
        }
        for j in 0..n {
            let x = y5[t * n + j] as i128 + (Q5 as i128) * (z[t * n + j] as i128);
            rhs_p = rhs_p.add(v_p[j].scale_base(res_p(x, P61)));
            let xm = res_p(x, M61) as u128;
            for l in 0..3 {
                rhs_m[l] = add_m61(rhs_m[l], reduce_m61_u128(xm * v_m[j][l] as u128));
            }
        }
        lhs_p == rhs_p && lhs_m == rhs_m
    });
    rows_ok.into_iter().all(|ok| ok)
}

// ---------------------------------------------------------------------------------------------------------
// One projection job: commit, mine, prove/verify a winning tile, CRT, lift, settle
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Default)]
pub struct Proj5Stats {
    pub label: String,
    pub dims: (usize, usize, usize),
    pub expand_ms: f64,
    pub commit_ms: f64,
    pub noise_ms: f64,
    pub mine_ms: f64,
    pub denoise_ms: f64,
    pub solve_wall_ms: f64,
    pub nonces_tried: u64,
    pub winners: u64,
    pub prove_tile_ms: f64,
    pub verify_tile_ms: f64,
    pub proof_cbor_bytes: usize,
    pub crt5_ms: f64,
    pub lift_ms: f64,
    pub settle_ms: f64,
    pub settle_ok: bool,
    pub download_y5_bytes: usize,
    pub settle_claim_z_bytes: usize,
}

/// Miner output of one projection: the `T` active rows of `Y5` (centered) and the settled lift `Z`.
pub struct Proj5Output {
    pub y5: Vec<i64>,
    pub z: Vec<i32>,
    pub proof: WinningTileProof,
    pub stats: Proj5Stats,
}

/// Mine one projection on its five planes and settle it publicly. `w_planes` are `w.residue_planes`.
pub fn mine_and_settle5(ct: &Mlwe5Ct, w: &IntWeight, w_planes: &[Vec<u8>], epoch_id: u64) -> Proj5Output {
    let primes = primes5();
    let mut st = Proj5Stats { label: w.name.clone(), ..Default::default() };
    let te = Instant::now();
    let (b_planes, m_pad) = ct.planes_for_miner(TILE_R5, &primes);
    let b_c = ct.centered();
    st.expand_ms = te.elapsed().as_secs_f64() * 1e3;

    let d = Dims { m: m_pad, k: w.k, n: w.n, r: TILE_R5 };
    st.dims = (d.m, d.k, d.n);
    let tc = Instant::now();
    let job = Job::commit(d, primes.clone(), b_planes, w_planes.to_vec());
    st.commit_ms = tc.elapsed().as_secs_f64() * 1e3;

    let subtiles = (primes.len() * d.transcript_subtiles()) as u64;
    let target = u64::MAX / (subtiles / 4).max(1);
    let mut h_sig = Ts::new(ds::LEAF);
    h_sig.absorb(b"bonsai-q5-precommit").absorb(w.name.as_bytes()).absorb_u64(epoch_id).absorb_u64(target);
    let sigma = h_sig.digest();
    let (mut hdr, mut outs) = (Header { sigma, eta: 0, root: job.root() }, Vec::new());
    let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
    for eta in 1u64.. {
        st.nonces_tried += 1;
        hdr = Header { sigma, eta, root: job.root() };
        let ts = Instant::now();
        let res = par_map(primes.len(), |t| solve_plane_honest(&job, &hdr, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target, true));
        st.solve_wall_ms += ts.elapsed().as_secs_f64() * 1e3;
        outs.clear();
        st.winners = 0;
        best.0 = u64::MAX;
        for (t, (c_out, ms, tm)) in res.into_iter().enumerate() {
            outs.push(c_out);
            st.noise_ms += tm.noise_ms;
            st.mine_ms += tm.mine_ms;
            st.denoise_ms += tm.denoise_ms;
            st.winners += ms.winners;
            if ms.best < best.0 {
                best = (ms.best, t, ms.best_at);
            }
        }
        if st.winners > 0 {
            break;
        }
    }
    let (_, bt, at) = best;
    let tp = Instant::now();
    let proof = prove_winning_tile(&job, &hdr, bt, at.0 as usize, at.1 as usize, at.2 as usize, at.3 as usize, at.4 as usize);
    st.prove_tile_ms = tp.elapsed().as_secs_f64() * 1e3;
    let tv = Instant::now();
    assert!(verify_winning_tile(&hdr, &d, &job.primes, &proof, DigestMode::TurboShake256, target), "winning tile rejected");
    st.verify_tile_ms = tv.elapsed().as_secs_f64() * 1e3;
    st.proof_cbor_bytes = proof.to_deterministic_cbor().len();

    let tcrt = Instant::now();
    let crt = Crt5::new();
    let active = ct.t_tok * w.n;
    let y5 = par_map(active, |idx| crt.reconstruct_centered(&std::array::from_fn(|t| outs[t][idx])));
    st.crt5_ms = tcrt.elapsed().as_secs_f64() * 1e3;

    let tl = Instant::now();
    let z = lift_quotient(&b_c, ct.t_tok, w, &y5);
    st.lift_ms = tl.elapsed().as_secs_f64() * 1e3;

    let tsl = Instant::now();
    st.settle_ok = settle_q5_lift(&b_c, w, &y5, &z, ct.t_tok, &job.root());
    st.settle_ms = tsl.elapsed().as_secs_f64() * 1e3;
    assert!(st.settle_ok, "public settlement rejected the honest miner");
    st.download_y5_bytes = 5 * active;
    st.settle_claim_z_bytes = 3 * active;
    Proj5Output { y5, z, proof, stats: st }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toy_weight(k: usize, n: usize, lq: u32, seed: u64) -> IntWeight {
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n * k / GROUP).map(|_| 0.01 * (0.85 + 0.3 * (next() % 1000) as f32 / 1000.0)).collect();
        IntWeight::from_ternary("toy", &codes, &scales, n, k, lq)
    }

    #[test]
    fn crt5_roundtrip_and_fwht_fp61_matches_f32() {
        let crt = Crt5::new();
        for &v in &[0i64, 1, -1, H5 as i64, -(H5 as i64) + 1, 123_456_789_012] {
            let res = std::array::from_fn(|t| v.rem_euclid(PRIMES5[t] as i64) as u32);
            assert_eq!(crt.reconstruct_centered(&res), v);
        }
        let signs: Vec<i8> = (0..2048).map(|i| if (i * 7 + 3) % 5 < 2 { -1 } else { 1 }).collect();
        let xi: Vec<i64> = (0..2048).map(|i| (i as i64 * 37 % 201) - 100).collect();
        let mut xf: Vec<f32> = xi.iter().map(|&v| v as f32).collect();
        let mut xp: Vec<u64> = xi.iter().map(|&v| v.rem_euclid(P61 as i64) as u64).collect();
        signed_fwht_f32(&mut xf, &signs, HADAMARD_BLOCK);
        signed_fwht_fp61(&mut xp, &signs, HADAMARD_BLOCK);
        for (f, p) in xf.iter().zip(&xp) {
            let s = if *p > P61 / 2 { -((P61 - p) as i64) } else { *p as i64 };
            assert!(((s as f32) / 32.0 - f).abs() < 1e-3);
        }
        // Shares rotate to shares of the rotation.
        let mut sh0: Vec<u64> = (0..2048).map(|i| (i as u64 * 0x9e37_79b9) % P61).collect();
        let mut sh1: Vec<u64> = xp.iter().zip(&sh0).map(|(&x, &a)| sub_mod(x, a, P61)).collect();
        let mut x_un: Vec<u64> = xi.iter().map(|&v| v.rem_euclid(P61 as i64) as u64).collect();
        signed_fwht_fp61(&mut x_un, &signs, HADAMARD_BLOCK);
        let mut x_twice = x_un.clone();
        signed_fwht_fp61(&mut sh0, &signs, HADAMARD_BLOCK);
        signed_fwht_fp61(&mut sh1, &signs, HADAMARD_BLOCK);
        signed_fwht_fp61(&mut x_twice, &signs, HADAMARD_BLOCK);
        for i in 0..2048 {
            assert_eq!(add_p61(sh0[i], sh1[i]), x_twice[i]);
        }
    }

    #[test]
    fn mlwe5_encrypt_mine_settle_decrypt_e2e_and_settlement_teeth() {
        let (k, n, t_tok) = (256usize, 256usize, 5usize);
        let w = toy_weight(k, n, 6, 7);
        let seeds = SeedSource::FixedForBenchmark(b"mlwe5-test");
        let key = Mlwe5Key::keygen_3custodian(k, &seeds);
        let plan = Dec5Plan::for_weight(&w, t_tok * n);
        assert!(plan.fail_log2 <= DEC5_FAIL_LOG2_MAX);
        let x: Vec<i64> = (0..t_tok * k).map(|i| ((i as i64 * 7919) % 61) - 30).collect();
        let x_l2 = (0..t_tok).map(|t| x[t * k..(t + 1) * k].iter().map(|&v| (v * v) as f64).sum::<f64>().sqrt()).fold(0.0, f64::max);
        assert!(x_l2 <= plan.x_l2_max);
        let shares: Vec<[i128; 3]> = x.iter().enumerate().map(|(i, &v)| {
            let a = ((i as i128 * 0x1234_5678_9abc) % (1i128 << 50)) - (1i128 << 49);
            let b = ((i as i128 * 0x0fed_cba9_8765) % (1i128 << 50)) - (1i128 << 49);
            [a, b, v as i128 - a - b]
        }).collect();
        let (ct, _) = key.encrypt_3custodian_shares(&shares, t_tok, &plan.jr, &seeds).unwrap();
        let planes = w.residue_planes(&primes5());
        let out = mine_and_settle5(&ct, &w, &planes, 1);
        assert!(out.stats.settle_ok && out.stats.winners > 0);

        let hints: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key, p, &w));
        let (sh, _, _) = distributed_decrypt5(&ct, &hints, &out.y5, &w, &plan, &seeds);
        for t in 0..t_tok {
            for j in 0..n {
                let want: i64 = (0..k).map(|kk| x[t * k + kk] * w.w[kk * n + j] as i64).sum();
                let s = sh[t * n + j].iter().fold(0u64, |a, &v| add_p61(a, v));
                let got = if s > P61 / 2 { -((P61 - s) as i64) } else { s as i64 };
                assert_eq!(got, want, "entry ({t}, {j})");
            }
        }

        // Teeth: a single wrong plane entry, a shifted lift, or an out-of-range `Z` all fail settlement.
        let b_c = ct.centered();
        let root = [9u8; 32];
        assert!(settle_q5_lift(&b_c, &w, &out.y5, &out.z, t_tok, &root));
        let mut y_bad = out.y5.clone();
        y_bad[17] += 1;
        assert!(!settle_q5_lift(&b_c, &w, &y_bad, &out.z, t_tok, &root));
        let mut y_wrap = out.y5.clone();
        let mut z_wrap = out.z.clone();
        if y_wrap[3] > 0 { y_wrap[3] -= Q5 as i64; z_wrap[3] += 1; } else { y_wrap[3] += Q5 as i64; z_wrap[3] -= 1; }
        assert!(!settle_q5_lift(&b_c, &w, &y_wrap, &z_wrap, t_tok, &root), "out-of-range Y5 accepted");
        let mut z_bad = out.z.clone();
        z_bad[5] += 1;
        assert!(!settle_q5_lift(&b_c, &w, &out.y5, &z_bad, t_tok, &root));
    }

    #[test]
    fn mlwe5_sample_cap_and_fresh_batches() {
        let w = toy_weight(128, 128, 1, 3);
        let key = Mlwe5Key::keygen_3custodian(128, &SeedSource::FixedForBenchmark(b"cap"));
        let plan = Dec5Plan::for_weight(&w, 128);
        let sh = vec![[0i128; 3]; 128];
        let (c1, _) = key.encrypt_3custodian_shares(&sh, 1, &plan.jr, &SeedSource::OsEntropy).unwrap();
        let (c2, _) = key.encrypt_3custodian_shares(&sh, 1, &plan.jr, &SeedSource::OsEntropy).unwrap();
        assert_ne!(c1.seed_a, c2.seed_a);
        assert_ne!(c1.batch, c2.batch);
        assert_ne!(c1.b_body, c2.b_body);
        // A `K = 1` key spends its whole budget in one call, then refuses the next row before doing any work.
        let thin = Mlwe5Key::keygen_3custodian(1, &SeedSource::FixedForBenchmark(b"cap1"));
        let all = vec![[0i128; 3]; SAMPLE_CAP5 as usize];
        thin.encrypt_3custodian_shares(&all, SAMPLE_CAP5 as usize, &plan.jr, &SeedSource::FixedForBenchmark(b"x")).unwrap();
        let err = thin.encrypt_3custodian_shares(&[[0i128; 3]], 1, &plan.jr, &SeedSource::FixedForBenchmark(b"y")).err().unwrap();
        assert_eq!((err.rows_used, err.cap), (SAMPLE_CAP5, SAMPLE_CAP5));
        assert_eq!(thin.batches_issued(), 1);
    }
}

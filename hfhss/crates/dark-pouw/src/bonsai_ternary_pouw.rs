// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Five-plane `Dark-PoUW` for ternary-basis weights (`Ternary Bonsai` g128 format) under a
//! `d_LWE = 2560` Matrix-LWE over the exact RNS modulus `Q5 = 251 * 241 * 239 * 233 * 229` (`2^39.49`).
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
//!   rows. The five-plane profile uses the same dimension and row cap as the six-plane Matrix-LWE profile.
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

use crate::barrett::Barrett;
use crate::cheater::{denoise_plane_honest, mine_plane_honest};
use crate::chain::{block_hash, verify_block, Block, BlockTemplate, GENESIS_PARENT};
use crate::weight_binding::WeightTree;
use crate::compact_mlwe::{noise_stream, sample_noise, SampleCapExceeded};
use crate::field::Prime;
use crate::limb_gemm::{gemm_at_w, split_limbs_transposed, transpose};
use crate::par::{par_chunks_mut, par_map};
use crate::pouw::{DigestMode, Dims, Header, Job, TranscriptMode};
use crate::proof_freivalds::{
    prove_winning_tile, res_i128_m61, res_i128_p61, signed_operand_digest, small_res, weight_digest_i8, Settled,
    SettledRelation, SettledStatement, SettlementMismatch, WinningTileProof, M61,
};
use crate::subring_ct_pt::JointRoundParams;
use crate::xof::{ds, BatchCounter, Digest, SeedSource, Ts};
use hfhss_benches::{add_p61, reduce_p61_u128, B61Ext5, P61};
use hfhss_wire::col_dispute::sha256_matrix::{
    build_col_dispute_matrix_tree, col_dispute_output_leaf, col_dispute_row_leaf, encode_bc_row_i40,
};
use std::time::Instant;

pub const PRIMES5: [u32; 5] = [251, 241, 239, 233, 229];
pub const Q5: u64 = 251 * 241 * 239 * 233 * 229; // 771,400,770,593 (~2^39.489)
pub const H5: u64 = (Q5 - 1) / 2;
pub const D_LWE5: usize = crate::compact_mlwe::D_LWE;
pub const SAMPLE_CAP5: u64 = 1 << 16;
pub const HADAMARD_BLOCK: usize = 1024;
pub const GROUP: usize = 128;
pub const TILE_R5: usize = 128;
/// Largest admissible per-call decryption failure probability (`log2`, union over all entries).
pub const DEC5_FAIL_LOG2_MAX: f64 = -64.0;
/// High-limb shift of the miner's quotient lift (`B = B_hi * 2^LIFT_SHIFT + B_lo`).
pub const LIFT_SHIFT: u32 = 8;
/// `A < Q5 < 2^40` enters the `i32` kernels as `A = A_hi * 2^A5_LIMB + A_lo`.
const A5_LIMB: u32 = 20;
/// Division-free reduction modulo `Q5` for `|x| < 2^80`.
const BQ5: Barrett = Barrett::new(Q5);
const TWO64_MOD_Q5: u64 = ((1u128 << 64) % Q5 as u128) as u64;

/// `x mod Q5` for any `i128` (`|x| = hi * 2^64 + lo`, each part below the Barrett input range).
#[inline(always)]
fn reduce_q5_any(x: i128) -> u64 {
    let u = x.unsigned_abs();
    let hi = BQ5.reduce_u128(BQ5.reduce_u128(u >> 64) as u128 * TWO64_MOD_Q5 as u128);
    let r = BQ5.reduce_u128(hi as u128 + (u as u64) as u128);
    if x < 0 && r != 0 { Q5 - r } else { r }
}

#[inline(always)]
fn add_q5(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q5 { s - Q5 } else { s }
}

/// Recombines the `2T x n` limb product `[A_lo | A_hi] * R` into `A * R` as `i128`.
#[inline(always)]
fn limb5_combine(c: &[i64], t_tok: usize, n: usize, t: usize, j: usize) -> i128 {
    c[t * n + j] as i128 + ((c[(t_tok + t) * n + j] as i128) << A5_LIMB)
}

/// `A^T` as `[A_lo | A_hi]` limbs, `D_LWE5 x 2T`.
fn a5_limbs_t(a_mat: &[u64], t_tok: usize) -> Vec<i32> {
    split_limbs_transposed(a_mat, t_tok, D_LWE5, A5_LIMB)
}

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

    /// A registered integer matrix with unit column scales.
    pub fn from_integers(k: usize, n: usize, w: Vec<i8>) -> Option<Self> {
        if n == 0 || k == 0 || k.checked_mul(n) != Some(w.len()) { return None; }
        let mut out = Self {
            name: "registered".into(), k, n, w, col_scale: vec![1.0; n], lq: 1,
            col_l2sq_max: 0, wmax: 0, col_l1_max: 0, scale_rel_err_rms: 0.0,
        };
        out.recompute_norms();
        Some(out)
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
// Matrix-LWE over `Q5`
// ---------------------------------------------------------------------------------------------------------

/// Three custodian ternary shares `S_p in {-1, 0, 1}^{D_LWE5 x K}` of one key, its batch counter and sample budget.
pub struct Mlwe5Key {
    pub k: usize,
    pub shares: [Vec<i8>; 3],
    batches: BatchCounter,
    rows_used: std::sync::Arc<crate::xof::RowLedger>,
}

impl Mlwe5Key {
    /// Custodian `party`'s share from its own seed alone: each coordinate is `-1` / `+1` w.p. `1/6` each, else `0`
    /// (`Var(s) = 1` summed over the three shares).
    pub fn keygen_share(k: usize, party: usize, own_seed: &Digest) -> Vec<i8> {
        let mut s = vec![0i8; D_LWE5 * k];
        par_chunks_mut(&mut s, k.max(1), |d, row| {
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(own_seed).absorb(b"mlwe5_sk").absorb_u32(party as u32).absorb_u32(d as u32);
            let mut st = h.reader();
            for v in row {
                *v = match st.next_mod(6) { 0 => -1, 1 => 1, _ => 0 };
            }
        });
        s
    }

    /// The three custodians' independent [`Mlwe5Key::keygen_share`] calls, one seed each.
    pub fn keygen_3custodian(k: usize, seeds: &SeedSource) -> Self {
        let own = seeds.draw3(b"mlwe5/keygen");
        let shares = std::array::from_fn(|party| Self::keygen_share(k, party, &own[party]));
        Self { k, shares, batches: BatchCounter::default(), rows_used: crate::xof::key_row_budget("bonsai-mlwe", &own, seeds.is_fixed_for_benchmark()) }
    }

    pub fn rows_used(&self) -> u64 {
        self.rows_used.used()
    }

    pub fn is_durable(&self) -> bool {
        self.rows_used.is_durable()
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
        self.rows_used.charge(req, SAMPLE_CAP5).map_err(|rows_used| SampleCapExceeded { requested_rows: req, rows_used, cap: SAMPLE_CAP5 })?;
        let (seed_a, seed_e, batch) = (seeds.draw(b"mlwe5/seed_a"), seeds.draw3(b"mlwe5/seed_e"), self.batches.next());
        assert!(
            seed_e.iter().all(|se| *se != seed_a),
            "Mlwe5 encryption noise seed must never equal public seed_a"
        );
        let at = a5_limbs_t(&expand_a5(&seed_a, batch, t_tok), t_tok);
        let delta = jr.delta() as i128;
        let mut body = vec![0u64; t_tok * k];
        let mut party_ms = [0f64; 3];
        for (p, share) in self.shares.iter().enumerate() {
            let tp = Instant::now();
            // `|A_limb S_p| <= 2560 * 2^20 < 2^32` per limb.
            let as_p: Vec<i64> = gemm_at_w(&at, 2 * t_tok, D_LWE5, share, k);
            par_chunks_mut(&mut body, k.max(1), |t, b_row| {
                let mut st = noise_stream(&seed_e[p], p, &seed_a, batch, t);
                for (col, dst) in b_row.iter_mut().enumerate() {
                    let e_p = sample_noise(&mut st) as i128;
                    // `|A S_p| < 2^52`, `Delta * (m mod Q5) < 2^37 * 2^40`: inside the `2^80` Barrett range.
                    let msg = delta * reduce_q5_any(m_shares[t * k + col][p]) as i128;
                    *dst = add_q5(*dst, BQ5.reduce_i128(limb5_combine(&as_p, t_tok, k, t, col) + msg + e_p));
                }
            });
            party_ms[p] = tp.elapsed().as_secs_f64() * 1e3;
        }
        Ok((Mlwe5Ct { t_tok, k, seed_a, batch, b_body: body }, party_ms))
    }
}

/// Public `A in Z_{Q5}^{t_tok x D_LWE5}` of batch `batch`.
pub fn expand_a5(seed_a: &Digest, batch: u64, t_tok: usize) -> Vec<u64> {
    let mut a = vec![0u64; t_tok * D_LWE5];
    par_chunks_mut(&mut a, D_LWE5, |t, row| {
        let mut ha = Ts::new(ds::KEYGEN);
        ha.absorb(seed_a).absorb(b"mlwe5_a").absorb_u64(batch).absorb_u32(t as u32);
        let mut st = ha.reader();
        for v in row {
            *v = st.next_below(Q5);
        }
    });
    a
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
        self.b_body.iter().map(|&v| v as i64 - (Q5 as i64) * ((v > H5) as i64)).collect()
    }

    /// Residue planes of the centered body zero-padded to `m_pad = ceil(T / pad) * pad` rows.
    pub fn planes_for_miner(&self, pad_multiple: usize, primes: &[Prime]) -> (Vec<Vec<u8>>, usize) {
        crate::compact_mlwe::validate_d_lwe_for_planes(D_LWE5, primes.len())
            .expect("D_LWE5 fails 128-bit security for requested plane count");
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
    /// [`weight_digest_i8`] of the `W_int` this hint was computed from; decryption requires the settled weight to match.
    pub w_digest: Digest,
}

impl Hint5 {
    pub fn precompute(key: &Mlwe5Key, p: usize, w: &IntWeight) -> Self {
        assert_eq!(key.k, w.k);
        assert!(w.k * 127 < (1 << 31), "U_p entries overflow i32");
        let s_t: Vec<i32> = transpose(&key.shares[p].iter().map(|&v| v as i32).collect::<Vec<_>>(), D_LWE5, w.k);
        let u: Vec<i32> = gemm_at_w(&s_t, D_LWE5, w.k, &w.w, w.n);
        Self { n: w.n, u, w_digest: weight_digest_i8(&w.w, w.k, w.n) }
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

/// 3-custodian distributed decryption of the `T` active rows of a settled `Y5` (centered, `T x N`) into `Fp61`
/// shares of `X * W_int`. Refuses a token whose statement is not this ciphertext times the weight the hints were
/// computed from. Returns the shares and the per-custodian `A * U_p` wall-clock (ms) plus the joint-rounding time.
pub fn distributed_decrypt5(
    ct: &Mlwe5Ct,
    hints: &[Hint5; 3],
    settled: &Settled<Vec<i64>>,
    w: &IntWeight,
    plan: &Dec5Plan,
    seeds: &SeedSource,
) -> Result<(Vec<[u64; 3]>, [f64; 3], f64), SettlementMismatch> {
    let (t_tok, n) = (ct.t_tok, w.n);
    let st = settled.statement();
    if st.relation != SettledRelation::Q5Lift || st.m != t_tok || st.k != ct.k || st.n != n || w.k != ct.k || st.a_abs_max != H5 || hints.iter().any(|h| h.n != n) {
        return Err(SettlementMismatch::Shape);
    }
    if hints.iter().any(|h| h.w_digest != st.w_digest) {
        return Err(SettlementMismatch::Weight);
    }
    if signed_operand_digest(&ct.centered(), t_tok, ct.k, H5) != st.a_digest {
        return Err(SettlementMismatch::Ciphertext);
    }
    let y5_active = settled.value();
    assert_dec5_budget(plan, w, t_tok * n);
    let jr = plan.jr;
    let at = a5_limbs_t(&expand_a5(&ct.seed_a, ct.batch, t_tok), t_tok);
    let mut neg_au: Vec<Vec<u64>> = Vec::with_capacity(3);
    let mut party_ms = [0f64; 3];
    for (p, hint) in hints.iter().enumerate() {
        let tp = Instant::now();
        // `|A_limb U_p| <= 2560 * 2^20 * 2^23 < 2^55`; `|A U_p| < 2^75`, inside the `2^80` Barrett range.
        let c: Vec<i64> = gemm_at_w(&at, 2 * t_tok, D_LWE5, &hint.u, n);
        let mut out = vec![0u64; t_tok * n];
        par_chunks_mut(&mut out, n.max(1), |t, row| {
            for (j, dst) in row.iter_mut().enumerate() {
                *dst = BQ5.reduce_i128(-limb5_combine(&c, t_tok, n, t, j));
            }
        });
        neg_au.push(out);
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
    let u0: Vec<u64> = (0..len)
        .map(|idx| {
            let y = small_res(y5_active[idx], Q5);
            jr.offset_share0(add_q5(y, neg_au[0][idx]))
        })
        .collect();
    let td_params = jr.to_threshold_params().expect("valid Q5 threshold decrypt params");
    let out = crate::threshold_decrypt::networked_round_phase_shares_3pc(
        &td_params,
        [&u0, &neg_au[1], &neg_au[2]],
        true,
        &mask_seed,
    )
    .expect("networked 3PC Ext2 threshold rounding failed");
    Ok((out, party_ms, tr.elapsed().as_secs_f64() * 1e3))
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
    let b_hi_t = transpose(&b_hi, t_tok, k);
    let y_hi: Vec<i64> = gemm_at_w(&b_hi_t, t_tok, k, &w.w, n);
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

/// Residue in `[0, p)` of a signed accumulator: `-r` maps to `p - r` (with `0` fixed).
#[inline]
fn res_signed_mod(x: i128, p: u64, reduce: impl Fn(u128) -> u64) -> u64 {
    let r = reduce(x.unsigned_abs());
    if x < 0 && r != 0 { p - r } else { r }
}

/// `W * v` over `B61Ext5` (`v` length `N`) for signed `W` (`K x N`): one branchless sign-extended `i128`
/// accumulator per limb, 64 terms at a time (akapug dpw-settle-lazy-fold: the per-term positive/negative
/// accumulator select was a data-dependent branch on every ternary weight; `|sum| <= 64 * 127 * (P61 - 1)
/// < 2^74` stays far inside `i128`, and the folded result is the identical residue).
fn w_times_ext5(w: &IntWeight, v: &[B61Ext5]) -> Vec<B61Ext5> {
    let n = w.n;
    par_map(w.k, |kk| {
        let row = &w.w[kk * n..(kk + 1) * n];
        let mut tot = [0u64; 5];
        for (rc, vc) in row.chunks(64).zip(v.chunks(64)) {
            let mut acc = [0i128; 5];
            for (&s, vx) in rc.iter().zip(vc) {
                let sv = s as i128;
                for (dst, &limb) in acc.iter_mut().zip(&vx.0) {
                    *dst = dst.wrapping_add(sv * limb.value() as i128);
                }
            }
            for l in 0..5 {
                tot[l] = add_p61(tot[l], res_signed_mod(acc[l], P61, reduce_p61_u128));
            }
        }
        B61Ext5::from_raw_u64s(tot).expect("canonical reduced limbs")
    })
}

/// Same branchless signed fold over `GF(M61)^3` probe columns (`|sum| < 2^74` in `i128`).
fn w_times_m61x3(w: &IntWeight, v: &[[u64; 3]]) -> Vec<[u64; 3]> {
    let n = w.n;
    par_map(w.k, |kk| {
        let row = &w.w[kk * n..(kk + 1) * n];
        let mut tot = [0u64; 3];
        for (rc, vc) in row.chunks(64).zip(v.chunks(64)) {
            let mut acc = [0i128; 3];
            for (&s, vx) in rc.iter().zip(vc) {
                let sv = s as i128;
                for (dst, &limb) in acc.iter_mut().zip(vx) {
                    *dst = dst.wrapping_add(sv * limb as i128);
                }
            }
            for l in 0..3 {
                tot[l] = add_m61(tot[l], res_signed_mod(acc[l], M61, reduce_m61_u128));
            }
        }
        tot
    })
}

/// Exact `max_n sum_k |W[k, n]|`, recomputed from the entries (the settlement does not trust the cached norm).
pub(crate) fn col_l1_max_of(w: &IntWeight) -> u64 {
    let mut l1 = vec![0u64; w.n];
    for row in w.w.chunks_exact(w.n.max(1)) {
        for (acc, &v) in l1.iter_mut().zip(row) {
            *acc += v.unsigned_abs() as u64;
        }
    }
    l1.into_iter().max().unwrap_or(0)
}

/// Fiat-Shamir probes of one `Q5`-lift settlement: hashed from the statement (context and the digests of
/// `B_c` and `W`), dims, `Q5`, `z_max` and every entry of `(Y5, Z)`.
fn q5_lift_probes(st: &SettledStatement, z_max: u64, y5: &[i64], z: &[i32]) -> (Vec<B61Ext5>, Vec<[u64; 3]>) {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/q5-lift-settlement/v2").absorb(&st.context).absorb(&st.a_digest).absorb(&st.w_digest);
    h.absorb_u64(st.m as u64).absorb_u64(st.k as u64).absorb_u64(st.n as u64).absorb_u64(Q5).absorb_u64(z_max);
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
    let v_p: Vec<B61Ext5> = (0..st.n).map(|_| rd.next_ext5()).collect();
    let v_m: Vec<[u64; 3]> = (0..st.n).map(|_| std::array::from_fn(|_| rd.next_below(M61))).collect();
    (v_p, v_m)
}

/// `PTJ1` input-row leaves (`dreggference/Bc-i40/v1`) of a centered `rows x k` matrix `B_c`, row `t` at leaf `t`.
/// `None` on a shape mismatch or an entry outside the signed 40-bit wire range.
pub fn q5_row_leaves(b_c: &[i64], rows: usize, k: usize) -> Option<Vec<Digest>> {
    if rows == 0 || k == 0 || b_c.len() != rows.checked_mul(k)? || u32::try_from(rows).is_err() {
        return None;
    }
    par_map(rows, |t| encode_bc_row_i40(&b_c[t * k..(t + 1) * k]).map(|row| col_dispute_row_leaf(t as u32, &row)))
        .into_iter()
        .collect()
}

/// `PTJ1` output leaves (`dreggference/Yq5/v1`) of a `rows x n` matrix with entries in `[0, Q5)`, cell
/// `(t, j)` at leaf `t * n + j`. `None` on a shape mismatch or an entry `>= Q5`.
pub fn q5_output_leaves(y5_mod_q5: &[u64], rows: usize, n: usize) -> Option<Vec<Digest>> {
    if rows == 0 || n == 0 || y5_mod_q5.len() != rows.checked_mul(n)? || u32::try_from(n).is_err() || u32::try_from(rows).is_err() {
        return None;
    }
    let per_row: Vec<Option<Vec<Digest>>> = par_map(rows, |t| {
        y5_mod_q5[t * n..(t + 1) * n]
            .iter()
            .enumerate()
            .map(|(j, &v)| (v < Q5).then(|| col_dispute_output_leaf(t as u32, j as u32, v)))
            .collect()
    });
    let mut out = Vec::with_capacity(rows * n);
    for row in per_row {
        out.extend(row?);
    }
    Some(out)
}

/// Root of the `PTJ1` SHA-256 matrix tree over `leaves` (zero-padded to a power of two).
pub fn q5_matrix_root(leaves: &[Digest]) -> Option<Digest> {
    build_col_dispute_matrix_tree(leaves, 0).map(|(root, _)| root)
}

/// The `Q5`-lift settlement's output commitment from the two `PTJ1` roots: binds the shape and
/// `(row_tree_root, output_tree_root)` together, so the output is committed as *the product of these rows*.
pub fn q5_lift_dispute_digest(rows: usize, k: usize, n: usize, row_tree_root: &Digest, output_tree_root: &Digest) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/q5-lift-output/v1")
        .absorb_u64(rows as u64)
        .absorb_u64(k as u64)
        .absorb_u64(n as u64)
        .absorb(row_tree_root)
        .absorb(output_tree_root);
    h.digest()
}

/// [`SettledStatement::output_digest`] of a [`SettledRelation::Q5Lift`] settlement of centered `B_c`
/// (`rows x k`) and centered `Y5` (`rows x n`, `|y| <= H5`): [`q5_lift_dispute_digest`] of the `PTJ1` row root
/// of `B_c` and output root of `Y5 mod Q5`. `None` on a shape or range violation.
pub fn q5_lift_output_digest(b_c: &[i64], y5: &[i64], rows: usize, k: usize, n: usize) -> Option<Digest> {
    if y5.len() != rows.checked_mul(n)? || y5.iter().any(|&v| v.unsigned_abs() > H5) {
        return None;
    }
    let row_root = q5_matrix_root(&q5_row_leaves(b_c, rows, k)?)?;
    let y_mod: Vec<u64> = y5.iter().map(|&v| v.rem_euclid(Q5 as i64) as u64).collect();
    let out_root = q5_matrix_root(&q5_output_leaves(&y_mod, rows, n)?)?;
    Some(q5_lift_dispute_digest(rows, k, n, &row_root, &out_root))
}

/// Public settlement of `Y5 = B_c * W mod Q5` via the integer identity `B_c * W = Y5 + Q5 * Z`.
/// Hard range checks: `|B_c|, |Y5| <= H5`, `|Z| <= z_max` (from the column `L1` norm of `W`, recomputed here);
/// then Freivalds modulo `p61` (one `B61Ext5` probe) and `M61` (three probes) under challenges hashed from the
/// statement (`context_bind` and the digests of `B_c` and `W` computed here), the dims and all of `(Y5, Z)`.
/// On success returns the settled `Y5` as a token for [`distributed_decrypt5`].
pub fn settle_q5_lift(
    b_c: &[i64], w: &IntWeight, y5: &[i64], z: &[i32], t_tok: usize, context_bind: &Digest,
) -> Option<Settled<Vec<i64>>> {
    let (k, n) = (w.k, w.n);
    if b_c.len() != t_tok * k || y5.len() != t_tok * n || z.len() != t_tok * n || w.w.len() != k * n {
        return None;
    }
    if w.w.iter().any(|&v| v == i8::MIN) || b_c.iter().any(|&v| v.unsigned_abs() > H5) || y5.iter().any(|&v| v.unsigned_abs() > H5) {
        return None;
    }
    let l1 = col_l1_max_of(w);
    // `|B_c W| <= H5 * ||W_n||_1`; the identity bounds `|Z| <= (H5 * l1 + H5) / Q5 + 1`.
    let z_max = ((H5 as u128) * (l1 as u128 + 1) / (Q5 as u128) + 1) as u64;
    if z.iter().any(|&v| v.unsigned_abs() as u64 > z_max) {
        return None;
    }
    let total_bound = (H5 as u128) * (l1 as u128) + (H5 as u128) + (Q5 as u128) * (z_max as u128);
    if total_bound.checked_mul(2).is_none_or(|b| b >= (P61 as u128) * (M61 as u128)) {
        return None;
    }
    let statement = SettledStatement {
        relation: SettledRelation::Q5Lift,
        m: t_tok, k, n, a_abs_max: H5,
        a_digest: signed_operand_digest(b_c, t_tok, k, H5),
        w_digest: weight_digest_i8(&w.w, k, n),
        output_digest: q5_lift_output_digest(b_c, y5, t_tok, k, n)?,
        context: *context_bind,
    };
    let (v_p, v_m) = q5_lift_probes(&statement, z_max, y5, z);

    let wv_p = w_times_ext5(w, &v_p);
    let wv_m = w_times_m61x3(w, &v_m);
    // Lazy multi-term folds (akapug dpw-settle-lazy-fold): both sides accumulate raw products in `u128`
    // limbs -- each `< 2^83`, 64 of them `< 2^89` -- and reduce once per 64-term chunk, instead of one
    // modular add per term. Same residues, bit for bit.
    let rows_ok = par_map(t_tok, |t| {
        let (mut lhs_p, mut rhs_p) = ([0u64; 5], [0u64; 5]);
        let (mut lhs_m, mut rhs_m) = ([0u64; 3], [0u64; 3]);
        for ((bc, wc), mc) in b_c[t * k..(t + 1) * k].chunks(64).zip(wv_p.chunks(64)).zip(wv_m.chunks(64)) {
            let (mut ap, mut am) = ([0u128; 5], [0u128; 3]);
            for ((&b, wp), wm_ch) in bc.iter().zip(wc).zip(mc) {
                let bp = small_res(b, P61) as u128;
                let bm = small_res(b, M61) as u128;
                for l in 0..5 {
                    ap[l] += bp * wp.0[l].value() as u128;
                }
                for l in 0..3 {
                    am[l] += bm * wm_ch[l] as u128;
                }
            }
            for l in 0..5 {
                lhs_p[l] = add_p61(lhs_p[l], reduce_p61_u128(ap[l]));
            }
            for l in 0..3 {
                lhs_m[l] = add_m61(lhs_m[l], reduce_m61_u128(am[l]));
            }
        }
        for (((yc, zc), vc), mc) in y5[t * n..(t + 1) * n]
            .chunks(64)
            .zip(z[t * n..(t + 1) * n].chunks(64))
            .zip(v_p.chunks(64))
            .zip(v_m.chunks(64))
        {
            let (mut rp, mut rm) = ([0u128; 5], [0u128; 3]);
            for (((&yv, &zv), vx), mx) in yc.iter().zip(zc).zip(vc).zip(mc) {
                let x = yv as i128 + (Q5 as i128) * (zv as i128);
                let xp = res_i128_p61(x) as u128;
                let xm = res_i128_m61(x) as u128;
                for l in 0..5 {
                    rp[l] += xp * vx.0[l].value() as u128;
                }
                for l in 0..3 {
                    rm[l] += xm * mx[l] as u128;
                }
            }
            for l in 0..5 {
                rhs_p[l] = add_p61(rhs_p[l], reduce_p61_u128(rp[l]));
            }
            for l in 0..3 {
                rhs_m[l] = add_m61(rhs_m[l], reduce_m61_u128(rm[l]));
            }
        }
        lhs_p == rhs_p && lhs_m == rhs_m
    });
    rows_ok.into_iter().all(|ok| ok).then(|| Settled::issue(y5.to_vec(), statement))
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
    /// Weight tree, registry record and randomized weight `W S` (one-time per registered weight in a deployment).
    pub randomize_ms: f64,
    /// `C S^{-1}` on every plane, once per job.
    pub derandomize_ms: f64,
}

/// Miner output of one projection: the settled `T` active rows of `Y5` (centered) and the lift `Z`.
pub struct Proj5Output {
    /// `Y5` with its settlement statement; the only form [`distributed_decrypt5`] accepts.
    pub settled: Settled<Vec<i64>>,
    pub z: Vec<i32>,
    pub proof: WinningTileProof,
    /// Winning challenge header (`sigma`, `eta`, `root`) and the ticket target the proof verifies against.
    pub header: Header,
    pub target: u64,
    /// The block this projection was mined as: its template (parent hash, height, target), nonce, root and proof.
    pub block: Block,
    pub stats: Proj5Stats,
}

/// Mine one projection on its five planes and settle it publicly, as a genesis block whose coinbase names the weight
/// and `epoch_id`. `w_planes` are `w.residue_planes`. See [`mine_and_settle5_on`] to extend a parent block.
pub fn mine_and_settle5(ct: &Mlwe5Ct, w: &IntWeight, w_planes: &[Vec<u8>], epoch_id: u64) -> Proj5Output {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"bonsai-q5-coinbase").absorb(w.name.as_bytes()).absorb_u64(epoch_id);
    mine_and_settle5_on(ct, w, w_planes, None, h.digest())
}

/// [`mine_and_settle5`] on the child template of `parent` (or a genesis template): `sigma` is derived from the parent's
/// hash, the height and the target ([`BlockTemplate::sigma`]), and the block verifies with [`verify_block`] against the
/// parent and the weight's registry record.
pub fn mine_and_settle5_on(ct: &Mlwe5Ct, w: &IntWeight, w_planes: &[Vec<u8>], parent: Option<&Block>, coinbase: Digest) -> Proj5Output {
    let primes = primes5();
    let mut st = Proj5Stats { label: w.name.clone(), ..Default::default() };
    let te = Instant::now();
    let (b_planes, m_pad) = ct.planes_for_miner(TILE_R5, &primes);
    let b_c = ct.centered();
    st.expand_ms = te.elapsed().as_secs_f64() * 1e3;

    let d = Dims { m: m_pad, k: w.k, n: w.n, r: TILE_R5 };
    st.dims = (d.m, d.k, d.n);
    // Register the weight directly (zero dense S_{t,j} expansion; admissibility verified via full-block,
    // off-diagonal sub-block, and Kronecker unfolding rank checks).
    let tr = Instant::now();
    let reg_planes = w.residue_planes(&primes);
    assert!(reg_planes.as_slice() == w_planes, "w_planes must match w.residue_planes");
    let wtree = WeightTree::commit(d.k, d.n, TILE_R5, &primes, w_planes);
    let registered = wtree.record.clone();
    st.randomize_ms = tr.elapsed().as_secs_f64() * 1e3;
    let tc = Instant::now();
    let job = Job::commit(d, primes.clone(), b_planes, w_planes.to_vec());
    st.commit_ms = tc.elapsed().as_secs_f64() * 1e3;

    let subtiles = (primes.len() * d.transcript_subtiles()) as u64;
    let target = u64::MAX / (subtiles / 4).max(1);
    let tmpl = match parent {
        Some(b) => BlockTemplate::child_of(b, coinbase, [0u8; 32], target),
        None => BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target, coinbase, tx_root: [0u8; 32] },
    };
    let (mut hdr, mut outs) = (tmpl.header(0, job.root()), Vec::new());
    let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
    for eta in 1u64.. {
        st.nonces_tried += 1;
        hdr = tmpl.header(eta, job.root());
        let ts = Instant::now();
        let res = par_map(primes.len(), |t| mine_plane_honest(&job, &hdr, t, TranscriptMode::ProductTile, DigestMode::TurboShake256, target, true));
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
    // The product is denoised once, for the winning nonce.
    let tdn = Instant::now();
    let c_primes = std::mem::take(&mut outs);
    outs = par_map(primes.len(), |t| denoise_plane_honest(&job, &hdr, t, c_primes[t].clone()));
    st.denoise_ms = tdn.elapsed().as_secs_f64() * 1e3;
    st.derandomize_ms = 0.0;
    let (_, bt, at) = best;
    let tp = Instant::now();
    let proof = prove_winning_tile(&job, &hdr, bt, at.0 as usize, at.1 as usize, at.2 as usize, at.3 as usize, at.4 as usize);
    let opening = wtree.open(&proof);
    st.prove_tile_ms = tp.elapsed().as_secs_f64() * 1e3;
    let tv = Instant::now();
    let block = Block { template: tmpl, eta: hdr.eta, root: hdr.root, proof: proof.clone(), opening };
    let (parent_hash, parent_height) = match parent {
        Some(b) => (block_hash(b), Some(b.template.height)),
        None => (GENESIS_PARENT, None),
    };
    // `target` is the difficulty rule for this job's size (E[winners] = 4 per nonce over the five planes).
    assert!(verify_block(&parent_hash, parent_height, target, &block, &d, &job.primes, DigestMode::TurboShake256, &registered), "winning block rejected");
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
    let settled = settle_q5_lift(&b_c, w, &y5, &z, ct.t_tok, &job.root());
    st.settle_ms = tsl.elapsed().as_secs_f64() * 1e3;
    st.settle_ok = settled.is_some();
    let settled = settled.expect("public settlement rejected the honest miner");
    st.download_y5_bytes = 5 * active;
    st.settle_claim_z_bytes = 3 * active;
    Proj5Output { settled, z, proof, header: hdr, target, block, stats: st }
}

// ---------------------------------------------------------------------------------------------------------
// Post-Hadamard activation quantization and modulus (plane-count) selection
// ---------------------------------------------------------------------------------------------------------

/// Residue primes of the 4..=7-plane moduli: the prefix of this list of length `p` is the `p`-plane modulus.
/// `PRIMES5` is the 5-prefix and `subring_ct_pt::Q_PT6` the 6-prefix.
pub const PRIMES7: [u32; 7] = [251, 241, 239, 233, 229, 227, 223];

/// Plane counts [`choose_planes`] considers.
pub const PLANES_RANGE: std::ops::RangeInclusive<usize> = 4..=7;

/// Product of the first `planes` entries of [`PRIMES7`].
pub fn modulus_of_planes(planes: usize) -> u64 {
    assert!((1..=PRIMES7.len()).contains(&planes));
    PRIMES7[..planes].iter().map(|&p| p as u64).product()
}

/// Width of the integer activation `x_int = round(H_1024 (signs * x) / 32 / step)` fed to the encryptor.
///
/// `Int8` is the shipped path: no guard beyond the existing [`Dec5Plan::x_l2_max`] ball, bound `||x||_inf <= 127`
/// only. `Int6` and `Int5` clamp to `[-31, 31]` / `[-15, 15]` and additionally carry the deterministic
/// Cauchy-Schwarz guard `||x_int||_2 <= 0.35 * x_max * sqrt(K)` ([`guard_activation`]), which is what lets the
/// message bound of [`choose_planes`] use `||x||_2 * ||W_n||_2` instead of `||x||_inf * ||W_n||_1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActQuant {
    Int8,
    Int6,
    Int5,
}

/// The guard is `400 * ||x||^2 <= CS_GUARD_NUM * x_max^2 * K` with `CS_GUARD_NUM / 400 = 0.35^2`.
pub const CS_GUARD_NUM: u128 = 49;
pub const CS_GUARD_DEN: u128 = 400;

impl ActQuant {
    pub const fn x_max(self) -> u64 {
        match self {
            ActQuant::Int8 => 127,
            ActQuant::Int6 => 31,
            ActQuant::Int5 => 15,
        }
    }

    /// Whether the deterministic Cauchy-Schwarz guard applies (and may be used in a message bound).
    pub const fn guarded(self) -> bool {
        !matches!(self, ActQuant::Int8)
    }

    /// Largest `||x_int||_2^2` the guard admits for a length-`k` row: `floor(0.35^2 * x_max^2 * k)`.
    pub fn l2sq_limit(self, k: usize) -> u64 {
        let xm = self.x_max() as u128;
        ((CS_GUARD_NUM * xm * xm * k as u128) / CS_GUARD_DEN) as u64
    }
}

fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let mut r = (n as f64).sqrt() as u128;
    while r * r > n {
        r -= 1;
    }
    while (r + 1) * (r + 1) <= n {
        r += 1;
    }
    r
}

/// Outcome of [`guard_activation`] on one row: coordinates clamped to `[-x_max, x_max]` and the integer
/// down-scale `num / 2^SCALE_SHIFT` applied afterwards (`num == 2^SCALE_SHIFT` means untouched).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ActGuard {
    pub clamped: usize,
    pub scale_num: u64,
    pub l2sq_before: u64,
    pub l2sq_after: u64,
}

pub const SCALE_SHIFT: u32 = 16;

impl ActGuard {
    pub fn scaled_down(&self) -> bool {
        self.scale_num < (1u64 << SCALE_SHIFT)
    }
}

/// `sum x_i^2`.
pub fn l2sq_i32(x: &[i32]) -> u64 {
    x.iter().map(|&v| (v as i64 * v as i64) as u64).sum()
}

/// `round(x_rot / step)` clamped to `[-x_max, x_max]` (non-finite inputs map to `0`). Call [`guard_activation`] on
/// each row of the result before encrypting it.
pub fn quantize_rotated(x_rot: &[f32], step: f32, q: ActQuant) -> Vec<i32> {
    let m = q.x_max() as f32;
    x_rot.iter().map(|&v| {
        let r = (v / step).round();
        if r.is_finite() { r.clamp(-m, m) as i32 } else { 0 }
    }).collect()
}

/// Make one activation row admissible before encryption: clamp to `[-x_max, x_max]`, then, for the guarded widths,
/// if `||x||_2^2` exceeds [`ActQuant::l2sq_limit`] multiply by `num / 2^16` and truncate toward zero. `num` is the
/// largest integer with `(num / 2^16)^2 * ||x||^2 <= limit`, so the result is inside the guard by construction
/// (integer arithmetic only; checked again before returning).
pub fn guard_activation(x: &mut [i32], q: ActQuant) -> ActGuard {
    let m = q.x_max() as i32;
    let mut clamped = 0usize;
    for v in x.iter_mut() {
        if *v > m || *v < -m {
            *v = (*v).clamp(-m, m);
            clamped += 1;
        }
    }
    let before = l2sq_i32(x);
    let one = 1u64 << SCALE_SHIFT;
    if !q.guarded() {
        return ActGuard { clamped, scale_num: one, l2sq_before: before, l2sq_after: before };
    }
    let limit = q.l2sq_limit(x.len());
    if before <= limit {
        return ActGuard { clamped, scale_num: one, l2sq_before: before, l2sq_after: before };
    }
    let num = isqrt_u128(((limit as u128) << (2 * SCALE_SHIFT)) / before as u128) as i64;
    for v in x.iter_mut() {
        *v = ((*v as i64 * num) / one as i64) as i32;
    }
    let after = l2sq_i32(x);
    assert!(after <= limit, "integer rescale left ||x||^2 = {after} above the guard {limit}");
    ActGuard { clamped, scale_num: num as u64, l2sq_before: before, l2sq_after: after }
}

/// `true` iff every coordinate is in `[-x_max, x_max]` and (guarded widths) `||x||_2^2 <= l2sq_limit`.
pub fn activation_admissible(x: &[i32], q: ActQuant) -> bool {
    let m = q.x_max() as i64;
    x.iter().all(|&v| (v as i64).abs() <= m) && (!q.guarded() || l2sq_i32(x) <= q.l2sq_limit(x.len()))
}

/// Exact column norms of one (possibly stacked) projection, the only weight data a plane choice reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightNorms {
    pub k: usize,
    pub col_l2sq_max: u64,
    pub col_l1_max: u64,
    pub wmax: u32,
}

impl WeightNorms {
    pub fn of(w: &IntWeight) -> Self {
        Self { k: w.k, col_l2sq_max: w.col_l2sq_max, col_l1_max: w.col_l1_max, wmax: w.wmax }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundKind {
    /// `||x||_inf * ||W_n||_1`.
    Holder,
    /// `floor(sqrt(l2sq_limit * ||W_n||_2^2))`, valid only behind [`guard_activation`].
    CauchySchwarz,
}

/// Tight deterministic bound on `|X_t . W_n|` for any admissible row: the smaller of the Holder and (guarded
/// widths) the Cauchy-Schwarz bound.
pub fn message_bound(n: &WeightNorms, q: ActQuant) -> (u64, BoundKind) {
    let holder = q.x_max() * n.col_l1_max;
    if !q.guarded() {
        return (holder, BoundKind::Holder);
    }
    let cs = isqrt_u128(q.l2sq_limit(n.k) as u128 * n.col_l2sq_max as u128) as u64;
    if cs < holder { (cs, BoundKind::CauchySchwarz) } else { (holder, BoundKind::Holder) }
}

/// A plane count with its rounding parameters.
#[derive(Clone, Copy, Debug)]
pub struct PlanePlan {
    pub planes: usize,
    pub q: u64,
    pub jr: JointRoundParams,
    pub fail_log2: f64,
    pub msg_bound: u64,
    pub bound_kind: BoundKind,
    pub msg_abs_max: i64,
}

impl PlanePlan {
    pub fn modulus_bits(&self) -> f64 {
        (self.q as f64).log2()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlaneChoiceError {
    /// No plane count in the requested range admits a `Delta` meeting both the `2^-64` noise budget and the
    /// message window of the activation bound.
    NoPlaneCountFits { largest_tried: usize },
}

/// Parameters of exactly `planes` planes: the smallest `Delta = 2^db` meeting the `2^-64` union noise budget
/// over `entries` outputs, kept only if its symmetric message window `[-m_bias, msg_max]` (half of `Z_Q` is the
/// unwrap domain, so `msg_abs_max ~ Q / (4 Delta)`) covers `message_bound`. A larger `Delta` only shrinks the
/// window, so the smallest noise-feasible one is the only candidate.
pub fn plan_for_planes(n: &WeightNorms, q: ActQuant, entries: usize, planes: usize) -> Option<PlanePlan> {
    let modulus = modulus_of_planes(planes);
    let h = (modulus - 1) / 2;
    let (bound, kind) = message_bound(n, q);
    for db in 4..=40u32 {
        let tau = ((1u64 << db) / 4 - 1) as f64;
        let fail = bernstein_tail_log2(n.col_l2sq_max, n.wmax, tau) + (entries.max(1) as f64).log2();
        if fail > DEC5_FAIL_LOG2_MAX {
            continue;
        }
        let delta = 1u64 << db;
        if delta >= h {
            return None;
        }
        let window = (h - delta / 2) / delta;
        if window < 4 {
            return None;
        }
        let bias = window / 2;
        if (bias as u128) * (delta as u128) + delta as u128 >= h as u128 {
            return None;
        }
        let jr = JointRoundParams::new(modulus, db, bias);
        let msg_abs_max = (-jr.msg_min()).min(jr.msg_max()) - 1;
        if msg_abs_max < 0 || (msg_abs_max as u64) < bound {
            return None;
        }
        return Some(PlanePlan { planes, q: modulus, jr, fail_log2: fail, msg_bound: bound, bound_kind: kind, msg_abs_max });
    }
    None
}

/// Smallest plane count in [`PLANES_RANGE`] whose [`plan_for_planes`] succeeds, from the real column norms of the
/// projection and the activation width.
pub fn choose_planes(n: &WeightNorms, q: ActQuant, entries: usize) -> Result<PlanePlan, PlaneChoiceError> {
    PLANES_RANGE
        .clone()
        .find_map(|p| plan_for_planes(n, q, entries, p))
        .ok_or(PlaneChoiceError::NoPlaneCountFits { largest_tried: *PLANES_RANGE.end() })
}

// ---------------------------------------------------------------------------------------------------------
// Shared-sign horizontal stacking
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StackError {
    Empty,
    /// Part `part` has a different input width than part 0.
    WidthMismatch { part: usize, k: usize, expected: usize },
    /// Part `part`'s sign vector is not `k` long.
    SignsLength { part: usize, len: usize, expected: usize },
    /// Part `part`'s Hadamard signs differ from part 0's first at index `index`.
    SignsDiffer { part: usize, index: usize },
}

impl std::fmt::Display for StackError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StackError::Empty => write!(f, "no parts to stack"),
            StackError::WidthMismatch { part, k, expected } => write!(f, "part {part} has K = {k}, expected {expected}"),
            StackError::SignsLength { part, len, expected } => write!(f, "part {part} has {len} signs, expected {expected}"),
            StackError::SignsDiffer { part, index } => write!(f, "part {part} Hadamard signs differ from part 0 at index {index}"),
        }
    }
}

impl std::error::Error for StackError {}

/// `[W_a | W_b | ...]` of projections that share `H_1024 (signs * x)`: one encryption of the rotated activation
/// serves every part, whose output columns are `col_ranges[i]` of the stacked product.
pub struct StackedWeight {
    pub weight: IntWeight,
    pub signs: Vec<i8>,
    pub col_ranges: Vec<std::ops::Range<usize>>,
}

impl StackedWeight {
    /// Stack `(weight, signs)` parts, refusing (never panicking) unless every part has the same width and the
    /// same Hadamard signs as part 0. The signs are the secret-free public per-projection vector of the model, so
    /// the check is exact equality, performed at load.
    pub fn try_hstack(name: &str, parts: &[(&IntWeight, &[i8])]) -> Result<Self, StackError> {
        let (w0, s0) = *parts.first().ok_or(StackError::Empty)?;
        for (i, &(w, s)) in parts.iter().enumerate() {
            if w.k != w0.k {
                return Err(StackError::WidthMismatch { part: i, k: w.k, expected: w0.k });
            }
            if s.len() != w0.k {
                return Err(StackError::SignsLength { part: i, len: s.len(), expected: w0.k });
            }
            if let Some(index) = s.iter().zip(s0).position(|(a, b)| a != b) {
                return Err(StackError::SignsDiffer { part: i, index });
            }
        }
        let ws: Vec<&IntWeight> = parts.iter().map(|p| p.0).collect();
        let weight = IntWeight::hstack(name, &ws);
        let mut start = 0;
        let col_ranges = ws.iter().map(|w| { let r = start..start + w.n; start += w.n; r }).collect();
        Ok(Self { weight, signs: s0.to_vec(), col_ranges })
    }
}

/// Exact integer product `X (t x K) * W (K x N)` in `i64`, row-major.
pub fn int_matmul(x: &[i32], t: usize, w: &IntWeight) -> Vec<i64> {
    assert_eq!(x.len(), t * w.k);
    let mut y = vec![0i64; t * w.n];
    for r in 0..t {
        let yr = &mut y[r * w.n..(r + 1) * w.n];
        for kk in 0..w.k {
            let xv = x[r * w.k + kk] as i64;
            if xv == 0 {
                continue;
            }
            for (acc, &wv) in yr.iter_mut().zip(&w.w[kk * w.n..(kk + 1) * w.n]) {
                *acc += xv * wv as i64;
            }
        }
    }
    y
}

/// One trunk projection of the model graph: which matrix, its `K x N`, and the shared-sign group it stacks into
/// (projections in one group read the same `H_1024 (signs * x)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrunkProj {
    pub name: &'static str,
    pub k: usize,
    pub n: usize,
    pub stack_group: Option<&'static str>,
}

/// Trunk matrices of layer `layer` of Ternary-Bonsai-2.5-27B (`i % 4 == 3` full attention, else Gated-DeltaNet).
pub fn qwen35_27b_layer_projs(layer: usize) -> Vec<TrunkProj> {
    let p = |name, k, n, g| TrunkProj { name, k, n, stack_group: g };
    let mut v = if layer % 4 == 3 {
        vec![p("q_proj", 5120, 12288, Some("qkv")), p("k_proj", 5120, 1024, Some("qkv")), p("v_proj", 5120, 1024, Some("qkv")), p("o_proj", 6144, 5120, None)]
    } else {
        vec![p("in_proj_qkv", 5120, 10240, Some("qkvz")), p("in_proj_z", 5120, 6144, Some("qkvz")), p("out_proj", 6144, 5120, None)]
    };
    v.push(p("gate_proj", 5120, 17408, Some("mlp_in")));
    v.push(p("up_proj", 5120, 17408, Some("mlp_in")));
    v.push(p("down_proj", 17408, 5120, None));
    v
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StackReport {
    pub calls_unstacked: usize,
    pub calls_stacked: usize,
    /// `sum K` over trunk matrices per token (one `K`-wide encrypted row each).
    pub query_k_unstacked: usize,
    pub query_k_stacked: usize,
    /// Largest stacked output width.
    pub max_stacked_n: usize,
}

impl StackReport {
    pub fn query_reduction(&self) -> f64 {
        1.0 - self.query_k_stacked as f64 / self.query_k_unstacked as f64
    }
}

/// Trunk call count and per-token query width with and without stacking every shared-sign group.
pub fn stack_report(layers: usize) -> StackReport {
    let mut r = StackReport { calls_unstacked: 0, calls_stacked: 0, query_k_unstacked: 0, query_k_stacked: 0, max_stacked_n: 0 };
    for l in 0..layers {
        let projs = qwen35_27b_layer_projs(l);
        let mut groups: Vec<(&str, usize, usize)> = Vec::new();
        for pr in &projs {
            r.calls_unstacked += 1;
            r.query_k_unstacked += pr.k;
            match pr.stack_group {
                Some(g) => match groups.iter_mut().find(|e| e.0 == g) {
                    Some(e) => e.2 += pr.n,
                    None => groups.push((g, pr.k, pr.n)),
                },
                None => {
                    r.calls_stacked += 1;
                    r.query_k_stacked += pr.k;
                    r.max_stacked_n = r.max_stacked_n.max(pr.n);
                }
            }
        }
        for &(_, k, n) in &groups {
            r.calls_stacked += 1;
            r.query_k_stacked += k;
            r.max_stacked_n = r.max_stacked_n.max(n);
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sub_mod(a: u64, b: u64, p: u64) -> u64 {
        if a >= b { a - b } else { a + p - b }
    }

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

    fn bonsai_like_weight(k: usize, n: usize, lq: u32, seed: u64) -> IntWeight {
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k)
            .map(|_| if next() % 1000 < 672 { if next() & 1 == 0 { 1 } else { -1 } } else { 0 })
            .collect();
        let scales: Vec<f32> = (0..n * k / GROUP).map(|_| 0.01 * (0.86 + 0.28 * (next() % 1000) as f32 / 1000.0)).collect();
        IntWeight::from_ternary("bonsai-like", &codes, &scales, n, k, lq)
    }

    fn random_signs(k: usize, seed: u64) -> Vec<i8> {
        let mut s = seed;
        (0..k).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); if (s >> 40) & 1 == 0 { 1 } else { -1 } }).collect()
    }

    #[test]
    fn act_guard_scales_adversarial_dense_rows_and_leaves_honest_rows_alone() {
        let k = 5120;
        for q in [ActQuant::Int6, ActQuant::Int5] {
            let m = q.x_max() as i32;
            // Dense extremal row: ||x||^2 = x_max^2 K, far above 0.35^2 x_max^2 K.
            let signs = random_signs(k, 9);
            let mut x: Vec<i32> = signs.iter().map(|&s| s as i32 * m).collect();
            assert!(!activation_admissible(&x, q));
            let g = guard_activation(&mut x, q);
            assert!(g.scaled_down() && g.clamped == 0);
            assert!(g.l2sq_after <= q.l2sq_limit(k) && activation_admissible(&x, q));
            assert_eq!(g.l2sq_after, l2sq_i32(&x));
            // Truncation toward zero (never up) costs at most one unit per coordinate, so the result stays close to the limit.
            assert!(g.l2sq_after as f64 >= 0.7 * q.l2sq_limit(k) as f64);
            // Honest row at crest 3.7: ||x|| = 0.27 x_max sqrt(K) is inside the guard and bit-untouched.
            let mut honest: Vec<i32> = (0..k).map(|i| ((i as i64 * 2654435761 % 1000 - 500) as f64 / 500.0 * 0.47 * m as f64).round() as i32).collect();
            let before = honest.clone();
            let g = guard_activation(&mut honest, q);
            assert!(!g.scaled_down() && g.clamped == 0 && honest == before);
            // Out-of-range input is clamped first.
            let mut wild = vec![0i32; k];
            (wild[0], wild[1]) = (i32::MAX, i32::MIN);
            assert_eq!(guard_activation(&mut wild, q).clamped, 2);
            assert_eq!(wild[..2], [m, -m]);
        }
        // INT8 is untouched by the guard (shipped behaviour): dense extremal rows pass through bit-identical.
        let mut x8 = vec![127i32; k];
        let g8 = guard_activation(&mut x8, ActQuant::Int8);
        assert!(!g8.scaled_down() && x8.iter().all(|&v| v == 127));
        // quantize_rotated rounds and clamps.
        assert_eq!(quantize_rotated(&[0.4, 0.6, -100.0, f32::NAN, 1e30], 1.0, ActQuant::Int6), vec![0, 1, -31, 0, 31]);
    }

    #[test]
    fn act_guard_dirac_preimage_clamps_after_h1024_and_worst_row_stays_in_message_window() {
        let k = 5120;
        let signs = random_signs(k, 3);
        // x = signs * H_1024(e_0) * A: the public self-inverse rotation maps it to the spike A * e_0 in every block.
        let mut h0 = vec![0f32; k];
        h0[0] = 1.0;
        signed_fwht_f32(&mut h0, &vec![1i8; k], HADAMARD_BLOCK);
        let a = 1000.0f32;
        let mut x: Vec<f32> = h0.iter().zip(&signs).map(|(&v, &s)| v * s as f32 * a).collect();
        signed_fwht_f32(&mut x, &signs, HADAMARD_BLOCK);
        assert!((x[0] - a).abs() < 0.5 && x[1..HADAMARD_BLOCK].iter().all(|v| v.abs() < 0.01));
        for q in [ActQuant::Int6, ActQuant::Int5] {
            let mut xi = quantize_rotated(&x, 1.0, q);
            let g = guard_activation(&mut xi, q);
            assert_eq!((xi[0], g.clamped, g.scaled_down()), (q.x_max() as i32, 0, false));
            assert!(xi[1..].iter().all(|&v| v == 0));
            assert!(activation_admissible(&xi, q));
        }
        // Worst case for the bound: the row sign-aligned to the densest column of W, then guarded. The exact
        // integer product stays inside the message window of the plane choice made from the same norms.
        let w = bonsai_like_weight(k, 32, 12, 17);
        let norms = WeightNorms::of(&w);
        for q in [ActQuant::Int6, ActQuant::Int5, ActQuant::Int8] {
            let plan = choose_planes(&norms, q, 16 * 5120).expect("plan");
            for j in 0..w.n {
                let mut xi: Vec<i32> = (0..k).map(|kk| q.x_max() as i32 * (w.w[kk * w.n + j] as i32).signum()).collect();
                guard_activation(&mut xi, q);
                let y = int_matmul(&xi, 1, &w);
                assert!(y.iter().all(|&v| v.unsigned_abs() <= plan.msg_bound && (v.unsigned_abs() as i64) <= plan.msg_abs_max), "{q:?} col {j}");
            }
        }
    }

    #[test]
    fn plane_choice_int8_matches_existing_q5_plan_and_narrow_acts_never_need_more_planes() {
        let w = bonsai_like_weight(5120, 64, 12, 5);
        let norms = WeightNorms::of(&w);
        let entries = 16 * 5120;
        // INT8 Holder path at 5 planes reproduces the shipped Dec5Plan's Delta (same noise rule, same window).
        let p8 = plan_for_planes(&norms, ActQuant::Int8, entries, 5);
        let shipped = Dec5Plan::for_weight(&w, entries);
        if let Some(p) = p8 {
            assert_eq!((p.jr.delta_bits, p.jr.m_bias, p.q), (shipped.jr.delta_bits, shipped.jr.m_bias, Q5));
        }
        // (K, lq, expected planes at INT8 / INT6 / INT5), from the column norms of Bonsai-like weights
        // (density 0.672, +-14% group scales), union over T = 16 rows of the real output width.
        let table: [(usize, u32, usize, [usize; 3]); 8] = [
            (17408, 12, 5120, [6, 5, 5]),
            (17408, 100, 5120, [7, 6, 6]),
            (5120, 1, 34816, [5, 4, 4]),
            (5120, 2, 34816, [5, 4, 4]),
            (6144, 2, 5120, [5, 5, 4]),
            (5120, 3, 34816, [5, 5, 4]),
            (5120, 12, 34816, [5, 5, 5]),
            (6144, 8, 5120, [5, 5, 5]),
        ];
        for (k, lq, n_out, expect) in table {
            let w = bonsai_like_weight(k, 16, lq, k as u64 + lq as u64);
            let n = WeightNorms::of(&w);
            let got: Vec<PlanePlan> = [ActQuant::Int8, ActQuant::Int6, ActQuant::Int5]
                .iter()
                .map(|&q| choose_planes(&n, q, 16 * n_out).expect("some plane count fits"))
                .collect();
            let planes: Vec<usize> = got.iter().map(|p| p.planes).collect();
            eprintln!(
                "K={k} lq={lq} l1={} l2sq={} planes int8/6/5 = {planes:?} bits {:.1}/{:.1}/{:.1} bound {}/{}/{} ({:?})",
                n.col_l1_max, n.col_l2sq_max, got[0].modulus_bits(), got[1].modulus_bits(), got[2].modulus_bits(),
                got[0].msg_bound, got[1].msg_bound, got[2].msg_bound, got[2].bound_kind
            );
            assert_eq!(planes, expect, "K={k} lq={lq}");
            for p in &got {
                assert!(p.fail_log2 <= DEC5_FAIL_LOG2_MAX && p.msg_abs_max as u64 >= p.msg_bound);
            }
            assert_eq!(got[0].bound_kind, BoundKind::Holder);
            // A smaller plane count than the chosen one never fits (the choice is minimal).
            for (p, q) in got.iter().zip([ActQuant::Int8, ActQuant::Int6, ActQuant::Int5]) {
                if p.planes > *PLANES_RANGE.start() {
                    assert!(plan_for_planes(&n, q, 16 * n_out, p.planes - 1).is_none());
                }
            }
        }
    }

    /// The tightness of a guarded plan rests on the guard: without it (Holder only at INT5) the same weight
    /// needs the INT8-class plane count, and with it the CS bound is strictly smaller than the Holder bound.
    #[test]
    fn plane_choice_cs_bound_is_what_buys_the_drop() {
        let w = bonsai_like_weight(17408, 16, 12, 1);
        let n = WeightNorms::of(&w);
        let (m5, kind) = message_bound(&n, ActQuant::Int5);
        assert_eq!(kind, BoundKind::CauchySchwarz);
        assert!(m5 < ActQuant::Int5.x_max() * n.col_l1_max);
        let holder_only = WeightNorms { col_l2sq_max: u64::MAX / (1 << 40), ..n };
        // Inflating l2 (so CS stops helping) pushes the choice back up; it must never go below.
        let big = choose_planes(&holder_only, ActQuant::Int5, 16 * 5120);
        assert!(big.map(|p| p.planes).unwrap_or(99) >= choose_planes(&n, ActQuant::Int5, 16 * 5120).unwrap().planes);
        // An impossible weight is an error, not a panic.
        let huge = WeightNorms { k: 17408, col_l2sq_max: 1 << 60, col_l1_max: 1 << 50, wmax: 127 };
        assert!(choose_planes(&huge, ActQuant::Int8, 1 << 20).is_err());
    }

    #[test]
    fn shared_sign_stack_rejects_mismatched_signs_and_equals_concatenated_products() {
        let k = 256;
        let signs = random_signs(k, 41);
        let a = toy_weight(k, 12, 4, 1);
        let b = toy_weight(k, 20, 4, 2);
        let c = toy_weight(k, 7, 4, 3);
        let st = StackedWeight::try_hstack("abc", &[(&a, &signs), (&b, &signs), (&c, &signs)]).expect("same signs stack");
        assert_eq!((st.weight.k, st.weight.n), (k, 39));
        assert_eq!(st.col_ranges, vec![0..12, 12..32, 32..39]);
        let t = 3;
        let x: Vec<i32> = (0..t * k).map(|i| ((i * 37 % 63) as i32) - 31).collect();
        let y = int_matmul(&x, t, &st.weight);
        for (part, r) in [&a, &b, &c].into_iter().zip(&st.col_ranges) {
            let yp = int_matmul(&x, t, part);
            for row in 0..t {
                assert_eq!(y[row * 39 + r.start..row * 39 + r.end], yp[row * part.n..(row + 1) * part.n]);
            }
        }
        // Column norms of the stack are the max of the parts' (what the plane choice reads).
        assert_eq!(st.weight.col_l2sq_max, a.col_l2sq_max.max(b.col_l2sq_max).max(c.col_l2sq_max));
        // One flipped sign anywhere is refused with the first offending index; other malformed inputs too.
        let mut bad = signs.clone();
        bad[200] = -bad[200];
        assert_eq!(StackedWeight::try_hstack("x", &[(&a, &signs), (&b, &bad)]).err(), Some(StackError::SignsDiffer { part: 1, index: 200 }));
        assert_eq!(StackedWeight::try_hstack("x", &[(&a, &signs), (&b, &signs[..k - 1])]).err(), Some(StackError::SignsLength { part: 1, len: k - 1, expected: k }));
        let narrow = toy_weight(128, 4, 4, 4);
        assert_eq!(StackedWeight::try_hstack("x", &[(&a, &signs), (&narrow, &signs[..128])]).err(), Some(StackError::WidthMismatch { part: 1, k: 128, expected: k }));
        assert_eq!(StackedWeight::try_hstack("x", &[]).err(), Some(StackError::Empty));
    }

    #[test]
    fn stack_report_counts_calls_and_query_bytes_of_the_27b_trunk() {
        let r = stack_report(64);
        eprintln!("{r:?} query reduction {:.4}", r.query_reduction());
        assert_eq!((r.calls_unstacked, r.calls_stacked), (400, 256));
        assert_eq!((r.query_k_unstacked, r.query_k_stacked), (2_899_968, 2_162_688));
        assert!((r.query_reduction() - 0.254).abs() < 5e-4, "{}", r.query_reduction());
        assert_eq!(r.max_stacked_n, 34816);
    }

    /// The branchless signed lazy folds replaced the split positive/negative `u128` accumulators:
    /// pin that both probe products are bit-identical to the retired reference on a mixed-sign weight.
    #[test]
    fn branchless_w_times_matches_split_reference() {
        use hfhss_benches::{reduce_p61_u128, sub_p61};
        let (k, n) = (256usize, 129usize); // K a multiple of GROUP; crosses the 64-term chunk boundary both ways
        let w = toy_weight(k, n, 12, 0xC0FFEE); // toy_weight(k, n) matches `IntWeight{k, n}`
        let mut s = 0xF00D_u64;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s
        };
        let v_p: Vec<B61Ext5> = (0..n).map(|_| B61Ext5::from_u64s(std::array::from_fn(|_| next() % P61))).collect();
        let v_m: Vec<[u64; 3]> = (0..n).map(|_| std::array::from_fn(|_| next() % M61)).collect();
        let ref_times_ext5 = |v: &[B61Ext5]| -> Vec<B61Ext5> {
            (0..k)
                .map(|kk| {
                    let mut tot = [0u64; 5];
                    for (rc, vc) in w.w[kk * n..(kk + 1) * n].chunks(64).zip(v.chunks(64)) {
                        let (mut pos, mut neg) = ([0u128; 5], [0u128; 5]);
                        for (&sv, vx) in rc.iter().zip(vc) {
                            let a = sv.unsigned_abs() as u128;
                            let acc = if sv >= 0 { &mut pos } else { &mut neg };
                            for (dst, &limb) in acc.iter_mut().zip(&vx.0) {
                                *dst += a * limb.value() as u128;
                            }
                        }
                        for l in 0..5 {
                            tot[l] = add_p61(tot[l], sub_p61(reduce_p61_u128(pos[l]), reduce_p61_u128(neg[l])));
                        }
                    }
                    B61Ext5::from_raw_u64s(tot).expect("canonical reduced limbs")
                })
                .collect()
        };
        let ref_times_m61x3 = |v: &[[u64; 3]]| -> Vec<[u64; 3]> {
            (0..k)
                .map(|kk| {
                    let mut tot = [0u64; 3];
                    for (rc, vc) in w.w[kk * n..(kk + 1) * n].chunks(64).zip(v.chunks(64)) {
                        let (mut pos, mut neg) = ([0u128; 3], [0u128; 3]);
                        for (&sv, vx) in rc.iter().zip(vc) {
                            let a = sv.unsigned_abs() as u128;
                            let acc = if sv >= 0 { &mut pos } else { &mut neg };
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
                .collect()
        };
        assert_eq!(w_times_ext5(&w, &v_p), ref_times_ext5(&v_p));
        assert_eq!(w_times_m61x3(&w, &v_m), ref_times_m61x3(&v_m));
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
    fn mlwe5_encrypt_mine_settle_decrypt_e2e_and_settlement_rejects_tampering() {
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
        let (sh, _, _) = distributed_decrypt5(&ct, &hints, &out.settled, &w, &plan, &seeds).expect("own token");
        for t in 0..t_tok {
            for j in 0..n {
                let want: i64 = (0..k).map(|kk| x[t * k + kk] * w.w[kk * n + j] as i64).sum();
                let s = sh[t * n + j].iter().fold(0u64, |a, &v| add_p61(a, v));
                let got = if s > P61 / 2 { -((P61 - s) as i64) } else { s as i64 };
                assert_eq!(got, want, "entry ({t}, {j})");
            }
        }

        // Controls: a single wrong plane entry, a shifted lift, or an out-of-range `Z` all fail settlement.
        let b_c = ct.centered();
        let root = [9u8; 32];
        let y5 = out.settled.value();
        assert!(settle_q5_lift(&b_c, &w, y5, &out.z, t_tok, &root).is_some());
        let mut y_bad = y5.clone();
        y_bad[17] += 1;
        assert!(settle_q5_lift(&b_c, &w, &y_bad, &out.z, t_tok, &root).is_none());
        let mut y_wrap = y5.clone();
        let mut z_wrap = out.z.clone();
        if y_wrap[3] > 0 { y_wrap[3] -= Q5 as i64; z_wrap[3] += 1; } else { y_wrap[3] += Q5 as i64; z_wrap[3] -= 1; }
        assert!(settle_q5_lift(&b_c, &w, &y_wrap, &z_wrap, t_tok, &root).is_none(), "out-of-range Y5 accepted");
        let mut z_bad = out.z.clone();
        z_bad[5] += 1;
        assert!(settle_q5_lift(&b_c, &w, y5, &z_bad, t_tok, &root).is_none());
    }

    /// Honest `Y5 = B_c * W mod Q5` (centered) computed directly, for tests that do not need a mined job.
    fn honest_y5(b_c: &[i64], w: &IntWeight, t_tok: usize) -> Vec<i64> {
        let (k, n) = (w.k, w.n);
        (0..t_tok * n)
            .map(|idx| {
                let (t, j) = (idx / n, idx % n);
                let s: i128 = (0..k).map(|kk| b_c[t * k + kk] as i128 * w.w[kk * n + j] as i128).sum();
                let r = s.rem_euclid(Q5 as i128) as i64;
                if r > H5 as i64 { r - Q5 as i64 } else { r }
            })
            .collect()
    }

    fn small_shares(x: &[i64]) -> Vec<[i128; 3]> {
        x.iter()
            .enumerate()
            .map(|(i, &v)| {
                let a = ((i as i128 * 0x1234_5678_9abc) % (1i128 << 50)) - (1i128 << 49);
                let b = ((i as i128 * 0x0fed_cba9_8765) % (1i128 << 50)) - (1i128 << 49);
                [a, b, v as i128 - a - b]
            })
            .collect()
    }

    /// Falsifier H1: the same `(Y5, Z)` settles for `(B_c, W)` and is rejected once one entry of `B_c` or `W` changes;
    /// both changes move the Freivalds challenge itself.
    #[test]
    fn rejects_q5_settlement_challenge_binds_operands() {
        let (k, n, t_tok) = (256usize, 128usize, 3usize);
        let w = toy_weight(k, n, 6, 21);
        let seeds = SeedSource::FixedForBenchmark(b"mlwe5-h1");
        let key = Mlwe5Key::keygen_3custodian(k, &seeds);
        let plan = Dec5Plan::for_weight(&w, t_tok * n);
        let x: Vec<i64> = (0..t_tok * k).map(|i| ((i as i64 * 31) % 41) - 20).collect();
        let (ct, _) = key.encrypt_3custodian_shares(&small_shares(&x), t_tok, &plan.jr, &seeds).unwrap();
        let b_c = ct.centered();
        let y5 = honest_y5(&b_c, &w, t_tok);
        let z = lift_quotient(&b_c, t_tok, &w, &y5);
        let ctx = [0x31u8; 32];
        let tok = settle_q5_lift(&b_c, &w, &y5, &z, t_tok, &ctx).expect("honest lift settles");
        assert_eq!(tok.value(), &y5);
        let st = *tok.statement();
        assert_eq!((st.m, st.k, st.n, st.a_abs_max, st.context), (t_tok, k, n, H5, ctx));

        let mut b_bad = b_c.clone();
        b_bad[k + 40] += if b_bad[k + 40] > 0 { -1 } else { 1 };
        let mut w_bad = w.clone();
        let idx = (0..k * n).find(|&i| w_bad.w[i] != 0 && w_bad.w[i].abs() < 127).unwrap();
        w_bad.w[idx] += w_bad.w[idx].signum();
        w_bad.recompute_norms();
        assert!(settle_q5_lift(&b_bad, &w, &y5, &z, t_tok, &ctx).is_none(), "modified B_c settled");
        assert!(settle_q5_lift(&b_c, &w_bad, &y5, &z, t_tok, &ctx).is_none(), "modified W settled");

        let z_max = ((H5 as u128) * (col_l1_max_of(&w) as u128 + 1) / (Q5 as u128) + 1) as u64;
        let p0 = q5_lift_probes(&st, z_max, &y5, &z);
        let pa = q5_lift_probes(&SettledStatement { a_digest: signed_operand_digest(&b_bad, t_tok, k, H5), ..st }, z_max, &y5, &z);
        let pw = q5_lift_probes(&SettledStatement { w_digest: weight_digest_i8(&w_bad.w, k, n), ..st }, z_max, &y5, &z);
        for (label, p) in [("B_c", pa), ("W", pw)] {
            assert_ne!(p.0, p0.0, "p61 probe ignores {label}");
            assert_ne!(p.1, p0.1, "M61 probes ignore {label}");
        }
        // A stale cached norm does not widen the range: the settlement recomputes `||W_n||_1`.
        let mut w_stale = w.clone();
        w_stale.col_l1_max *= 4;
        assert_eq!(settle_q5_lift(&b_c, &w_stale, &y5, &z, t_tok, &ctx).map(|t| *t.statement()), Some(st));
    }

    /// Falsifier H2: a settlement token decrypts only the ciphertext and weight it settled. A token for another
    /// ciphertext, for a true statement about a different `B_c` with the same `Y5`, for a different weight, or for
    /// a different row count is refused before any custodian work.
    #[test]
    fn rejects_q5_settled_token_refuses_foreign_ciphertext_weight_and_shape() {
        let (k, n, t_tok) = (256usize, 128usize, 3usize);
        let mut w = toy_weight(k, n, 6, 22);
        // Row `KZ` of `W` is zero, so changing column `KZ` of `B_c` leaves `B_c * W` unchanged.
        const KZ: usize = 77;
        w.w[KZ * n..(KZ + 1) * n].fill(0);
        w.recompute_norms();
        let seeds = SeedSource::FixedForBenchmark(b"mlwe5-h2");
        let key = Mlwe5Key::keygen_3custodian(k, &seeds);
        let plan = Dec5Plan::for_weight(&w, t_tok * n);
        let hints: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key, p, &w));
        let ctx = [0x42u8; 32];
        let settle_ct = |ct: &Mlwe5Ct| {
            let b_c = ct.centered();
            let y5 = honest_y5(&b_c, &w, t_tok);
            let z = lift_quotient(&b_c, t_tok, &w, &y5);
            (settle_q5_lift(&b_c, &w, &y5, &z, t_tok, &ctx).expect("honest"), b_c, y5, z)
        };
        let x1: Vec<i64> = (0..t_tok * k).map(|i| ((i as i64 * 31) % 41) - 20).collect();
        let x2: Vec<i64> = (0..t_tok * k).map(|i| ((i as i64 * 17) % 37) - 18).collect();
        let (ct1, _) = key.encrypt_3custodian_shares(&small_shares(&x1), t_tok, &plan.jr, &seeds).unwrap();
        let (ct2, _) = key.encrypt_3custodian_shares(&small_shares(&x2), t_tok, &plan.jr, &seeds).unwrap();
        let (tok1, b_c1, y1, z1) = settle_ct(&ct1);
        let (tok2, _, _, _) = settle_ct(&ct2);

        let (sh, _, _) = distributed_decrypt5(&ct1, &hints, &tok1, &w, &plan, &seeds).expect("own token decrypts");
        let open = |s: &[u64; 3]| {
            let v = s.iter().fold(0u64, |a, &x| add_p61(a, x));
            if v > P61 / 2 { -((P61 - v) as i64) } else { v as i64 }
        };
        assert_eq!(open(&sh[n + 5]), (0..k).map(|kk| x1[k + kk] * w.w[kk * n + 5] as i64).sum::<i64>());
        assert!(distributed_decrypt5(&ct2, &hints, &tok2, &w, &plan, &seeds).is_ok());

        assert_eq!(distributed_decrypt5(&ct2, &hints, &tok1, &w, &plan, &seeds).err(), Some(SettlementMismatch::Ciphertext));
        assert_eq!(distributed_decrypt5(&ct1, &hints, &tok2, &w, &plan, &seeds).err(), Some(SettlementMismatch::Ciphertext));

        // A true settlement about `B_c'` (one entry of the dead column changed) with ct1's own `Y5` and `Z`.
        let mut b_shift = b_c1.clone();
        b_shift[KZ] = if b_shift[KZ] == H5 as i64 { b_shift[KZ] - 1 } else { b_shift[KZ] + 1 };
        let tok_shift = settle_q5_lift(&b_shift, &w, &y1, &z1, t_tok, &ctx).expect("B_c' * W = Y5 + Q5 Z holds");
        assert_eq!(tok_shift.value(), tok1.value());
        assert_ne!(tok_shift.statement().a_digest, tok1.statement().a_digest);
        assert_eq!(distributed_decrypt5(&ct1, &hints, &tok_shift, &w, &plan, &seeds).err(), Some(SettlementMismatch::Ciphertext));

        // Hints computed from a different weight.
        let w_other = toy_weight(k, n, 6, 23);
        let hints_other: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key, p, &w_other));
        assert_eq!(distributed_decrypt5(&ct1, &hints_other, &tok1, &w_other, &plan, &seeds).err(), Some(SettlementMismatch::Weight));

        // A settlement of only the first `T - 1` rows.
        let rows = t_tok - 1;
        let tok_short = settle_q5_lift(&b_c1[..rows * k], &w, &y1[..rows * n], &z1[..rows * n], rows, &ctx).expect("prefix settles");
        assert_eq!(distributed_decrypt5(&ct1, &hints, &tok_short, &w, &plan, &seeds).err(), Some(SettlementMismatch::Shape));
    }

    fn digest_words(vals: impl IntoIterator<Item = u64>) -> String {
        let mut h = Ts::new(ds::LEAF);
        for v in vals {
            h.absorb(&v.to_le_bytes());
        }
        h.digest().iter().map(|b| format!("{b:02x}")).collect()
    }

    /// Fixed-seed key shares, `A`, ciphertext body, hints, lift and decryption shares, pinned byte for byte.
    #[test]
    fn mlwe5_fixed_seed_encrypt_hint_lift_decrypt_bytes_pinned() {
        let (k, n, t_tok) = (256usize, 128usize, 3usize);
        let w = toy_weight(k, n, 6, 11);
        let seeds = SeedSource::FixedForBenchmark(b"mlwe5-byte-pin");
        let key = Mlwe5Key::keygen_3custodian(k, &seeds);
        let plan = Dec5Plan::for_weight(&w, t_tok * n);
        let x: Vec<i64> = (0..t_tok * k).map(|i| ((i as i64 * 7919) % 41) - 20).collect();
        // Mask shares span `2^49` and, at every 17th entry, `2^100` (beyond the `Q5` Barrett input range).
        let shares: Vec<[i128; 3]> = x
            .iter()
            .enumerate()
            .map(|(i, &v)| {
                let span = if i % 17 == 0 { 100 } else { 49 };
                let a = ((i as i128 * 0x1234_5678_9abc_def1) % (1i128 << span)) - (1i128 << (span - 1));
                let b = ((i as i128 * 0x0fed_cba9_8765_4321) % (1i128 << span)) - (1i128 << (span - 1));
                [a, b, v as i128 - a - b]
            })
            .collect();
        let (ct, _) = key.encrypt_3custodian_shares(&shares, t_tok, &plan.jr, &seeds).unwrap();
        let a_mat = expand_a5(&ct.seed_a, ct.batch, t_tok);
        let hints: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key, p, &w));
        let b_c = ct.centered();
        let y5: Vec<i64> = (0..t_tok * n)
            .map(|idx| {
                let (t, j) = (idx / n, idx % n);
                let s: i128 = (0..k).map(|kk| b_c[t * k + kk] as i128 * w.w[kk * n + j] as i128).sum();
                let r = s.rem_euclid(Q5 as i128) as i64;
                if r > H5 as i64 { r - Q5 as i64 } else { r }
            })
            .collect();
        let z = lift_quotient(&b_c, t_tok, &w, &y5);
        let tok = settle_q5_lift(&b_c, &w, &y5, &z, t_tok, &[3u8; 32]).expect("honest lift settles");
        let (sh, _, _) = distributed_decrypt5(&ct, &hints, &tok, &w, &plan, &seeds).expect("own token");
        let (sh2, _, _) = distributed_decrypt5(&ct, &hints, &tok, &w, &plan, &seeds).expect("own token");
        assert_ne!(sh, sh2, "networked 3PC threshold rounding must freshly re-randomize output shares per run");
        for dec in [&sh, &sh2] {
            for idx in 0..t_tok * n {
                let (t, j) = (idx / n, idx % n);
                let want: i64 = (0..k).map(|kk| x[t * k + kk] * w.w[kk * n + j] as i64).sum();
                let s = dec[idx].iter().fold(0u64, |a, &v| add_p61(a, v));
                assert_eq!(if s > P61 / 2 { -((P61 - s) as i64) } else { s as i64 }, want);
            }
        }
        let got = [
            digest_words(key.shares.iter().flatten().map(|&v| v as u64)),
            digest_words(a_mat.iter().copied()),
            digest_words(ct.b_body.iter().copied()),
            digest_words(hints.iter().flat_map(|h| h.u.iter().map(|&v| v as u64))),
            digest_words(z.iter().map(|&v| v as u64)),
        ];
        let want = [
            "7ecca1bbafd40767e83ee92c99e884e1703ec21f4b4d1e293afa78a4c57b3df9",
            "04084850d6e5c86ce205946fc88b8dfda9475cef3539fca7282d991d38d985b3",
            "491509c0011671dbfc272d0a1f098d8b84204cde46682c97120b1f7c97d31468",
            "2df17686624b07cd12640f638c724279ce9954bd988f6c630a6b2b4bc7a28629",
            "ba523afc8746429d0edd5ff3f6ca9997980c15ad6b56163e2c1274f33c2de326",
        ];
        assert_eq!(got, want);
    }

    /// Known answer for the `Q5`-lift settlement transcript (operand digests and the first probe of each prime),
    /// shared with the browser verifier `docs/verifier.js`.
    #[test]
    fn q5_lift_transcript_known_answer() {
        let h5 = H5 as i64;
        let (bc, w) = (vec![1i64, -2, h5, -h5, 0, 77], vec![127i8, -127, 0, 5, -1, 3]);
        let (y5, z) = (vec![3i64, -4, 5, -6], vec![0i32, 1, -1, 2]);
        let st = SettledStatement {
            relation: SettledRelation::Q5Lift,
            m: 2, k: 3, n: 2, a_abs_max: H5,
            a_digest: signed_operand_digest(&bc, 2, 3, H5),
            w_digest: weight_digest_i8(&w, 3, 2),
            output_digest: q5_lift_output_digest(&bc, &y5, 2, 3, 2).unwrap(),
            context: [7u8; 32],
        };
        let (vp, vm) = q5_lift_probes(&st, 9, &y5, &z);
        let hex = |d: &Digest| d.iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(hex(&st.a_digest), "591beb2bb81141493e1eb30eb44b8c219690d8183f80f348f7e30d4bf0de40be");
        assert_eq!(hex(&st.w_digest), "c3abc0e34694f8e91b67efe8eed521710b4d24c759c84d2226bac8466d4cbc16");
        assert_eq!((vp[0].0[0].value(), vm[0][0]), (791_973_122_791_134_058, 56_359_847_569_286_415));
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
        // Exercise encryption at both sides of the durable budget boundary.
        let thin = Mlwe5Key::keygen_3custodian(1, &SeedSource::FixedForBenchmark(b"cap1"));
        thin.rows_used.charge(SAMPLE_CAP5 - 1, SAMPLE_CAP5).unwrap();
        thin.encrypt_3custodian_shares(&[[0; 3]], 1, &plan.jr, &SeedSource::FixedForBenchmark(b"x")).unwrap();
        let err = thin.encrypt_3custodian_shares(&[[0i128; 3]], 1, &plan.jr, &SeedSource::FixedForBenchmark(b"y")).err().unwrap();
        assert_eq!((err.rows_used, err.cap), (SAMPLE_CAP5, SAMPLE_CAP5));
        assert_eq!(thin.batches_issued(), 1);
    }
}

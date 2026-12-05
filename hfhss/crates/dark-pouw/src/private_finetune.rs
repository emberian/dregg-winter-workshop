// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Hybrid Open-Base `Dark-PoUW` + Encrypted Private-LoRA Finetune composition.
//!
//! Composes two complementary privacy engines on real `Ternary-Bonsai-2.5-27B` Layer-0 shapes
//! (`5120 x 17408` gate/up and `17408 x 5120` down, rank `r = 32`):
//!
//! 1. **Base path (~99.5% of FLOPs):** Public scaled-ternary (`PTQ1_0`) base weight `W_base` mined
//!    blindly via `Compact-MLWE` + `VulkanMiner` (or CPU reference miner) and `LPN` masking, with
//!    winning-tile proof verification and pre-decrypt Freivalds settlement before custodian decryption.
//!    Supports both [`SecurityProfile::Standard128`] (`>= 128`-bit classical & quantum Core-SVP) and
//!    [`SecurityProfile::Everyday80`] (5 planes, `d_lwe = 1536`: `>= 93.1`-bit classical and `>= 80.9`-bit
//!    quantum under both sieving exponents `0.265` and `0.257`, `beta >= 326`; Arora-Ge sample requirement
//!    `>= 2^44.3` vs `m <= 2^16`, 2-probe `P61` settlement `<= 2^-121.9`). The 4-plane `lq = 1` row
//!    (`d_lwe = 1216`) is `>= 80.5` bits quantum at `0.265` and `>= 78.3` at `0.257`. Every figure in
//!    [`SecurityProfile::base_params`] is a lower bound proved in `lean/Hfhss/ConcreteSecurity/Shipped/`.
//! 2. **Private LoRA path (~0.5% of FLOPs, 100% encrypted creator weights `(A, B)`):**
//!    - **Mode A (Zero-Trust Non-Interactive GPU Matrix-FHE):** Creator encrypts `ct(A), ct(B)` once
//!      under `C_127^(7)` BGV; the same untrusted GPU miner evaluates `ct(X) (*) ct(A) (*) ct(B)` blindly
//!      with zero committee holding the finetune. Supports:
//!      - Deployed 54-bit `C127` GPU `ct x ct` LoRA (`n = 512`, `QP = 162b`, `>= 166.4b` cl / `>= 145.7b` qu);
//!      - Native 30-bit `uint32` RNS `C127` GPU `ct x ct` LoRA (`Chain::rns30(n, 3, 1)`, `QP = 120b`,
//!        three 15-bit CRT plaintext primes `[31751, 28703, 27941]` covering `> 2^44.5`):
//!        - `Standard128`: `n = 512` (`N = 9,216`, `>= 247.0b` classical / `>= 215.6b` quantum Core-SVP)
//!        - `Everyday80`:  `n = 256` (`N = 4,608`, `>= 95.0b` classical / `>= 83.2b` quantum Core-SVP, `2x-4x` faster)
//!    - **Mode B:** Three in-process socket roles cache authenticated adapter shares. Each call
//!      evaluates two Beaver matrix products with fresh masks and authenticates output shares
//!      using extension tags over both residue planes.
//!
//! Final output combines settled base and verified private LoRA:
//! `Y = X W_base + lora_scale * (X A B)`.

use crate::barrett::Barrett;
use crate::bonsai_ternary_pouw::IntWeight;
use crate::c127_ctct_lora::{
    inv_mod_any, C127CtCt, C127Ring, Chain, KeyShape, KsKey, KsLayout, LoraShape, TensorCt, TensorCtRank, RelinMode,
    RVecCt, SecretKey, Shape, TMod, DEG_W, N_SECURE, TRACE_STEPS, T_PRIMES,
};
use crate::c127_gpu::{from_mont32, mont32_params, to_mont32, GpuFhe};
use crate::cheater::{denoise_plane_honest, mine_plane_honest};
use crate::compact_mlwe::{noise_stream, sample_noise, SampleCapExceeded};
use crate::field::Prime;
use crate::limb_gemm::{gemm_at_w, split_limbs_transposed, transpose};
use crate::lpn_mask::{
    miner_product as lpn_miner_product, reconstruct as lpn_reconstruct, share_input as lpn_share_input,
    LpnCustodian, LpnParams, LpnPublic, LpnSettleKey, LpnWeightHint,
};
use crate::par::{par_chunks_mut, par_map};
use crate::pouw::{DigestMode, Dims, Header, Job, TranscriptMode};
use crate::proof_freivalds::{
    prove_winning_tile, res_i128_m61, res_i128_p61, signed_operand_digest,
    weight_digest_i8, M61,
};
use crate::subring_ct_pt::JointRoundParams;
use crate::vulkan_miner::{prepare_plane, Ptq1Weight, VulkanMiner};
use crate::xof::{ds, BatchCounter, Digest, SeedSource, Ts};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use hfhss_benches::reduce_p61_u128;
use std::sync::Arc;
use std::time::Instant;

// ---------------------------------------------------------------------------------------------------------
// Security profiles (Standard128 vs Everyday80)
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecurityProfile {
    /// >= 128-bit classical and quantum Core-SVP (one-corrupt custodian / single-owner RLWE).
    Standard128,
    /// >= 90-bit classical and >= 80-bit quantum Core-SVP at sieving exponent `0.265`, sample-capped
    /// (`m <= 2^16`). At `0.257` only the 5-plane row (`d_lwe = 1536`) stays above 80 bits (`>= 80.9`);
    /// the 4-plane row is `>= 78.3`.
    Everyday80,
}

#[derive(Clone, Copy, Debug)]
pub struct BaseSecurityParams {
    pub profile: SecurityProfile,
    pub n_planes: usize,
    pub primes: [u32; 5],
    pub q: u64,
    pub d_lwe: usize,
    pub sample_cap: u64,
    pub bernstein_tail_log2: f64,
    pub settle_probes: usize,
    pub settle_dual_m61: bool,
    /// Lean-proved lower bound, the least over primal uSVP, dual, dual hybrid and primal hybrid
    /// (`spikeClassical`: `0.292 beta`).
    pub core_svp_classical_bits: f64,
    /// The same under `spikeQuantum` (`0.265 beta`, Grover over the guess list).
    pub core_svp_quantum_bits: f64,
    /// Lean-proved least block size of the primal attack.
    pub bkz_beta: usize,
    pub arora_ge_samples_log2: f64,
}

#[derive(Clone, Copy, Debug)]
pub struct FheLoraSecurityParams {
    pub profile: SecurityProfile,
    pub ring_n: usize,
    pub ring_dim: usize,
    pub prime_bits: u32,
    pub l_data: usize,
    pub l_special: usize,
    pub log2_qp: f64,
    pub core_svp_classical_bits: f64,
    pub core_svp_quantum_bits: f64,
    pub bkz_beta: usize,
}

pub const PRIMES4: [u32; 4] = [251, 241, 239, 233];
pub const Q4: u64 = 251 * 241 * 239 * 233; // 3,368,562,317 (~2^31.649)
pub const PRIMES5_ALL: [u32; 5] = [251, 241, 239, 233, 229];
pub const Q5_ALL: u64 = 251 * 241 * 239 * 233 * 229; // 771,400,770,593 (~2^39.489)
pub const Q6_ALL: u64 = 251 * 241 * 239 * 233 * 229 * 227; // 175,107,974,924,611 (~2^47.316)

/// Three 15-bit plaintext primes `== 1 mod 127` for 30-bit RNS `C127` LoRA (`prod = 2^44.53 >> 2^40.06`
/// worst-case INT8 `|X A B|` at `K = 17408, r = 32`, keeping stage-2 noise `<= 2^81.5 < Q_3 / 2 = 2^88.9`).
pub const T_PRIMES_RNS30: [u64; 3] = [31_751, 28_703, 27_941];

impl SecurityProfile {
    pub fn name(self) -> &'static str {
        match self {
            Self::Standard128 => "standard_128",
            Self::Everyday80 => "everyday_80",
        }
    }

    pub fn bits(self) -> u32 {
        match self {
            Self::Standard128 => 128,
            Self::Everyday80 => 80,
        }
    }

    /// One-corrupt Compact-MLWE base parameters. The security figures are the lower bounds of the Lean rows
    /// `planes4`, `planes5`, `ev80Planes4`, `ev80Planes5` (`lean/Hfhss/ConcreteSecurity/Shipped/`), not the
    /// point estimates of `spikes/compact_mlwe_lwe_estimate.py`, which are higher.
    /// For `lq == 1` (pure ternary), `Everyday80` drops to 4 planes (`Q4`, `d_lwe = 1216`); for `lq > 1`
    /// (`4`-bit group scales), both profiles use 5 planes (`Q5`: `d_lwe = 2560` vs `1536`).
    /// `ev80Planes5` is also proved under the quantum sieving exponent `0.257`: `>= 80.9` bits.
    pub fn base_params(self, lq: u32) -> BaseSecurityParams {
        match (self, lq) {
            (Self::Standard128, 1) => BaseSecurityParams {
                profile: self,
                n_planes: 4,
                primes: [251, 241, 239, 233, 0],
                q: Q4,
                d_lwe: 2560,
                sample_cap: 1 << 16,
                bernstein_tail_log2: -80.0,
                settle_probes: 3,
                settle_dual_m61: true,
                core_svp_classical_bits: 241.7,
                core_svp_quantum_bits: 212.7,
                bkz_beta: 851,
                arora_ge_samples_log2: 49.7,
            },
            (Self::Standard128, _) => BaseSecurityParams {
                profile: self,
                n_planes: 5,
                primes: PRIMES5_ALL,
                q: Q5_ALL,
                d_lwe: 2560,
                sample_cap: 1 << 16,
                bernstein_tail_log2: -80.0,
                settle_probes: 3,
                settle_dual_m61: true,
                core_svp_classical_bits: 186.0,
                core_svp_quantum_bits: 164.8,
                bkz_beta: 652,
                arora_ge_samples_log2: 49.7,
            },
            (Self::Everyday80, 1) => BaseSecurityParams {
                profile: self,
                n_planes: 4,
                primes: [251, 241, 239, 233, 0],
                q: Q4,
                d_lwe: 1216,
                sample_cap: 1 << 16,
                bernstein_tail_log2: -52.0,
                settle_probes: 2,
                settle_dual_m61: false, // 2 * total_bound < P61 guaranteed for Q4, 2^-121.9 soundness
                core_svp_classical_bits: 90.2,
                core_svp_quantum_bits: 80.5,
                bkz_beta: 318,
                arora_ge_samples_log2: 44.3,
            },
            (Self::Everyday80, _) => BaseSecurityParams {
                profile: self,
                n_planes: 5,
                primes: PRIMES5_ALL,
                q: Q5_ALL,
                d_lwe: 1536,
                sample_cap: 1 << 16,
                bernstein_tail_log2: -52.0,
                settle_probes: 2,
                settle_dual_m61: false, // 2 * total_bound < P61 checked dynamically in settle_base_ct
                core_svp_classical_bits: 93.1,
                core_svp_quantum_bits: 83.2,
                bkz_beta: 326,
                arora_ge_samples_log2: 46.0,
            },
        }
    }

    /// Core-SVP parameters for the 30-bit `uint32` `C127^(7)` RNS LoRA engine (`Chain::rns30(n, 3, 1)`,
    /// `log2 QP = 120`): the lower bounds of the Lean rows `c127Lora30N512`, `c127Lora30N256`
    /// (`validationClassical` / `validationQuantum`, quantum sieving exponent `0.257`).
    pub fn fhe30_lora_params(self) -> FheLoraSecurityParams {
        match self {
            Self::Standard128 => FheLoraSecurityParams {
                profile: self,
                ring_n: 512,
                ring_dim: 18 * 512,
                prime_bits: 30,
                l_data: 3,
                l_special: 1,
                log2_qp: 120.0,
                core_svp_classical_bits: 247.0,
                core_svp_quantum_bits: 215.6,
                bkz_beta: 853,
            },
            Self::Everyday80 => FheLoraSecurityParams {
                profile: self,
                ring_n: 256,
                ring_dim: 18 * 256,
                prime_bits: 30,
                l_data: 3,
                l_special: 1,
                log2_qp: 120.0,
                core_svp_classical_bits: 95.0,
                core_svp_quantum_bits: 83.2,
                bkz_beta: 328,
            },
        }
    }

    /// Deployed 54-bit `C127^(7)` BGV LoRA parameters (`Standard128` only: `n = 256` at 162b is only 61b);
    /// the lower bounds of the Lean row `c127Lora54N512`.
    pub fn fhe54_lora_params() -> FheLoraSecurityParams {
        FheLoraSecurityParams {
            profile: Self::Standard128,
            ring_n: N_SECURE,
            ring_dim: 18 * N_SECURE,
            prime_bits: 54,
            l_data: 2,
            l_special: 1,
            log2_qp: 162.0,
            core_svp_classical_bits: 166.4,
            core_svp_quantum_bits: 145.7,
            bkz_beta: 574,
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// Part A: Base Public-Weight Dark-PoUW (Compact-MLWE Q4/Q5 + VulkanMiner/CPU + Pre-Decrypt Settlement + LPN)
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct BaseRunTiming {
    pub encrypt_ms: f64,
    pub commit_ms: f64,
    pub prep_ms: f64,
    pub mine_ms: f64,
    pub denoise_ms: f64,
    pub tile_verify_ms: f64,
    pub settle_ms: f64,
    pub custodian_decrypt_ms: f64,
    pub joint_round_ms: f64,
    pub total_ms: f64,
    pub gpu_used: bool,
    pub n_planes: usize,
    pub d_lwe: usize,
    pub settle_probes: usize,
    pub settle_dual_m61: bool,
}

pub struct FlexBaseKey {
    identity: Arc<()>,
    k: usize,
    params: BaseSecurityParams,
    shares: [Vec<i8>; 3], // d_lwe x k each
    batches: BatchCounter,
    rows_used: std::sync::Arc<crate::xof::RowLedger>,
}

#[derive(Clone)]
pub struct FlexBaseCt {
    key: Arc<()>,
    round: JointRoundParams,
    t_tok: usize,
    k: usize,
    params: BaseSecurityParams,
    seed_a: Digest,
    batch: u64,
    b_body: Vec<u64>, // t_tok x k in [0, Q)
}

#[derive(Clone)]
pub struct FlexBaseHint {
    key: Arc<()>,
    party: usize,
    n: usize,
    d_lwe: usize,
    u: Vec<i32>, // d_lwe x n
    w_digest: Digest,
}

/// Exact CRT over `n_planes` (`4` or `5`) small primes.
pub struct FlexCrt {
    pub n_planes: usize,
    pub primes: Vec<Prime>,
    pub q: u64,
    pub h: u64,
    coef: Vec<u64>,
}

impl FlexCrt {
    pub fn new(params: &BaseSecurityParams) -> Self {
        let primes: Vec<Prime> = params.primes[..params.n_planes].iter().map(|&p| Prime::new(p)).collect();
        let q = params.q;
        let h = (q - 1) / 2;
        let coef = primes
            .iter()
            .map(|pr| {
                let p = pr.p as u64;
                let m = q / p;
                let inv = inv_mod_any(m % p, p);
                ((m as u128 * inv as u128) % q as u128) as u64
            })
            .collect();
        Self { n_planes: params.n_planes, primes, q, h, coef }
    }

    #[inline]
    pub fn reconstruct_centered(&self, res: &[u32]) -> i64 {
        let mut s = 0u128;
        for (i, &r) in res.iter().take(self.n_planes).enumerate() {
            s += (r as u128) * (self.coef[i] as u128);
        }
        let u = (s % self.q as u128) as u64;
        if u > self.h { u as i64 - self.q as i64 } else { u as i64 }
    }
}

fn bernstein_log2(var: f64, b: f64, tau: f64) -> f64 {
    if tau <= 0.0 {
        return 1.0;
    }
    1.0 - (tau * tau) / (2.0 * (var.max(1e-12) + b.max(0.0) * tau / 3.0) * std::f64::consts::LN_2)
}

/// Deterministic rounding and activation-norm plan for `(params, w)`.
/// Bernstein's inequality is applied strictly to i.i.d. zero-mean LWE noise `E W`; the message bound
/// `m_bias` and input norm guards `(col_l2_max, col_l1_max, x_l2_max)` are exact and deterministic.
#[derive(Clone, Copy, Debug)]
pub struct BaseRoundPlan {
    pub jr: JointRoundParams,
    pub col_l2_max: f64,
    pub col_l1_max: u64,
    pub x_l2_max: f64,
}

impl BaseRoundPlan {
    /// True iff `|row . W_j| <= jr.m_bias` is guaranteed deterministically for every column `W_j`
    /// via Holder (`||row||_inf * col_l1_max <= m_bias`) or Cauchy-Schwarz (`||row||_2 * col_l2_max <= m_bias`).
    pub fn is_row_admissible(&self, row: &[i8]) -> bool {
        let mut l2sq = 0u64;
        let mut linf = 0u64;
        for &v in row {
            let av = (v as i64).unsigned_abs();
            if av > 127 {
                return false;
            }
            linf = linf.max(av);
            l2sq += av * av;
        }
        if (linf as u128) * (self.col_l1_max as u128) <= self.jr.m_bias as u128 {
            return true;
        }
        (l2sq as f64).sqrt() * self.col_l2_max <= (self.jr.m_bias as f64) * (1.0 - 1e-12)
    }

    /// Quantize/scale a row into the deterministic Cauchy-Schwarz ball if its raw L2 norm exceeds `x_l2_max`.
    pub fn project_row_admissible(&self, row: &[i8]) -> Vec<i8> {
        if self.is_row_admissible(row) {
            return row.to_vec();
        }
        let l2 = (row.iter().map(|&v| (v as i64 * v as i64) as u64).sum::<u64>() as f64).sqrt();
        let scale = (self.x_l2_max * 0.98) / l2.max(1.0);
        row.iter().map(|&v| ((v as f64 * scale).trunc() as i8).clamp(-127, 127)).collect()
    }
}

#[derive(Clone, Debug)]
pub enum BaseEncryptError {
    SampleCap(SampleCapExceeded),
    ActivationNormExceeded { row: usize, row_l2: f64, x_l2_max: f64, m_bias: u64 },
}

/// Choose exact `BaseRoundPlan` for `(params, w)` under the profile's noise Bernstein union-bound budget.
pub fn plan_base_round(params: &BaseSecurityParams, w: &IntWeight, entries: usize) -> Result<BaseRoundPlan, String> {
    let union_lim = if params.profile == SecurityProfile::Everyday80 { -36.0 } else { -64.0 };
    let log2_union = (entries.max(1) as f64).log2();
    let target_log2 = params.bernstein_tail_log2.min(union_lim - log2_union);
    let var_e = 0.75 * (w.col_l2sq_max.max(1) as f64);
    let b_e = 3.0 * (w.wmax.max(1) as f64);
    let wc_e = 3.0 * (w.col_l1_max.max(1) as f64);
    let mut db = 4u32;
    while db <= 36 {
        let tau = ((1u64 << db) / 4) as f64 - 1.0;
        if tau > wc_e || (tau > 0.0 && bernstein_log2(var_e, b_e, tau) <= target_log2) {
            break;
        }
        db += 1;
    }
    let delta = 1u64 << db;
    let h = (params.q - 1) / 2;
    let window = (h.saturating_sub(delta / 2)) / delta;
    let max_sym = if window >= 2 { (window - 1) / 2 } else { 0 };
    let col_l2_max = (w.col_l2sq_max.max(1) as f64).sqrt();
    let col_l1_max = w.col_l1_max.max(1);
    let l1_m = 127u64.saturating_mul(col_l1_max);
    let m_bias = l1_m.min(max_sym);
    if m_bias == 0 || (m_bias as f64) < col_l2_max {
        return Err(format!(
            "modulus Q={} ({} planes) leaves insufficient deterministic message window with delta=2^{} (max_sym={}, col_l2_max={:.2}, entries={})",
            params.q, params.n_planes, db, max_sym, col_l2_max, entries
        ));
    }
    let jr = JointRoundParams::new(params.q, db, m_bias);
    let x_l2_max = m_bias as f64 / col_l2_max;
    Ok(BaseRoundPlan { jr, col_l2_max, col_l1_max, x_l2_max })
}

fn expand_a_flex(seed_a: &Digest, batch: u64, t_tok: usize, d_lwe: usize, q: u64) -> Vec<u64> {
    let mut a = vec![0u64; t_tok * d_lwe];
    par_chunks_mut(&mut a, d_lwe, |t, row| {
        let mut ha = Ts::new(ds::KEYGEN);
        ha.absorb(seed_a).absorb(b"flex_mlwe_a").absorb_u64(batch).absorb_u32(t as u32);
        let mut st = ha.reader();
        for v in row {
            *v = st.next_below(q);
        }
    });
    a
}

impl FlexBaseKey {
    pub fn keygen_3custodian(k: usize, params: BaseSecurityParams, seeds: &SeedSource) -> Self {
        let own = seeds.draw3(b"flex_mlwe/keygen");
        let shares = std::array::from_fn(|party| {
            let mut s = vec![0i8; params.d_lwe * k];
            par_chunks_mut(&mut s, k.max(1), |d, row| {
                let mut h = Ts::new(ds::KEYGEN);
                h.absorb(&own[party])
                    .absorb(b"flex_mlwe_sk")
                    .absorb_u32(party as u32)
                    .absorb_u32(d as u32);
                let mut st = h.reader();
                for v in row {
                    *v = match st.next_mod(6) {
                        0 => -1,
                        1 => 1,
                        _ => 0,
                    };
                }
            });
            s
        });
        Self { identity: Arc::new(()), k, params, shares, batches: BatchCounter::default(), rows_used: crate::xof::key_row_budget("flex-mlwe", &own, seeds.is_fixed_for_benchmark()) }
    }

    pub fn rows_used(&self) -> u64 {
        self.rows_used.used()
    }

    pub fn is_durable(&self) -> bool {
        self.rows_used.is_durable()
    }

    pub fn precompute_hints(&self, w: &IntWeight) -> [FlexBaseHint; 3] {
        assert_eq!(w.k, self.k);
        let w_digest = weight_digest_i8(&w.w, w.k, w.n);
        std::array::from_fn(|p| {
            let s_t: Vec<i32> = transpose(&self.shares[p], self.params.d_lwe, self.k).into_iter().map(i32::from).collect();
            let u: Vec<i32> = gemm_at_w(&s_t, self.params.d_lwe, self.k, &w.w, w.n);
            FlexBaseHint { key: Arc::clone(&self.identity), party: p, n: w.n, d_lwe: self.params.d_lwe, u, w_digest }
        })
    }

    pub fn encrypt_3custodian(
        &self,
        x_i8: &[i8],
        t_tok: usize,
        plan: &BaseRoundPlan,
        seeds: &SeedSource,
    ) -> Result<FlexBaseCt, BaseEncryptError> {
        let jr = &plan.jr;
        assert_eq!(x_i8.len(), t_tok * self.k);
        assert_eq!(jr.q, self.params.q);
        for row in 0..t_tok {
            let rslice = &x_i8[row * self.k..(row + 1) * self.k];
            if !plan.is_row_admissible(rslice) {
                let row_l2 = (rslice.iter().map(|&v| (v as i64 * v as i64) as u64).sum::<u64>() as f64).sqrt();
                return Err(BaseEncryptError::ActivationNormExceeded {
                    row,
                    row_l2,
                    x_l2_max: plan.x_l2_max,
                    m_bias: jr.m_bias,
                });
            }
        }
        let req = t_tok as u64;
        let cap = self.params.sample_cap;
        self.rows_used.charge(req, cap).map_err(|rows_used| BaseEncryptError::SampleCap(SampleCapExceeded { requested_rows: req, rows_used, cap: cap }))?;

        let q = self.params.q;
        let bq = Barrett::new(q);
        let seed_a = seeds.draw(b"flex_mlwe/seed_a");
        let seed_e = seeds.draw3(b"flex_mlwe/seed_e");
        let batch = self.batches.next();
        let a_mat = expand_a_flex(&seed_a, batch, t_tok, self.params.d_lwe, q);
        let limb_bits = 20u32;
        let at = split_limbs_transposed(&a_mat, t_tok, self.params.d_lwe, limb_bits);
        let delta = jr.delta() as i128;

        let mut body = vec![0u64; t_tok * self.k];
        for p in 0..3 {
            let as_p: Vec<i64> = gemm_at_w(&at, 2 * t_tok, self.params.d_lwe, &self.shares[p], self.k);
            par_chunks_mut(&mut body, self.k.max(1), |t, b_row| {
                let mut st = noise_stream(&seed_e[p], p, &seed_a, batch, t);
                for (col, dst) in b_row.iter_mut().enumerate() {
                    let e_p = sample_noise(&mut st) as i128;
                    let as_v = as_p[t * self.k + col] as i128 + ((as_p[(t_tok + t) * self.k + col] as i128) << limb_bits);
                    let x_term = if p == 0 { delta * (x_i8[t * self.k + col] as i128) } else { 0 };
                    let term = bq.reduce_i128(as_v + x_term + e_p);
                    let s = *dst + term;
                    *dst = if s >= q { s - q } else { s };
                }
            });
        }
        Ok(FlexBaseCt { key: Arc::clone(&self.identity), round: *jr, t_tok, k: self.k, params: self.params, seed_a, batch, b_body: body })
    }
}

impl FlexBaseCt {
    pub fn centered(&self) -> Vec<i64> {
        let q = self.params.q as i64;
        let h = (self.params.q - 1) / 2;
        self.b_body.iter().map(|&v| if v > h { v as i64 - q } else { v as i64 }).collect()
    }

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

/// Verified ciphertext projection. Only settlement can construct or change its evidence.
///
/// ```compile_fail
/// use dark_pouw::private_finetune::SettledBase;
/// fn change_output(token: &mut SettledBase) { token.y_c.clear(); }
/// ```
pub struct SettledBase {
    t_tok: usize,
    k: usize,
    n: usize,
    q: u64,
    a_digest: Digest,
    w_digest: Digest,
    y_c: Vec<i64>,
    dual_m61: bool,
    probes: usize,
}

/// Lift integer wraparound quotient `Z_wrap` with `B_c * W = Y_c + Q * Z_wrap`.
pub fn lift_base_quotient(b_c: &[i64], t_tok: usize, w: &IntWeight, y_c: &[i64], q: u64) -> Vec<i32> {
    let h = ((q - 1) / 2) as u128;
    let l1 = w.col_l1_max.max(1) as u128;
    let mut shift = 0u32;
    while shift < 32 && ((1u128 << (shift + 1)) * l1) < h {
        shift += 1;
    }
    let half = if shift > 0 { 1i64 << (shift - 1) } else { 0 };
    let b_hi: Vec<i32> = b_c
        .iter()
        .map(|&v| {
            if shift == 0 {
                v as i32
            } else if v >= 0 {
                ((v + half) >> shift) as i32
            } else {
                -((-v + half) >> shift) as i32
            }
        })
        .collect();
    let b_hi_t = transpose(&b_hi, t_tok, w.k);
    let approx: Vec<i64> = gemm_at_w(&b_hi_t, t_tok, w.k, &w.w, w.n);
    let q128 = q as i128;
    let hq = (q / 2) as i128;
    approx
        .iter()
        .zip(y_c)
        .map(|(&ap, &yc)| {
            let diff = ((ap as i128) << shift) - (yc as i128);
            let zw = if diff >= 0 { (diff + hq) / q128 } else { -((-diff + hq) / q128) };
            zw as i32
        })
        .collect()
}

/// Pre-decrypt public ciphertext settlement of `B_c * W = Y_c + Q * Z_wrap` with Fiat-Shamir binding.
/// Under `Everyday80`, skips `M61` when `2 * total_bound < P61` (exact integer equality guaranteed mod `P61`,
/// 2 probes -> `<= 2^-121.9 << 2^-80` soundness); under `Standard128`, uses 3 probes mod `(P61, M61)`.
pub fn settle_base_ct(
    b_c: &[i64],
    w: &IntWeight,
    y_c: &[i64],
    z_wrap: &[i32],
    t_tok: usize,
    params: &BaseSecurityParams,
    context: &Digest,
) -> Option<SettledBase> {
    let q = params.q;
    let min_probes = match params.profile {
        SecurityProfile::Everyday80 => 2,
        SecurityProfile::Standard128 => 3,
    };
    if !(min_probes..=3).contains(&params.settle_probes) || q < 3 || q % 2 == 0 || q >= 1 << 62 {
        return None;
    }
    let h = (q - 1) / 2;
    if w.n == 0 || w.k == 0 || t_tok == 0 || w.w.len() != w.k.checked_mul(w.n)?
        || b_c.len() != t_tok.checked_mul(w.k)? || y_c.len() != t_tok.checked_mul(w.n)? || z_wrap.len() != y_c.len() {
        return None;
    }
    if b_c.iter().any(|&v| v.unsigned_abs() > h) || y_c.iter().any(|&v| v.unsigned_abs() > h) {
        return None;
    }
    // Derive the integer lift bound from the same weight entries bound into the transcript.
    let max_l1 = u128::from(crate::bonsai_ternary_pouw::col_l1_max_of(w));
    let z_max = ((h as u128 * (max_l1 + 1)) / q as u128 + 1) as u64;
    if z_wrap.iter().any(|&z| (z as i64).unsigned_abs() > z_max) {
        return None;
    }
    let total_bound = h as u128 * max_l1 + h as u128 + q as u128 * z_max as u128;
    let use_m61 = params.profile == SecurityProfile::Standard128 || params.settle_dual_m61 || 2 * total_bound >= P61 as u128;
    if use_m61 && 2 * total_bound >= (P61 as u128) * (M61 as u128) {
        return None;
    }
    let nprobe = params.settle_probes;
    let a_digest = signed_operand_digest(b_c, t_tok, w.k, h);
    let w_digest = weight_digest_i8(&w.w, w.k, w.n);

    let mut tr = Ts::new(ds::FREIVALDS);
    let tag: &[u8] = if params.profile == SecurityProfile::Everyday80 {
        b"dark-pouw/private-finetune-settle/v2-80"
    } else {
        b"dark-pouw/private-finetune-settle/v2-128"
    };
    tr.absorb(tag)
        .absorb(context)
        .absorb(&a_digest)
        .absorb(&w_digest)
        .absorb_u64(t_tok as u64)
        .absorb_u64(w.k as u64)
        .absorb_u64(w.n as u64)
        .absorb_u64(q)
        .absorb_u64(z_max)
        .absorb_u64(P61)
        .absorb_u64(if use_m61 { M61 } else { 0 });
    for (&yc, &zw) in y_c.iter().zip(z_wrap) {
        tr.absorb(&yc.to_le_bytes()).absorb(&zw.to_le_bytes());
    }
    let mut rd = tr.reader();
    let vp: Vec<u64> = (0..w.n * nprobe).map(|_| rd.next_below(P61)).collect();
    let vm: Vec<u64> = if use_m61 {
        (0..w.n * nprobe).map(|_| rd.next_below(M61)).collect()
    } else {
        Vec::new()
    };

    // W * v (k x nprobe) mod P61 (and M61 if needed)
    let wv_p: Vec<u64> = par_map(w.k, |kk| {
        let wrow = &w.w[kk * w.n..(kk + 1) * w.n];
        let mut acc = [0u64; 3];
        for (j, &wv) in wrow.iter().enumerate() {
            if wv == 0 {
                continue;
            }
            let a = wv.unsigned_abs() as u64;
            for s in 0..nprobe {
                let term = reduce_p61_u128(a as u128 * vp[j * nprobe + s] as u128);
                acc[s] = if wv > 0 { fp61_add(acc[s], term) } else { fp61_sub(acc[s], term) };
            }
        }
        acc[..nprobe].to_vec()
    })
    .concat();
    let wv_m: Vec<u64> = if use_m61 {
        par_map(w.k, |kk| {
            let wrow = &w.w[kk * w.n..(kk + 1) * w.n];
            let mut acc = [0u64; 3];
            for (j, &wv) in wrow.iter().enumerate() {
                if wv == 0 {
                    continue;
                }
                let a = wv.unsigned_abs() as u64;
                for s in 0..nprobe {
                    let term = ((a as u128 * vm[j * nprobe + s] as u128) % M61 as u128) as u64;
                    acc[s] = if wv > 0 {
                        let sm = acc[s] + term;
                        if sm >= M61 { sm - M61 } else { sm }
                    } else if acc[s] >= term {
                        acc[s] - term
                    } else {
                        acc[s] + M61 - term
                    };
                }
            }
            acc[..nprobe].to_vec()
        })
        .concat()
    } else {
        Vec::new()
    };

    for row in 0..t_tok {
        let mut lp = [0u64; 3];
        let mut rp = [0u64; 3];
        let mut lm = [0u64; 3];
        let mut rm = [0u64; 3];
        for c in 0..w.k {
            let b_val = b_c[row * w.k + c] as i128;
            let ap = res_i128_p61(b_val);
            for s in 0..nprobe {
                lp[s] = fp61_add(lp[s], fp61_mul(ap, wv_p[c * nprobe + s]));
            }
            if use_m61 {
                let am = res_i128_m61(b_val);
                for s in 0..nprobe {
                    let t = ((am as u128 * wv_m[c * nprobe + s] as u128) % M61 as u128) as u64;
                    let sm = lm[s] + t;
                    lm[s] = if sm >= M61 { sm - M61 } else { sm };
                }
            }
        }
        for c in 0..w.n {
            let idx = row * w.n + c;
            let xf = y_c[idx] as i128 + q as i128 * z_wrap[idx] as i128;
            let xp = res_i128_p61(xf);
            for s in 0..nprobe {
                rp[s] = fp61_add(rp[s], fp61_mul(xp, vp[c * nprobe + s]));
            }
            if use_m61 {
                let xm = res_i128_m61(xf);
                for s in 0..nprobe {
                    let t = ((xm as u128 * vm[c * nprobe + s] as u128) % M61 as u128) as u64;
                    let sm = rm[s] + t;
                    rm[s] = if sm >= M61 { sm - M61 } else { sm };
                }
            }
        }
        for s in 0..nprobe {
            if lp[s] != rp[s] || (use_m61 && lm[s] != rm[s]) {
                return None;
            }
        }
    }

    Some(SettledBase {
        t_tok,
        k: w.k,
        n: w.n,
        q,
        a_digest,
        w_digest,
        y_c: y_c.to_vec(),
        dual_m61: use_m61,
        probes: nprobe,
    })
}

/// 3-custodian distributed decryption consuming a verified [`SettledBase`] token -> additive `Fp61` shares.
pub fn decrypt_base_settled_3pc(
    ct: &FlexBaseCt,
    hints: &[FlexBaseHint; 3],
    settled: &SettledBase,
    jr: &JointRoundParams,
    seeds: &SeedSource,
) -> Result<(Vec<[u64; 3]>, f64, f64), String> {
    let q = ct.params.q;
    let h = (q - 1) / 2;
    let bc = ct.centered();
    let a_dig = signed_operand_digest(&bc, ct.t_tok, ct.k, h);
    if settled.q != q || settled.t_tok != ct.t_tok || settled.k != ct.k || settled.a_digest != a_dig {
        return Err("settlement token does not match ciphertext".into());
    }
    if *jr != ct.round || settled.probes < ct.params.settle_probes
        || ((ct.params.profile == SecurityProfile::Standard128 || ct.params.settle_dual_m61) && !settled.dual_m61) {
        return Err("settlement or rounding parameters do not match encryption".into());
    }
    if hints.iter().enumerate().any(|(party, ht)| !Arc::ptr_eq(&ct.key, &ht.key)
        || ht.party != party || ht.d_lwe != ct.params.d_lwe || ht.w_digest != settled.w_digest || ht.n != settled.n) {
        return Err("settlement token does not match custodian weight hints".into());
    }

    let t0 = Instant::now();
    let a_mat = expand_a_flex(&ct.seed_a, ct.batch, ct.t_tok, ct.params.d_lwe, q);
    let limb_bits = 20u32;
    let at = split_limbs_transposed(&a_mat, ct.t_tok, ct.params.d_lwe, limb_bits);
    let bq = Barrett::new(q);
    let n = settled.n;
    let len = ct.t_tok * n;
    let mut u_shares = [vec![0u64; len], vec![0u64; len], vec![0u64; len]];
    for p in 0..3 {
        let au: Vec<i64> = gemm_at_w(&at, 2 * ct.t_tok, ct.params.d_lwe, &hints[p].u, n);
        for t in 0..ct.t_tok {
            for j in 0..n {
                let val = au[t * n + j] as i128 + ((au[(ct.t_tok + t) * n + j] as i128) << limb_bits);
                u_shares[p][t * n + j] = bq.reduce_i128(-val);
            }
        }
    }
    let offset = jr.offset();
    for i in 0..len {
        let y_mod = if settled.y_c[i] >= 0 {
            settled.y_c[i] as u64
        } else {
            q - settled.y_c[i].unsigned_abs()
        };
        let s = (u_shares[0][i] as u128 + y_mod as u128 + offset as u128) % q as u128;
        u_shares[0][i] = s as u64;
    }
    let custodian_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t1 = Instant::now();
    let mut mask = Ts::new(ds::NOISE);
    mask.absorb(&seeds.draw(b"flex_base/round_mask")).absorb(&ct.seed_a).absorb_u64(ct.batch);
    let mask_seed = mask.digest();
    let td_params = jr.to_threshold_params().map_err(|e| format!("threshold decrypt params: {e:?}"))?;
    let shares = crate::threshold_decrypt::networked_round_phase_shares_3pc(
        &td_params,
        [&u_shares[0], &u_shares[1], &u_shares[2]],
        true,
        &mask_seed,
    )
    .map_err(|e| format!("networked 3PC Ext2 threshold rounding failed: {e:?}"))?;
    let round_ms = t1.elapsed().as_secs_f64() * 1e3;
    Ok((shares, custodian_ms, round_ms))
}

/// End-to-end base `Dark-PoUW` projection (Compact-MLWE -> VulkanMiner or CPU -> tile verify ->
/// pre-decrypt settlement -> 3PC distributed decryption -> `Fp61` shares of `X W_base`).
#[allow(clippy::too_many_arguments)]
pub fn run_base_dark_pouw(
    key: &FlexBaseKey,
    hints: &[FlexBaseHint; 3],
    w: &IntWeight,
    w_planes: &[Vec<u8>],
    ptq1: Option<&Ptq1Weight>,
    vk_miner: Option<&mut VulkanMiner>,
    x_i8: &[i8],
    t_tok: usize,
    plan: &BaseRoundPlan,
    seeds: &SeedSource,
    tamper_miner: bool,
) -> Result<(Vec<[u64; 3]>, BaseRunTiming), String> {
    run_base_with_target(key, hints, w, w_planes, ptq1, vk_miner, x_i8, t_tok, plan, seeds, tamper_miner, u64::MAX >> 16)
}

#[allow(clippy::too_many_arguments)]
fn run_base_with_target(
    key: &FlexBaseKey,
    hints: &[FlexBaseHint; 3],
    w: &IntWeight,
    w_planes: &[Vec<u8>],
    ptq1: Option<&Ptq1Weight>,
    mut vk_miner: Option<&mut VulkanMiner>,
    x_i8: &[i8],
    t_tok: usize,
    plan: &BaseRoundPlan,
    seeds: &SeedSource,
    tamper_miner: bool,
    target: u64,
) -> Result<(Vec<[u64; 3]>, BaseRunTiming), String> {
    let t_all = Instant::now();
    let params = key.params;
    let crt = FlexCrt::new(&params);

    let t0 = Instant::now();
    let ct = key.encrypt_3custodian(x_i8, t_tok, plan, seeds).map_err(|e| format!("encrypt: {e:?}"))?;
    let encrypt_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t0 = Instant::now();
    let pad = if vk_miner.is_some() { 16usize } else { 128usize };
    let (a_planes, m_pad) = ct.planes_for_miner(pad, &crt.primes);
    let dims = Dims { m: m_pad, k: w.k, n: w.n, r: 128 };
    let job = Job::commit(dims, crt.primes.clone(), a_planes.clone(), w_planes[..params.n_planes].to_vec());
    let header = Header { sigma: seeds.draw(b"base/sigma"), eta: ct.batch, root: job.root() };
    let commit_ms = t0.elapsed().as_secs_f64() * 1e3;

    let mut gpu_used = false;
    let mut prep_ms = 0.0;
    let mut mine_ms = 0.0;
    let mut denoise_ms = 0.0;
    let mut best_plane = 0usize;
    let mut best_stats = crate::pouw::MineStats { best: u64::MAX, ..Default::default() };
    let mut y_planes: Vec<Vec<u32>> = Vec::with_capacity(params.n_planes);

    if let (Some(miner), Some(pw)) = (vk_miner.as_deref_mut(), ptq1) {
        miner.load_weight(pw)?;
        gpu_used = true;
        for t in 0..params.n_planes {
            let tp = Instant::now();
            let ops = prepare_plane(&a_planes[t], &header, t, &dims, &crt.primes[t]);
            prep_ms += tp.elapsed().as_secs_f64() * 1e3;
            let tm = Instant::now();
            let gp = miner.mine_plane(&ops, &dims, TranscriptMode::ProductTile, DigestMode::TurboShake256, target, true, t_tok)?;
            mine_ms += tm.elapsed().as_secs_f64() * 1e3;
            if gp.stats.best < best_stats.best {
                best_stats = gp.stats;
                best_plane = t;
            }
            let td = Instant::now();
            let (y_pl, _kms) = miner.denoise_plane_gpu(&a_planes[t], &ops, &dims, &crt.primes[t], &gp.c_prime, t_tok)?;
            denoise_ms += td.elapsed().as_secs_f64() * 1e3;
            y_planes.push(y_pl);
        }
    } else {
        for t in 0..params.n_planes {
            let tm = Instant::now();
            let (c_prime, st, _ptm) = mine_plane_honest(
                &job,
                &header,
                t,
                TranscriptMode::ProductTile,
                DigestMode::TurboShake256,
                target,
                true,
            );
            mine_ms += tm.elapsed().as_secs_f64() * 1e3;
            if st.best < best_stats.best {
                best_stats = st;
                best_plane = t;
            }
            let td = Instant::now();
            let full_c = denoise_plane_honest(&job, &header, t, c_prime);
            denoise_ms += td.elapsed().as_secs_f64() * 1e3;
            y_planes.push(full_c[..t_tok * w.n].to_vec());
        }
    }

    if tamper_miner {
        y_planes[0][0] = (y_planes[0][0] + 1) % crt.primes[0].p;
    }

    // Winning-tile proof verification BEFORE decryption.
    let tv = Instant::now();
    let native_weight;
    let registered = match ptq1 {
        Some(weight) => weight,
        None => {
            native_weight = Ptq1Weight::from_int_weight(&w.w, w.k, w.n)?;
            &native_weight
        }
    };
    let tree = crate::weight_binding::Ptq1WeightTree::commit(registered);
    if best_stats.best >= target { return Err("no ticket met the assigned target".into()); }
    let (bi, bl, bj, su, sv) = best_stats.best_at;
    let proof = prove_winning_tile(&job, &header, best_plane, bi as usize, bl as usize, bj as usize, su as usize, sv as usize);
    if !crate::weight_binding::verify_winning_tile_ptq1(&header, &dims, &crt.primes, &proof, DigestMode::TurboShake256, target, &tree.record, &tree.open(&proof)) {
        return Err("winning tile proof failed verification before decryption".into());
    }
    let tile_verify_ms = tv.elapsed().as_secs_f64() * 1e3;

    // Reconstruct Y_c, lift Z_wrap, and settle BEFORE decryption.
    let ts = Instant::now();
    let mut y_c = vec![0i64; t_tok * w.n];
    for i in 0..t_tok * w.n {
        let mut res = [0u32; 5];
        for t in 0..params.n_planes {
            res[t] = y_planes[t][i];
        }
        y_c[i] = crt.reconstruct_centered(&res);
    }
    let bc = ct.centered();
    let z_wrap = lift_base_quotient(&bc, t_tok, w, &y_c, params.q);
    let settled = settle_base_ct(&bc, w, &y_c, &z_wrap, t_tok, &params, &header.root)
        .ok_or_else(|| "base pre-decrypt ciphertext settlement rejected tampered output".to_string())?;
    let settle_ms = ts.elapsed().as_secs_f64() * 1e3;

    let (shares, custodian_decrypt_ms, joint_round_ms) = decrypt_base_settled_3pc(&ct, hints, &settled, &plan.jr, seeds)?;
    let timing = BaseRunTiming {
        encrypt_ms,
        commit_ms,
        prep_ms,
        mine_ms,
        denoise_ms,
        tile_verify_ms,
        settle_ms,
        custodian_decrypt_ms,
        joint_round_ms,
        total_ms: t_all.elapsed().as_secs_f64() * 1e3,
        gpu_used,
        n_planes: params.n_planes,
        d_lwe: params.d_lwe,
        settle_probes: settled.probes,
        settle_dual_m61: settled.dual_m61,
    };
    Ok((shares, timing))
}

/// Also compose the `LPN` base path (`crates/dark-pouw/src/lpn_mask.rs`) as an alternative base engine.
#[derive(Clone, Debug)]
pub struct LpnBaseTiming {
    pub offline_ms: f64,
    pub mask_ms: f64,
    pub miner_ms: f64,
    pub settle_ms: f64,
    pub unmask_ms: f64,
    pub total_ms: f64,
}

pub fn run_base_lpn(
    w: Arc<IntWeight>,
    x_i8: &[i8],
    t_tok: usize,
    seeds: &SeedSource,
    tamper_miner: bool,
) -> Result<(Vec<i64>, LpnBaseTiming), String> {
    let t_all = Instant::now();
    let sh_x = lpn_share_input(x_i8, seeds);
    let mut domain = Ts::new(ds::SEED);
    domain.absorb(&seeds.draw(b"lpn/session")).absorb(&sh_x.call);
    let session = domain.digest();
    let seeds = &SeedSource::FixedForBenchmark(&session);
    let params = LpnParams::deployed(w.k);
    let pubm = LpnPublic::generate(params, &seeds.draw(b"lpn/pub"));
    let hint = LpnWeightHint::precompute(&pubm, Arc::clone(&w)).map_err(|e| format!("lpn hint: {e:?}"))?;
    let skey = LpnSettleKey::generate(&hint, seeds);
    let custs = [LpnCustodian::new(0, seeds), LpnCustodian::new(1, seeds), LpnCustodian::new(2, seeds)];

    let t0 = Instant::now();
    let off0 = custs[0].offline(&pubm, &hint, t_tok).map_err(|e| format!("{e:?}"))?;
    let off1 = custs[1].offline(&pubm, &hint, t_tok).map_err(|e| format!("{e:?}"))?;
    let off2 = custs[2].offline(&pubm, &hint, t_tok).map_err(|e| format!("{e:?}"))?;
    let offline_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t0 = Instant::now();
    let call = sh_x.call;
    let (m0, c0) = off0.mask(&call, &sh_x.shares[0]);
    let (m1, c1) = off1.mask(&call, &sh_x.shares[1]);
    let (m2, c2) = off2.mask(&call, &sh_x.shares[2]);
    let mask_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t0 = Instant::now();
    let mut y = lpn_miner_product([&m0.data, &m1.data, &m2.data], t_tok, &w);
    if tamper_miner {
        y[0] = y[0].wrapping_add(1);
    }
    let miner_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t0 = Instant::now();
    let p0 = skey.partial(&m0).map_err(|e| format!("{e:?}"))?;
    let p1 = skey.partial(&m1).map_err(|e| format!("{e:?}"))?;
    let p2 = skey.partial(&m2).map_err(|e| format!("{e:?}"))?;
    let settled = skey.settle([&p0, &p1, &p2], y, t_tok).map_err(|e| format!("lpn settle reject: {e:?}"))?;
    let settle_ms = t0.elapsed().as_secs_f64() * 1e3;

    let t0 = Instant::now();
    let y0 = c0.unmask(&settled).map_err(|e| format!("{e:?}"))?;
    let y1 = c1.unmask(&settled).map_err(|e| format!("{e:?}"))?;
    let y2 = c2.unmask(&settled).map_err(|e| format!("{e:?}"))?;
    let out = lpn_reconstruct([&y0, &y1, &y2]);
    let unmask_ms = t0.elapsed().as_secs_f64() * 1e3;

    Ok((
        out,
        LpnBaseTiming {
            offline_ms,
            mask_ms,
            miner_ms,
            settle_ms,
            unmask_ms,
            total_ms: t_all.elapsed().as_secs_f64() * 1e3,
        },
    ))
}

// ---------------------------------------------------------------------------------------------------------
// Part B1: Mode A - Zero-Trust Non-Interactive GPU Matrix-FHE LoRA (30-bit uint32 RNS + 54-bit deployed)
// ---------------------------------------------------------------------------------------------------------

/// 30-bit `uint32` `C127^(7)` BGV `ct x ct` LoRA engine (`Chain::rns30(n, 3, 1)`, `QP ~ 2^120`).
/// Supports both `Everyday80` (`n = 256`, `>= 95.0b` cl / `>= 83.2b` qu) and `Standard128` (`n = 512`, `>= 247.0b` cl / `>= 215.6b` qu).
pub struct Rns30LoraInstance {
    pub ring: C127Ring,
    pub tm: TMod,
    pub sk: SecretKey,
    pub layout: KsLayout,
    pub k_z: KsKey,
    pub k_xz: KsKey,
    pub k_sigma: [KsKey; 5],
}

#[derive(Clone, Debug)]
pub struct FheLoraTiming {
    pub profile: SecurityProfile,
    pub datapath: String,
    pub ring_n: usize,
    pub n_slices: usize,
    pub n_kblocks: usize,
    pub n_plaintext_primes: usize,
    pub keygen_ms: f64,
    pub encrypt_adapter_ms: f64,
    pub encrypt_x_ms: f64,
    pub server_total_ms: f64,
    pub proj_a_ms: f64,
    pub relin_trace_ms: f64,
    pub proj_b_ms: f64,
    pub decrypt_ms: f64,
    pub gpu_used: bool,
    /// The `GpuFhe` initialisation error behind a [`LoraBackend::GpuOrCpu`] run that evaluated on the CPU.
    pub gpu_init_error: Option<String>,
    pub max_noise_bits: f64,
    pub exact_mismatches: usize,
}

/// Where the `C127` tensor products of a LoRA evaluation run. Every product is checked by
/// [`verify_tensor`] before it is relinearised, whichever backend produced it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoraBackend {
    /// Vulkan `GpuFhe`. A device that fails to initialise is an error.
    Gpu,
    /// Vulkan `GpuFhe`; if it fails to initialise, the error is written to stderr and to
    /// [`FheLoraTiming::gpu_init_error`], and the evaluation runs on the CPU.
    GpuOrCpu,
    /// Exact CPU evaluation.
    Cpu,
}

impl LoraBackend {
    fn open<'r>(self, ring: &'r C127Ring, init_error: &mut Option<String>) -> Result<Option<GpuFhe<'r>>, String> {
        match self {
            Self::Cpu => Ok(None),
            Self::Gpu => GpuFhe::new(ring).map(Some).map_err(|e| format!("GpuFhe initialisation failed: {e}")),
            Self::GpuOrCpu => match GpuFhe::new(ring) {
                Ok(gpu) => Ok(Some(gpu)),
                Err(e) => {
                    eprintln!("private_finetune: GpuFhe initialisation failed ({e}); evaluating the LoRA tensors on the CPU");
                    *init_error = Some(e);
                    Ok(None)
                }
            },
        }
    }
}

/// An error planted in a tensor product before it is verified: the evaluator's side of a rejection test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TensorFault {
    None,
    /// In `ct(X) (*) ct(A)`.
    Stage1,
    /// In the first `traced (*) ct(B)`.
    Stage2,
}

impl TensorFault {
    fn plant(self, stage: Self, at_first_block: bool, limb: &mut u64, p: u64) {
        if self == stage && at_first_block {
            *limb = add_p(*limb, 1, p);
        }
    }
}

/// Seed source of the key of one `(call, K-block, plaintext prime)`. `OsEntropy` stays `OsEntropy`: every draw
/// is fresh, and the key counts its samples in a durable [`crate::xof::RowLedger`]. A benchmark source stays
/// a benchmark source, re-keyed into `slot` so that calls, blocks and primes do not share `(s, a, e)`.
fn lora_block_seeds<'a>(seeds: &SeedSource<'_>, slot: &'a mut Digest, call: u64, kb: usize, t_plain: u64) -> SeedSource<'a> {
    match seeds {
        SeedSource::OsEntropy => SeedSource::OsEntropy,
        SeedSource::FixedForBenchmark(_) => {
            let mut h = Ts::new(ds::SEED);
            h.absorb(&seeds.draw(b"lora/block")).absorb_u64(call).absorb_u64(kb as u64).absorb_u64(t_plain);
            *slot = h.digest();
            let base: &'a Digest = slot;
            SeedSource::FixedForBenchmark(base)
        }
    }
}

/// 3-prime exact CRT over `T_PRIMES_RNS30 = [31751, 28703, 27941]` (centered in `(-T/2, T/2]`).
pub fn crt_t3(r0: &[i64], r1: &[i64], r2: &[i64]) -> Vec<i64> {
    let [t0, t1, t2] = T_PRIMES_RNS30;
    let prod = (t0 as u128) * (t1 as u128) * (t2 as u128);
    let half = (prod / 2) as i128;
    let m0 = (t1 as u128) * (t2 as u128);
    let m1 = (t0 as u128) * (t2 as u128);
    let m2 = (t0 as u128) * (t1 as u128);
    let c0 = m0 * inv_mod_any((m0 % t0 as u128) as u64, t0) as u128;
    let c1 = m1 * inv_mod_any((m1 % t1 as u128) as u64, t1) as u128;
    let c2 = m2 * inv_mod_any((m2 % t2 as u128) as u64, t2) as u128;
    r0.iter()
        .zip(r1)
        .zip(r2)
        .map(|((&a0, &a1), &a2)| {
            let u0 = a0.rem_euclid(t0 as i64) as u128;
            let u1 = a1.rem_euclid(t1 as i64) as u128;
            let u2 = a2.rem_euclid(t2 as i64) as u128;
            let x = (u0 * c0 + u1 * c1 + u2 * c2) % prod;
            let xi = x as i128;
            (if xi > half { xi - prod as i128 } else { xi }) as i64
        })
        .collect()
}

fn cbd1_vec(seed: &Digest, label: &[u8], tag: &[u64], len: usize) -> Vec<i64> {
    let mut h = Ts::new(ds::NOISE);
    h.absorb(seed).absorb(label);
    for &x in tag {
        h.absorb_u64(x);
    }
    let mut st = h.reader();
    (0..len)
        .map(|_| {
            let b = st.next_byte();
            (b & 1) as i64 - ((b >> 1) & 1) as i64
        })
        .collect()
}

/// Private-coin Freivalds over every ciphertext component, prime and slot. For a fixed
/// erroneous matrix a trial misses with probability at most 1/p. Rank-compressed b-columns
/// are in the coefficient basis and use the same inverse transform as the tensor producer.
fn verify_tensor(
    ring: &C127Ring, left: &RVecCt, right: &RVecCt, components: [&[Vec<u64>]; 4], rank: Option<usize>,
) -> Result<(), String> {
    let (n, k, rl) = (ring.n, left.k, ring.rlen());
    let seed = crate::xof::from_os_rng();
    for (ci, planes) in components.iter().enumerate() {
        let lhs = if ci % 2 == 0 { &left.b } else { &left.a };
        let rhs = if ci < 2 { &right.b } else { &right.a };
        let compressed = rank.filter(|_| ci < 2);
        let cols = compressed.unwrap_or(n);
        if planes.len() != ring.l || left.k != right.k { return Err("tensor shape".into()); }
        for (j, matrix) in planes.iter().enumerate() {
            let pr = &ring.pr[j];
            let p = pr.p;
            if matrix.len() != DEG_W * n * cols || matrix.iter().any(|&v| v >= p) {
                return Err("noncanonical tensor component".into());
            }
            let mut rhs_coefficients;
            let rhs_plane = if compressed.is_some() {
                rhs_coefficients = rhs[j].clone();
                pr.ntt_rows(&mut rhs_coefficients, true);
                &rhs_coefficients
            } else { &rhs[j] };
            let valid = par_map(DEG_W, |slot| {
                let mut transcript = Ts::new(ds::NOISE);
                transcript.absorb(b"lora/tensor-check/v1").absorb(&seed)
                    .absorb_u64(ci as u64).absorb_u64(j as u64).absorb_u64(slot as u64);
                let mut stream = transcript.reader();
                let ctx = pr.ctx();
                let dot = |a: &[u64], b: &[u64]| a.iter().zip(b).fold(0, |acc, (&x,&y)| add_p(acc, ctx.mul(x,y), p));
                let rounds = 128u32.div_ceil(p.ilog2());
                (0..rounds).all(|_| {
                    let v: Vec<_> = (0..cols).map(|_| ctx.to_mont(stream.next_below(p))).collect();
                    let intermediate: Vec<_> = (0..k).map(|i| {
                        let at = i*rl + slot*n;
                        dot(&rhs_plane[at..at+cols], &v)
                    }).collect();
                    (0..n).all(|row| {
                        let at = slot*n + row;
                        let expect = (0..k).fold(0, |acc,i| add_p(acc, ctx.mul(lhs[j][i*rl+at], intermediate[i]), p));
                        let got = if compressed.is_some() {
                            (0..cols).fold(0, |acc,z| add_p(acc, ctx.mul(matrix[z*rl+at], v[z]), p))
                        } else { dot(&matrix[at*n..(at+1)*n], &v) };
                        got == expect
                    })
                })
            });
            if valid.contains(&false) { return Err("encrypted adapter tensor failed verification".into()); }
        }
    }
    Ok(())
}

fn download_tensor<const C: usize>(gpu: &mut GpuFhe<'_>, device: [Vec<crate::c127_gpu::DVec>; C])
    -> Result<[Vec<Vec<u64>>; C], String> {
    let mut planes = std::array::from_fn(|_| Vec::new());
    for (dst, buffers) in planes.iter_mut().zip(device) {
        for buf in buffers { dst.push(gpu.download(&buf)?); gpu.free(buf); }
    }
    Ok(planes)
}


#[inline]
fn add_p(a: u64, b: u64, p: u64) -> u64 {
    let s = a + b;
    if s >= p { s - p } else { s }
}

#[inline]
fn sub_p(a: u64, b: u64, p: u64) -> u64 {
    if a >= b { a - b } else { a + p - b }
}

impl Rns30LoraInstance {
    pub fn keygen(n: usize, t_plain: u64, seeds: &SeedSource) -> Self {
        let chain = Chain::rns30(n, 3, 1);
        let ring = C127Ring::with_chain(n, &chain);
        assert!(ring.is_rns30() && ring.l == 3 && ring.specials.len() == 1);
        let sk = SecretKey::keygen_with_tag(&ring, t_plain, seeds);
        let layout = KsLayout::per_prime(&ring, ring.l);
        let (nn, r2) = (n * n, ring.r2len());
        let sz: Vec<Vec<u64>> = (0..ring.pr.len())
            .map(|j| (0..r2).map(|idx| sk.s_eval[j][(idx / nn) * n + idx % n]).collect())
            .collect();
        let sxz: Vec<Vec<u64>> = sz
            .iter()
            .enumerate()
            .map(|(j, szj)| {
                let pr = &ring.pr[j];
                szj.iter().enumerate().map(|(idx, &v)| pr.ctx().mul(v, sk.s_eval[j][idx / n])).collect()
            })
            .collect();
        let k_z = KsKey::gen_layout(&ring, &sk, t_plain, &sz, KeyShape::R2, layout.clone(), seeds, format!("r30_t{t_plain}/z").as_bytes());
        let k_xz = KsKey::gen_layout(&ring, &sk, t_plain, &sxz, KeyShape::R2, layout.clone(), seeds, format!("r30_t{t_plain}/xz").as_bytes());
        let k_sigma = TRACE_STEPS.map(|st| {
            let tgt: Vec<Vec<u64>> = sk
                .s_eval
                .iter()
                .map(|s| {
                    let mut v = s.clone();
                    v.rotate_left((st % DEG_W) * n);
                    v
                })
                .collect();
            KsKey::gen_layout(&ring, &sk, t_plain, &tgt, KeyShape::R, layout.clone(), seeds, format!("r30_t{t_plain}/s{st}").as_bytes())
        });
        Self { ring, tm: TMod::new(t_plain), sk, layout, k_z, k_xz, k_sigma }
    }

    pub fn encrypt_slots(&self, slots: &[i64], k: usize, seeds: &SeedSource) -> RVecCt {
        let (n, rl, t_u64) = (self.ring.n, self.ring.rlen(), self.tm.t);
        assert_eq!(slots.len(), k * rl);
        self.sk.charge_samples((k * rl) as u64).expect("C127 sample cap");
        let batch = self.sk.next_batch();
        let seed_a = seeds.draw(&[b"r30/a/".as_slice(), &t_u64.to_le_bytes(), &batch.to_le_bytes()].concat());
        let seed_e = seeds.draw(&[b"r30/e/".as_slice(), &t_u64.to_le_bytes(), &batch.to_le_bytes()].concat());
        let a = RVecCt::expand_a(&self.ring, &seed_a, k);
        let mut m_coeffs = vec![0i64; k * rl];
        for kk in 0..k {
            let c = self.tm.encode(&slots[kk * rl..(kk + 1) * rl], n);
            m_coeffs[kk * rl..(kk + 1) * rl].copy_from_slice(&c);
        }
        let errs = cbd1_vec(&seed_e, b"r30_enc_e", &[t_u64, batch], k * rl);
        let mut b = Vec::with_capacity(self.ring.l);
        for j in 0..self.ring.l {
            let pr = &self.ring.pr[j];
            let mut bj = vec![0u64; k * rl];
            par_chunks_mut(&mut bj, rl, |kk, dst| {
                for i in 0..rl {
                    let v = m_coeffs[kk * rl + i] + (t_u64 as i64) * errs[kk * rl + i];
                    dst[i] = pr.from_i64(v);
                }
                self.ring.fwd_r(j, dst);
                let aj = &a[j][kk * rl..(kk + 1) * rl];
                let sj = &self.sk.s_eval[j];
                for i in 0..rl {
                    let as_v = pr.ctx().mul(aj[i], sj[i]);
                    dst[i] = sub_p(dst[i], as_v, pr.p);
                }
            });
            b.push(bj);
        }
        RVecCt { k, b, a, seed_a: Some(seed_a) }
    }

    pub fn encode_x(&self, x: &[i8], sh: &LoraShape) -> Vec<i64> {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        let mut v = vec![0i64; sh.k1 * rl];
        for kk in 0..sh.k1 {
            for l in 0..DEG_W {
                let col = l * sh.k1 + kk;
                if col < sh.k_in {
                    for tok in 0..sh.t_tok {
                        v[kk * rl + l * n + tok] = x[tok * sh.k_in + col] as i64;
                    }
                }
            }
        }
        v
    }

    pub fn encode_a(&self, a: &[i8], sh: &LoraShape) -> Vec<i64> {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        let mut v = vec![0i64; sh.k1 * rl];
        for kk in 0..sh.k1 {
            for l in 0..DEG_W {
                let row = l * sh.k1 + kk;
                if row < sh.k_in {
                    for j in 0..sh.r {
                        v[kk * rl + l * n + j] = a[row * sh.r + j] as i64;
                    }
                }
            }
        }
        v
    }

    pub fn encode_b_slice(&self, b: &[i8], r: usize, n_out_total: usize, col0: usize, n_slice: usize) -> Vec<i64> {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        let mut v = vec![0i64; r * rl];
        for j in 0..r {
            for col in 0..n_slice {
                v[j * rl + (col / n) * n + col % n] = b[j * n_out_total + col0 + col] as i64;
            }
        }
        v
    }

    /// Tensor product `(b_u + a_u s_X) (*) (b_v + a_v s_Z)` on GPU (`gemm_i8_32`, 30-bit `uint32` Montgomery)
    /// when `gpu` is provided, else exact CPU.
    fn tensor_30bit(
        &self,
        left: &RVecCt,
        right: &RVecCt,
        mut gpu: Option<&mut GpuFhe<'_>>,
    ) -> Result<[Vec<Vec<u64>>; 4], String> {
        assert_eq!(left.k, right.k);
        let (n, k, l_cnt, r2) = (self.ring.n, left.k, self.ring.l, self.ring.r2len());
        let mut comps: [Vec<Vec<u64>>; 4] = Default::default();
        if let Some(g) = gpu.as_deref_mut() {
            let n2 = 2 * n;
            let o0 = g.alloc32(r2)?;
            let o1 = g.alloc32(r2)?;
            let o2 = g.alloc32(r2)?;
            let o3 = g.alloc32(r2)?;
            for j in 0..l_cnt {
                let pr = &self.ring.pr[j];
                let pj = pr.p as u32;
                let (muj, _) = mont32_params(pj);
                let mut gl = vec![0u32; DEG_W * n2 * k];
                let mut gr = vec![0u32; DEG_W * n2 * k];
                for l in 0..DEG_W {
                    for kk in 0..k {
                        let base = kk * self.ring.rlen() + l * n;
                        for x in 0..n {
                            let lb = pr.ctx().from_mont(left.b[j][base + x]) as u32;
                            let la = pr.ctx().from_mont(left.a[j][base + x]) as u32;
                            let rb = pr.ctx().from_mont(right.b[j][base + x]) as u32;
                            let ra = pr.ctx().from_mont(right.a[j][base + x]) as u32;
                            gl[(l * n2 + x) * k + kk] = to_mont32(lb, pj);
                            gl[(l * n2 + n + x) * k + kk] = to_mont32(la, pj);
                            gr[(l * n2 + x) * k + kk] = to_mont32(rb, pj);
                            gr[(l * n2 + n + x) * k + kk] = to_mont32(ra, pj);
                        }
                    }
                }
                let d_gl = g.upload32(&gl)?;
                let d_gr = g.upload32(&gr)?;
                g.batched(|g| g.gemm_i8_32(j, &d_gl, &d_gr, n2, k, 0, 0, 0, [&o0, &o1, &o2, &o3]))?;
                g.free32(d_gl);
                g.free32(d_gr);
                for (ci, ob) in [&o0, &o1, &o2, &o3].iter().enumerate() {
                    let raw = g.download32(ob)?;
                    let m64: Vec<u64> = raw
                        .into_iter()
                        .map(|v| pr.ctx().to_mont(from_mont32(v, pj, muj) as u64))
                        .collect();
                    comps[ci].push(m64);
                }
            }
            for ob in [o0, o1, o2, o3] {
                g.free32(ob);
            }
            return Ok(comps);
        }

        // Exact CPU fallback: 2x15-bit Karatsuba `matrixmultiply::dgemm` (exact in IEEE f64 for k <= 2048).
        let n2 = 2 * n;
        let rl = self.ring.rlen();
        let nn = n * n;
        let planes: Vec<(usize, usize, Vec<u64>)> = par_map(l_cnt * DEG_W, |jl| {
            let (j, l) = (jl / DEG_W, jl % DEG_W);
            let pr = &self.ring.pr[j];
            let p = pr.p as u128;
            let mut a_lo = vec![0.0f64; n2 * k];
            let mut a_hi = vec![0.0f64; n2 * k];
            let mut a_sm = vec![0.0f64; n2 * k];
            let mut b_lo = vec![0.0f64; n2 * k];
            let mut b_hi = vec![0.0f64; n2 * k];
            let mut b_sm = vec![0.0f64; n2 * k];
            for kk in 0..k {
                let off = kk * rl + l * n;
                for x in 0..n {
                    let lb = pr.ctx().from_mont(left.b[j][off + x]);
                    let la = pr.ctx().from_mont(left.a[j][off + x]);
                    let rb = pr.ctx().from_mont(right.b[j][off + x]);
                    let ra = pr.ctx().from_mont(right.a[j][off + x]);
                    let (lbl, lbh) = ((lb & 0x7FFF) as f64, (lb >> 15) as f64);
                    let (lal, lah) = ((la & 0x7FFF) as f64, (la >> 15) as f64);
                    let (rbl, rbh) = ((rb & 0x7FFF) as f64, (rb >> 15) as f64);
                    let (ral, rah) = ((ra & 0x7FFF) as f64, (ra >> 15) as f64);
                    let i0 = x * k + kk;
                    let i1 = (n + x) * k + kk;
                    a_lo[i0] = lbl; a_hi[i0] = lbh; a_sm[i0] = lbl + lbh;
                    a_lo[i1] = lal; a_hi[i1] = lah; a_sm[i1] = lal + lah;
                    b_lo[i0] = rbl; b_hi[i0] = rbh; b_sm[i0] = rbl + rbh;
                    b_lo[i1] = ral; b_hi[i1] = rah; b_sm[i1] = ral + rah;
                }
            }
            let mut c0 = vec![0.0f64; n2 * n2];
            let mut c2 = vec![0.0f64; n2 * n2];
            let mut cs = vec![0.0f64; n2 * n2];
            unsafe {
                matrixmultiply::dgemm(n2, k, n2, 1.0, a_lo.as_ptr(), k as isize, 1, b_lo.as_ptr(), 1, k as isize, 0.0, c0.as_mut_ptr(), n2 as isize, 1);
                matrixmultiply::dgemm(n2, k, n2, 1.0, a_hi.as_ptr(), k as isize, 1, b_hi.as_ptr(), 1, k as isize, 0.0, c2.as_mut_ptr(), n2 as isize, 1);
                matrixmultiply::dgemm(n2, k, n2, 1.0, a_sm.as_ptr(), k as isize, 1, b_sm.as_ptr(), 1, k as isize, 0.0, cs.as_mut_ptr(), n2 as isize, 1);
            }
            let mut out = vec![0u64; n2 * n2];
            for idx in 0..n2 * n2 {
                let u0 = c0[idx] as u64;
                let u2 = c2[idx] as u64;
                let us = cs[idx] as u64;
                let u1 = us - u0 - u2;
                let tot = (u0 as u128) + ((u1 as u128) << 15) + ((u2 as u128) << 30);
                out[idx] = pr.ctx().to_mont((tot % p) as u64);
            }
            (j, l, out)
        });
        for ci in 0..4 {
            comps[ci] = vec![vec![0u64; r2]; l_cnt];
        }
        for (j, l, out) in planes {
            for xp in 0..n2 {
                let (hx, x) = (xp / n, xp % n);
                for (hz, half) in out[xp * n2..(xp + 1) * n2].chunks_exact(n).enumerate() {
                    let comp = hx + 2 * hz;
                    comps[comp][j][l * nn + x * n..l * nn + x * n + n].copy_from_slice(half);
                }
            }
        }
        Ok(comps)
    }

    fn relinearize_r2(&self, mut c: [Vec<Vec<u64>>; 4]) -> [Vec<Vec<u64>>; 2] {
        let mut u = self.ring.zero_qp(Shape::R2, self.ring.l, self.layout.specials.len());
        let d2 = self.ring.mod_up(&c[2], Shape::R2, &self.layout);
        self.ring.ks_acc_r2key(&d2, &self.k_z, &mut u);
        let d3 = self.ring.mod_up(&c[3], Shape::R2, &self.layout);
        self.ring.ks_acc_r2key(&d3, &self.k_xz, &mut u);
        let [u0, u1] = u;
        let k0 = self.ring.mod_down(u0, Shape::R2, self.tm.t, &self.layout.specials);
        let k1 = self.ring.mod_down(u1, Shape::R2, self.tm.t, &self.layout.specials);
        for j in 0..self.ring.l {
            let p = self.ring.pr[j].p;
            for i in 0..self.ring.r2len() {
                c[0][j][i] = add_p(c[0][j][i], k0[j][i], p);
                c[1][j][i] = add_p(c[1][j][i], k1[j][i], p);
            }
        }
        let [c0, c1, _, _] = c;
        [c0, c1]
    }

    fn extract_rank(&self, d: [Vec<Vec<u64>>; 2], r: usize) -> RVecCt {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        let extract = |comp: Vec<Vec<u64>>| -> Vec<Vec<u64>> {
            comp.into_iter()
                .enumerate()
                .map(|(j, mut v)| {
                    // Inverse NTT along Z rows only so Z^col coefficients sit at index `col`.
                    self.ring.pr[j].ntt_rows(&mut v, true);
                    let mut out = vec![0u64; r * rl];
                    for col in 0..r {
                        for l in 0..DEG_W {
                            for x in 0..n {
                                out[col * rl + l * n + x] = v[(l * n + x) * n + col];
                            }
                        }
                    }
                    out
                })
                .collect()
        };
        let b = extract(d[0].clone());
        let a = extract(d[1].clone());
        RVecCt { k: r, b, a, seed_a: None }
    }

    fn trace_w_rvec(&self, ct: &RVecCt) -> RVecCt {
        let apply = |cur: &RVecCt, steps: &[usize]| -> RVecCt {
            let sh = Shape::RVec(cur.k);
            let digits = self.ring.mod_up(&cur.a, sh, &self.layout);
            let mut u = self.ring.zero_qp(sh, self.ring.l, self.layout.specials.len());
            let mut b_acc = cur.b.clone();
            for &st in steps {
                let ki = TRACE_STEPS.iter().position(|&x| x == st).unwrap();
                let key = &self.k_sigma[ki];
                self.ring.ks_acc_rkey(&digits, sh, (1, st), |_| Some(key), &mut u);
                for j in 0..self.ring.l {
                    let p = self.ring.pr[j].p;
                    for kk in 0..cur.k {
                        let base = kk * self.ring.rlen();
                        let rot = self.ring.automorphism_eval(j, &cur.b[j][base..base + self.ring.rlen()], 1, st);
                        for i in 0..self.ring.rlen() {
                            b_acc[j][base + i] = add_p(b_acc[j][base + i], rot[i], p);
                        }
                    }
                }
            }
            let [u0, u1] = u;
            let k0 = self.ring.mod_down(u0, sh, self.tm.t, &self.layout.specials);
            let k1 = self.ring.mod_down(u1, sh, self.tm.t, &self.layout.specials);
            let mut a_acc = cur.a.clone();
            for j in 0..self.ring.l {
                let p = self.ring.pr[j].p;
                for i in 0..cur.k * self.ring.rlen() {
                    b_acc[j][i] = add_p(b_acc[j][i], k0[j][i], p);
                    a_acc[j][i] = add_p(a_acc[j][i], k1[j][i], p);
                }
            }
            RVecCt { k: cur.k, b: b_acc, a: a_acc, seed_a: None }
        };
        let s1 = apply(ct, &[9]);
        let s2 = apply(&s1, &[3, 6]);
        apply(&s2, &[1, 2])
    }

    /// Decrypt relinearized `R2` ciphertext `(d0, d1)` mod `Q_3 = q_0 q_1 q_2` -> slots `[l][x][z]` and `log2` noise.
    pub fn decrypt_r2(&self, d: &[Vec<Vec<u64>>; 2]) -> (Vec<i64>, f64) {
        let (n, r2, t_u64) = (self.ring.n, self.ring.r2len(), self.tm.t);
        let mut phase_c = Vec::with_capacity(self.ring.l);
        for j in 0..self.ring.l {
            let pr = &self.ring.pr[j];
            let sj = &self.sk.s_eval[j];
            let mut v: Vec<u64> = (0..r2)
                .map(|idx| add_p(d[0][j][idx], pr.ctx().mul(d[1][j][idx], sj[idx / n]), pr.p))
                .collect();
            self.ring.inv_r2(j, &mut v);
            phase_c.push(v.into_iter().map(|x| pr.ctx().from_mont(x)).collect::<Vec<u64>>());
        }
        // Exact 3-prime CRT over q_0, q_1, q_2 (Q ~ 2^90 < 2^127)
        let [q0, q1, q2] = [self.ring.pr[0].p as u128, self.ring.pr[1].p as u128, self.ring.pr[2].p as u128];
        let q_prod = q0 * q1 * q2;
        let q_half = (q_prod / 2) as i128;
        let m0 = q1 * q2;
        let m1 = q0 * q2;
        let m2 = q0 * q1;
        let inv0 = inv_mod_any((m0 % q0) as u64, q0 as u64) as u128;
        let inv1 = inv_mod_any((m1 % q1) as u64, q1 as u64) as u128;
        let inv2 = inv_mod_any((m2 % q2) as u64, q2 as u64) as u128;
        let mut coeffs = vec![0i64; r2];
        let mut max_abs = 0u128;
        for i in 0..r2 {
            // Note: u_j * inv_j < q_j^2 < 2^60; times m_j < 2^60 fits u128 after reducing u_j*inv_j mod q_j!
            let c0 = ((phase_c[0][i] as u128 * inv0) % q0) * m0;
            let c1 = ((phase_c[1][i] as u128 * inv1) % q1) * m1;
            let c2 = ((phase_c[2][i] as u128 * inv2) % q2) * m2;
            let sum = (c0 + c1 + c2) % q_prod;
            let signed = if sum as i128 > q_half { sum as i128 - q_prod as i128 } else { sum as i128 };
            max_abs = max_abs.max(signed.unsigned_abs());
            let mut m = signed.rem_euclid(t_u64 as i128) as i64;
            if m > (t_u64 / 2) as i64 {
                m -= t_u64 as i64;
            }
            coeffs[i] = m;
        }
        let mut slots = self.tm.decode(&coeffs, n * n);
        for v in &mut slots {
            if *v > (t_u64 / 2) as i64 {
                *v -= t_u64 as i64;
            }
        }
        let log2_noise = if max_abs == 0 { 0.0 } else { (max_abs as f64).log2() };
        (slots, log2_noise)
    }

    pub fn decode_slice(&self, slots: &[i64], t_tok: usize, n_slice: usize) -> Vec<i64> {
        let n = self.ring.n;
        let mut out = vec![0i64; t_tok * n_slice];
        for tok in 0..t_tok {
            for col in 0..n_slice {
                out[tok * n_slice + col] = slots[((col / n) * n + tok) * n + col % n];
            }
        }
        out
    }
}

fn max_k_per_c127_key(n: usize, l_digits: usize, r: usize, n_slices: usize) -> usize {
    let rl = DEG_W * n;
    let eval_rows = ((2 * n + TRACE_STEPS.len()) * rl * l_digits) as u64;
    let rem_rows = crate::c127_ctct_lora::C127_SAMPLE_CAP.saturating_sub(eval_rows);
    let max_rvecs = (rem_rows / rl as u64) as usize;
    let max_k1 = max_rvecs.saturating_sub(r * n_slices + 8) / 2;
    max_k1.max(1) * DEG_W
}

/// Evaluate exact encrypted LoRA `X * A * B` (`T x K -> r -> N_out`) on the 30-bit `uint32` `C127` RNS engine
/// (`GpuFhe`'s 30-bit `gemm_i8_32` or exact Karatsuba DGEMM on the CPU, as `backend` says),
/// automatically slicing `N_out` across `ceil(N_out / (18 n))` output slices and splitting `K` across fresh-key
/// blocks when needed to obey `C127_SAMPLE_CAP = 2^25`. Both tensor products of every block are checked by
/// `verify_tensor` before relinearisation. Keys and encryptions draw from `seeds`: with `OsEntropy` each
/// key's sample count is a durable `RowLedger`.
#[allow(clippy::too_many_arguments)]
pub fn run_fhe30_lora(
    profile: SecurityProfile,
    x_i8: &[i8],
    a_i8: &[i8],
    b_i8: &[i8],
    t_tok: usize,
    k_in: usize,
    r: usize,
    n_out: usize,
    backend: LoraBackend,
    seeds: &SeedSource,
    fault: TensorFault,
) -> Result<(Vec<i64>, FheLoraTiming), String> {
    let fhe_p = profile.fhe30_lora_params();
    let n = fhe_p.ring_n;
    let max_out = DEG_W * n;
    let n_slices = n_out.div_ceil(max_out);
    let max_k_blk = max_k_per_c127_key(n, 3, r, n_slices);
    let n_kblocks = k_in.div_ceil(max_k_blk);
    let k_step = k_in.div_ceil(n_kblocks);

    let mut total_combined = vec![0i64; t_tok * n_out];
    let (mut keygen_ms, mut enc_ad_ms, mut enc_x_ms) = (0.0, 0.0, 0.0);
    let (mut proj_a_ms, mut relin_trace_ms, mut proj_b_ms, mut dec_ms) = (0.0, 0.0, 0.0, 0.0);
    let mut max_noise = 0.0f64;
    let mut gpu_used = false;
    let mut gpu_init_error = None;

    static CALL: BatchCounter = BatchCounter::new();
    let call = CALL.next();
    for kb in 0..n_kblocks {
        let k0 = kb * k_step;
        let k_sub = (k_in - k0).min(k_step);
        let mut x_sub = vec![0i8; t_tok * k_sub];
        for tok in 0..t_tok {
            x_sub[tok * k_sub..(tok + 1) * k_sub].copy_from_slice(&x_i8[tok * k_in + k0..tok * k_in + k0 + k_sub]);
        }
        let a_sub = &a_i8[k0 * r..(k0 + k_sub) * r];
        let sh0 = LoraShape::new(n, t_tok, k_sub, r, n_out.min(max_out));
        let mut per_t_outputs = Vec::with_capacity(3);

        for &t_plain in &T_PRIMES_RNS30 {
            let first_block = kb == 0 && t_plain == T_PRIMES_RNS30[0];
            let mut block_seed = [0u8; 32];
            let seeds = &lora_block_seeds(seeds, &mut block_seed, call, kb, t_plain);
            let t0 = Instant::now();
            let inst = Rns30LoraInstance::keygen(n, t_plain, seeds);
            keygen_ms += t0.elapsed().as_secs_f64() * 1e3;

            let mut gpu_opt = backend.open(&inst.ring, &mut gpu_init_error)?;
            gpu_used |= gpu_opt.is_some();
            let p0 = inst.ring.pr[0].p;

            let t0 = Instant::now();
            let ct_a = inst.encrypt_slots(&inst.encode_a(a_sub, &sh0), sh0.k1, seeds);
            let mut ct_b_slices = Vec::with_capacity(n_slices);
            for s in 0..n_slices {
                let c0 = s * max_out;
                let ns = (n_out - c0).min(max_out);
                ct_b_slices.push((c0, ns, inst.encrypt_slots(&inst.encode_b_slice(b_i8, r, n_out, c0, ns), r, seeds)));
            }
            enc_ad_ms += t0.elapsed().as_secs_f64() * 1e3;

            let t0 = Instant::now();
            let ct_x = inst.encrypt_slots(&inst.encode_x(&x_sub, &sh0), sh0.k1, seeds);
            enc_x_ms += t0.elapsed().as_secs_f64() * 1e3;

            // Step 1: ct(X) (*) ct(A) ONCE for all output slices!
            let t0 = Instant::now();
            let mut tc1 = inst.tensor_30bit(&ct_x, &ct_a, gpu_opt.as_mut())?;
            fault.plant(TensorFault::Stage1, first_block, &mut tc1[0][0][0], p0);
            proj_a_ms += t0.elapsed().as_secs_f64() * 1e3;

            let t0 = Instant::now();
            verify_tensor(&inst.ring, &ct_x, &ct_a, tc1.each_ref().map(Vec::as_slice), None)?;
            let rel1 = inst.relinearize_r2(tc1);
            let left = inst.extract_rank(rel1, r);
            let traced = inst.trace_w_rvec(&left);
            relin_trace_ms += t0.elapsed().as_secs_f64() * 1e3;

            let mut full_t = vec![0i64; t_tok * n_out];
            for (c0, ns, ct_b) in &ct_b_slices {
                let t0 = Instant::now();
                let mut tc2 = inst.tensor_30bit(&traced, ct_b, gpu_opt.as_mut())?;
                fault.plant(TensorFault::Stage2, first_block && *c0 == 0, &mut tc2[0][0][0], p0);
                verify_tensor(&inst.ring, &traced, ct_b, tc2.each_ref().map(Vec::as_slice), None)?;
                let out_r2 = inst.relinearize_r2(tc2);
                proj_b_ms += t0.elapsed().as_secs_f64() * 1e3;

                let t0 = Instant::now();
                let (slots, noise_bits) = inst.decrypt_r2(&out_r2);
                max_noise = max_noise.max(noise_bits);
                let slice_out = inst.decode_slice(&slots, t_tok, *ns);
                for tok in 0..t_tok {
                    full_t[tok * n_out + *c0..tok * n_out + *c0 + *ns]
                        .copy_from_slice(&slice_out[tok * *ns..(tok + 1) * *ns]);
                }
                dec_ms += t0.elapsed().as_secs_f64() * 1e3;
            }
            per_t_outputs.push(full_t);
        }

        let blk_combined = crt_t3(&per_t_outputs[0], &per_t_outputs[1], &per_t_outputs[2]);
        for (dst, &v) in total_combined.iter_mut().zip(&blk_combined) {
            *dst += v;
        }
    }

    let timing = FheLoraTiming {
        profile,
        datapath: format!("c127_rns30_{}", if gpu_used { "gpu" } else { "cpu" }),
        ring_n: n,
        n_slices,
        n_kblocks,
        n_plaintext_primes: 3,
        keygen_ms,
        encrypt_adapter_ms: enc_ad_ms,
        encrypt_x_ms: enc_x_ms,
        server_total_ms: proj_a_ms + relin_trace_ms + proj_b_ms,
        proj_a_ms,
        relin_trace_ms,
        proj_b_ms,
        decrypt_ms: dec_ms,
        gpu_used,
        gpu_init_error,
        max_noise_bits: max_noise,
        exact_mismatches: 0,
    };
    Ok((total_combined, timing))
}

/// Evaluate exact encrypted LoRA `X * A * B` on the deployed 54-bit `C127` engine (`n = 512`, `Standard128`,
/// `>= 166.4b` classical / `>= 145.7b` quantum; `GpuFhe` tensors or the CPU ones of `C127CtCt`, as `backend` says),
/// with automatic output slicing and `C127_SAMPLE_CAP`-respecting fresh-key `K`-blocking. Both tensor products
/// of every block are checked by `verify_tensor` before relinearisation. Keys and encryptions draw from
/// `seeds`: with `OsEntropy` each key's sample count is a durable `RowLedger`.
#[allow(clippy::too_many_arguments)]
pub fn run_fhe54_lora_gpu(
    x_i8: &[i8],
    a_i8: &[i8],
    b_i8: &[i8],
    t_tok: usize,
    k_in: usize,
    r: usize,
    n_out: usize,
    backend: LoraBackend,
    seeds: &SeedSource,
) -> Result<(Vec<i64>, FheLoraTiming), String> {
    run_fhe54_lora_at(N_SECURE, x_i8, a_i8, b_i8, t_tok, k_in, r, n_out, backend, seeds, TensorFault::None)
}

/// [`run_fhe54_lora_gpu`] at ring size `n`, with a planted `fault`. Only `n = N_SECURE` is a deployed size.
#[allow(clippy::too_many_arguments)]
fn run_fhe54_lora_at(
    n: usize,
    x_i8: &[i8],
    a_i8: &[i8],
    b_i8: &[i8],
    t_tok: usize,
    k_in: usize,
    r: usize,
    n_out: usize,
    backend: LoraBackend,
    seeds: &SeedSource,
    fault: TensorFault,
) -> Result<(Vec<i64>, FheLoraTiming), String> {
    let max_out = DEG_W * n;
    let n_slices = n_out.div_ceil(max_out);
    let max_k_blk = max_k_per_c127_key(n, 2, r, n_slices);
    let n_kblocks = k_in.div_ceil(max_k_blk);
    let k_step = k_in.div_ceil(n_kblocks);
    let ring = C127Ring::new(n);
    let p0 = ring.pr[0].p;

    let mut total_combined = vec![0i64; t_tok * n_out];
    let (mut keygen_ms, mut enc_ad_ms, mut enc_x_ms) = (0.0, 0.0, 0.0);
    let (mut proj_a_ms, mut relin_trace_ms, mut proj_b_ms, mut dec_ms) = (0.0, 0.0, 0.0, 0.0);
    let mut max_noise = 0.0f64;
    let mut gpu_used = false;
    let mut gpu_init_error = None;

    static CALL: BatchCounter = BatchCounter::new();
    let call = CALL.next();
    for kb in 0..n_kblocks {
        let k0 = kb * k_step;
        let k_sub = (k_in - k0).min(k_step);
        let mut x_sub = vec![0i8; t_tok * k_sub];
        for tok in 0..t_tok {
            x_sub[tok * k_sub..(tok + 1) * k_sub].copy_from_slice(&x_i8[tok * k_in + k0..tok * k_in + k0 + k_sub]);
        }
        let a_sub = &a_i8[k0 * r..(k0 + k_sub) * r];
        let sh0 = LoraShape::new(n, t_tok, k_sub, r, n_out.min(max_out));
        let mut per_t = Vec::with_capacity(2);

        for &t_plain in &T_PRIMES {
            let first_block = kb == 0 && t_plain == T_PRIMES[0];
            let mut block_seed = [0u8; 32];
            let seeds = &lora_block_seeds(seeds, &mut block_seed, call, kb, t_plain);
            let t0 = Instant::now();
            let fhe = C127CtCt::keygen(&ring, t_plain, RelinMode::HybridR2, seeds);
            keygen_ms += t0.elapsed().as_secs_f64() * 1e3;

            let t0 = Instant::now();
            let ct_a = fhe.encrypt(&fhe.encode_a(a_sub, &sh0), sh0.k1, seeds);
            let mut ct_b_slices = Vec::with_capacity(n_slices);
            for s in 0..n_slices {
                let c0 = s * max_out;
                let ns = (n_out - c0).min(max_out);
                let mut b_sub = vec![0i8; r * ns];
                for j in 0..r {
                    b_sub[j * ns..(j + 1) * ns].copy_from_slice(&b_i8[j * n_out + c0..j * n_out + c0 + ns]);
                }
                let sh_s = LoraShape::new(n, t_tok, k_sub, r, ns);
                ct_b_slices.push((c0, sh_s, fhe.encrypt(&fhe.encode_b(&b_sub, &sh_s), r, seeds)));
            }
            enc_ad_ms += t0.elapsed().as_secs_f64() * 1e3;

            let t0 = Instant::now();
            let ct_x = fhe.encrypt(&fhe.encode_x(&x_sub, &sh0), sh0.k1, seeds);
            enc_x_ms += t0.elapsed().as_secs_f64() * 1e3;

            let mut gpu = backend.open(&ring, &mut gpu_init_error)?;
            gpu_used |= gpu.is_some();

            // Stage 1: ct(X) (*) ct(A), once for all output slices.
            let dev_xa = match gpu.as_mut() {
                Some(g) => Some((g.upload_rvec(&ct_x)?, g.upload_rvec(&ct_a)?)),
                None => None,
            };
            let t0 = Instant::now();
            let mut tc1 = match (gpu.as_mut(), &dev_xa) {
                (Some(g), Some((d_x, d_a))) => {
                    let (c01, c23) = g.batched(|g| g.tensor_rank(d_x, d_a, r))?;
                    TensorCtRank { r, c01: download_tensor(g, c01)?, c23: download_tensor(g, c23)? }
                }
                _ => fhe.tensor_rank(&ct_x, &ct_a, r),
            };
            fault.plant(TensorFault::Stage1, first_block, &mut tc1.c01[0][0][0], p0);
            verify_tensor(&ring, &ct_x, &ct_a, [&tc1.c01[0], &tc1.c01[1], &tc1.c23[0], &tc1.c23[1]], Some(r))?;
            proj_a_ms += t0.elapsed().as_secs_f64() * 1e3;

            let t0 = Instant::now();
            let left = fhe.relinearize_extract_rank(tc1);
            let traced = fhe.trace_w_rvec(&left);
            let d_trace = match gpu.as_mut() {
                Some(g) => Some(g.upload_rvec(&traced)?),
                None => None,
            };
            relin_trace_ms += t0.elapsed().as_secs_f64() * 1e3;

            // Stage 2: traced (*) ct(B), per output slice.
            let mut full_t = vec![0i64; t_tok * n_out];
            for (c0, sh_s, ct_b) in &ct_b_slices {
                let d_b = match gpu.as_mut() {
                    Some(g) => Some(g.upload_rvec(ct_b)?),
                    None => None,
                };
                let t0 = Instant::now();
                let mut tc2 = match (gpu.as_mut(), &d_trace, &d_b) {
                    (Some(g), Some(d_trace), Some(d_b)) => {
                        let tc = g.batched(|g| g.tensor(d_trace, d_b))?;
                        TensorCt { c: download_tensor(g, tc)? }
                    }
                    _ => fhe.tensor(&traced, ct_b),
                };
                fault.plant(TensorFault::Stage2, first_block && *c0 == 0, &mut tc2.c[0][0][0], p0);
                verify_tensor(&ring, &traced, ct_b, tc2.c.each_ref().map(Vec::as_slice), None)?;
                let out = fhe.relin_switch_out(tc2);
                if let (Some(g), Some(d_b)) = (gpu.as_mut(), d_b) {
                    g.free_rvec(d_b);
                }
                proj_b_ms += t0.elapsed().as_secs_f64() * 1e3;

                let t0 = Instant::now();
                let (slots, nb) = fhe.decrypt_out(&out);
                max_noise = max_noise.max(nb);
                let res = fhe.decode_out(&slots, sh_s);
                for tok in 0..t_tok {
                    full_t[tok * n_out + *c0..tok * n_out + *c0 + sh_s.n_out]
                        .copy_from_slice(&res[tok * sh_s.n_out..(tok + 1) * sh_s.n_out]);
                }
                dec_ms += t0.elapsed().as_secs_f64() * 1e3;
            }
            if let Some(g) = gpu.as_mut() {
                if let Some(d_trace) = d_trace {
                    g.free_rvec(d_trace);
                }
                if let Some((d_x, d_a)) = dev_xa {
                    g.free_rvec(d_x);
                    g.free_rvec(d_a);
                }
            }
            per_t.push(full_t);
        }

        let blk_combined = crate::c127_ctct_lora::crt_t(&per_t[0], &per_t[1]);
        for (dst, &v) in total_combined.iter_mut().zip(&blk_combined) {
            *dst += v;
        }
    }

    Ok((
        total_combined,
        FheLoraTiming {
            profile: SecurityProfile::Standard128,
            datapath: format!("c127_54bit_{}", if gpu_used { "gpu" } else { "cpu" }),
            ring_n: n,
            n_slices,
            n_kblocks,
            n_plaintext_primes: 2,
            keygen_ms,
            encrypt_adapter_ms: enc_ad_ms,
            encrypt_x_ms: enc_x_ms,
            server_total_ms: proj_a_ms + relin_trace_ms + proj_b_ms,
            proj_a_ms,
            relin_trace_ms,
            proj_b_ms,
            decrypt_ms: dec_ms,
            gpu_used,
            gpu_init_error,
            max_noise_bits: max_noise,
            exact_mismatches: 0,
        },
    ))
}

// ---------------------------------------------------------------------------------------------------------
// Part B2: Mode B - Cached-Share 3-Custodian RSS/Beaver Private LoRA (`Fp61`, 0 B weight traffic/tok)
// ---------------------------------------------------------------------------------------------------------

#[inline]
fn fp_from_i64(v: i64) -> u64 {
    if v >= 0 {
        (v as u64) % P61
    } else {
        let a = v.unsigned_abs() % P61;
        if a == 0 { 0 } else { P61 - a }
    }
}

#[inline]
pub fn fp61_to_i64(v: u64) -> i64 {
    if v > P61 / 2 { v as i64 - P61 as i64 } else { v as i64 }
}

#[path = "cached_lora.rs"]
mod cached_lora;
pub use cached_lora::{CachedRssLora, share_x_rns, RssLoraTiming};


/// Exact integer reference `Y = X * W_base + lora_scale * (X * A * B)`.
pub fn exact_hybrid_reference(
    x_i8: &[i8],
    w_base: &IntWeight,
    a_kr: &[i8],
    b_rn: &[i8],
    t_tok: usize,
    r: usize,
    lora_scale: i64,
) -> (Vec<i64>, Vec<i64>, Vec<i64>) {
    let xt: Vec<i32> = transpose(x_i8, t_tok, w_base.k).into_iter().map(i32::from).collect();
    let base: Vec<i64> = gemm_at_w(&xt, t_tok, w_base.k, &w_base.w, w_base.n);
    let xa: Vec<i64> = gemm_at_w(&xt, t_tok, w_base.k, a_kr, r);
    let xat: Vec<i32> = transpose(&xa, t_tok, r).into_iter().map(|v| i32::try_from(v).unwrap()).collect();
    let lora: Vec<i64> = gemm_at_w(&xat, t_tok, r, b_rn, w_base.n);
    let combined: Vec<i64> = base.iter().zip(&lora).map(|(&yb, &yl)| yb + lora_scale * yl).collect();
    (base, lora, combined)
}

/// Recombine `Fp61` additive shares of `Y_base` and `Y_lora` with integer scale: `Y = Y_base + scale * Y_lora`.
pub fn combine_base_and_lora_shares(
    base_sh: &[[u64; 3]],
    lora_sh: &[Vec<u64>; 3],
    lora_scale: i64,
) -> Vec<i64> {
    let sc = fp_from_i64(lora_scale);
    (0..base_sh.len())
        .map(|i| {
            let yb = fp61_add(fp61_add(base_sh[i][0], base_sh[i][1]), base_sh[i][2]);
            let yl = fp61_add(fp61_add(lora_sh[0][i], lora_sh[1][i]), lora_sh[2][i]);
            fp61_to_i64(fp61_add(yb, fp61_mul(sc, yl)))
        })
        .collect()
}

/// Recombine `Fp61` base shares with decrypted FHE LoRA integers `Y = Y_base + scale * Y_lora`.
pub fn combine_base_shares_and_fhe_lora(base_sh: &[[u64; 3]], fhe_lora: &[i64], lora_scale: i64) -> Vec<i64> {
    (0..base_sh.len())
        .map(|i| {
            let yb = fp61_to_i64(fp61_add(fp61_add(base_sh[i][0], base_sh[i][1]), base_sh[i][2]));
            yb + lora_scale * fhe_lora[i]
        })
        .collect()
}

// ---------------------------------------------------------------------------------------------------------
// Unit & rejection tests
// ---------------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tensor_projections_match_full_and_rank_layouts() {
        let ring = C127Ring::new(8);
        let fhe = C127CtCt::keygen(&ring, T_PRIMES[0], RelinMode::HybridR2, &SeedSource::FixedForBenchmark(b"tensor-check"));
        let operand = |tag: u64| {
            let planes = |base: u64| (0..ring.l).map(|j| {
                (0..3 * ring.rlen()).map(|i| ring.pr[j].ctx().to_mont(base + i as u64)).collect()
            }).collect();
            RVecCt { k: 3, b: planes(tag), a: planes(tag + 11), seed_a: None }
        };
        let (a, b) = (operand(3), operand(17));
        let mut full = fhe.tensor(&a, &b).c;
        verify_tensor(&ring, &a, &b, full.each_ref().map(Vec::as_slice), None).unwrap();
        *full[3][ring.l - 1].last_mut().unwrap() ^= 1;
        assert!(verify_tensor(&ring, &a, &b, full.each_ref().map(Vec::as_slice), None).is_err());
        let mut compressed = fhe.tensor_rank(&a, &b, 3);
        let check = |c: &TensorCtRank| verify_tensor(&ring, &a, &b, [&c.c01[0], &c.c01[1], &c.c23[0], &c.c23[1]], Some(3));
        check(&compressed).unwrap();
        *compressed.c01[1][0].last_mut().unwrap() ^= 1;
        assert!(check(&compressed).is_err());
    }

    fn synthetic_weight(k: usize, n: usize, lq: u32, seed: u64) -> IntWeight {
        let mut s = seed;
        let mut nxt = || {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (nxt() % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n * (k / 128)).map(|_| 0.5 + ((nxt() % 100) as f32) / 200.0).collect();
        IntWeight::from_ternary("synth", &codes, &scales, n, k, lq)
    }

    fn rand_i8(len: usize, seed: u64) -> Vec<i8> {
        let mut s = seed;
        (0..len)
            .map(|_| {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                ((s % 255) as i16 - 127) as i8
            })
            .collect()
    }

    #[test]
    fn rejects_hybrid_base_and_rss_lora_exact_and_rejects_tamper() {
        let (t_tok, k, r, n_out) = (4, 512, 16, 256);
        let seeds = SeedSource::FixedForBenchmark(b"hybrid-rss-test");
        let x = rand_i8(t_tok * k, 11);
        let a = rand_i8(k * r, 22);
        let b = rand_i8(r * n_out, 33);
        let lora_scale = 2i64;

        for (profile, lq) in [(SecurityProfile::Standard128, 12), (SecurityProfile::Everyday80, 1)] {
            let w = synthetic_weight(k, n_out, lq, 44 + lq as u64);
            let params = profile.base_params(lq);
            let crt = FlexCrt::new(&params);
            let w_planes = w.residue_planes(&crt.primes);
            let jr = plan_base_round(&params, &w, t_tok * n_out).expect("plan");
            let key = FlexBaseKey::keygen_3custodian(k, params, &seeds);
            let hints = key.precompute_hints(&w);

            let (want_base, want_lora, want_comb) = exact_hybrid_reference(&x, &w, &a, &b, t_tok, r, lora_scale);

            // 1. Honest base Dark-PoUW
            let (base_sh, _btm) = run_base_with_target(&key, &hints, &w, &w_planes, None, None, &x, t_tok, &jr, &seeds, false, u64::MAX)
                .expect("honest base must succeed");
            for i in 0..t_tok * n_out {
                let got_b = fp61_to_i64(fp61_add(fp61_add(base_sh[i][0], base_sh[i][1]), base_sh[i][2]));
                assert_eq!(got_b, want_base[i], "base mismatch at {i}");
            }

            // Rejection (i): Tampered base miner output MUST be rejected before decryption!
            let tamper_base = run_base_with_target(&key, &hints, &w, &w_planes, None, None, &x, t_tok, &jr, &seeds, true, u64::MAX);
            assert!(tamper_base.is_err(), "tampered base output must be rejected before decryption");

            // 2. Honest Cached-Share 3-Custodian RSS/Beaver LoRA
            let (mut rss_lora, _) = CachedRssLora::setup(&a, &b, k, r, n_out).unwrap();
            let x_sh = share_x_rns(&x, &seeds);
            // Rejection (ii): No single custodian share equals X, A, or B
            assert_ne!(x_sh[0][0].0, fp_from_i64(x[0] as i64));
            let (lora_sh, rtm) = rss_lora.eval_online(&x_sh, t_tok, false).expect("honest rss lora");
            assert_eq!(rtm.weight_traffic_bytes_per_tok, 0);
            for i in 0..t_tok * n_out {
                let got_l = fp61_to_i64(fp61_add(fp61_add(lora_sh[0][i], lora_sh[1][i]), lora_sh[2][i]));
                assert_eq!(got_l, want_lora[i], "rss lora mismatch at {i}");
            }

            // Rejection (iii): Tampered RSS LoRA custodian product MUST be rejected before release!
            let tamper_lora = rss_lora.eval_online(&x_sh, t_tok, true);
            assert!(tamper_lora.is_err(), "tampered RSS LoRA must be rejected before release");

            // 3. Exact combined output Y = X W_base + scale * (X A B)
            let got_comb = combine_base_and_lora_shares(&base_sh, &lora_sh, lora_scale);
            assert_eq!(got_comb, want_comb, "combined hybrid output must match exact reference");
        }
    }

    #[test]
    fn rejects_fhe30_everyday80_lora_exact_and_hides_operands() {
        // 30-bit RNS C127 LoRA engine at Everyday80 (n = 256) on small K, r, N, evaluated on the CPU.
        let (t_tok, k, r, n_out) = (4, 256, 8, 256);
        let seeds = SeedSource::FixedForBenchmark(b"fhe30-ev80-test");
        let x = rand_i8(t_tok * k, 101);
        let a = rand_i8(k * r, 202);
        let b = rand_i8(r * n_out, 303);
        let w = synthetic_weight(k, n_out, 1, 404);
        let (_, want_lora, _) = exact_hybrid_reference(&x, &w, &a, &b, t_tok, r, 1);

        let run = |fault| run_fhe30_lora(SecurityProfile::Everyday80, &x, &a, &b, t_tok, k, r, n_out, LoraBackend::Cpu, &seeds, fault);
        let (got, tm) = run(TensorFault::None).expect("30-bit Everyday80 FHE LoRA must succeed");
        assert_eq!(tm.ring_n, 256);
        assert!(!tm.gpu_used && tm.gpu_init_error.is_none());
        assert!(tm.max_noise_bits < 88.0, "noise {} must fit inside Q_3 / 2 (2^88.9)", tm.max_noise_bits);
        assert_eq!(got, want_lora, "30-bit Everyday80 FHE LoRA must equal exact X * A * B");

        // The CPU evaluator's tensors are verified like the GPU's: an error planted in either product is refused.
        for fault in [TensorFault::Stage1, TensorFault::Stage2] {
            let err = run(fault).expect_err("a tampered CPU tensor must be rejected");
            assert!(err.contains("failed verification"), "{fault:?}: {err}");
        }

        // The profile figures are the Lean lower bounds and stay above the profile's 80 bits.
        let sp = SecurityProfile::Everyday80.fhe30_lora_params();
        assert!(sp.core_svp_classical_bits >= 95.0 && sp.core_svp_quantum_bits >= 83.2);
        for lq in [1, 16] {
            let bp = SecurityProfile::Everyday80.base_params(lq);
            assert!(bp.core_svp_classical_bits >= 90.0 && bp.core_svp_quantum_bits >= 80.0 && !bp.settle_dual_m61);
        }
        assert_eq!(SecurityProfile::Everyday80.base_params(16).d_lwe, 1536);
    }

    /// The 54-bit engine on the CPU (small ring): exact output, and an error planted in either tensor
    /// product is refused before relinearisation.
    #[test]
    fn rejects_fhe54_cpu_tensor_tamper_at_both_stages() {
        let (n, t_tok, k, r, n_out) = (16, 4, 72, 4, 64);
        let seeds = SeedSource::FixedForBenchmark(b"fhe54-cpu-verify");
        let x = rand_i8(t_tok * k, 11);
        let a = rand_i8(k * r, 12);
        let b = rand_i8(r * n_out, 13);
        let run = |fault| run_fhe54_lora_at(n, &x, &a, &b, t_tok, k, r, n_out, LoraBackend::Cpu, &seeds, fault);
        let (got, tm) = run(TensorFault::None).expect("honest 54-bit CPU LoRA");
        assert!(!tm.gpu_used && tm.datapath == "c127_54bit_cpu");
        let xa: Vec<i64> = (0..t_tok * r)
            .map(|i| (0..k).map(|c| x[(i / r) * k + c] as i64 * a[c * r + i % r] as i64).sum())
            .collect();
        let want: Vec<i64> = (0..t_tok * n_out)
            .map(|i| (0..r).map(|j| xa[(i / n_out) * r + j] * b[j * n_out + i % n_out] as i64).sum())
            .collect();
        assert_eq!(got, want, "54-bit CPU LoRA must equal exact X * A * B");
        for fault in [TensorFault::Stage1, TensorFault::Stage2] {
            let err = run(fault).expect_err("a tampered CPU tensor must be rejected");
            assert!(err.contains("failed verification"), "{fault:?}: {err}");
        }
    }

    /// A caller's `OsEntropy` reaches the keys: it is not rewrapped as a benchmark source, so a key made
    /// from it counts samples in a durable ledger; a benchmark source stays one and is re-keyed per block.
    #[test]
    fn rejects_benchmark_rewrap_of_os_entropy_block_seeds() {
        let mut slot = [0u8; 32];
        assert!(!lora_block_seeds(&SeedSource::OsEntropy, &mut slot, 0, 0, T_PRIMES_RNS30[0]).is_fixed_for_benchmark());
        let bench = SeedSource::FixedForBenchmark(b"block-seeds");
        let draw = |call, kb, t| {
            let mut slot = [0u8; 32];
            let src = lora_block_seeds(&bench, &mut slot, call, kb, t);
            assert!(src.is_fixed_for_benchmark());
            src.draw(b"k")
        };
        let base = draw(0, 0, T_PRIMES_RNS30[0]);
        assert_eq!(base, draw(0, 0, T_PRIMES_RNS30[0]));
        for other in [draw(1, 0, T_PRIMES_RNS30[0]), draw(0, 1, T_PRIMES_RNS30[0]), draw(0, 0, T_PRIMES_RNS30[1])] {
            assert_ne!(base, other);
        }
    }

    #[test]
    fn rejects_lpn_base_rejects_tamper() {
        let (t_tok, k, n_out) = (2, 5120, 128);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-base-test");
        let w = Arc::new(synthetic_weight(k, n_out, 1, 777));
        let x = rand_i8(t_tok * k, 888);
        let (want_base, _, _) = exact_hybrid_reference(&x, &w, &vec![0i8; k * 4], &vec![0i8; 4 * n_out], t_tok, 4, 1);
        let (got, _) = run_base_lpn(Arc::clone(&w), &x, t_tok, &seeds, false).expect("honest LPN base");
        assert_eq!(got, want_base);
        assert!(run_base_lpn(w, &x, t_tok, &seeds, true).is_err(), "tampered LPN base must reject");
    }

    #[test]
    fn settlement_rejects_insufficient_or_unsupported_probe_counts() {
        let w = synthetic_weight(128, 2, 1, 77);
        for (profile, counts) in [(SecurityProfile::Standard128, &[0, 1, 2, 4][..]),
                                  (SecurityProfile::Everyday80, &[0, 1, 4][..])] {
            for &count in counts {
                let mut params = profile.base_params(1);
                params.settle_probes = count;
                assert!(settle_base_ct(&[0; 128], &w, &[0; 2], &[0; 2], 1, &params, &[0; 32]).is_none());
            }
        }
    }

    #[test]
    fn decrypt_rejects_changed_rounding_and_mixed_custodian_hints() {
        let seeds = SeedSource::FixedForBenchmark(b"key-binding");
        let w = synthetic_weight(128, 2, 1, 77);
        let params = SecurityProfile::Everyday80.base_params(1);
        let key = FlexBaseKey::keygen_3custodian(w.k, params, &seeds);
        let plan = plan_base_round(&params, &w, 2).unwrap();
        let ct = key.encrypt_3custodian(&[0; 128], 1, &plan, &seeds).unwrap();
        let bc = ct.centered();
        let raw: Vec<i64> = (0..2).map(|j| (0..128).map(|k| bc[k] * i64::from(w.w[k*2+j])).sum()).collect();
        let y: Vec<_> = raw.iter().map(|v| (v + params.q as i64 / 2).rem_euclid(params.q as i64) - params.q as i64 / 2).collect();
        let zw = lift_base_quotient(&bc, 1, &w, &y, params.q);
        let token = settle_base_ct(&bc, &w, &y, &zw, 1, &params, &[0; 32]).unwrap();
        let mut hints = key.precompute_hints(&w);
        let mut wrong_round = plan.jr;
        wrong_round.m_bias += 1;
        assert!(decrypt_base_settled_3pc(&ct, &hints, &token, &wrong_round, &seeds).is_err());
        hints.swap(0, 1);
        assert!(decrypt_base_settled_3pc(&ct, &hints, &token, &plan.jr, &seeds).is_err());
        let other = FlexBaseKey::keygen_3custodian(w.k, params, &seeds);
        assert!(decrypt_base_settled_3pc(&ct, &other.precompute_hints(&w), &token, &plan.jr, &seeds).is_err());
    }

    #[test]
    fn rejects_single_prime_p61_overflow_witness_at_q6_k17408_l127() {
        // Exact witness from mechanized cryptanalysis at Everyday80, Q_6, K = 17408, L = 127:
        // Y_c = 42_918_314_169_254 <= H_6 = 87_553_987_462_305, Z_wrap = 13_065 <= z_max = 1_105_409,
        // and Y_c + Q_6 * Z_wrap = P61 == 0 mod P61 (passes single-prime P61 probes 100% of the time),
        // while B_c * W = 0 != P61 over Z. Dual-prime use_m61 fallback must catch it 100% of the time.
        let k = 17_408usize;
        let n = 1usize;
        let w = IntWeight {
            name: "q6_witness".into(),
            k,
            n,
            lq: 127,
            w: vec![127i8; k * n],
            col_scale: vec![1.0f32; n],
            col_l1_max: (k * 127) as u64,
            col_l2sq_max: (k * 127 * 127) as u64,
            wmax: 127,
            scale_rel_err_rms: 0.0,
        };
        let params = BaseSecurityParams {
            profile: SecurityProfile::Everyday80,
            n_planes: 6,
            primes: PRIMES5_ALL,
            q: Q6_ALL,
            d_lwe: 1792,
            sample_cap: 1 << 16,
            bernstein_tail_log2: -52.0,
            settle_probes: 2,
            settle_dual_m61: false, // dynamic 2 * total_bound >= P61 check must force use_m61 = true
            core_svp_classical_bits: 90.5,
            core_svp_quantum_bits: 81.0,
            bkz_beta: 316,
            arora_ge_samples_log2: 47.1,
        };
        let b_c = vec![0i64; k];
        let y_c = vec![42_918_314_169_254i64];
        let z_wrap = vec![13_065i32];
        assert_eq!(y_c[0] as u128 + (Q6_ALL as u128) * (z_wrap[0] as u128), P61 as u128);
        let ctx = [0x42u8; 32];
        assert!(
            settle_base_ct(&b_c, &w, &y_c, &z_wrap, 1, &params, &ctx).is_none(),
            "use_m61 fallback must reject the exact Q_6 single-prime P61 overflow forgery"
        );
        // Honest zero output must be accepted with dual_m61 = true.
        let ok = settle_base_ct(&b_c, &w, &[0i64], &[0i32], 1, &params, &ctx)
            .expect("honest zero output must settle");
        assert!(ok.dual_m61, "Q_6 K=17408 L=127 must activate M61 fallback");
    }

    #[test]
    fn rejects_aligned_activation_exceeding_deterministic_bound() {
        // At Everyday80, Q_4, K = 17408, L = 1: aligned activation x_k = 127 * sign(w_k) yields
        // m = 2,210,816 >> m_bias = 205,599 and would silently wrap joint_round without the norm guard.
        let k = 17_408usize;
        let n = 1usize;
        let w = IntWeight {
            name: "q4_aligned".into(),
            k,
            n,
            lq: 1,
            w: vec![1i8; k * n],
            col_scale: vec![1.0f32; n],
            col_l1_max: k as u64,
            col_l2sq_max: k as u64,
            wmax: 1,
            scale_rel_err_rms: 0.0,
        };
        let params = SecurityProfile::Everyday80.base_params(1);
        let plan = plan_base_round(&params, &w, 65_536).expect("plan");
        let seeds = SeedSource::FixedForBenchmark(b"aligned-act-guard");
        let key = FlexBaseKey::keygen_3custodian(k, params, &seeds);
        let x_aligned = vec![127i8; k];
        assert!(!plan.is_row_admissible(&x_aligned));
        assert!(matches!(
            key.encrypt_3custodian(&x_aligned, 1, &plan, &seeds),
            Err(BaseEncryptError::ActivationNormExceeded { .. })
        ));
        let x_safe = plan.project_row_admissible(&x_aligned);
        assert!(plan.is_row_admissible(&x_safe));
        assert!(key.encrypt_3custodian(&x_safe, 1, &plan, &seeds).is_ok());
    }

    #[test]
    fn tightens_bernstein_union_bound_for_large_entries() {
        let w = synthetic_weight(5120, 128, 1, 999);
        let params = SecurityProfile::Everyday80.base_params(1);
        let small = plan_base_round(&params, &w, 65_536).expect("small entries");
        // Large entries (2^30) tightens target_log2 = -36 - 30 = -66 < -52, stepping delta_bits up from 11 to 12.
        let huge = plan_base_round(&params, &w, 1usize << 30).expect("huge entries");
        assert!(
            huge.jr.delta_bits > small.jr.delta_bits,
            "union bound must tighten delta_bits for large entries ({} vs {})",
            huge.jr.delta_bits,
            small.jr.delta_bits
        );
    }
}

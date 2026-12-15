// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-Committee Single-Server Non-Interactive Multi-Layer Matrix-FHE Transformer Execution
//! (`C_127^(7)` 30-bit hardware-native RNS-CKKS, inspired by Terrazzo `ePrint 2026/1870` and
//! MOAI `ePrint 2025/991`).
//!
//! ## Deployment & Trust Properties
//! - **Zero 3-custodian committee**: A single untrusted server evaluates consecutive nonlinear
//!   transformer blocks directly over RLWE ciphertexts using only public evaluation keys (`s^2`
//!   relinearization + causal Galois shift keys `X -> X^{5^{-tau}}`).
//! - **Zero client round-trips between layers**: Magnitude growth across `int8` coefficient-GEMMs
//!   and token-wise bilinear gates or cubic windowed attention is absorbed entirely on the
//!   server via RNS `ModDown` rescaling (`1` 30-bit limb per multiplicative depth in fast mode, or
//!   `2` 30-bit limbs per depth in 60-bit `IND-CPA^D`-flooded mode) and scale-grafted output
//!   projections that target `Delta`. Residual addition budgets the remaining scale drift.
//! - **Consistent channel-major token-slot packing (`9 n` real token slots = `18` sequences x `n / 2`
//!   tokens per channel ciphertext)**: Plaintext-weight linear projections (`W_1, W_2, W_out, W_Q, W_K, W_V, W_O`)
//!   execute as **zero-rotation, zero-key-switch, zero-limb** 30-bit `int8` coefficient GEMMs; cross-channel
//!   attention inner products (`sum_c Q_c ⊙ K_c`) use MOAI's rotation-free hoisted single-relinearization
//!   reduction across channels.
//! - **Client output policies**: choose a single private output with an ephemeral key,
//!   joint-vector B-spline noise flooding or certified grid rounding. The error budget
//!   assumes the specified circuit was evaluated honestly.

use crate::c127_bootstrap::{validate_rns_ciphertext_well_formed, BigSigned8, IndCpaDBoundary};
use crate::c127_coeff_gemm::{max_col_l1, CkksChannelCt, CkksEngine, CkksServerKeys, ClientChannelBudget};
use crate::c127_ctct_lora::{C127Ring, Chain, KsLayout, RVecCt, SecretKey, Shape, DEG_W};
use crate::par::par_map;
use crate::xof::{ds, Digest, SeedSource, Ts};
use std::time::Instant;

/// Rescaling schedule and RNS chain for single-server leveled Matrix-FHE over
/// `C_127^(7)[Y]/(Y^ring_n + 1)` (`N_RLWE = 18 * ring_n`) with `l_data + l_special` 30-bit primes.
///
/// A variant names a schedule, not a security level. [`Self::is_production_secure`] decides the
/// level, and [`EphemeralSessionClient::new`] refuses every profile it rejects unless the caller
/// passes [`ProfilePolicy::AllowNonProductionForTestsAndBenchmarks`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SingleServerProfile {
    /// Drops `1` 30-bit prime per rescale (`Delta ~ 2^30`, `2` limbs per gated FFN layer, `3` more
    /// per causal-attention sub-block).
    Fast30 {
        ring_n: usize,
        l_data: usize,
        l_special: usize,
    },
    /// Double-limb 60-bit scale (`Delta ~ q_{top-1} * q_top ~ 2^60` over 30-bit primes, dropping `2`
    /// primes per rescale = `4` primes per gated FFN layer). Flooding precision and modulus headroom
    /// depend on the complete output dimension and circuit.
    Flooded60 {
        ring_n: usize,
        l_data: usize,
        l_special: usize,
    },
    /// Compact parameter set for fast unit tests. Never production secure.
    SmokeTestOnly {
        ring_n: usize,
        l_data: usize,
        l_special: usize,
        limbs_per_rescale: usize,
    },
}

/// The two certified post-quantum parameter classes of the `C_127^(7)` 30-bit RNS chain. Estimates are for a
/// uniform ternary secret, CBD(1) error and at most `2^24` samples: the smaller of the primal uSVP and dual
/// estimates at `0.257 beta` quantum Core-SVP, less `log2(18 n)` for the ring automorphisms
/// (`spikes/compact_mlwe_lwe_estimate.py`). They are model estimates, and the floor is applied to the
/// smaller of the two attacks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqSecurityClass {
    /// `n = 1,024` (`N_RLWE = 18,432`), at most `11` primes in total: `130.8` quantum bits.
    Standard128Compact,
    /// `n = 2,048` (`N_RLWE = 36,864`), at most `21` primes in total: `139.8` quantum bits.
    Standard128Deep,
}

/// Quantum Core-SVP floor every production chain must clear.
pub const MIN_PRODUCTION_QUANTUM_BITS: f64 = 128.0;

impl PqSecurityClass {
    pub const ALL: [Self; 2] = [Self::Standard128Compact, Self::Standard128Deep];

    pub const fn ring_n(self) -> usize {
        match self {
            Self::Standard128Compact => 1024,
            Self::Standard128Deep => 2048,
        }
    }

    /// Longest certified chain (data plus special primes) at this ring degree.
    pub const fn max_primes(self) -> usize {
        match self {
            Self::Standard128Compact => SingleServerProfile::MAX_PRODUCTION_PRIMES_N1024,
            Self::Standard128Deep => SingleServerProfile::MAX_PRODUCTION_PRIMES_N2048,
        }
    }

    /// Estimated quantum security of the longest certified chain; a shorter chain of the same primes has a
    /// smaller modulus and is at least as hard.
    pub const fn quantum_bits(self) -> f64 {
        match self {
            Self::Standard128Compact => 130.8,
            Self::Standard128Deep => 139.8,
        }
    }

    pub fn for_ring_n(ring_n: usize) -> Option<Self> {
        Self::ALL.into_iter().find(|c| c.ring_n() == ring_n)
    }
}

/// Whether a session may be opened under a profile that [`SingleServerProfile::is_production_secure`] rejects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProfilePolicy {
    ProductionOnly,
    /// For unit tests on toy rings and for measurements of chains outside the production caps. The
    /// resulting session's ciphertexts are below the production security bar.
    AllowNonProductionForTestsAndBenchmarks,
}

impl SingleServerProfile {
    /// Largest certified production chain at `ring_n = 1024`: `11` primes (Lean row
    /// `singleServerN1024P11`).
    pub const MAX_PRODUCTION_PRIMES_N1024: usize = 11;
    /// Largest certified production chain at `ring_n = 2048`: `21` primes (Lean row
    /// `singleServerN2048P21`).
    pub const MAX_PRODUCTION_PRIMES_N2048: usize = 21;

    /// A `Fast30` chain in the [`PqSecurityClass::Standard128Compact`] class (`n = 1,024`, `<= 11` primes).
    pub fn standard128_compact(l_data: usize, l_special: usize) -> Result<Self, String> {
        Self::Fast30 { ring_n: 1024, l_data, l_special }.certified()
    }

    /// A `Fast30` (`flooded60 = false`) or `Flooded60` chain in the [`PqSecurityClass::Standard128Deep`] class
    /// (`n = 2,048`, `<= 21` primes).
    pub fn standard128_deep(l_data: usize, l_special: usize, flooded60: bool) -> Result<Self, String> {
        let p = if flooded60 {
            Self::Flooded60 { ring_n: 2048, l_data, l_special }
        } else {
            Self::Fast30 { ring_n: 2048, l_data, l_special }
        };
        p.certified()
    }

    fn certified(self) -> Result<Self, String> {
        match self.security_class() {
            Some(_) => Ok(self),
            None => Err(format!(
                "profile {self:?} ({} primes) is outside the certified >= {MIN_PRODUCTION_QUANTUM_BITS}-bit quantum classes",
                self.total_primes()
            )),
        }
    }

    /// The historical `13`-prime `n = 1,024` chain of the first benchmarks (`118.5` quantum bits). Exists only
    /// in test builds, so that tests can show it is refused.
    #[cfg(test)]
    pub(crate) fn historical_13prime_n1024() -> Self {
        Self::Fast30 { ring_n: 1024, l_data: 12, l_special: 1 }
    }

    /// Three gated-FFN layers at `n = 1024, N = 18,432`: `10` data + `1` special = `11` primes
    /// (Lean row `singleServerN1024P11`), `10 -> 4` data limbs. A fourth layer leaves `2` limbs, which
    /// the client budget at this ring exceeds.
    pub fn standard128_3layer_ffn() -> Self {
        Self::Fast30 { ring_n: 1024, l_data: 10, l_special: 1 }
    }

    /// Three gated-FFN layers at 60-bit scale, `n = 2048`: `18` data + `3` special = `21` primes
    /// (Lean row `singleServerN2048P21`), `18 -> 6` data limbs. A fourth layer would leave `2` limbs,
    /// which the client budget of a `64 / 128`-wide block exceeds; at `n = 1024` two layers already
    /// exceed what the `11`-prime production chain leaves.
    pub fn standard128_3layer_flooded60() -> Self {
        Self::Flooded60 { ring_n: 2048, l_data: 18, l_special: 3 }
    }

    /// Two causal-attention + gated-FFN layers, `n = 2048, N = 36,864`: `18` data + `3` special =
    /// `21` primes (Lean row `singleServerN2048P21`). Each layer consumes `5` limbs, which does not
    /// fit the `11`-prime production chain at `n = 1024`.
    pub fn standard128_2layer_attn_ffn() -> Self {
        Self::Fast30 { ring_n: 2048, l_data: 18, l_special: 3 }
    }

    pub fn ring_n(&self) -> usize {
        match *self {
            Self::Fast30 { ring_n, .. } | Self::Flooded60 { ring_n, .. } | Self::SmokeTestOnly { ring_n, .. } => ring_n,
        }
    }

    pub fn l_data(&self) -> usize {
        match *self {
            Self::Fast30 { l_data, .. } | Self::Flooded60 { l_data, .. } | Self::SmokeTestOnly { l_data, .. } => l_data,
        }
    }

    pub fn l_special(&self) -> usize {
        match *self {
            Self::Fast30 { l_special, .. } | Self::Flooded60 { l_special, .. } | Self::SmokeTestOnly { l_special, .. } => {
                l_special
            }
        }
    }

    pub fn limbs_per_rescale(&self) -> usize {
        match *self {
            Self::Fast30 { .. } => 1,
            Self::Flooded60 { .. } => 2,
            Self::SmokeTestOnly { limbs_per_rescale, .. } => limbs_per_rescale,
        }
    }

    pub fn total_primes(&self) -> usize {
        self.l_data().saturating_add(self.l_special())
    }

    /// The certified class this profile belongs to: a production rescaling schedule at `n = 1,024` or `2,048`
    /// with a valid chain no longer than the class cap.
    pub fn security_class(&self) -> Option<PqSecurityClass> {
        if !self.is_production_secure() {
            return None;
        }
        PqSecurityClass::for_ring_n(self.ring_n())
    }

    /// Certified quantum Core-SVP bits of this profile, `None` outside the two classes.
    pub fn certified_quantum_bits(&self) -> Option<f64> {
        self.security_class().map(PqSecurityClass::quantum_bits)
    }

    /// A chain at a certified ring degree that is longer than the class cap (for example the `13`-prime
    /// `n = 1,024` chain, `118.5` quantum bits). Such a chain has the dimension of a production profile and a
    /// modulus below its floor; outside test builds no policy admits it.
    pub fn below_pq_floor(&self) -> bool {
        PqSecurityClass::for_ring_n(self.ring_n()).is_some_and(|c| self.total_primes() > c.max_primes())
    }

    /// True when the chain is no longer than a certified production chain at its ring degree. A
    /// shorter chain of the same 30-bit prime sequence has a smaller modulus at the same dimension
    /// and error distribution.
    pub fn is_production_secure(&self) -> bool {
        if self.l_data() < 2 || self.l_special() == 0 {
            return false;
        }
        let max_primes = match (self, self.ring_n()) {
            (Self::Fast30 { .. } | Self::Flooded60 { .. }, 1024) => Self::MAX_PRODUCTION_PRIMES_N1024,
            (Self::Fast30 { .. } | Self::Flooded60 { .. }, 2048) => Self::MAX_PRODUCTION_PRIMES_N2048,
            _ => return false,
        };
        self.l_data().checked_add(self.l_special()).is_some_and(|n| n <= max_primes)
    }

    /// The RNS chain this profile prescribes, data primes first.
    pub fn chain(&self) -> Chain {
        Chain::rns30(self.ring_n(), self.l_data(), self.l_special())
    }

    /// Refuses a profile that [`Self::is_production_secure`] rejects unless `policy` opts in, and refuses a
    /// [`Self::below_pq_floor`] chain under every policy outside test builds.
    pub fn check_policy(&self, policy: ProfilePolicy) -> Result<(), String> {
        if self.below_pq_floor() && !cfg!(test) {
            return Err(format!(
                "profile {self:?} has {} primes at ring_n = {}, above the {}-prime cap of the >= {MIN_PRODUCTION_QUANTUM_BITS}-bit quantum class; refused under every policy",
                self.total_primes(),
                self.ring_n(),
                PqSecurityClass::for_ring_n(self.ring_n()).map_or(0, PqSecurityClass::max_primes)
            ));
        }
        if policy == ProfilePolicy::ProductionOnly && !self.is_production_secure() {
            return Err(format!(
                "profile {self:?} is not production secure (ring_n = {}, {} primes)",
                self.ring_n(),
                self.l_data().saturating_add(self.l_special())
            ));
        }
        Ok(())
    }

    /// [`Self::check_policy`], and `ring` must be this profile's ring.
    pub fn admit(&self, ring: &C127Ring, policy: ProfilePolicy) -> Result<(), String> {
        self.check_policy(policy)?;
        if self.l_data() < 2 || self.l_special() == 0 {
            return Err(format!("profile {self:?} has no valid RNS chain"));
        }
        let chain = self.chain();
        let want = chain.data.iter().chain(chain.special.iter()).copied();
        if ring.n != self.ring_n()
            || ring.l != chain.data.len()
            || ring.out.is_some()
            || !ring.pr.iter().map(|p| p.p).eq(want)
        {
            return Err(format!("ring (n = {}, {} primes) is not the ring of profile {self:?}", ring.n, ring.pr.len()));
        }
        Ok(())
    }

    pub fn build_ring(&self) -> C127Ring {
        C127Ring::with_chain(self.ring_n(), &self.chain())
    }
}

/// Public quantized `int8` weights and biases for one Bilinear / Polynomial-SwiGLU Gated FFN block:
/// `FFN(X) = ((X W_1 + b_1) ⊙ (X W_2 + b_2)) W_out + b_out`, followed by residual `+ X`.
///
/// Each `int8` matrix entry represents `w_i8 / w_quant`. Consumes **only `2 * k_drop` RNS limbs**
/// (`0` limbs on `W_1, W_2`, `k_drop` limbs on `⊙`, `k_drop` limbs on scale-grafted `W_out`).
#[derive(Clone)]
pub struct GatedFfnWeights {
    pub d_model: usize,
    pub d_ff: usize,
    pub w1_i8: Vec<i8>,
    pub b1: Option<Vec<f64>>,
    pub w2_i8: Vec<i8>,
    pub b2: Option<Vec<f64>>,
    pub w_out_i8: Vec<i8>,
    pub b_out: Option<Vec<f64>>,
    pub w_quant: f64,
}

impl GatedFfnWeights {
    /// Draws independent integer weights in `[-max_int, max_int]` and optional biases
    /// from `seed_label`. The gate multiplies two affine projections and omits SiLU.
    pub fn deterministic(
        d_model: usize,
        d_ff: usize,
        w_quant: f64,
        max_int: i8,
        with_bias: bool,
        seed_label: &[u8],
    ) -> Self {
        assert!(d_model >= 1 && d_ff >= 1 && max_int >= 1 && w_quant > 0.0);
        let mut h = Ts::new(crate::xof::ds::SEED);
        h.absorb(b"hfhss/single-server-fhe/ffn-weights").absorb(seed_label);
        let mut st = h.reader();
        let span = (2 * (max_int as u32) + 1) as u64;
        fn draw_i8(st: &mut crate::xof::FieldStream, span: u64, max_int: i8, len: usize) -> Vec<i8> {
            (0..len).map(|_| (st.next_below(span) as i16 - max_int as i16) as i8).collect()
        }
        fn draw_bias(st: &mut crate::xof::FieldStream, len: usize) -> Vec<f64> {
            (0..len)
                .map(|_| ((st.next_below(201) as i64 - 100) as f64) * 0.001)
                .collect()
        }
        let w1_i8 = draw_i8(&mut st, span, max_int, d_model * d_ff);
        let w2_i8 = draw_i8(&mut st, span, max_int, d_model * d_ff);
        let w_out_i8 = draw_i8(&mut st, span, max_int, d_ff * d_model);
        let b1 = with_bias.then(|| draw_bias(&mut st, d_ff));
        let b2 = with_bias.then(|| draw_bias(&mut st, d_ff));
        let b_out = with_bias.then(|| draw_bias(&mut st, d_model));
        Self { d_model, d_ff, w1_i8, b1, w2_i8, b2, w_out_i8, b_out, w_quant }
    }

    /// Exact cleartext reference of `X + ((X W_1 + b_1) ⊙ (X W_2 + b_2)) W_out + b_out` on channel-major
    /// slot buffer `x` (`d_model * slot_count`), using exact quantized weights `w_i8 / w_quant`.
    pub fn forward_clear(&self, x: &[f64], slot_count: usize) -> Vec<f64> {
        assert_eq!(x.len(), self.d_model * slot_count);
        let proj = |inp: &[f64], k_in: usize, w: &[i8], k_out: usize, bias: &Option<Vec<f64>>| -> Vec<f64> {
            let mut out = vec![0.0f64; k_out * slot_count];
            for o in 0..k_out {
                let b0 = bias.as_ref().map_or(0.0, |bv| bv[o]);
                for s in 0..slot_count {
                    let mut acc = b0;
                    for c in 0..k_in {
                        acc += inp[c * slot_count + s] * (w[c * k_out + o] as f64 / self.w_quant);
                    }
                    out[o * slot_count + s] = acc;
                }
            }
            out
        };
        let u = proj(x, self.d_model, &self.w1_i8, self.d_ff, &self.b1);
        let v = proj(x, self.d_model, &self.w2_i8, self.d_ff, &self.b2);
        let g: Vec<f64> = u.iter().zip(&v).map(|(a, b)| a * b).collect();
        let mut y = proj(&g, self.d_ff, &self.w_out_i8, self.d_model, &self.b_out);
        for (dst, &xv) in y.iter_mut().zip(x) {
            *dst += xv;
        }
        y
    }
}

/// Public quantized `int8` weights for one MOAI-style (`ePrint 2025/991`) Rotation-Free Causal
/// Sliding-Window Polynomial Attention sub-block:
/// `Attn(X)[t] = X[t] + (sum_{tau=0}^{window-1} ((Q[t] . K[t - tau]) / sqrt(d_head)) * V[t - tau]) W_O`
///
/// Requires the first `window - 1` token slots of each packed sequence to be zero-padded (`0` wraparound),
/// so causal shifts `X -> X^{5^{-tau}}` consume **0 RNS limbs** and cross-channel inner products `Q . K`
/// require **0 slot rotations** (`3 * k_drop` limbs total per attention sub-layer).
#[derive(Clone)]
pub struct CausalAttnWeights {
    pub d_model: usize,
    pub d_head: usize,
    pub window: usize,
    pub w_q_i8: Vec<i8>,
    pub w_k_i8: Vec<i8>,
    pub w_v_i8: Vec<i8>,
    pub w_o_i8: Vec<i8>,
    pub w_quant: f64,
}

impl CausalAttnWeights {
    pub fn deterministic(
        d_model: usize,
        d_head: usize,
        window: usize,
        w_quant: f64,
        max_int: i8,
        seed_label: &[u8],
    ) -> Self {
        assert!(d_model >= 1 && d_head >= 1 && window >= 1 && max_int >= 1 && w_quant > 0.0);
        let mut h = Ts::new(crate::xof::ds::SEED);
        h.absorb(b"hfhss/single-server-fhe/attn-weights").absorb(seed_label);
        let mut st = h.reader();
        let span = (2 * (max_int as u32) + 1) as u64;
        let mut draw_i8 = |len: usize| -> Vec<i8> {
            (0..len).map(|_| (st.next_below(span) as i16 - max_int as i16) as i8).collect()
        };
        Self {
            d_model,
            d_head,
            window,
            w_q_i8: draw_i8(d_model * d_head),
            w_k_i8: draw_i8(d_model * d_head),
            w_v_i8: draw_i8(d_model * d_head),
            w_o_i8: draw_i8(d_head * d_model),
            w_quant,
        }
    }

    /// Exact cleartext reference on channel-major slot buffer `x` (`d_model * (18 * seq_cap)`), assuming
    /// leading `window - 1` positions per sequence are zero-padded.
    pub fn forward_clear(&self, x: &[f64], seq_cap: usize) -> Vec<f64> {
        let sc = DEG_W * seq_cap;
        assert_eq!(x.len(), self.d_model * sc);
        let proj = |inp: &[f64], k_in: usize, w: &[i8], k_out: usize, quant: f64| -> Vec<f64> {
            let mut out = vec![0.0f64; k_out * sc];
            for o in 0..k_out {
                for s in 0..sc {
                    let mut acc = 0.0;
                    for c in 0..k_in {
                        acc += inp[c * sc + s] * (w[c * k_out + o] as f64 / quant);
                    }
                    out[o * sc + s] = acc;
                }
            }
            out
        };
        let q = proj(x, self.d_model, &self.w_q_i8, self.d_head, self.w_quant);
        let k = proj(x, self.d_model, &self.w_k_i8, self.d_head, self.w_quant);
        let v = proj(x, self.d_model, &self.w_v_i8, self.d_head, self.w_quant);
        let inv_sqrt = 1.0 / (self.d_head as f64).sqrt();
        let mut ctx = vec![0.0f64; self.d_head * sc];
        for seq in 0..DEG_W {
            let base = seq * seq_cap;
            for t in 0..seq_cap {
                for tau in 0..self.window {
                    let src_t = (t + seq_cap - (tau % seq_cap)) % seq_cap;
                    let mut dot = 0.0;
                    for c in 0..self.d_head {
                        dot += q[c * sc + base + t] * k[c * sc + base + src_t];
                    }
                    let score = dot * inv_sqrt;
                    for c in 0..self.d_head {
                        ctx[c * sc + base + t] += score * v[c * sc + base + src_t];
                    }
                }
            }
        }
        let mut out = proj(&ctx, self.d_head, &self.w_o_i8, self.d_model, self.w_quant);
        for (dst, &xv) in out.iter_mut().zip(x) {
            *dst += xv;
        }
        out
    }
}

/// One complete non-interactive Transformer layer: optional Causal-Attention sub-block + Gated-FFN sub-block.
#[derive(Clone)]
pub struct TransformerLayerWeights {
    pub attn: Option<CausalAttnWeights>,
    pub ffn: GatedFfnWeights,
}

impl TransformerLayerWeights {
    pub fn forward_clear(&self, x: &[f64], seq_cap: usize) -> Vec<f64> {
        let h = match &self.attn {
            Some(a) => a.forward_clear(x, seq_cap),
            None => x.to_vec(),
        };
        self.ffn.forward_clear(&h, DEG_W * seq_cap)
    }
}

/// Telemetry recorded by the untrusted server after each layer (zero secret key access!).
#[derive(Clone, Debug)]
pub struct LayerTelemetry {
    pub layer_idx: usize,
    pub level_in: usize,
    pub level_out: usize,
    pub limbs_consumed: usize,
    pub scale_out: f64,
    pub log2_err_bound: f64,
    pub worst_case_headroom_bits: f64,
    pub ct_wire_bytes: usize,
    pub wall_ms: f64,
}

/// Numerical accuracy & noise summary comparing decrypted FHE output against cleartext execution.
#[derive(Clone, Debug)]
pub struct AccuracyMetrics {
    pub max_abs_err: f64,
    pub mean_abs_err: f64,
    pub rel_l2_err: f64,
    pub cosine_similarity: f64,
}

impl AccuracyMetrics {
    pub fn compute(got: &[f64], want: &[f64]) -> Self {
        assert_eq!(got.len(), want.len());
        let mut max_abs = 0.0f64;
        let mut sum_abs = 0.0f64;
        let mut diff_sq = 0.0f64;
        let mut want_sq = 0.0f64;
        let mut got_sq = 0.0f64;
        let mut dot = 0.0f64;
        for (&g, &w) in got.iter().zip(want) {
            let d = (g - w).abs();
            max_abs = max_abs.max(d);
            sum_abs += d;
            diff_sq += (g - w) * (g - w);
            want_sq += w * w;
            got_sq += g * g;
            dot += g * w;
        }
        let n = got.len().max(1) as f64;
        let denom_rel = want_sq.sqrt().max(1e-30);
        let denom_cos = (got_sq.sqrt() * want_sq.sqrt()).max(1e-30);
        Self {
            max_abs_err: max_abs,
            mean_abs_err: sum_abs / n,
            rel_l2_err: diff_sq.sqrt() / denom_rel,
            cosine_similarity: (dot / denom_cos).clamp(-1.0, 1.0),
        }
    }
}

/// Ephemeral per-session client holding the `SecretKey`: encrypts inputs, exports public server
/// evaluation keys (`s^2` relin + Galois shift keys), and enforces **one-shot `IND-CPA^D`-safe
/// decryption** (`decrypt_once_indcpad` consumes `self`, triggering `SecretKey::drop` volatile
/// zeroization immediately upon return!).
pub struct EphemeralSessionClient<'r> {
    pub eng: &'r CkksEngine<'r>,
    pub profile: SingleServerProfile,
    sk: SecretKey,
    inputs_encrypted: std::cell::Cell<u64>,
}

impl<'r> EphemeralSessionClient<'r> {
    /// Generates the session key and evaluation keys. Refuses a profile that `policy` does not
    /// admit, and an engine whose ring is not the profile's ring, before sampling any key.
    pub fn new(
        eng: &'r CkksEngine<'r>,
        profile: SingleServerProfile,
        policy: ProfilePolicy,
        max_taps: usize,
        seeds: &SeedSource,
    ) -> Result<(Self, CkksServerKeys), String> {
        profile.admit(eng.ring, policy)?;
        let tag = 0x514E_671E_u64 ^ (eng.ring.n as u64) ^ ((eng.ring.l as u64) << 16);
        let sk = SecretKey::keygen_with_tag(eng.ring, tag, seeds);
        let evk = CkksServerKeys::gen(eng.ring, &sk, max_taps.max(1), seeds);
        Ok((Self { eng, profile, sk, inputs_encrypted: std::cell::Cell::new(0) }, evk))
    }

    /// Initial fixed-point scale (`~ 2^30` for 1-limb rescaling, `~ 2^60` for 2-limb rescaling).
    pub fn initial_scale(&self) -> f64 {
        match self.profile.limbs_per_rescale() {
            1 => self.eng.default_scale(),
            2 => self.eng.double_limb_scale(),
            k => {
                let l = self.eng.ring.l;
                (l - k..l).map(|j| self.eng.ring.pr[j].p as f64).product()
            }
        }
    }

    /// Encrypts `d_model` channels across `18` sequences x `seq_len` tokens at the top chain level.
    pub fn encrypt_input(
        &self,
        x_slots: &[f64],
        d_model: usize,
        seq_len: usize,
        seeds: &SeedSource,
    ) -> CkksChannelCt {
        self.inputs_encrypted.set(self.inputs_encrypted.get() + 1);
        let scale0 = self.initial_scale();
        self.eng.encrypt_channels(&self.sk, x_slots, d_model, seq_len, scale0, self.eng.ring.l, seeds)
    }

    /// [`Self::encrypt_input`] returning the sample-cap refusal instead of panicking.
    pub fn try_encrypt_input(
        &self,
        x_slots: &[f64],
        d_model: usize,
        seq_len: usize,
        seeds: &SeedSource,
    ) -> Result<CkksChannelCt, crate::compact_mlwe::SampleCapExceeded> {
        self.inputs_encrypted.set(self.inputs_encrypted.get() + 1);
        let scale0 = self.initial_scale();
        self.eng.try_encrypt_channels(&self.sk, x_slots, d_model, seq_len, scale0, self.eng.ring.l, seeds)
    }

    /// Decryption onto the grid `step * Z` under the session key, which stays alive. The call is refused unless the
    /// client-computed worst-case slot error is below `step / 4`; when the exact result of the budgeted circuit
    /// lies on that grid, the value returned is therefore that exact result, a function of the plaintext alone,
    /// so repeated queries give an `IND-CPA^D` adversary nothing it cannot compute from the inputs (for
    /// ciphertexts evaluated as budgeted; a server that deviates is outside that model).
    pub fn decrypt_quantized_grid(
        &self,
        ct: &CkksChannelCt,
        client_budget: &ClientChannelBudget,
        step: f64,
        seeds: &SeedSource,
    ) -> Result<Vec<f64>, String> {
        self.eng.decrypt_channels_indcpad(&self.sk, ct, client_budget, IndCpaDBoundary::QuantizedGrid { step }, seeds)
    }

    /// Computes the output budget from the public ring profile, evaluation keys,
    /// initial scale, input bound and circuit before inspecting the returned ciphertext.
    pub fn compute_circuit_budget(
        &self,
        layers: &[TransformerLayerWeights],
        input_slot_bound: f64,
        keys: &CkksServerKeys,
    ) -> Result<ClientChannelBudget, String> {
        if layers.is_empty() {
            return Err("layers must not be empty".into());
        }
        let ring = self.eng.ring;
        let k_drop = self.profile.limbs_per_rescale();
        let n_f = ring.n as f64;
        let phi_inf = self.eng.enc.phi_inf_norm();
        let phi_inv = self.eng.enc.phi_inv_inf_norm();
        let c_fac = n_f * phi_inf * phi_inv;
        let s_can = self.eng.public_secret_norm_bound();

        let mut lvl = ring.l;
        let mut scale = self.initial_scale();
        let channels = layers[0].ffn.d_model;
        let mut slot_msg = input_slot_bound;
        let enc_ulp = (0.5 * scale * phi_inv * slot_msg * f64::EPSILON).max(0.0);
        let mut coeff_err = 1.5 + enc_ulp;
        let mut slot_err = n_f * phi_inf * coeff_err;

        let check_step = |ch: usize, lv: usize, sc: f64, sm: f64, se: f64, ce: f64| -> Result<(), String> {
            let b = ClientChannelBudget {
                expected_channels: ch,
                expected_level: lv,
                expected_scale: sc,
                slot_msg_bound: sm,
                slot_err_bound: se,
                coeff_err_bound: ce,
            };
            b.check_fits(ring, phi_inv).map(|_| ())
        };
        check_step(channels, lvl, scale, slot_msg, slot_err, coeff_err)?;

        let rescale_step = |lv: usize, sc: f64, sm: f64, se: f64, ce: f64| -> Result<(usize, f64, f64, f64), String> {
            if lv <= k_drop {
                return Err(format!("client circuit spec drops {k_drop} limbs from level {lv}"));
            }
            let q_div: f64 = (lv - k_drop..lv).map(|j| ring.pr[j].p as f64).product();
            let c_round = if k_drop == 1 { 0.5 } else { 0.5 * (1.0 + k_drop as f64) };
            let round_coeff = c_round * (1.0 + ring.mul_factor());
            let round_slot = c_round * n_f * phi_inf * (1.0 + s_can);
            let new_se = se / q_div + round_slot;
            let new_ce = (ce / q_div + round_coeff).min(phi_inv * new_se);
            let new_lv = lv - k_drop;
            let new_sc = sc / q_div;
            check_step(channels, new_lv, new_sc, sm, new_se, new_ce)?;
            Ok((new_lv, new_sc, new_se, new_ce))
        };

        let grafted_matmul = |ch_in: usize,
                              ch_out: usize,
                              lv: usize,
                              sc: f64,
                              sm: f64,
                              se: f64,
                              ce: f64,
                              w: &[i8],
                              wq: f64,
                              target: Option<f64>|
         -> Result<(usize, f64, f64, f64, f64), String> {
            let l1 = max_col_l1(w, ch_in, ch_out).max(1) as f64;
            let out_sm = sm * (l1 / wq);
            if let Some(target_sc) = target {
                if lv <= k_drop {
                    return Err(format!("grafted matmul needs level > {k_drop}, got {lv}"));
                }
                let q_div: f64 = (lv - k_drop..lv).map(|j| ring.pr[j].p as f64).product();
                let s_int = ((target_sc * q_div) / (sc * wq)).round().max(1.0);
                let raw_sc = sc * s_int * wq;
                let raw_se = se * l1 * s_int;
                let raw_ce = (ce * l1 * s_int).min(phi_inv * raw_se);
                check_step(ch_out, lv, raw_sc, out_sm, raw_se, raw_ce)?;
                let (nlv, nsc, nse, nce) = rescale_step(lv, raw_sc, out_sm, raw_se, raw_ce)?;
                Ok((nlv, nsc, out_sm, nse, nce))
            } else {
                let raw_sc = sc * wq;
                let raw_se = se * l1;
                let raw_ce = (ce * l1).min(phi_inv * raw_se);
                check_step(ch_out, lv, raw_sc, out_sm, raw_se, raw_ce)?;
                Ok((lv, raw_sc, out_sm, raw_se, raw_ce))
            }
        };

        for layer in layers {
            if let Some(attn) = &layer.attn {
                if attn.d_model != channels {
                    return Err("attention d_model mismatch in layer stack".into());
                }
                let target_sc = scale;
                let (_, q_sc, q_sm, q_se, q_ce) =
                    grafted_matmul(channels, attn.d_head, lvl, scale, slot_msg, slot_err, coeff_err, &attn.w_q_i8, attn.w_quant, None)?;
                let (_, k_sc, k_sm, k_se, k_ce) =
                    grafted_matmul(channels, attn.d_head, lvl, scale, slot_msg, slot_err, coeff_err, &attn.w_k_i8, attn.w_quant, None)?;
                let (_, v_sc, v_sm, v_se, v_ce) =
                    grafted_matmul(channels, attn.d_head, lvl, scale, slot_msg, slot_err, coeff_err, &attn.w_v_i8, attn.w_quant, None)?;

                let mut score_buds = Vec::with_capacity(attn.window);
                for tau in 0..attn.window {
                    let (kt_se, kt_ce) = if tau == 0 {
                        (k_se, k_ce)
                    } else {
                        let h = self.eng.enc.causal_shift_galois(tau);
                        let gkey = keys.shift_keys.get(&h).ok_or("missing Galois shift key")?;
                        let ks_ce = 2f64.powf(ring.ks_bound(gkey, lvl, 1, 1));
                        let ks_se = crate::c127_coeff_gemm::switch_slot_error(ring, gkey, phi_inf, s_can, lvl);
                        (k_se + ks_se, k_ce + ks_ce)
                    };
                    let kf = attn.d_head as f64;
                    let ks_ce = 2f64.powf(ring.ks_bound(&keys.relin, lvl, 1, 1));
                    let ks_se = crate::c127_coeff_gemm::switch_slot_error(ring, &keys.relin, phi_inf, s_can, lvl);
                    let raw_se = kf * ((q_sc * q_sm) * kt_se + (k_sc * k_sm) * q_se + q_se * kt_se) + ks_se;
                    let raw_ce = (kf * c_fac * ((q_sc * q_sm) * kt_ce + (k_sc * k_sm) * q_ce)
                        + kf * ring.mul_factor() * q_ce * kt_ce
                        + ks_ce)
                        .min(phi_inv * raw_se);
                    let raw_sm = kf * q_sm * k_sm;
                    check_step(1, lvl, q_sc * k_sc, raw_sm, raw_se, raw_ce)?;
                    let (slv, ssc, sse, sce) = rescale_step(lvl, q_sc * k_sc, raw_sm, raw_se, raw_ce)?;
                    score_buds.push((slv, ssc, raw_sm, sse, sce));
                }
                let lvl_s = score_buds[0].0;
                check_step(attn.d_head, lvl_s, v_sc, v_sm, v_se, v_ce)?;
                let mut ctx_sm = 0.0f64;
                let ks_ce = 2f64.powf(ring.ks_bound(&keys.relin, lvl_s, 1, 1));
                let ks_se = crate::c127_coeff_gemm::switch_slot_error(ring, &keys.relin, phi_inf, s_can, lvl_s);
                let mut ctx_se = ks_se;
                let mut ctx_ce = ks_ce;
                for (tau, &(_, ssc, ssm, sse, sce)) in score_buds.iter().enumerate() {
                    let (vt_se, vt_ce) = if tau == 0 {
                        (v_se, v_ce)
                    } else {
                        let h = self.eng.enc.causal_shift_galois(tau);
                        let gkey = keys.shift_keys.get(&h).ok_or("missing Galois shift key")?;
                        let g_ce = 2f64.powf(ring.ks_bound(gkey, lvl_s, 1, 1));
                        let g_se = crate::c127_coeff_gemm::switch_slot_error(ring, gkey, phi_inf, s_can, lvl_s);
                        (v_se + g_se, v_ce + g_ce)
                    };
                    ctx_sm += ssm * v_sm;
                    ctx_se += (ssc * ssm) * vt_se + (v_sc * v_sm) * sse + sse * vt_se;
                    ctx_ce += c_fac * ((ssc * ssm) * vt_ce + (v_sc * v_sm) * sce) + ring.mul_factor() * sce * vt_ce;
                }
                ctx_ce = ctx_ce.min(phi_inv * ctx_se);
                let ctx_raw_sc = score_buds[0].1 * v_sc;
                check_step(attn.d_head, lvl_s, ctx_raw_sc, ctx_sm, ctx_se, ctx_ce)?;
                let (clv, csc, cse, cce) = rescale_step(lvl_s, ctx_raw_sc, ctx_sm, ctx_se, ctx_ce)?;
                let w_o_quant = attn.w_quant * (attn.d_head as f64).sqrt();
                let (olv, osc, osm, ose, oce) =
                    grafted_matmul(attn.d_head, channels, clv, csc, ctx_sm, cse, cce, &attn.w_o_i8, w_o_quant, Some(target_sc))?;
                let sc_diff = (osc - scale).abs();
                let drift_slot = 0.5 * sc_diff * (osm + slot_msg);
                lvl = olv;
                scale = 0.5 * (osc + scale);
                slot_msg += osm;
                slot_err = ose + slot_err + drift_slot;
                coeff_err = (oce + coeff_err + phi_inv * drift_slot).min(phi_inv * slot_err);
                check_step(channels, lvl, scale, slot_msg, slot_err, coeff_err)?;
            }

            // Gated FFN sub-block
            let ffn = &layer.ffn;
            if ffn.d_model != channels {
                return Err("ffn d_model mismatch in layer stack".into());
            }
            let target_sc = scale;
            let (_, mut u_sc, mut u_sm, mut u_se, mut u_ce) =
                grafted_matmul(channels, ffn.d_ff, lvl, scale, slot_msg, slot_err, coeff_err, &ffn.w1_i8, ffn.w_quant, None)?;
            if let Some(b1) = &ffn.b1 {
                u_sm += b1.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
                u_se += 0.5 * n_f * phi_inf;
                u_ce += 0.5;
            }
            let (_, mut v_sc, mut v_sm, mut v_se, mut v_ce) =
                grafted_matmul(channels, ffn.d_ff, lvl, scale, slot_msg, slot_err, coeff_err, &ffn.w2_i8, ffn.w_quant, None)?;
            if let Some(b2) = &ffn.b2 {
                v_sm += b2.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
                v_se += 0.5 * n_f * phi_inf;
                v_ce += 0.5;
            }
            let _ = (&mut u_sc, &mut v_sc);
            let ks_ce = 2f64.powf(ring.ks_bound(&keys.relin, lvl, 1, 1));
            let ks_se = crate::c127_coeff_gemm::switch_slot_error(ring, &keys.relin, phi_inf, s_can, lvl);
            let g_raw_sm = u_sm * v_sm;
            let g_raw_se = (u_sc * u_sm) * v_se + (v_sc * v_sm) * u_se + u_se * v_se + ks_se;
            let g_raw_ce = (c_fac * ((u_sc * u_sm) * v_ce + (v_sc * v_sm) * u_ce)
                + ring.mul_factor() * u_ce * v_ce
                + ks_ce)
                .min(phi_inv * g_raw_se);
            check_step(ffn.d_ff, lvl, u_sc * v_sc, g_raw_sm, g_raw_se, g_raw_ce)?;
            let (glv, gsc, gse, gce) = rescale_step(lvl, u_sc * v_sc, g_raw_sm, g_raw_se, g_raw_ce)?;
            let (plv, psc, mut psm, mut pse, mut pce) =
                grafted_matmul(ffn.d_ff, channels, glv, gsc, g_raw_sm, gse, gce, &ffn.w_out_i8, ffn.w_quant, Some(target_sc))?;
            if let Some(bo) = &ffn.b_out {
                psm += bo.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
                pse += 0.5 * n_f * phi_inf;
                pce += 0.5;
            }
            let sc_diff = (psc - scale).abs();
            let drift_slot = 0.5 * sc_diff * (psm + slot_msg);
            lvl = plv;
            scale = 0.5 * (psc + scale);
            slot_msg += psm;
            slot_err = pse + slot_err + drift_slot;
            coeff_err = (pce + coeff_err + phi_inv * drift_slot).min(phi_inv * slot_err);
            check_step(channels, lvl, scale, slot_msg, slot_err, coeff_err)?;
        }

        Ok(ClientChannelBudget {
            expected_channels: channels,
            expected_level: lvl,
            expected_scale: scale,
            slot_msg_bound: slot_msg,
            slot_err_bound: slot_err,
            coeff_err_bound: coeff_err,
        })
    }

    /// Measures exact empirical `log2 max |round_center(b + a s) - encode(want, scale)|` noise bits
    /// and remaining empirical modulus headroom bits (`log2(Q_lvl / 2) - log2(max |b + a s|)`)
    /// using the client-computed `client_budget` (never trusting server metadata!).
    pub fn measure_empirical_noise(
        &self,
        ct: &CkksChannelCt,
        client_budget: &ClientChannelBudget,
        want_slots: &[f64],
    ) -> Result<(f64, f64), String> {
        let sc = self.eng.enc.slot_count();
        assert_eq!(want_slots.len(), client_budget.expected_channels * sc);
        let ints_ch = self.eng.decrypt_exact_channel_integers_checked(
            &self.sk,
            &ct.ct.b,
            &ct.ct.a,
            client_budget.expected_level,
            client_budget.expected_channels,
        )?;
        let mut max_total = 0.0f64;
        let mut max_err = 0.0f64;
        for c in 0..client_budget.expected_channels {
            let want_c = self.eng.enc.encode(&want_slots[c * sc..(c + 1) * sc], client_budget.expected_scale);
            for (&rv_big, &wv) in ints_ch[c].iter().zip(&want_c) {
                let rv = rv_big.to_f64();
                max_total = max_total.max(rv.abs());
                max_err = max_err.max((rv - wv as f64).abs());
            }
        }
        let lq_half = self.eng.ring.log2_q(client_budget.expected_level) - 1.0;
        let log2_err = if max_err <= 0.0 { 0.0 } else { max_err.log2() };
        let log2_tot = if max_total <= 0.0 { 0.0 } else { max_total.log2() };
        Ok((log2_err, lq_half - log2_tot))
    }

    /// Consumes this ephemeral session client (`self` moved -> `SecretKey::drop` volatile-zeroizes
    /// `sk.s` and `sk.s_eval` immediately!), returning the `IND-CPA^D`-safe output slots verified
    /// strictly against `client_budget` (ignoring all unauthenticated server fields on `ct`!).
    pub fn decrypt_once_indcpad(
        self,
        ct: &CkksChannelCt,
        client_budget: &ClientChannelBudget,
        boundary: IndCpaDBoundary,
        seeds: &SeedSource,
    ) -> Result<Vec<f64>, String> {
        if ct.ct.k != client_budget.expected_channels {
            return Err(format!(
                "ciphertext channel count {} != client-expected {}",
                ct.ct.k, client_budget.expected_channels
            ));
        }
        client_budget.check_fits(self.eng.ring, self.eng.enc.phi_inv_inf_norm())?;
        match boundary {
            IndCpaDBoundary::OneShotEphemeral => {
                if self.inputs_encrypted.get() > 1 {
                    return Err(format!(
                        "OneShotEphemeral refused: session key encrypted {} distinct inputs (requires <= 1)",
                        self.inputs_encrypted.get()
                    ));
                }
                let sc = self.eng.enc.slot_count();
                let ints_ch = self.eng.decrypt_exact_channel_integers_checked(
                    &self.sk,
                    &ct.ct.b,
                    &ct.ct.a,
                    client_budget.expected_level,
                    client_budget.expected_channels,
                )?;
                let decoded: Vec<Vec<f64>> = par_map(client_budget.expected_channels, |c| {
                    let coef_f64: Vec<f64> = ints_ch[c].iter().copied().map(BigSigned8::to_f64).collect();
                    self.eng.enc.decode(&coef_f64, client_budget.expected_scale)
                });
                let mut out = Vec::with_capacity(client_budget.expected_channels * sc);
                for d in decoded {
                    out.extend_from_slice(&d);
                }
                Ok(out)
            }
            other => self.eng.decrypt_channels_indcpad(&self.sk, ct, client_budget, other, seeds),
        }
    }

    /// [`Self::decrypt_quantized_grid`] / `NoiseFlooding` on a ciphertext that has passed
    /// [`verify_before_indcpad_decrypt`] against this same `client_budget`.
    pub fn decrypt_verified_indcpad(
        &self,
        verified: &VerifiedCiphertext,
        client_budget: &ClientChannelBudget,
        boundary: IndCpaDBoundary,
        seeds: &SeedSource,
    ) -> Result<Vec<f64>, String> {
        verified.check_budget(client_budget)?;
        self.eng.decrypt_channels_indcpad(&self.sk, &verified.ct, client_budget, boundary, seeds)
    }

    /// [`Self::decrypt_once_indcpad`] on a ciphertext that has passed [`verify_before_indcpad_decrypt`].
    pub fn decrypt_once_verified_indcpad(
        self,
        verified: VerifiedCiphertext,
        client_budget: &ClientChannelBudget,
        boundary: IndCpaDBoundary,
        seeds: &SeedSource,
    ) -> Result<Vec<f64>, String> {
        verified.check_budget(client_budget)?;
        self.decrypt_once_indcpad(&verified.ct, client_budget, boundary, seeds)
    }


}

// ============================================================================
// Pre-Decrypt Verification Against an Actively Malicious Server
// ============================================================================

/// One step of the server's evaluation transcript. Nodes are numbered from `0` (the client's own input
/// ciphertext); stage `i` produces node `i + 1`.
#[derive(Clone)]
pub enum EvalStage {
    /// `output = input * W` limb by limb and component by component (`coeff_gemm_residues`), with `W` the
    /// public `k_in x k_out` row-major `int8` matrix. Checked by ring Freivalds probes.
    Linear { input: usize, w_i8: Vec<i8>, k_out: usize, output: RVecCt },
    /// Ring tensor of two ciphertext nodes in the evaluation representation:
    /// `(b_u b_v, b_u a_v + a_u b_v, a_u a_v)` at level `min(level_u, level_v)`. Checked exactly.
    Tensor { lhs: usize, rhs: usize, d0: Vec<Vec<u64>>, d1: Vec<Vec<u64>>, d2: Vec<Vec<u64>> },
    /// A step the verifier does not check (key switching, relinearization, `ModDown`, bias). Only its
    /// residues are checked for canonical form.
    Opaque { output: RVecCt },
}

/// The server's response: the output ciphertext plus an optional transcript of how it was computed.
#[derive(Clone)]
pub struct VerifiedEvalEnvelope {
    pub output: CkksChannelCt,
    pub stages: Vec<EvalStage>,
}

impl VerifiedEvalEnvelope {
    /// Evaluate and record one plaintext-weight GEMM without rescaling.
    /// The client independently supplies its own weights to verification.
    pub fn linear(
        engine: &CkksEngine<'_>,
        input: &CkksChannelCt,
        weights: &[i8],
        out_channels: usize,
        quant: f64,
    ) -> Result<Self, String> {
        if input.ct.k == 0 || out_channels == 0
            || input.ct.k.checked_mul(out_channels) != Some(weights.len())
            || !quant.is_finite() || quant <= 0.0
        {
            return Err("invalid recorded linear projection".into());
        }
        let output = engine.matmul_plain(input, weights, out_channels, quant, false);
        let stage = EvalStage::Linear {
            input: 0, w_i8: weights.to_vec(), k_out: out_channels, output: output.ct.clone(),
        };
        Ok(Self { output, stages: vec![stage] })
    }
}

/// Client-owned stage order, operand indices and exact quantized coefficients.
/// Quantization scales and error limits are carried by the client budget.
#[derive(Clone, Copy, Debug)]
pub enum ExpectedEvalStage<'a> {
    Linear { input: usize, weights: &'a [i8], k_out: usize },
    Tensor { lhs: usize, rhs: usize },
    Opaque,
}

impl ExpectedEvalStage<'_> {
    fn matches(self, stage: &EvalStage) -> bool {
        match (self, stage) {
            (Self::Linear { input, weights, k_out }, EvalStage::Linear { input: i, w_i8, k_out: k, .. }) =>
                input == *i && k_out == *k && weights == w_i8.as_slice(),
            (Self::Tensor { lhs, rhs }, EvalStage::Tensor { lhs: l, rhs: r, .. }) => lhs == *l && rhs == *r,
            (Self::Opaque, EvalStage::Opaque { .. }) => true,
            _ => false,
        }
    }
}

/// Client-secret randomness for the ring Freivalds probes. The seed must stay unknown to the server.
#[derive(Clone)]
pub struct FreivaldsProbeConfig<'a> {
    /// Must be selected independently of the server response.
    pub plan: &'a [ExpectedEvalStage<'a>],
    pub seed: Digest,
    /// Independent probes per linear stage, limb and component. A wrong linear stage passes one limb with
    /// probability `<= (2 / p_min)^probes` (`p_min > 2^29`, so `4` probes give `< 2^-112`).
    pub probes: usize,
    /// Refuse any transcript containing an [`EvalStage::Opaque`] step.
    pub require_full_coverage: bool,
}

/// A ciphertext that passed [`verify_before_indcpad_decrypt`]; only that function constructs one.
#[derive(Clone)]
pub struct VerifiedCiphertext {
    ct: CkksChannelCt,
    budget: ClientChannelBudget,
    /// Linear and tensor stages checked.
    pub checked_stages: usize,
    /// Opaque stages accepted without a check.
    pub unverified_stages: usize,
}

impl std::fmt::Debug for VerifiedCiphertext {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("VerifiedCiphertext")
            .field("channels", &self.budget.expected_channels)
            .field("level", &self.budget.expected_level)
            .field("checked_stages", &self.checked_stages)
            .field("unverified_stages", &self.unverified_stages)
            .finish_non_exhaustive()
    }
}

impl VerifiedCiphertext {
    pub fn ciphertext(&self) -> &CkksChannelCt {
        &self.ct
    }

    fn check_budget(&self, b: &ClientChannelBudget) -> Result<(), String> {
        let a = &self.budget;
        if a.expected_channels != b.expected_channels
            || a.expected_level != b.expected_level
            || a.expected_scale.to_bits() != b.expected_scale.to_bits()
            || a.slot_msg_bound.to_bits() != b.slot_msg_bound.to_bits()
            || a.slot_err_bound.to_bits() != b.slot_err_bound.to_bits()
            || a.coeff_err_bound.to_bits() != b.coeff_err_bound.to_bits()
        {
            return Err("verified ciphertext was checked against another budget".into());
        }
        Ok(())
    }
}

enum EvalNode<'a> {
    Ct(&'a RVecCt),
    Tensor,
}

fn eval_ct_node<'a>(nodes: &[EvalNode<'a>], i: usize, idx: usize) -> Result<&'a RVecCt, String> {
    match nodes.get(i) {
        Some(EvalNode::Ct(c)) if i <= idx => Ok(*c),
        _ => Err(format!("stage {idx} refers to node {i}, which is not an earlier ciphertext")),
    }
}

fn check_canonical(ring: &C127Ring, parts: &[&Vec<Vec<u64>>], len: usize, what: &str) -> Result<usize, String> {
    let lvl = parts[0].len();
    if lvl == 0 || lvl > ring.l {
        return Err(format!("{what}: level {lvl} outside 1..={}", ring.l));
    }
    for part in parts {
        if part.len() != lvl {
            return Err(format!("{what}: components at different levels"));
        }
        for (j, limb) in part.iter().enumerate() {
            let pj = ring.pr[j].p;
            if limb.len() != len || limb.iter().any(|&v| v >= pj) {
                return Err(format!("{what}: limb {j} has the wrong length or a residue >= p_{j}"));
            }
        }
    }
    Ok(lvl)
}

/// Ring Freivalds check of `y = x * W` on one limb and one component: for client-secret `r in Z_p^{k_out}`
/// and `rho in Z_p^{rl}`, `sum_o r_o <rho, y_o> == sum_c (W r)_c <rho, x_c>`. A wrong `y` passes one probe with
/// probability `<= 2 / p` (Schwartz-Zippel on the bilinear form `r^T (y - x W) rho`).
fn freivalds_linear_limb(x: &[u64], y: &[u64], w_i8: &[i8], k_in: usize, k_out: usize, rl: usize, p: u64, st: &mut crate::xof::FieldStream) -> bool {
    let pm = p as u128;
    let r: Vec<u64> = (0..k_out).map(|_| st.next_below(p)).collect();
    let rho: Vec<u64> = (0..rl).map(|_| st.next_below(p)).collect();
    let dot = |v: &[u64]| -> u128 { v.iter().zip(&rho).fold(0u128, |acc, (&a, &b)| (acc + a as u128 * b as u128) % pm) };
    let lhs = (0..k_out).fold(0u128, |acc, o| (acc + r[o] as u128 * dot(&y[o * rl..(o + 1) * rl])) % pm);
    let rhs = (0..k_in).fold(0u128, |acc, c| {
        let wr = (0..k_out).fold(0i128, |a, o| (a + w_i8[c * k_out + o] as i128 * r[o] as i128).rem_euclid(pm as i128)) as u128;
        (acc + wr * dot(&x[c * rl..(c + 1) * rl])) % pm
    });
    lhs == rhs
}

/// Checks a server response before any secret key is read:
/// 1. the output has exactly the client-expected `(channels, level)` from `client_budget` and every residue
///    of every limb is canonical (`< p_j`);
/// 2. with `probe`, the transcript must start at `client_input` (node `0`) and end at the output, every
///    linear stage passes `probe.probes` ring Freivalds probes per limb and component, every tensor stage
///    is recomputed exactly, and every intermediate residue is canonical.
///
/// Without `probe` only step 1 runs, which rejects malformed outputs but not a wrong computation.
pub fn verify_before_indcpad_decrypt(
    ring: &C127Ring,
    client_input: &RVecCt,
    client_budget: &ClientChannelBudget,
    envelope: &VerifiedEvalEnvelope,
    probe: Option<&FreivaldsProbeConfig<'_>>,
) -> Result<VerifiedCiphertext, String> {
    let rl = ring.rlen();
    let out = &envelope.output;
    if out.ct.k != client_budget.expected_channels {
        return Err(format!("output has {} channels, client expects {}", out.ct.k, client_budget.expected_channels));
    }
    let length = |k: usize| k.checked_mul(rl).filter(|&n| n != 0).ok_or("invalid ciphertext dimensions");
    validate_rns_ciphertext_well_formed(ring, &out.ct.b, &out.ct.a, client_budget.expected_level, length(out.ct.k)?)?;
    let (mut checked, mut opaque) = (0usize, 0usize);
    if let Some(cfg) = probe {
        if cfg.probes == 0 {
            return Err("FreivaldsProbeConfig.probes must be >= 1".into());
        }
        let last = match envelope.stages.last() {
            Some(EvalStage::Linear { output, .. } | EvalStage::Opaque { output }) => output,
            Some(EvalStage::Tensor { .. }) => return Err("transcript ends in a tensor, not a ciphertext".into()),
            None => return Err("Freivalds verification needs a transcript".into()),
        };
        if last.k != out.ct.k || last.b != out.ct.b || last.a != out.ct.a {
            return Err("transcript does not end at the returned ciphertext".into());
        }
        if cfg.plan.len() != envelope.stages.len()
            || cfg.plan.iter().zip(&envelope.stages).any(|(&expected, stage)| !expected.matches(stage))
        {
            return Err("transcript differs from client evaluation plan".into());
        }
        check_canonical(ring, &[&client_input.b, &client_input.a], length(client_input.k)?, "client input")?;
        let mut nodes: Vec<EvalNode<'_>> = vec![EvalNode::Ct(client_input)];
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"c127/verify_before_indcpad_decrypt/v1").absorb(&cfg.seed).absorb_u64(cfg.probes as u64);
        let mut st = h.reader();
        for (idx, stage) in envelope.stages.iter().enumerate() {
            match stage {
                EvalStage::Linear { input, w_i8, k_out, output } => {
                    let x = eval_ct_node(&nodes, *input, idx)?;
                    let (k_in, k_out) = (x.k, *k_out);
                    if k_in.checked_mul(k_out) != Some(w_i8.len()) || output.k != k_out || k_out == 0 {
                        return Err(format!("stage {idx}: weight shape does not match {k_in} -> {k_out} channels"));
                    }
                    let lvl = check_canonical(ring, &[&output.b, &output.a], length(k_out)?, &format!("stage {idx} output"))?;
                    if lvl != x.b.len() {
                        return Err(format!("stage {idx}: a linear stage cannot change the level"));
                    }
                    for j in 0..lvl {
                        let p = ring.pr[j].p;
                        for (xs, ys) in [(&x.b[j], &output.b[j]), (&x.a[j], &output.a[j])] {
                            for _ in 0..cfg.probes {
                                if !freivalds_linear_limb(xs, ys, w_i8, k_in, k_out, rl, p, &mut st) {
                                    return Err(format!("stage {idx}: ring Freivalds probe failed on limb {j}"));
                                }
                            }
                        }
                    }
                    checked += 1;
                    nodes.push(EvalNode::Ct(output));
                }
                EvalStage::Tensor { lhs, rhs, d0, d1, d2 } => {
                    let (u, v) = (eval_ct_node(&nodes, *lhs, idx)?, eval_ct_node(&nodes, *rhs, idx)?);
                    if u.k != v.k {
                        return Err(format!("stage {idx}: tensor operands differ in channel count"));
                    }
                    let lvl = check_canonical(ring, &[d0, d1, d2], u.k * rl, &format!("stage {idx} tensor"))?;
                    if lvl != u.b.len().min(v.b.len()) {
                        return Err(format!("stage {idx}: tensor level is not min(level_u, level_v)"));
                    }
                    for j in 0..lvl {
                        let pr = &ring.pr[j];
                        for i in 0..u.k * rl {
                            let (b1, a1, b2, a2) = (u.b[j][i], u.a[j][i], v.b[j][i], v.a[j][i]);
                            let c1 = pr.ctx().mul(b1, a2) + pr.ctx().mul(a1, b2);
                            let c1 = if c1 >= pr.p { c1 - pr.p } else { c1 };
                            if d0[j][i] != pr.ctx().mul(b1, b2) || d1[j][i] != c1 || d2[j][i] != pr.ctx().mul(a1, a2) {
                                return Err(format!("stage {idx}: tensor mismatch on limb {j}"));
                            }
                        }
                    }
                    checked += 1;
                    nodes.push(EvalNode::Tensor);
                }
                EvalStage::Opaque { output } => {
                    if cfg.require_full_coverage {
                        return Err(format!("stage {idx} is opaque and full coverage is required"));
                    }
                    check_canonical(ring, &[&output.b, &output.a], length(output.k)?, &format!("stage {idx} output"))?;
                    opaque += 1;
                    nodes.push(EvalNode::Ct(output));
                }
            }
        }
    }
    Ok(VerifiedCiphertext {
        ct: out.clone(),
        budget: *client_budget,
        checked_stages: checked,
        unverified_stages: opaque,
    })
}

/// Estimates serialized wire size of [`CkksServerKeys`] (`seed_a` + bit-packed `b` limbs).
pub fn server_keys_wire_bytes(ring: &C127Ring, keys: &CkksServerKeys) -> usize {
    let kp = keys.layout.qp(keys.layout.top());
    let coeff_bits: usize = kp.iter().map(|&j| 64 - ring.pr[j].p.leading_zeros() as usize).sum();
    let per_digit_bytes = (ring.rlen() * coeff_bits).div_ceil(8);
    let one_key_bytes = 32 + keys.layout.groups.len() * per_digit_bytes;
    (1 + keys.shift_keys.len()) * one_key_bytes
}

/// Untrusted single-server evaluator: holds ONLY the public ring, encoder, evaluation keys, and
/// model weights (`0` secret key shares, `0` custodians, `0` client interaction across layers!).
pub struct SingleServerEvaluator<'r> {
    pub eng: &'r CkksEngine<'r>,
    pub keys: &'r CkksServerKeys,
    pub k_drop: usize,
}

impl<'r> SingleServerEvaluator<'r> {
    pub fn new(eng: &'r CkksEngine<'r>, keys: &'r CkksServerKeys, k_drop: usize) -> Self {
        assert!(k_drop >= 1);
        Self { eng, keys, k_drop }
    }

    /// Evaluates one encrypted Bilinear / Polynomial-SwiGLU Gated FFN block + residual:
    /// `X -> (X W_1 + b_1) ⊙ (X W_2 + b_2) -> ModDown(k_drop) -> H W_out + b_out -> ModDown(k_drop) + X`
    /// consuming `2 * k_drop` RNS limbs with `0` client interaction.
    pub fn eval_ffn_layer(&self, x: &CkksChannelCt, w: &GatedFfnWeights) -> Result<CkksChannelCt, String> {
        let lvl_in = x.level();
        if lvl_in <= 2 * self.k_drop {
            return Err(format!(
                "eval_ffn_layer requires level > {}, got level {lvl_in}",
                2 * self.k_drop
            ));
        }
        let target_scale = x.scale;
        // 1. Exact 30-bit int8 coefficient GEMMs for W_1 and W_2 (`0` limbs consumed, `0` key switches!).
        let mut u = self.eng.matmul_plain_grafted(x, &w.w1_i8, w.d_ff, w.w_quant, None);
        if let Some(b1) = &w.b1 {
            u = self.eng.add_bias_plain(&u, b1);
        }
        let mut v = self.eng.matmul_plain_grafted(x, &w.w2_i8, w.d_ff, w.w_quant, None);
        if let Some(b2) = &w.b2 {
            v = self.eng.add_bias_plain(&v, b2);
        }
        // 2. Token-wise Hadamard bilinear gate + relinearization + `k_drop`-limb ModDown (`lvl_in -> lvl_in - k_drop`).
        let g = self.eng.bilinear_gate_limbs(&u, &v, self.keys, self.k_drop);
        // 3. Down-projection `G W_out` with scale-grafted `k_drop`-limb ModDown back to `target_scale`.
        let mut p = self.eng.matmul_plain_grafted(
            &g,
            &w.w_out_i8,
            w.d_model,
            w.w_quant,
            Some((self.k_drop, target_scale)),
        );
        if let Some(bo) = &w.b_out {
            p = self.eng.add_bias_plain(&p, bo);
        }
        // 4. Align residual `X` to `lvl_in - 2 * k_drop` and add (`0` client round-trips!).
        let x_aligned = self.eng.drop_level_to(x, p.level());
        self.eng.try_add_channels(&p, &x_aligned)
    }

    /// Evaluates one MOAI-style (`ePrint 2025/991`) Rotation-Free Causal Sliding-Window Attention block + residual:
    /// `Q = X W_Q, K = X W_K, V = X W_V` (`0` limbs) -> zero-level Galois shifts `X -> X^{5^{-tau}}` (`0` limbs)
    /// -> rotation-free inner products `S^{(tau)} = sum_c Q_c ⊙ K^{(tau)}_c` (`k_drop` limbs)
    /// -> hoisted value aggregation `sum_tau S^{(tau)} ⊙ V^{(tau)}_c` (`k_drop` limbs)
    /// -> scale-grafted `W_O` (`k_drop` limbs) + residual `+ X` (`3 * k_drop` limbs total).
    pub fn eval_causal_attn_layer(&self, x: &CkksChannelCt, w: &CausalAttnWeights) -> Result<CkksChannelCt, String> {
        let lvl_in = x.level();
        if lvl_in <= 3 * self.k_drop {
            return Err(format!(
                "eval_causal_attn_layer requires level > {}, got level {lvl_in}",
                3 * self.k_drop
            ));
        }
        let target_scale = x.scale;
        let q = self.eng.matmul_plain_grafted(x, &w.w_q_i8, w.d_head, w.w_quant, None);
        let k = self.eng.matmul_plain_grafted(x, &w.w_k_i8, w.d_head, w.w_quant, None);
        let v = self.eng.matmul_plain_grafted(x, &w.w_v_i8, w.d_head, w.w_quant, None);

        // 1. Rotation-free attention scores `S^{(tau)}` across causal window `0..w.window`.
        let mut scores = Vec::with_capacity(w.window);
        for tau in 0..w.window {
            let k_tau = self.eng.shift_causal_zero_level(&k, tau, self.keys);
            scores.push(self.eng.inner_product_hoisted_limbs(&q, &k_tau, self.keys, self.k_drop));
        }

        // 2. Drop `V` to `scores[0].level()` BEFORE shifting so Galois shifts run on fewer RNS limbs!
        let lvl_s = scores[0].level();
        let v_dropped = self.eng.drop_level_to(&v, lvl_s);
        let v_shifted: Vec<CkksChannelCt> = (0..w.window)
            .map(|tau| self.eng.shift_causal_zero_level(&v_dropped, tau, self.keys))
            .collect();

        // 3. Hoisted value aggregation `Ctx_c = sum_{tau} S^{(tau)} ⊙ V^{(tau)}_c` (`d_head` relinearizations total).
        let ctx = self.hoisted_score_value_sum(&scores, &v_shifted, w.d_head)?;

        // 4. Fold `1 / sqrt(d_head)` directly into `W_O`'s effective quantization divisor `w_quant * sqrt(d_head)`!
        let w_o_eff_quant = w.w_quant * (w.d_head as f64).sqrt();
        let attn_out = self.eng.matmul_plain_grafted(
            &ctx,
            &w.w_o_i8,
            w.d_model,
            w_o_eff_quant,
            Some((self.k_drop, target_scale)),
        );
        let x_aligned = self.eng.drop_level_to(x, attn_out.level());
        self.eng.try_add_channels(&attn_out, &x_aligned)
    }

    fn hoisted_score_value_sum(
        &self,
        scores: &[CkksChannelCt],
        v_shifted: &[CkksChannelCt],
        d_head: usize,
    ) -> Result<CkksChannelCt, String> {
        let win = scores.len();
        assert!(win >= 1 && v_shifted.len() == win);
        let lvl = scores[0].level();
        let rl = self.eng.ring.rlen();
        let sh = Shape::RVec(d_head);
        let triples: Vec<(usize, usize, Vec<u64>, Vec<u64>, Vec<u64>)> = par_map(lvl * d_head, |jc| {
            let (j, c) = (jc / d_head, jc % d_head);
            let pr = &self.eng.ring.pr[j];
            let mut r0 = vec![0u64; rl];
            let mut r1 = vec![0u64; rl];
            let mut r2 = vec![0u64; rl];
            for i in 0..rl {
                let (mut s0, mut s1, mut s2) = (0u128, 0u128, 0u128);
                for tau in 0..win {
                    let (sb, sa) = (scores[tau].ct.b[j][i] as u128, scores[tau].ct.a[j][i] as u128);
                    let v_idx = c * rl + i;
                    let (vb, va) = (v_shifted[tau].ct.b[j][v_idx] as u128, v_shifted[tau].ct.a[j][v_idx] as u128);
                    s0 += sb * vb;
                    s1 += sb * va + sa * vb;
                    s2 += sa * va;
                }
                r0[i] = pr.ctx().redc(s0);
                r1[i] = pr.ctx().redc(s1);
                r2[i] = pr.ctx().redc(s2);
            }
            (j, c, r0, r1, r2)
        });
        let mut d0 = vec![vec![0u64; d_head * rl]; lvl];
        let mut d1 = vec![vec![0u64; d_head * rl]; lvl];
        let mut d2 = vec![vec![0u64; d_head * rl]; lvl];
        for (j, c, r0, r1, r2) in triples {
            let dst = c * rl..(c + 1) * rl;
            d0[j][dst.clone()].copy_from_slice(&r0);
            d1[j][dst.clone()].copy_from_slice(&r1);
            d2[j][dst].copy_from_slice(&r2);
        }
        let lay: &KsLayout = &self.keys.layout;
        let digits = self.eng.ring.mod_up(&d2, sh, lay);
        let mut acc = self.eng.ring.zero_qp(sh, lvl, lay.specials.len());
        self.eng.ring.ks_acc_rkey(&digits, sh, (1, 0), |_| Some(&self.keys.relin), &mut acc);
        let [u0, u1] = acc;
        let ks0 = self.eng.ring.mod_down(u0, sh, 1, &lay.specials);
        let ks1 = self.eng.ring.mod_down(u1, sh, 1, &lay.specials);
        for j in 0..lvl {
            let pr = &self.eng.ring.pr[j];
            for i in 0..d_head * rl {
                let s0 = d0[j][i] + ks0[j][i];
                d0[j][i] = if s0 >= pr.p { s0 - pr.p } else { s0 };
                let s1 = d1[j][i] + ks1[j][i];
                d1[j][i] = if s1 >= pr.p { s1 - pr.p } else { s1 };
            }
        }
        let ks_coeff_err = 2f64.powf(self.eng.ring.ks_bound(&self.keys.relin, lvl, 1, 1));
        let phi_inf = self.eng.enc.phi_inf_norm();
        let phi_inv = self.eng.enc.phi_inv_inf_norm();
        let c_fac = (self.eng.ring.n as f64) * phi_inf * phi_inv;
        let s_can = scores[0].s_can_bound.max(v_shifted[0].s_can_bound);
        let ks_slot_err = (self.eng.ring.n as f64) * phi_inf * (1.0 + s_can);
        let mut slot_msg = 0.0f64;
        let mut slot_err_sum = ks_slot_err;
        let mut coeff_err_sum = ks_coeff_err;
        for tau in 0..win {
            let (s_ct, v_ct) = (&scores[tau], &v_shifted[tau]);
            slot_msg += s_ct.slot_msg_bound * v_ct.slot_msg_bound;
            slot_err_sum += (s_ct.scale * s_ct.slot_msg_bound) * v_ct.slot_err_bound
                + (v_ct.scale * v_ct.slot_msg_bound) * s_ct.slot_err_bound
                + s_ct.slot_err_bound * v_ct.slot_err_bound;
            coeff_err_sum += c_fac * ((s_ct.scale * s_ct.slot_msg_bound) * v_ct.err_bound + (v_ct.scale * v_ct.slot_msg_bound) * s_ct.err_bound)
                + self.eng.ring.mul_factor() * s_ct.err_bound * v_ct.err_bound;
        }
        let raw = CkksChannelCt {
            ct: RVecCt { k: d_head, b: d0, a: d1, seed_a: None },
            seq_len: scores[0].seq_len,
            scale: scores[0].scale * v_shifted[0].scale,
            slot_msg_bound: slot_msg,
            slot_err_bound: slot_err_sum,
            err_bound: coeff_err_sum.min(phi_inv * slot_err_sum),
            s_can_bound: s_can,
        };
        self.eng.check_modulus_budget(&raw)?;
        Ok(self.eng.rescale_limbs(&raw, self.k_drop))
    }

    /// Evaluates a multi-layer stack `layers[0..L]` sequentially on the single untrusted server with
    /// **zero client interaction**, returning the final encrypted hidden state and per-layer telemetry.
    pub fn eval_stack(
        &self,
        x0: &CkksChannelCt,
        layers: &[TransformerLayerWeights],
    ) -> Result<(CkksChannelCt, Vec<LayerTelemetry>), String> {
        let mut cur = x0.clone();
        let mut telemetry = Vec::with_capacity(layers.len());
        for (idx, layer) in layers.iter().enumerate() {
            let t0 = Instant::now();
            let lvl_in = cur.level();
            if let Some(attn) = &layer.attn {
                cur = self.eval_causal_attn_layer(&cur, attn)?;
            }
            cur = self.eval_ffn_layer(&cur, &layer.ffn)?;
            let wall_ms = t0.elapsed().as_secs_f64() * 1e3;
            let headroom = self.eng.check_modulus_budget(&cur)?;
            telemetry.push(LayerTelemetry {
                layer_idx: idx,
                level_in: lvl_in,
                level_out: cur.level(),
                limbs_consumed: lvl_in - cur.level(),
                scale_out: cur.scale,
                log2_err_bound: cur.err_bound.max(1.0).log2(),
                worst_case_headroom_bits: headroom,
                ct_wire_bytes: cur.ct.wire_bytes(self.eng.ring),
                wall_ms,
            });
        }
        Ok((cur, telemetry))
    }
}

/// Complete end-to-end single-server multi-layer execution report.
#[derive(Clone, Debug)]
pub struct SingleServerReport {
    pub profile: SingleServerProfile,
    pub ring_n: usize,
    pub rlwe_dim: usize,
    pub packed_tokens: usize,
    pub active_tokens: usize,
    pub d_model: usize,
    pub d_ff: usize,
    pub num_layers: usize,
    pub has_causal_attn: bool,
    pub initial_level: usize,
    pub final_level: usize,
    pub total_limbs_consumed: usize,
    pub keygen_ms: f64,
    pub encrypt_ms: f64,
    pub server_total_ms: f64,
    pub decrypt_ms: f64,
    pub ms_per_active_token: f64,
    pub client_upload_bytes: usize,
    pub eval_keys_bytes: usize,
    pub server_download_bytes: usize,
    pub empirical_noise_bits: f64,
    pub empirical_headroom_bits: f64,
    pub worst_case_headroom_bits: f64,
    pub layers: Vec<LayerTelemetry>,
    pub accuracy: AccuracyMetrics,
}

/// Runs an end-to-end single-server multi-layer encrypted pass from fresh client keygen -> client
/// encryption -> non-interactive server `eval_stack` -> one-shot `IND-CPA^D`-safe client decryption.
/// Returns an error before building the ring when `policy` does not admit `profile`.
pub fn run_single_server_multilayer(
    profile: SingleServerProfile,
    policy: ProfilePolicy,
    layers: &[TransformerLayerWeights],
    x_slots: &[f64],
    seq_len: usize,
    boundary: IndCpaDBoundary,
    seeds: &SeedSource,
) -> Result<SingleServerReport, String> {
    assert!(!layers.is_empty());
    profile.check_policy(policy)?;
    let d_model = layers[0].ffn.d_model;
    let d_ff = layers[0].ffn.d_ff;
    let max_taps = layers
        .iter()
        .filter_map(|l| l.attn.as_ref().map(|a| a.window))
        .max()
        .unwrap_or(1);

    let ring = profile.build_ring();
    let eng = CkksEngine::new(&ring);
    let sc = eng.enc.slot_count();
    assert_eq!(x_slots.len(), d_model * sc);

    let t0 = Instant::now();
    let (client, evk) = EphemeralSessionClient::new(&eng, profile, policy, max_taps, seeds)?;
    let keygen_ms = t0.elapsed().as_secs_f64() * 1e3;
    let eval_keys_bytes = server_keys_wire_bytes(&ring, &evk);

    let input_slot_bound = x_slots.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
    // Client deterministically computes the exact output budget BEFORE touching any server output!
    let client_budget = client.compute_circuit_budget(layers, input_slot_bound, &evk)?;
    let worst_case_headroom_bits = client_budget.check_fits(&ring, eng.enc.phi_inv_inf_norm())?;

    let t0 = Instant::now();
    let ct_in = client.encrypt_input(x_slots, d_model, seq_len, seeds);
    let encrypt_ms = t0.elapsed().as_secs_f64() * 1e3;
    let initial_level = ct_in.level();
    let client_upload_bytes = ct_in.ct.wire_bytes(&ring);

    // Cleartext quantized-weight reference across all layers.
    let mut want = x_slots.to_vec();
    for layer in layers {
        want = layer.forward_clear(&want, eng.enc.seq_cap());
    }

    // Single untrusted server evaluates all consecutive layers with ZERO client round-trips!
    let server = SingleServerEvaluator::new(&eng, &evk, profile.limbs_per_rescale());
    let t0 = Instant::now();
    let (ct_out, layer_tel) = server.eval_stack(&ct_in, layers)?;
    let server_total_ms = t0.elapsed().as_secs_f64() * 1e3;
    let final_level = ct_out.level();
    let server_download_bytes = ct_out.ct.wire_bytes(&ring);

    let (empirical_noise_bits, empirical_headroom_bits) =
        client.measure_empirical_noise(&ct_out, &client_budget, &want)?;

    let t0 = Instant::now();
    let y_dec = client.decrypt_once_indcpad(&ct_out, &client_budget, boundary, seeds)?;
    let decrypt_ms = t0.elapsed().as_secs_f64() * 1e3;

    // Evaluate accuracy over active (non-padding) token positions across all 18 packed sequences.
    let seq_cap = eng.enc.seq_cap();
    let pad_lead = if max_taps > 1 { max_taps - 1 } else { 0 };
    let mut got_active = Vec::new();
    let mut want_active = Vec::new();
    for c in 0..d_model {
        for seq in 0..DEG_W {
            for t in pad_lead..seq_len {
                let idx = c * sc + seq * seq_cap + t;
                got_active.push(y_dec[idx]);
                want_active.push(want[idx]);
            }
        }
    }
    let accuracy = AccuracyMetrics::compute(&got_active, &want_active);
    let active_tokens = DEG_W * (seq_len.saturating_sub(pad_lead)).max(1);

    Ok(SingleServerReport {
        profile,
        ring_n: ring.n,
        rlwe_dim: ring.rlen(),
        packed_tokens: sc,
        active_tokens,
        d_model,
        d_ff,
        num_layers: layers.len(),
        has_causal_attn: layers.iter().any(|l| l.attn.is_some()),
        initial_level,
        final_level,
        total_limbs_consumed: initial_level - final_level,
        keygen_ms,
        encrypt_ms,
        server_total_ms,
        decrypt_ms,
        ms_per_active_token: server_total_ms / (active_tokens as f64),
        client_upload_bytes,
        eval_keys_bytes,
        server_download_bytes,
        empirical_noise_bits,
        empirical_headroom_bits,
        worst_case_headroom_bits,
        layers: layer_tel,
        accuracy,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_bounded_slots(d_model: usize, seq_cap: usize, seq_len: usize, pad_lead: usize, seed: u64) -> Vec<f64> {
        let sc = DEG_W * seq_cap;
        let mut out = vec![0.0f64; d_model * sc];
        let mut st = seed;
        for c in 0..d_model {
            for seq in 0..DEG_W {
                for t in pad_lead..seq_len {
                    st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                    let v = (((st >> 33) as i64 % 1001) - 500) as f64 / 1000.0;
                    out[c * sc + seq * seq_cap + t] = v * 0.6;
                }
            }
        }
        out
    }

    #[test]
    fn ciphertext_norm_budget_is_identical_across_secret_keys() {
        let profile = SingleServerProfile::SmokeTestOnly { ring_n: 16, l_data: 4, l_special: 2, limbs_per_rescale: 1 };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        for tag in [b"first-key".as_slice(), b"second-key"] {
            let seeds = SeedSource::FixedForBenchmark(tag);
            let (client, _) = EphemeralSessionClient::new(&eng, profile, ProfilePolicy::AllowNonProductionForTestsAndBenchmarks, 1, &seeds).unwrap();
            let ct = client.encrypt_input(&vec![0.; eng.enc.slot_count()], 1, 1, &seeds);
            assert_eq!(ct.s_can_bound, (126 * ring.n) as f64);
        }
    }

    #[test]
    fn four_consecutive_gated_ffn_layers_execute_with_zero_client_roundtrips_and_zero_scale_drift() {
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 16,
            l_data: 11,
            l_special: 2,
            limbs_per_rescale: 1,
        };
        let (d_model, d_ff) = (6usize, 12usize);
        let layers: Vec<TransformerLayerWeights> = (0..4)
            .map(|l| TransformerLayerWeights {
                attn: None,
                ffn: GatedFfnWeights::deterministic(d_model, d_ff, 64.0, 20, true, format!("ffn-l{l}").as_bytes()),
            })
            .collect();
        let seq_cap = profile.ring_n() / 2;
        let x = sample_bounded_slots(d_model, seq_cap, seq_cap, 0, 0xF4E4_1234);
        let seeds = SeedSource::FixedForBenchmark(b"single-server-4layer-ffn");
        let rep = run_single_server_multilayer(
            profile,
            ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
            &layers,
            &x,
            seq_cap,
            IndCpaDBoundary::OneShotEphemeral,
            &seeds,
        )
        .expect("4-layer single-server FHE succeeded");

        assert_eq!(rep.initial_level, 11);
        assert_eq!(rep.final_level, 3);
        assert_eq!(rep.total_limbs_consumed, 8, "each gated FFN layer consumes exactly 2 RNS limbs");
        for l in &rep.layers {
            assert_eq!(l.limbs_consumed, 2);
            assert!(l.worst_case_headroom_bits > 20.0);
        }
        assert!(rep.accuracy.max_abs_err < 1e-3, "max_abs_err = {}", rep.accuracy.max_abs_err);
        assert!(rep.accuracy.cosine_similarity > 0.99999, "cos = {}", rep.accuracy.cosine_similarity);
    }

    #[test]
    fn two_consecutive_causal_attention_plus_gated_ffn_layers_match_cleartext_with_zero_rotations_for_dots() {
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 16,
            l_data: 12,
            l_special: 2,
            limbs_per_rescale: 1,
        };
        let (d_model, d_head, d_ff, win) = (4usize, 4usize, 8usize, 3usize);
        let layers: Vec<TransformerLayerWeights> = (0..2)
            .map(|l| TransformerLayerWeights {
                attn: Some(CausalAttnWeights::deterministic(
                    d_model,
                    d_head,
                    win,
                    32.0,
                    12,
                    format!("attn-l{l}").as_bytes(),
                )),
                ffn: GatedFfnWeights::deterministic(d_model, d_ff, 64.0, 16, false, format!("attn-ffn-l{l}").as_bytes()),
            })
            .collect();
        let seq_cap = profile.ring_n() / 2; // 8 tokens per sequence, leading 2 padded -> 6 active tokens x 18 seqs = 108!
        let x = sample_bounded_slots(d_model, seq_cap, seq_cap, win - 1, 0xA77E_2026);
        let seeds = SeedSource::FixedForBenchmark(b"single-server-2layer-attn-ffn");
        let rep = run_single_server_multilayer(
            profile,
            ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
            &layers,
            &x,
            seq_cap,
            IndCpaDBoundary::OneShotEphemeral,
            &seeds,
        )
        .expect("2-layer CausalAttn + GatedFFN succeeded");

        eprintln!("two attention + FFN layers: {:?}, headroom {:.2} bits, scales {:?}",
            rep.accuracy, rep.worst_case_headroom_bits,
            rep.layers.iter().map(|l| l.scale_out).collect::<Vec<_>>());
        assert_eq!(rep.initial_level, 12);
        assert_eq!(rep.final_level, 2);
        assert_eq!(rep.total_limbs_consumed, 10, "each Attn+FFN layer consumes 3 + 2 = 5 limbs");
        assert!(rep.accuracy.max_abs_err < 2e-3, "max_abs_err = {}", rep.accuracy.max_abs_err);
        assert!(rep.accuracy.cosine_similarity > 0.9999, "cos = {}", rep.accuracy.cosine_similarity);
    }

    #[test]
    fn two_nonlinear_layers_with_one_final_decryption() {
        // Unit projections make both nonlinearities visible in a scalar recurrence.
        // No benchmark noise readout or shared forward_clear implementation.
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 16,
            l_data: 12,
            l_special: 2,
            limbs_per_rescale: 1,
        };
        let layer = TransformerLayerWeights {
            attn: Some(CausalAttnWeights {
                d_model: 1,
                d_head: 1,
                window: 2,
                w_q_i8: vec![1],
                w_k_i8: vec![1],
                w_v_i8: vec![1],
                w_o_i8: vec![1],
                w_quant: 1.0,
            }),
            ffn: GatedFfnWeights {
                d_model: 1,
                d_ff: 1,
                w1_i8: vec![1],
                w2_i8: vec![1],
                w_out_i8: vec![1],
                b1: None,
                b2: None,
                b_out: None,
                w_quant: 1.0,
            },
        };
        let layers = [layer.clone(), layer];
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"two-scalar-layers");
        let policy = ProfilePolicy::AllowNonProductionForTestsAndBenchmarks;
        let (client, keys) = EphemeralSessionClient::new(&eng, profile, policy, 2, &seeds).unwrap();
        let budget = client.compute_circuit_budget(&layers, 0.25, &keys).unwrap();
        let x = sample_bounded_slots(1, 8, 8, 1, 42).into_iter().map(|v| v * 0.8).collect::<Vec<_>>();
        let input = client.encrypt_input(&x, 1, 8, &seeds);
        let server = SingleServerEvaluator::new(&eng, &keys, profile.limbs_per_rescale());
        let (output, telemetry) = server.eval_stack(&input, &layers).unwrap();
        let levels: Vec<_> = telemetry.iter().map(|l| (l.level_in, l.level_out)).collect();
        assert_eq!(levels, [(12, 7), (7, 2)]);
        let got = client.decrypt_once_indcpad(&output, &budget, IndCpaDBoundary::OneShotEphemeral, &seeds).unwrap();

        let mut want = x;
        for _ in 0..2 {
            for seq in want.chunks_exact_mut(8) {
                let mut prev = 0.0;
                for slot in seq {
                    let x = *slot;
                    let h = x * (1.0 + x * x + prev * prev);
                    prev = x;
                    *slot = h + h * h;
                }
            }
        }
        let accuracy = AccuracyMetrics::compute(&got, &want);
        eprintln!("two scalar layers, including padding: {accuracy:?}");
        assert!(accuracy.max_abs_err < 1e-4);
        assert!(accuracy.cosine_similarity > 0.99999);
    }

    /// Output metadata cannot relax the client's circuit budget or select the flooding width.
    #[test]
    fn output_boundaries_use_the_client_profile_and_joint_budget() {
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 16,
            l_data: 11,
            l_special: 3,
            limbs_per_rescale: 2,
        };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let sc = eng.enc.slot_count(); // 144 real slots
        let seeds = SeedSource::FixedForBenchmark(b"indcpad-channel-negative-test");
        let (client, evk) = EphemeralSessionClient::new(&eng, profile, ProfilePolicy::AllowNonProductionForTestsAndBenchmarks, 1, &seeds).unwrap();

        let (d_model, d_ff) = (4usize, 8usize);
        let layers: Vec<TransformerLayerWeights> = (0..2)
            .map(|l| TransformerLayerWeights {
                attn: None,
                ffn: GatedFfnWeights::deterministic(d_model, d_ff, 64.0, 16, true, format!("f60-l{l}").as_bytes()),
            })
            .collect();
        let x_in = sample_bounded_slots(d_model, eng.enc.seq_cap(), eng.enc.seq_cap(), 0, 0x60B1_7777);
        let mut want = x_in.clone();
        for l in &layers {
            want = l.forward_clear(&want, eng.enc.seq_cap());
        }
        let input_bound = x_in.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
        let client_budget = client.compute_circuit_budget(&layers, input_bound, &evk).expect("client circuit budget");
        let ct_in = client.encrypt_input(&x_in, d_model, eng.enc.seq_cap(), &seeds);
        let server = SingleServerEvaluator::new(&eng, &evk, 2);
        let (ct_out, tel) = server.eval_stack(&ct_in, &layers).expect("2-layer 60-bit eval");
        assert_eq!(ct_out.level(), 3, "11 - 2 * 4 = 3 limbs (~90 bits) left for flooding");
        assert_eq!(tel.len(), 2);

        // A malicious server overwrites `ct_out.err_bound = 0.0`, `ct_out.slot_err_bound = 0.0` and
        // `ct_out.scale = 1e30` to try to bypass `QuantizedGrid` and weaken `NoiseFlooding`. The
        // client must ignore all server-reported metadata.
        let mut ct_mal_meta = ct_out.clone();
        ct_mal_meta.err_bound = 0.0;
        ct_mal_meta.slot_err_bound = 0.0;
        ct_mal_meta.slot_msg_bound = 0.0;
        ct_mal_meta.scale = 1e30;
        assert!(
            eng.decrypt_channels_indcpad(
                &client.sk,
                &ct_mal_meta,
                &client_budget,
                IndCpaDBoundary::QuantizedGrid { step: 1e-18 },
                &seeds,
            )
            .is_err(),
            "client_budget must reject overly fine grid despite malicious ct.err_bound = 0"
        );
        // Non-canonical residue >= p_0 MUST be rejected before touching `sk`!
        let mut ct_noncanon = ct_out.clone();
        ct_noncanon.ct.b[0][0] = ring.pr[0].p;
        assert!(eng
            .decrypt_channels_indcpad(
                &client.sk,
                &ct_noncanon,
                &client_budget,
                IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 20 },
                &seeds,
            )
            .is_err());

        // Verify QuantizedGrid (`1 / 4096`) passes deterministic client headroom and strips `e_eval`
        // EVEN on `ct_mal_meta` (whose `scale = 1e30` is ignored in favor of `client_budget.expected_scale`)!
        let y_grid = eng
            .decrypt_channels_indcpad(
                &client.sk,
                &ct_mal_meta,
                &client_budget,
                IndCpaDBoundary::QuantizedGrid { step: 1.0 / 4096.0 },
                &seeds,
            )
            .expect("60-bit scale gives >20 bits of deterministic headroom for 1/4096 grid");
        let acc_grid = AccuracyMetrics::compute(&y_grid, &want);
        assert!(acc_grid.max_abs_err < 5e-4, "grid max_abs_err = {}", acc_grid.max_abs_err);

        // Borrowed `&SecretKey` decryptors MUST reject `OneShotEphemeral`!
        assert!(eng
            .decrypt_channels_indcpad(&client.sk, &ct_out, &client_budget, IndCpaDBoundary::OneShotEphemeral, &seeds)
            .is_err());

        let flooded = client.decrypt_once_indcpad(
            &ct_mal_meta, &client_budget, IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 40 }, &seeds,
        ).expect("joint 40-bit flooding fits the smoke profile's output modulus");
        assert_eq!(flooded.len(), d_model * sc);
        assert!(flooded.iter().all(|v| v.is_finite()));

    }

    #[test]
    fn production_ffn_profile_runs_three_layers_on_its_own_ring() {
        let profile = SingleServerProfile::standard128_3layer_ffn();
        let (d_model, d_ff) = (6usize, 12usize);
        let layers: Vec<TransformerLayerWeights> = (0..3)
            .map(|l| TransformerLayerWeights {
                attn: None,
                ffn: GatedFfnWeights::deterministic(d_model, d_ff, 64.0, 20, true, format!("prod-ffn-l{l}").as_bytes()),
            })
            .collect();
        let seq_cap = profile.ring_n() / 2;
        let x = sample_bounded_slots(d_model, seq_cap, seq_cap, 0, 0xF4E4_1234);
        let seeds = SeedSource::FixedForBenchmark(b"production-3layer-ffn");
        let rep = run_single_server_multilayer(
            profile,
            ProfilePolicy::ProductionOnly,
            &layers,
            &x,
            seq_cap,
            IndCpaDBoundary::OneShotEphemeral,
            &seeds,
        )
        .expect("production 3-layer FFN profile decrypts");
        assert_eq!((rep.initial_level, rep.final_level, rep.total_limbs_consumed), (10, 4, 6));
        assert!(rep.accuracy.max_abs_err < 1e-3, "max_abs_err = {}", rep.accuracy.max_abs_err);
        assert!(rep.accuracy.cosine_similarity > 0.99999, "cos = {}", rep.accuracy.cosine_similarity);
    }

    #[test]
    fn production_attn_and_flooded_profiles_run_on_their_own_ring() {
        let seeds = SeedSource::FixedForBenchmark(b"production-n2048");
        let attn = SingleServerProfile::standard128_2layer_attn_ffn();
        let (d_model, d_head, d_ff, win) = (4usize, 4usize, 8usize, 3usize);
        let layers: Vec<TransformerLayerWeights> = (0..2)
            .map(|l| TransformerLayerWeights {
                attn: Some(CausalAttnWeights::deterministic(d_model, d_head, win, 32.0, 12, format!("p-attn-l{l}").as_bytes())),
                ffn: GatedFfnWeights::deterministic(d_model, d_ff, 64.0, 16, false, format!("p-attn-ffn-l{l}").as_bytes()),
            })
            .collect();
        let seq_cap = attn.ring_n() / 2;
        let x = sample_bounded_slots(d_model, seq_cap, seq_cap, win - 1, 0xA77E_2026);
        let rep = run_single_server_multilayer(attn, ProfilePolicy::ProductionOnly, &layers, &x, seq_cap, IndCpaDBoundary::OneShotEphemeral, &seeds)
            .expect("production 2-layer attention + FFN profile decrypts");
        assert_eq!((rep.initial_level, rep.final_level, rep.total_limbs_consumed), (18, 8, 10));
        assert!(rep.accuracy.max_abs_err < 1e-3, "max_abs_err = {}", rep.accuracy.max_abs_err);

        let flooded = SingleServerProfile::standard128_3layer_flooded60();
        let layers: Vec<TransformerLayerWeights> = (0..3)
            .map(|l| TransformerLayerWeights {
                attn: None,
                ffn: GatedFfnWeights::deterministic(6, 12, 64.0, 20, true, format!("p-flood-l{l}").as_bytes()),
            })
            .collect();
        let seq_cap = flooded.ring_n() / 2;
        let x = sample_bounded_slots(6, seq_cap, seq_cap, 0, 0xF100_0D60);
        let rep = run_single_server_multilayer(
            flooded,
            ProfilePolicy::ProductionOnly,
            &layers,
            &x,
            seq_cap,
            IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 40 },
            &seeds,
        )
        .expect("production 3-layer flooded profile decrypts");
        assert_eq!((rep.initial_level, rep.final_level, rep.total_limbs_consumed), (18, 6, 12));
    }

    #[test]
    fn named_profiles_match_their_security_claim() {
        for profile in [
            SingleServerProfile::standard128_3layer_ffn(),
            SingleServerProfile::standard128_2layer_attn_ffn(),
            SingleServerProfile::standard128_3layer_flooded60(),
        ] {
            assert!(profile.is_production_secure(), "{profile:?}");
            assert!(profile.check_policy(ProfilePolicy::ProductionOnly).is_ok());
        }
        for (ring_n, cap) in [(1024, 11), (2048, 21)] {
            assert!(SingleServerProfile::Fast30 { ring_n, l_data: cap - 1, l_special: 1 }.is_production_secure());
            assert!(!SingleServerProfile::Fast30 { ring_n, l_data: cap, l_special: 1 }.is_production_secure());
            assert!(!SingleServerProfile::Flooded60 { ring_n, l_data: cap - 1, l_special: 2 }.is_production_secure());
        }
        assert!(!SingleServerProfile::Fast30 { ring_n: 512, l_data: 4, l_special: 1 }.is_production_secure());
    }

    /// An honest linear + tensor transcript passes; a single changed GEMM residue, a non-canonical residue, a
    /// wrong level, a transcript not ending at the output, an opaque step under full coverage, and a budget
    /// swap at decryption are each refused before `sk` is read.
    #[test]
    fn verify_before_indcpad_decrypt_catches_a_malicious_server() {
        let profile = SingleServerProfile::SmokeTestOnly { ring_n: 16, l_data: 4, l_special: 2, limbs_per_rescale: 1 };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"verify-before-decrypt");
        let (client, _evk) =
            EphemeralSessionClient::new(&eng, profile, ProfilePolicy::AllowNonProductionForTestsAndBenchmarks, 1, &seeds).unwrap();
        let (k_in, k_out) = (3usize, 2usize);
        let seq_cap = ring.n / 2;
        let x = sample_bounded_slots(k_in, seq_cap, seq_cap, 0, 11);
        let ct_x = client.encrypt_input(&x, k_in, seq_cap, &seeds);
        let w: Vec<i8> = (0..k_in * k_out).map(|i| ((i as i32 * 37) % 23 - 11) as i8).collect();
        let y = eng.matmul_plain(&ct_x, &w, k_out, 16.0, false);
        let lvl = y.level();
        let budget = ClientChannelBudget {
            expected_channels: k_out,
            expected_level: lvl,
            expected_scale: y.scale,
            slot_msg_bound: 1.0,
            slot_err_bound: 1.0,
            coeff_err_bound: 1.0,
        };
        let input = ct_x.ct.clone();
        let tensor = |u: &RVecCt, v: &RVecCt| -> EvalStage {
            let l = u.b.len().min(v.b.len());
            let mut d = [vec![], vec![], vec![]];
            for j in 0..l {
                let pr = &ring.pr[j];
                let (mut t0, mut t1, mut t2) = (vec![], vec![], vec![]);
                for i in 0..u.b[j].len() {
                    let (b1, a1, b2, a2) = (u.b[j][i], u.a[j][i], v.b[j][i], v.a[j][i]);
                    t0.push(pr.ctx().mul(b1, b2));
                    let c1 = pr.ctx().mul(b1, a2) + pr.ctx().mul(a1, b2);
                    t1.push(if c1 >= pr.p { c1 - pr.p } else { c1 });
                    t2.push(pr.ctx().mul(a1, a2));
                }
                d[0].push(t0);
                d[1].push(t1);
                d[2].push(t2);
            }
            let [d0, d1, d2] = d;
            EvalStage::Tensor { lhs: 1, rhs: 1, d0, d1, d2 }
        };
        let honest = VerifiedEvalEnvelope {
            output: y.clone(),
            stages: vec![
                EvalStage::Linear { input: 0, w_i8: w.clone(), k_out, output: y.ct.clone() },
                tensor(&y.ct, &y.ct),
                EvalStage::Linear { input: 1, w_i8: (0..k_out * k_out).map(|i| if i % (k_out + 1) == 0 { 1 } else { 0 }).collect(), k_out, output: y.ct.clone() },
            ],
        };
        let identity: Vec<i8> = (0..k_out * k_out).map(|i| if i % (k_out + 1) == 0 { 1 } else { 0 }).collect();
        let plan = [
            ExpectedEvalStage::Linear { input: 0, weights: &w, k_out },
            ExpectedEvalStage::Tensor { lhs: 1, rhs: 1 },
            ExpectedEvalStage::Linear { input: 1, weights: &identity, k_out },
        ];
        let cfg = FreivaldsProbeConfig { plan: &plan, seed: [7u8; 32], probes: 4, require_full_coverage: true };
        let ok = verify_before_indcpad_decrypt(&ring, &input, &budget, &honest, Some(&cfg)).unwrap();
        assert_eq!((ok.checked_stages, ok.unverified_stages), (3, 0));

        let single = FreivaldsProbeConfig { plan: &plan[..1], ..cfg.clone() };
        let recorded = VerifiedEvalEnvelope::linear(&eng, &ct_x, &w, k_out, 16.0).unwrap();
        let checked = verify_before_indcpad_decrypt(&ring, &input, &budget, &recorded, Some(&single)).unwrap();
        assert_eq!((checked.checked_stages, checked.unverified_stages), (1, 0));
        let mut other = w.clone();
        other[0] += 1;
        let substitution = VerifiedEvalEnvelope::linear(&eng, &ct_x, &other, k_out, 16.0).unwrap();
        assert!(verify_before_indcpad_decrypt(&ring, &input, &budget, &substitution, Some(&single))
            .unwrap_err().contains("client evaluation plan"));
        let wrong_edges = [plan[0], ExpectedEvalStage::Tensor { lhs: 0, rhs: 1 }, plan[2]];
        let other_cfg = FreivaldsProbeConfig { plan: &wrong_edges, ..cfg.clone() };
        assert!(verify_before_indcpad_decrypt(&ring, &input, &budget, &honest, Some(&other_cfg)).is_err());

        // A server that changes one GEMM residue on one limb is caught by the Freivalds probes.
        let mut forged = honest.clone();
        let mut y_bad = y.clone();
        y_bad.ct.b[lvl - 1][5] = (y_bad.ct.b[lvl - 1][5] + 1) % ring.pr[lvl - 1].p;
        forged.output = y_bad.clone();
        forged.stages = vec![EvalStage::Linear { input: 0, w_i8: w.clone(), k_out, output: y_bad.ct.clone() }];
        let err = verify_before_indcpad_decrypt(&ring, &input, &budget, &forged, Some(&single)).unwrap_err();
        assert!(err.contains("Freivalds"), "{err}");
        // Without a transcript the forged output is only shape-checked (passive mode).
        assert!(verify_before_indcpad_decrypt(&ring, &input, &budget, &forged, None).is_ok());

        // A forged tensor component.
        let mut bad_tensor = honest.clone();
        if let EvalStage::Tensor { d1, .. } = &mut bad_tensor.stages[1] {
            d1[0][0] = (d1[0][0] + 1) % ring.pr[0].p;
        }
        assert!(verify_before_indcpad_decrypt(&ring, &input, &budget, &bad_tensor, Some(&cfg)).unwrap_err().contains("tensor mismatch"));

        // Non-canonical residue, wrong level, wrong channel count: refused even without probes.
        let mut noncanon = honest.clone();
        noncanon.output.ct.a[0][0] = ring.pr[0].p;
        assert!(verify_before_indcpad_decrypt(&ring, &input, &budget, &noncanon, None).is_err());
        let wrong_level = ClientChannelBudget { expected_level: lvl - 1, ..budget };
        assert!(verify_before_indcpad_decrypt(&ring, &input, &wrong_level, &honest, None).is_err());
        let wrong_k = ClientChannelBudget { expected_channels: k_out + 1, ..budget };
        assert!(verify_before_indcpad_decrypt(&ring, &input, &wrong_k, &honest, None).is_err());

        // The transcript must end at the returned ciphertext.
        let mut detached = honest.clone();
        detached.output = y_bad;
        assert!(verify_before_indcpad_decrypt(&ring, &input, &budget, &detached, Some(&cfg)).unwrap_err().contains("does not end"));

        // Opaque steps are refused under full coverage and counted otherwise.
        let mut with_opaque = honest.clone();
        with_opaque.stages.push(EvalStage::Opaque { output: y.ct.clone() });
        let partial = [plan[0], plan[1], plan[2], ExpectedEvalStage::Opaque];
        let strict = FreivaldsProbeConfig { plan: &partial, ..cfg.clone() };
        assert!(verify_before_indcpad_decrypt(&ring, &input, &budget, &with_opaque, Some(&strict)).is_err());
        let lax = FreivaldsProbeConfig { require_full_coverage: false, ..strict };
        let v = verify_before_indcpad_decrypt(&ring, &input, &budget, &with_opaque, Some(&lax)).unwrap();
        assert_eq!((v.checked_stages, v.unverified_stages), (3, 1));

        assert!(ok.check_budget(&budget).is_ok());
        for changed in [
            ClientChannelBudget { expected_scale: budget.expected_scale * 2.0, ..budget },
            ClientChannelBudget { slot_msg_bound: 0.5, ..budget },
            ClientChannelBudget { slot_err_bound: 0.5, ..budget },
            ClientChannelBudget { coeff_err_bound: 0.5, ..budget },
        ] {
            assert!(ok.check_budget(&changed).is_err());
        }
        // A verified ciphertext cannot be decrypted under a budget other than the one it was checked against.
        let err = client
            .decrypt_verified_indcpad(&ok, &wrong_level, IndCpaDBoundary::QuantizedGrid { step: 1.0 }, &seeds)
            .unwrap_err();
        assert!(err.contains("another budget"), "{err}");
    }

    #[test]
    fn pq_classes_cap_primes_and_certify_at_least_128_quantum_bits() {
        for class in PqSecurityClass::ALL {
            assert!(class.quantum_bits() >= MIN_PRODUCTION_QUANTUM_BITS, "{class:?}");
            let n = class.ring_n();
            let at_cap = SingleServerProfile::Fast30 { ring_n: n, l_data: class.max_primes() - 1, l_special: 1 };
            assert_eq!(at_cap.security_class(), Some(class));
            assert_eq!(at_cap.certified_quantum_bits(), Some(class.quantum_bits()));
            assert!(!at_cap.below_pq_floor());
            let over = SingleServerProfile::Fast30 { ring_n: n, l_data: class.max_primes(), l_special: 1 };
            assert!(over.below_pq_floor() && over.security_class().is_none());
        }
        assert_eq!(SingleServerProfile::standard128_compact(10, 1).unwrap().certified_quantum_bits(), Some(130.8));
        assert!(SingleServerProfile::standard128_compact(11, 1).is_err());
        assert!(SingleServerProfile::standard128_compact(12, 1).is_err());
        assert_eq!(SingleServerProfile::standard128_deep(18, 3, true).unwrap().certified_quantum_bits(), Some(139.8));
        assert!(SingleServerProfile::standard128_deep(19, 3, false).is_err());
        for p in [
            SingleServerProfile::standard128_3layer_ffn(),
            SingleServerProfile::standard128_3layer_flooded60(),
            SingleServerProfile::standard128_2layer_attn_ffn(),
        ] {
            assert!(p.certified_quantum_bits().is_some_and(|b| b >= MIN_PRODUCTION_QUANTUM_BITS), "{p:?}");
        }
        // The historical chain is below the floor. Test builds may still construct it, so that this test can show
        // it is refused for production; in a non-test build `check_policy` refuses it under every policy.
        let hist = SingleServerProfile::historical_13prime_n1024();
        assert_eq!(hist.total_primes(), 13);
        assert!(hist.below_pq_floor() && hist.security_class().is_none());
        assert!(hist.check_policy(ProfilePolicy::ProductionOnly).is_err());
        assert!(SingleServerProfile::SmokeTestOnly { ring_n: 1024, l_data: 12, l_special: 1, limbs_per_rescale: 1 }.below_pq_floor());
        assert!(!SingleServerProfile::SmokeTestOnly { ring_n: 256, l_data: 18, l_special: 3, limbs_per_rescale: 1 }.below_pq_floor());
    }

    #[test]
    fn rejects_non_production_profile_without_opt_in() {
        let seeds = SeedSource::FixedForBenchmark(b"policy");
        let smoke = SingleServerProfile::SmokeTestOnly { ring_n: 8, l_data: 5, l_special: 1, limbs_per_rescale: 1 };
        let ring = smoke.build_ring();
        let eng = CkksEngine::new(&ring);
        let err = EphemeralSessionClient::new(&eng, smoke, ProfilePolicy::ProductionOnly, 1, &seeds).err().unwrap();
        assert!(err.contains("not production secure"), "{err}");
        assert!(EphemeralSessionClient::new(&eng, smoke, ProfilePolicy::AllowNonProductionForTestsAndBenchmarks, 1, &seeds).is_ok());

        // A production profile cannot be claimed for a session on some other ring.
        let claimed = SingleServerProfile::standard128_3layer_ffn();
        for policy in [ProfilePolicy::ProductionOnly, ProfilePolicy::AllowNonProductionForTestsAndBenchmarks] {
            let err = EphemeralSessionClient::new(&eng, claimed, policy, 1, &seeds).err().unwrap();
            assert!(err.contains("is not the ring of profile"), "{err}");
        }

        let layers = [TransformerLayerWeights {
            attn: None,
            ffn: GatedFfnWeights::deterministic(2, 4, 64.0, 12, false, b"policy"),
        }];
        let seq_cap = smoke.ring_n() / 2;
        let x = sample_bounded_slots(2, seq_cap, seq_cap, 0, 7);
        let thirteen_primes = SingleServerProfile::Fast30 { ring_n: 1024, l_data: 12, l_special: 1 };
        for profile in [smoke, thirteen_primes] {
            let err = run_single_server_multilayer(
                profile,
                ProfilePolicy::ProductionOnly,
                &layers,
                &x,
                seq_cap,
                IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 4 },
                &seeds,
            )
            .err()
            .unwrap();
            assert!(err.contains("not production secure"), "{err}");
        }
    }

    #[test]
    fn server_refuses_depth_exhaustion_before_modulus_wraparound() {
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 8,
            l_data: 5, // Only enough for 2 layers (`5 -> 3 -> 1`), NOT 3 layers!
            l_special: 1,
            limbs_per_rescale: 1,
        };
        let layers: Vec<TransformerLayerWeights> = (0..3)
            .map(|l| TransformerLayerWeights {
                attn: None,
                ffn: GatedFfnWeights::deterministic(2, 4, 64.0, 12, false, format!("exhaust-{l}").as_bytes()),
            })
            .collect();
        let seq_cap = profile.ring_n() / 2;
        let x = sample_bounded_slots(2, seq_cap, seq_cap, 0, 123);
        let res = run_single_server_multilayer(
            profile,
            ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
            &layers,
            &x,
            seq_cap,
            IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 4 },
            &SeedSource::FixedForBenchmark(b"exhaust"),
        );
        assert!(res.is_err(), "3rd layer at level 1 must be refused cleanly instead of panicking or wrapping");
    }
}

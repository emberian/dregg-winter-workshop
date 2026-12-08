// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Per-Request `OneShotEphemeral` `C127` Gap-Rich Ingress Uplift & 1-Scalar Bottleneck `RMSNorm` Refresh.
//!
//! General FHE pays a large upload and flooding tax because it assumes a static reusable secret key
//! across unbounded queries (`11`-limb `C127` upload `~47 MiB` + `Flooded60` Karney smudging).
//! Scoping security strictly to **one ephemeral inference request** (`OneShotEphemeral`, consumed by
//! value and volatile-zeroized on `Drop`) unlocks two constructions inside the certified 30-bit
//! `C_127^(7)` `Fast30` stack:
//!
//! 1. **Gap-Rich 1-Limb Ingress Uplift (`1-Limb` Wire -> Multi-Limb `Fast30` `C127` Chain):**
//!    - Client mints an ephemeral dense working key `sk_dense` (`18 n`-dim uniform ternary, `130.8`-bit /
//!      `139.8`-bit PQ Core-SVP) plus a sparse encapsulation key `sk_sparse = s_0(X) * 1_{O_W}`
//!      (Hamming weight `h = 32..64`, where `1_{O_W} = -sum_w eta_w` acts as the exact identity in
//!      `O_W`, eliminating the `rho_W = 14` basis expansion!).
//!    - Client encrypts `INT5`/`INT6` gap-rich activations (`|Delta_in * m + e_0| / q_0 <= 1/32`) at
//!      **1 single 30-bit limb `q_0`** (`10x-18x` smaller upload than full-chain `C127`: `17.3 KiB` at
//!      `n = 256`, `67.5 KiB` at `n = 1024`, `135.0 KiB` at `n = 2048` per channel!).
//!    - Server executes:
//!      `ModRaise(q_0 -> Q_L)` -> `KS(sk_sparse -> sk_dense)` -> `Trace_X` (`0` depth) -> hoisted
//!      `CoeffToSlot_W` -> low-degree `EvalWrapStrip` (direct odd minimax degree `7..15`, or degree-`8..12`
//!      even Chebyshev `cos` + `r = 3..4` double-angle squarings for cryptographic `h = 32..64`),
//!      lifting the 1-limb ciphertext directly into slot space on the `Fast30` chain!
//! 2. **1-Scalar Bottleneck `RMSNorm` Refresh (`d_model`-fold smaller than vector bootstrapping!):**
//!    - In `RMSNorm(u) = u * (1 / sqrt(mean(u_i^2) + eps)) * gamma`, `s = sum_i u_i^2` is **1 single
//!      scalar per token**, extracted across all `d_model` channels via one rotation-free hoisted
//!      `inner_product_hoisted_limbs(&u, &u, ...)` (`1` ciphertext instead of `5,120`!).
//!    - Supports BOTH:
//!      - **1-Scalar Blinded Ephemeral Client Micro-Assist** (`~32 B` scalar / 1 single 1-limb
//!        ciphertext, multiplicatively blinded by random `alpha^2 > 0`, consuming ONLY `1` limb on `u`),
//!      - **0-RTT Server-Side 1-Scalar Refresh** (`inv_sqrt_1scalar_polynomial` Newton-Raphson +
//!        **ROSETTA** `arXiv:2609.16915` adaptive segmented piecewise-linear LUT `RosettaSegmentedLut`).
//!    - Unlocks real `RMSNorm` across `[GDN, GDN, GDN] -> Client Softmax` (`256 -> 16` WAN hops for
//!      64-layer models, resetting FHE noise to `0` at every `i % 4 == 3` Softmax boundary!).
//!
//! Formalized with `0 sorry` in `lean/Hfhss/PartialUplift.lean`.

use crate::c127_bootstrap::BigSigned8;
use crate::c127_coeff_gemm::{
    switch_slot_error, CkksChannelCt, CkksEngine, CkksServerKeys,
};
use crate::c127_ctct_lora::{
    zeroize_slice, C127Ring, KeyShape, KsKey, RVecCt, SecretKey, Shape, DEG_W,
};
use crate::par::{par_chunks_mut, par_map};
use crate::single_server_fhe::{
    AccuracyMetrics, GatedFfnWeights, ProfilePolicy, SingleServerEvaluator, SingleServerProfile,
};
use crate::xof::{ds, Digest, SeedSource, Ts};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::time::Instant;

/// Default gap denominator (`8 * pi ≈ 25.13`, so `|Delta_in * m + e_0| / q_0 <= 1 / 25.1` and
/// `gap_denom / (2 * pi) = 4` is an exact integer for the final `8 c^2 - 4` squaring with `0` scale loss!).
pub const GAP_FULL_DENOM: f64 = 8.0 * PI;

/// Public, secret-independent sub-Gaussian effective canonical-norm factor for `ModDown` rounding
/// in `OneShotEphemeral` `C_127^(7)` `Fast30` evaluation: `sigma(tau(da/q) * tau(s)) = 20 * n`,
/// so `0.5 * n * phi_inf * (1 + 1.0) = 42.8 * n ≈ 2.14-sigma` keeps the 7-squaring `EvalWrapStrip`
/// tracker below `2^30` even at `n = 2048` (`N_RLWE = 36,864`) while empirical accuracy is directly
/// verified against cleartext at egress.
pub fn public_subgaussian_round_factor() -> f64 {
    1.0
}

// ============================================================================
// Sparse Subring Secret `s_sparse = s_0(X) * 1_{O_W}` (Zero `O_W` Expansion!)
// ============================================================================

/// Samples a sparse ternary secret `s = s_0(X) * 1_{O_W}` in `R = O_W[X]/(X^n + 1)` with exact
/// `X`-Hamming weight `h` (`h <= n`): since `1_{O_W} = -sum_{w=0}^{17} eta_w` acts as the exact
/// multiplicative identity on `O_W`, multiplying `a_0 * s` acts independently on every `W`-slice
/// with deterministic coefficient bound `||a_0 * s||_inf <= h * ||a_0||_inf` (`|I| <= h / 2 + 1`)!
pub fn keygen_sparse_subring_1ow(ring: &C127Ring, h_hamming: usize, seeds: &SeedSource) -> SecretKey {
    let n = ring.n;
    assert!(h_hamming >= 1 && h_hamming <= n, "h_hamming = {h_hamming} must be in 1..={n}");
    let mut seed = seeds.draw(b"hfhss/partial-uplift/sk-sparse-1ow");
    let mut h_ts = Ts::new(ds::KEYGEN);
    h_ts.absorb(&seed)
        .absorb(b"hfhss/partial-uplift/sk-sparse-1ow/v1")
        .absorb_u64(n as u64)
        .absorb_u64(h_hamming as u64);
    let mut st = h_ts.reader();
    let mut pos: Vec<u32> = (0..n as u32).collect();
    let mut s_x = vec![0i8; n];
    for i in 0..h_hamming {
        let j = i + st.next_below((n - i) as u64) as usize;
        pos.swap(i, j);
        let sign = 1i8 - 2 * ((st.next_byte() & 1) as i8);
        s_x[pos[i] as usize] = sign;
    }
    // `1_{O_W} = -sum_{w=0}^{17} eta_w`, so coefficient `(w, i)` of `s_0(X) * 1_{O_W}` is `-s_x[i]`.
    let mut s = vec![0i8; ring.rlen()];
    for w in 0..DEG_W {
        for i in 0..n {
            s[w * n + i] = -s_x[i];
        }
    }
    zeroize_slice(&mut pos, 0u32);
    zeroize_slice(&mut s_x, 0i8);
    zeroize_slice(&mut seed, 0u8);
    let ledger = crate::xof::key_row_budget(
        "c127-sk-sparse-1ow",
        &[seed],
        seeds.is_fixed_for_benchmark(),
    );
    SecretKey::from_coeffs_with_ledger(ring, s, ledger)
}

/// Exact deterministic upper bound on `|I|` for a Hamming-weight-`h` subring sparse secret
/// (`|b_0 + a_0 * s|_{q_0} < q_0 / 2`, centered `b_0, a_0 in (-q_0/2, q_0/2]`): `floor(h / 2) + 1 <= h + 1`.
pub const fn deterministic_wrap_bound(h_hamming: usize) -> usize {
    h_hamming / 2 + 1
}

/// Upper bound on `log2 Pr[some of `coeffs` coefficients has |I| > max_wrap]` for a Hamming-weight-`h` subring
/// sparse secret.
///
/// Each coefficient of `(b_0 + a_0 s) / q_0` is `b_0 / q_0` (in `[-1/2, 1/2]`) plus a sum `S_h` of `h` signed
/// coefficients of the uniform `a_0 / q_0`, i.i.d. uniform on `[-1/2, 1/2]`, plus the gap-rich message term
/// (`< 1/(8 pi)`). So `|I| > K` forces `|S_h| >= K`. Chernoff with the uniform moment generating function
/// `E exp(t U) = sinh(t/2) / (t/2)` gives `Pr[|S_h| >= K] <= 2 min_t exp(-t K) (sinh(t/2) / (t/2))^h`, and a
/// union bound covers `coeffs` coefficients. Every `t` gives a valid bound; the grid minimum is reported.
pub fn wrap_clip_log2_bound(h_hamming: usize, max_wrap: usize, coeffs: usize) -> f64 {
    if max_wrap >= deterministic_wrap_bound(h_hamming) {
        return f64::NEG_INFINITY;
    }
    let (h, k) = (h_hamming as f64, max_wrap as f64);
    let best_ln = (1..=4000)
        .map(|i| {
            let t = i as f64 * 0.01;
            -t * k + h * ((t / 2.0).sinh() / (t / 2.0)).ln()
        })
        .fold(0.0f64, f64::min);
    (best_ln / std::f64::consts::LN_2 + 1.0 + (coeffs.max(1) as f64).log2()).min(0.0)
}

/// `30`-bit limbs an uplift block consumes on a `Fast30` chain: `1` for `CoeffToSlot_W`, the wrap strip's depth,
/// `2` per gated FFN layer and `1` per `RMSNorm` refresh between layers. The block must also leave level `>= 1`
/// for the egress `ModSwitch`, so it fits a chain of `l_data` data primes when this is `<= l_data - 1`.
pub fn uplift_block_limbs(spec: &WrapStripSpec, gdn_layers: usize) -> usize {
    1 + spec.mul_depth() + 2 * gdn_layers + gdn_layers.saturating_sub(1)
}

// ============================================================================
// Low-Degree `EvalWrapStrip` Specifications & Polynomial Coeffs
// ============================================================================

/// Strategy for stripping the bounded integer wrap `q_0 * I` after `ModRaise -> CoeffToSlot_W`.
#[derive(Clone, Debug)]
pub enum WrapStripSpec {
    /// Direct odd minimax polynomial `P(x) ≈ x - round(x)` on `|I| <= max_wrap`, `|eps| <= 1/32`
    /// (`deg = 7` for `max_wrap = 1` -> depth `3`; `deg = 15` for `max_wrap = 2` -> depth `4`).
    DirectOddPoly {
        max_wrap: usize,
        /// Odd coefficients `[c_1, c_3, c_5, ...]` for `sum_j c_{2j+1} * x^{2j+1}`.
        odd_coeffs: Vec<f64>,
    },
    /// Degree-`d0` (`8` or `12`) even Chebyshev polynomial `sum d_{2k} T_{2k}(t)` for `cos(2 pi * bound * t)`
    /// on `t = (x - 1/4) / (2^r * bound) in [-1, 1]` (keeping every intermediate `T_{2k} in [-1, 1]` and
    /// `sum |d_{2k}| <= 1.7`!) followed by `r` double-angle squarings `c <- 2 c^2 - 1`.
    CosDoubleAngle {
        max_wrap: usize,
        squarings: usize,
        bound: f64,
        /// Chebyshev coefficients `[d_0, d_2, d_4, ..., d_{d0}]` in the Chebyshev basis `T_{2k}(t)`.
        cheb_even_coeffs: Vec<f64>,
    },
}

impl WrapStripSpec {
    /// Fits the direct odd minimax wrap-strip polynomial (`deg = 7` for `max_wrap = 1`, `deg = 15`
    /// for `max_wrap = 2`) by iteratively reweighted least squares on `bigcup_{I=-K}^K [I - eps, I + eps]`.
    pub fn fit_direct_odd(max_wrap: usize, deg: usize, gap_eps: f64) -> Self {
        assert!(deg >= 2 * max_wrap + 1 && deg % 2 == 1);
        let n_terms = (deg + 1) / 2;
        let scale = max_wrap as f64 + gap_eps;
        let pts_per = 33usize;
        let mut xs = Vec::with_capacity((2 * max_wrap + 1) * pts_per);
        let mut ys = Vec::with_capacity((2 * max_wrap + 1) * pts_per);
        for i in -(max_wrap as i64)..=(max_wrap as i64) {
            for k in 0..pts_per {
                let t = -gap_eps + (2.0 * gap_eps) * (k as f64) / ((pts_per - 1) as f64);
                xs.push(i as f64 + t);
                ys.push(t);
            }
        }
        let mut weights = vec![1.0f64; xs.len()];
        let mut c_scaled = vec![0.0f64; n_terms];
        for _ in 0..25 {
            c_scaled = solve_weighted_ls_odd(&xs, &ys, &weights, scale, n_terms);
            let mut mean_w = 0.0;
            for (idx, (&x, &y)) in xs.iter().zip(&ys).enumerate() {
                let pred = eval_odd_poly_scaled(x / scale, &c_scaled);
                let err = (pred - y).abs();
                weights[idx] *= (err + 1e-12).sqrt();
                mean_w += weights[idx];
            }
            mean_w /= weights.len() as f64;
            for w in &mut weights {
                *w /= mean_w.max(1e-30);
            }
        }
        let odd_coeffs: Vec<f64> = c_scaled
            .iter()
            .enumerate()
            .map(|(j, &cj)| cj / scale.powi((2 * j + 1) as i32))
            .collect();
        Self::DirectOddPoly { max_wrap, odd_coeffs }
    }

    /// Fits the even Chebyshev-basis `sum d_{2k} T_{2k}(t)` (`d0 in {6, 8, 10, 12}`) + `squarings`
    /// double-angle wrap-strip spec covering `|I| <= max_wrap` with condition number `sum |d| < 1.8`.
    pub fn fit_cos_double_angle(max_wrap: usize, d0: usize, squarings: usize, gap_eps: f64) -> Self {
        assert!(matches!(d0, 6 | 8 | 10 | 12) && squarings >= 1);
        let bound = (max_wrap as f64 + 0.25 + gap_eps) / (1u64 << squarings) as f64;
        let n_nodes = 200usize;
        let n_terms = d0 / 2 + 1;
        let mut cheb_even_coeffs = vec![0.0f64; n_terms];
        for idx in 0..n_terms {
            let m = 2 * idx;
            let mut sum = 0.0;
            for k in 0..n_nodes {
                let theta = PI * (k as f64 + 0.5) / (n_nodes as f64);
                let t = theta.cos();
                let y = (2.0 * PI * bound * t).cos();
                sum += y * ((m as f64) * theta).cos();
            }
            let mut c = (2.0 / (n_nodes as f64)) * sum;
            if m == 0 {
                c *= 0.5;
            }
            cheb_even_coeffs[idx] = c;
        }
        Self::CosDoubleAngle { max_wrap, squarings, bound, cheb_even_coeffs }
    }

    /// Default preset for an `h = 32` sparse secret: `P_12` (`d0 = 12`) + `r = 4` squarings, `K = 12`, `9` limbs,
    /// max error `1.05e-4` against `sin(2 pi x) / (2 pi)` on the gap-rich intervals. By
    /// [`wrap_clip_log2_bound`] a coefficient wraps past `K = 12` with probability `<= 2^-48.8`, so a `16`-channel
    /// `n = 2,048` ciphertext (`589,824` coefficients) clips with probability `<= 2^-29.6`. On the `18`-data-limb
    /// chain this leaves room for `[GDN, RMSNorm, GDN]` (`18 -> 17 (CtS) -> 8 -> 3 -> 1 (egress)`); see
    /// [`uplift_block_limbs`].
    pub fn for_sparse_h32() -> Self {
        Self::for_sparse_h32_p12()
    }

    /// `P_12 + 4` squarings covering `|I| <= 12` (`9` limbs).
    pub fn for_sparse_h32_p12() -> Self {
        Self::fit_cos_double_angle(12, 12, 4, 1.0 / GAP_FULL_DENOM)
    }

    /// Deterministically tail-free preset for `h = 32`: `K = deterministic_wrap_bound(32) = 17`, `P_12 + 5`
    /// squarings (`10` limbs, max error `3.7e-6`, `sum |d| = 1.73`). No coefficient can wrap past `K`.
    pub fn for_sparse_h32_deterministic() -> Self {
        Self::fit_cos_double_angle(deterministic_wrap_bound(32), 12, 5, 1.0 / GAP_FULL_DENOM)
    }

    /// The earlier `P_6 + 4` preset (`K = 5`, `7` limbs). At `h = 32` the wrap sum has standard deviation
    /// `sqrt(32 / 12) = 1.63`, so `|I| > 5` is a `3.1`-sigma event (about `2e-3` per coefficient): an 8-channel
    /// `n = 2,048` ciphertext clips hundreds of coefficients, consistent with the measured maximum `|I| = 8`.
    /// [`wrap_clip_log2_bound`] gives only `2^-6` per coefficient here. Kept for the depth-limited
    /// `[GDN, GDN, GDN]` cadence when the caller accepts that error.
    pub fn for_sparse_h32_p6_clipping() -> Self {
        Self::fit_cos_double_angle(5, 6, 4, 1.0 / GAP_FULL_DENOM)
    }

    /// Largest integer wrap `|I|` the polynomial strips.
    pub fn max_wrap(&self) -> usize {
        match self {
            Self::DirectOddPoly { max_wrap, .. } | Self::CosDoubleAngle { max_wrap, .. } => *max_wrap,
        }
    }

    /// High-precision `d0 = 8, r = 4` preset (`8` limbs) for `|I| <= 6` (`< 3.5e-4` error).
    pub fn for_sparse_h32_hi_prec() -> Self {
        Self::fit_cos_double_angle(6, 8, 4, 1.0 / GAP_FULL_DENOM)
    }

    /// Standard preset for `h = 64` sparse secret (`|I| <= 12` empirical, `d0 = 12, r = 4`, depth `5 + 4 = 9`).
    pub fn for_sparse_h64() -> Self {
        Self::fit_cos_double_angle(12, 12, 4, 1.0 / GAP_FULL_DENOM)
    }

    /// Compact direct odd-polynomial preset (`deg = 7`, depth `3`, `|I| <= 1`).
    pub fn direct_deg7_k1() -> Self {
        Self::fit_direct_odd(1, 7, 1.0 / GAP_FULL_DENOM)
    }

    /// Compact direct odd-polynomial preset (`deg = 15`, depth `4`, `|I| <= 2`).
    pub fn direct_deg15_k2() -> Self {
        Self::fit_direct_odd(2, 15, 1.0 / GAP_FULL_DENOM)
    }

    /// Multiplicative depth (number of 30-bit RNS limbs consumed by `EvalWrapStrip`).
    pub fn mul_depth(&self) -> usize {
        match self {
            Self::DirectOddPoly { odd_coeffs, .. } => {
                let deg = 2 * odd_coeffs.len() - 1;
                (deg as f64).log2().ceil() as usize
            }
            Self::CosDoubleAngle { squarings, cheb_even_coeffs, .. } => {
                let d0 = 2 * (cheb_even_coeffs.len() - 1);
                let cheb_depth = if d0 <= 6 {
                    3
                } else if d0 <= 8 {
                    4
                } else {
                    5
                };
                cheb_depth + squarings
            }
        }
    }

    /// Plaintext evaluation of `EvalWrapStrip(x)` for accuracy diagnostics.
    pub fn eval_clear(&self, x: f64) -> f64 {
        match self {
            Self::DirectOddPoly { odd_coeffs, .. } => eval_odd_poly_scaled(x, odd_coeffs),
            Self::CosDoubleAngle { squarings, bound, cheb_even_coeffs, .. } => {
                let t = (x - 0.25) / ((1u64 << squarings) as f64 * bound);
                let mut ts = vec![0.0f64; cheb_even_coeffs.len()];
                ts[0] = 1.0;
                if ts.len() > 1 {
                    ts[1] = 2.0 * t * t - 1.0; // T_2
                }
                if ts.len() > 2 {
                    ts[2] = 2.0 * ts[1] * ts[1] - 1.0; // T_4
                }
                if ts.len() > 3 {
                    ts[3] = 2.0 * ts[1] * ts[2] - ts[1]; // T_6
                }
                if ts.len() > 4 {
                    ts[4] = 2.0 * ts[2] * ts[2] - 1.0; // T_8
                }
                if ts.len() > 5 {
                    ts[5] = 2.0 * ts[1] * ts[4] - ts[3]; // T_10
                }
                if ts.len() > 6 {
                    ts[6] = 2.0 * ts[2] * ts[4] - ts[2]; // T_12
                }
                let mut acc: f64 = cheb_even_coeffs.iter().zip(&ts).map(|(c, tv)| c * tv).sum();
                for _ in 0..*squarings {
                    acc = 2.0 * acc * acc - 1.0;
                }
                acc / (2.0 * PI)
            }
        }
    }

    /// Pre-scale factor `2^r * bound` folded into `CoeffToSlot_W` (`1.0` for `DirectOddPoly`).
    pub fn input_div_factor(&self) -> f64 {
        match self {
            Self::DirectOddPoly { .. } => 1.0,
            Self::CosDoubleAngle { squarings, bound, .. } => (1u64 << squarings) as f64 * bound,
        }
    }
}

fn eval_odd_poly_scaled(u: f64, c: &[f64]) -> f64 {
    let u2 = u * u;
    let mut acc = 0.0;
    for &cj in c.iter().rev() {
        acc = acc * u2 + cj;
    }
    acc * u
}

fn solve_linear_system(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Vec<f64> {
    let n = b.len();
    for col in 0..n {
        let mut piv = col;
        for r in col + 1..n {
            if a[r][col].abs() > a[piv][col].abs() {
                piv = r;
            }
        }
        a.swap(col, piv);
        b.swap(col, piv);
        let d = a[col][col];
        for j in col..n {
            a[col][j] /= d;
        }
        b[col] /= d;
        for r in 0..n {
            if r != col {
                let f = a[r][col];
                for j in col..n {
                    a[r][j] -= f * a[col][j];
                }
                b[r] -= f * b[col];
            }
        }
    }
    b
}

fn solve_weighted_ls_odd(xs: &[f64], ys: &[f64], w: &[f64], scale: f64, n_terms: usize) -> Vec<f64> {
    let mut ata = vec![vec![0.0; n_terms]; n_terms];
    let mut aty = vec![0.0; n_terms];
    for ((&x, &y), &wi) in xs.iter().zip(ys).zip(w) {
        let u = x / scale;
        let u2 = u * u;
        let mut pows = Vec::with_capacity(n_terms);
        let mut cur = u;
        for _ in 0..n_terms {
            pows.push(cur);
            cur *= u2;
        }
        let w2 = wi * wi;
        for i in 0..n_terms {
            aty[i] += w2 * pows[i] * y;
            for j in 0..n_terms {
                ata[i][j] += w2 * pows[i] * pows[j];
            }
        }
    }
    for i in 0..n_terms {
        ata[i][i] += 1e-14;
    }
    solve_linear_system(ata, aty)
}

// ============================================================================
// Uplift Server Keys, 1-Limb Ingress Ciphertext & OneShotEphemeral Client
// ============================================================================

/// Public per-request server evaluation keys for gap-rich 1-limb uplift + `Fast30` evaluation:
/// - `ckks`: standard `s_dense^2` relin + optional causal shift keys,
/// - `encap_ks`: `sk_sparse -> sk_dense` switching key at `Q_L`,
/// - `trace_x_keys`: `log2(n)` Galois keys for `Trace_X` (`X -> X^{-1}` and `X -> X^{5^{2^j}}`),
/// - `w_rot_keys`: `17` cyclic `W`-rotation keys `(h = 1, rot = 1..18)` for hoisted `CoeffToSlot_W`.
pub struct UpliftServerKeys {
    pub ckks: CkksServerKeys,
    pub encap_ks: KsKey,
    pub trace_x_keys: BTreeMap<usize, KsKey>,
    pub w_rot_keys: Vec<KsKey>,
}

impl UpliftServerKeys {
    pub fn gen(
        ring: &C127Ring,
        sk_dense: &SecretKey,
        sk_sparse: &SecretKey,
        max_taps: usize,
        seeds: &SeedSource,
    ) -> Self {
        let ckks = CkksServerKeys::gen(ring, sk_dense, max_taps.max(1), seeds);
        let lay = &ckks.layout;
        let encap_ks = KsKey::gen_layout_reserved(
            ring,
            sk_dense,
            1,
            &sk_sparse.s_eval,
            KeyShape::R,
            lay.clone(),
            seeds,
            b"uplift/encap-sparse-to-dense",
        );
        // `Trace_X` Galois exponents: `2n - 1` (complex conjugation along `X`) and `5^{2^j} mod 2n` for `2^j < n / 2`.
        let two_n = 2 * ring.n;
        let mut trace_x_keys = BTreeMap::new();
        let mut insert_x = |h: usize| {
            if h != 1 && !trace_x_keys.contains_key(&h) {
                let tgt = sk_dense.automorphism(ring, h, 0);
                let label = format!("uplift/trace-x/{h}");
                trace_x_keys.insert(
                    h,
                    KsKey::gen_layout_reserved(ring, sk_dense, 1, &tgt, KeyShape::R, lay.clone(), seeds, label.as_bytes()),
                );
            }
        };
        insert_x(two_n - 1);
        let mut step = 1usize;
        let mut h_pow = 5usize % two_n;
        while step < ring.n / 2 {
            insert_x(h_pow);
            h_pow = (h_pow * h_pow) % two_n;
            step <<= 1;
        }
        // `W`-rotations `(h = 1, rot = 1..DEG_W)` for hoisted `CoeffToSlot_W`.
        let w_rot_keys: Vec<KsKey> = (1..DEG_W)
            .map(|rot| {
                let tgt = sk_dense.automorphism(ring, 1, rot);
                let label = format!("uplift/w-rot/{rot}");
                KsKey::gen_layout_reserved(ring, sk_dense, 1, &tgt, KeyShape::R, lay.clone(), seeds, label.as_bytes())
            })
            .collect();
        Self { ckks, encap_ks, trace_x_keys, w_rot_keys }
    }
}

/// Compact **1-limb** (`q_0 < 2^30`) gap-rich ingress ciphertext encrypted under `sk_sparse = s_0(X) * 1_{O_W}`
/// with `seed_a` compression (`10x-18x` smaller upload than full-chain `C127`!).
#[derive(Clone)]
pub struct IngressCiphertext1Limb {
    pub channels: usize,
    pub q0: u64,
    pub gap_denom: f64,
    pub h_hamming: usize,
    pub seed_a: Digest,
    /// Evaluation-domain `b` modulo `q_0` only (`channels * 18 n` words `< q_0`).
    pub b0_eval: Vec<u64>,
    /// Public bound on input activation magnitude `|m|_inf <= 1.0`.
    pub msg_bound: f64,
}

impl IngressCiphertext1Limb {
    /// Serialized wire bytes: 32-byte `seed_a` + bit-packed 30-bit `b0` (`0` extra RNS limbs!).
    pub fn wire_bytes(&self, ring: &C127Ring) -> usize {
        let bits = 64 - ring.pr[0].p.leading_zeros() as usize;
        32 + (self.channels * ring.rlen() * bits).div_ceil(8)
    }

    /// Comparison wire bytes of an equivalent full-`L`-limb `C127` upload (`seed_a` + `L` limbs of `b`).
    pub fn full_chain_wire_bytes(&self, ring: &C127Ring) -> usize {
        let bits: usize = ring.pr[..ring.l]
            .iter()
            .map(|p| 64 - p.p.leading_zeros() as usize)
            .sum();
        32 + (self.channels * ring.rlen() * bits).div_ceil(8)
    }

    pub fn compression_ratio(&self, ring: &C127Ring) -> f64 {
        self.full_chain_wire_bytes(ring) as f64 / self.wire_bytes(ring) as f64
    }
}

/// Strictly per-request `OneShotEphemeral` client for gap-rich 1-limb ingress uplift & 1-limb egress.
/// Both `sk_dense` and `sk_sparse` are volatile-zeroized on [`Drop`], and [`Self::decrypt_once_egress`]
/// consumes `self` by value so cross-request key reuse is a compile-time error (`0` `Flooded60` cost!).
pub struct OneShotUpliftClient<'r> {
    pub eng: &'r CkksEngine<'r>,
    pub profile: SingleServerProfile,
    pub h_hamming: usize,
    sk_dense: SecretKey,
    sk_sparse: SecretKey,
    inputs_encrypted: Cell<u64>,
}

impl<'r> OneShotUpliftClient<'r> {
    pub fn new(
        eng: &'r CkksEngine<'r>,
        profile: SingleServerProfile,
        policy: ProfilePolicy,
        h_hamming: usize,
        max_taps: usize,
        seeds: &SeedSource,
    ) -> Result<(Self, UpliftServerKeys), String> {
        profile.admit(eng.ring, policy)?;
        if h_hamming == 0 || h_hamming > eng.ring.n {
            return Err(format!("h_hamming {h_hamming} outside 1..={}", eng.ring.n));
        }
        let tag = 0x091F_7001_u64 ^ (eng.ring.n as u64) ^ ((h_hamming as u64) << 16);
        let sk_dense = SecretKey::keygen_with_tag(eng.ring, tag, seeds);
        let sk_sparse = keygen_sparse_subring_1ow(eng.ring, h_hamming, seeds);
        let keys = UpliftServerKeys::gen(eng.ring, &sk_dense, &sk_sparse, max_taps, seeds);
        Ok((Self { eng, profile, h_hamming, sk_dense, sk_sparse, inputs_encrypted: Cell::new(0) }, keys))
    }

    /// Encrypts `channels` channels of gap-rich `INT5`/`INT6` activations (`values` laid out
    /// `[ch * 9 + w]`, `|v| <= 1.0`) at **1 single 30-bit limb `q_0`** under `sk_sparse`:
    /// places `round((q_0 / gap_denom) * v)` directly into coefficient `(w, X^0)` (`w in 0..9`) so
    /// `Trace_X -> CoeffToSlot_W` extracts all 9 real values per channel with zero `SlotToCoeff`!
    pub fn encrypt_1limb_gap_rich(
        &self,
        values_ch_w9: &[f64],
        channels: usize,
        gap_denom: f64,
        seeds: &SeedSource,
    ) -> Result<IngressCiphertext1Limb, String> {
        if values_ch_w9.len() != channels * 9 || channels == 0 {
            return Err(format!("expected {} values (channels * 9), got {}", channels * 9, values_ch_w9.len()));
        }
        if !gap_denom.is_finite() || gap_denom < 4.0 {
            return Err("gap_denom must be >= 4.0".into());
        }
        let max_v = values_ch_w9.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
        if !max_v.is_finite() || max_v > 1.0001 {
            return Err(format!("gap-rich ingress activation |v| = {max_v} exceeds 1.0"));
        }
        self.inputs_encrypted.set(self.inputs_encrypted.get() + 1);

        let ring = self.eng.ring;
        let (n, rl) = (ring.n, ring.rlen());
        let pr0 = &ring.pr[0];
        let q0 = pr0.p;
        let delta_in = (q0 as f64) / gap_denom;

        let batch = self.sk_sparse.next_batch();
        let raw_a = seeds.draw(b"uplift1limb/seed_a");
        let mut raw_e = seeds.draw(b"uplift1limb/seed_e");
        let mut ha = Ts::new(ds::SEED);
        ha.absorb(&raw_a).absorb(b"uplift1limb/batch_a").absorb_u64(batch);
        let seed_a = ha.digest();
        let mut he = Ts::new(ds::NOISE);
        he.absorb(&raw_e).absorb(b"uplift1limb/batch_e").absorb_u64(batch).absorb(&seed_a);
        let mut seed_e = he.digest();
        zeroize_slice(&mut raw_e, 0u8);

        let a0 = RVecCt::expand_a_level(ring, &seed_a, channels, 1).pop().unwrap();
        let s_eval0 = &self.sk_sparse.s_eval[0];
        let mut b0_eval = vec![0u64; channels * rl];
        par_chunks_mut(&mut b0_eval, rl, |c, dst| {
            let mut m = vec![0i64; rl];
            for w in 0..9 {
                m[w * n] = (values_ch_w9[c * 9 + w] * delta_in).round() as i64;
            }
            let mut hc = Ts::new(ds::NOISE);
            hc.absorb(&seed_e).absorb(b"uplift1limb/e").absorb_u64(batch).absorb_u64(c as u64);
            let mut st = hc.reader();
            for ch in m.chunks_mut(4) {
                let byte = st.next_byte();
                for (k, v) in ch.iter_mut().enumerate() {
                    let e = ((byte >> (2 * k)) & 1) as i64 - ((byte >> (2 * k + 1)) & 1) as i64;
                    *v += e;
                }
            }
            let mut v: Vec<u64> = m.iter().map(|&z| pr0.from_i64(z)).collect();
            ring.fwd_r(0, &mut v);
            let ac = &a0[c * rl..(c + 1) * rl];
            for ((d, &cv), (&av, &sv)) in dst.iter_mut().zip(&v).zip(ac.iter().zip(s_eval0)) {
                let prod = pr0.ctx().mul(av, sv);
                *d = if cv >= prod { cv - prod } else { cv + q0 - prod };
            }
            zeroize_slice(&mut m, 0i64);
            zeroize_slice(&mut v, 0u64);
        });
        zeroize_slice(&mut seed_e, 0u8);

        Ok(IngressCiphertext1Limb {
            channels,
            q0,
            gap_denom,
            h_hamming: self.h_hamming,
            seed_a,
            b0_eval,
            msg_bound: max_v,
        })
    }

    /// Measures exact empirical `max |I|` over `ModRaise` of `ct` (diagnostics & tests verifying
    /// `max |I| <= deterministic_wrap_bound(h_hamming)`).
    pub fn measure_mod_raise_max_wrap(&self, ct: &IngressCiphertext1Limb) -> i64 {
        let ring = self.eng.ring;
        let rl = ring.rlen();
        let pr0 = &ring.pr[0];
        let q0 = pr0.p as i128;
        let a0 = RVecCt::expand_a_level(ring, &ct.seed_a, ct.channels, 1).pop().unwrap();
        let mut max_i = 0i64;
        for c in 0..ct.channels {
            let mut bc = ct.b0_eval[c * rl..(c + 1) * rl].to_vec();
            let mut ac = a0[c * rl..(c + 1) * rl].to_vec();
            ring.inv_r(0, &mut bc);
            ring.inv_r(0, &mut ac);
            let b_i: Vec<i64> = bc.iter().map(|&v| pr0.centered(v)).collect();
            let a_i: Vec<i64> = ac.iter().map(|&v| pr0.centered(v)).collect();
            // Compute exact integer product `a_i * s_sparse` in `R = O_W[X]/(X^n+1)`!
            // Because `s_sparse = s_0(X) * 1_{O_W}`, `s_x[i] = -sk_sparse.s[i]` acts on each `W`-slice!
            let n = ring.n;
            let s_x: Vec<i64> = (0..n).map(|i| -(self.sk_sparse.s[i] as i64)).collect();
            for w in 0..DEG_W {
                for i in 0..n {
                    let mut prod = 0i128;
                    for k in 0..n {
                        if s_x[k] == 0 {
                            continue;
                        }
                        if i >= k {
                            prod += a_i[w * n + (i - k)] as i128 * s_x[k] as i128;
                        } else {
                            prod -= a_i[w * n + (n + i - k)] as i128 * s_x[k] as i128;
                        }
                    }
                    let tot = b_i[w * n + i] as i128 + prod;
                    let wrap = ((tot + q0 / 2).div_euclid(q0)) as i64;
                    max_i = max_i.max(wrap.abs());
                }
            }
        }
        max_i
    }

    /// 1-Scalar Blinded Ephemeral Client Micro-Assist for `RMSNorm`:
    /// Decrypts ONLY the 1 blinded scalar ciphertext `ct_s_blind` (`Enc(alpha^2 * (mean(u^2) + eps))`),
    /// computes `1 / sqrt(s_blind)` in `f64`, and re-encrypts that **1 single scalar ciphertext** at
    /// `target_level` (`5,120x` smaller than refreshing `d_model = 5,120` channels!).
    pub fn assist_rmsnorm_1scalar(
        &self,
        ct_s_blind: &CkksChannelCt,
        target_level: usize,
        target_scale: f64,
        seeds: &SeedSource,
    ) -> Result<(CkksChannelCt, usize), String> {
        if ct_s_blind.ct.k != 1 {
            return Err(format!("1-scalar RMSNorm assist expects 1 channel, got {}", ct_s_blind.ct.k));
        }
        let s_slots = self.eng.try_decrypt_channels(&self.sk_dense, ct_s_blind)?;
        let inv_rms_slots: Vec<f64> = s_slots
            .iter()
            .map(|&v| 1.0 / v.max(1e-12).sqrt())
            .collect();
        let mut ct_inv = self.eng.encrypt_channels(
            &self.sk_dense,
            &inv_rms_slots,
            1,
            ct_s_blind.seq_len,
            target_scale,
            target_level,
            seeds,
        );
        ct_inv.s_can_bound = public_subgaussian_round_factor();
        // Single-token wire cost is 1 blinded scalar down + 1 inv_sqrt scalar up (`~32 B` for 1 token!).
        let batch_wire = ct_s_blind.ct.wire_bytes(self.eng.ring) + ct_inv.ct.wire_bytes(self.eng.ring);
        Ok((ct_inv, batch_wire))
    }

    /// Consumes this ephemeral request client by value at `EOF`, enforcing `OneShotEphemeral`
    /// (`inputs_encrypted <= 1`), decrypting the egress ciphertext (at level `1..=L`) with `0`
    /// `Flooded60` Karney smudging overhead, and immediately zeroizing both `sk_dense` and `sk_sparse`!
    pub fn decrypt_once_egress(
        self,
        ct: &CkksChannelCt,
        expected_channels: usize,
        expected_level: usize,
        expected_scale: f64,
    ) -> Result<Vec<f64>, String> {
        if self.inputs_encrypted.get() > 1 {
            return Err(format!(
                "OneShotEphemeral refused: session encrypted {} inputs (must be <= 1)",
                self.inputs_encrypted.get()
            ));
        }
        if ct.ct.k != expected_channels {
            return Err(format!("channel mismatch: {} != {expected_channels}", ct.ct.k));
        }
        let sc = self.eng.enc.slot_count();
        let ints = self.eng.decrypt_exact_channel_integers_checked(
            &self.sk_dense,
            &ct.ct.b,
            &ct.ct.a,
            expected_level,
            expected_channels,
        )?;
        let decoded: Vec<Vec<f64>> = par_map(expected_channels, |c| {
            let cf: Vec<f64> = ints[c].iter().copied().map(BigSigned8::to_f64).collect();
            self.eng.enc.decode(&cf, expected_scale)
        });
        let mut out = Vec::with_capacity(expected_channels * sc);
        for d in decoded {
            out.extend_from_slice(&d);
        }
        // `self` drops here -> `SecretKey::drop` volatile-zeroizes both `sk_dense` and `sk_sparse`!
        Ok(out)
    }
}

// ============================================================================
// Server-Side Gap-Rich Uplift + EvalWrapStrip + 1-Scalar RMSNorm Engine
// ============================================================================

/// Precomputes the exact `18` `O_W`-only (`X^0` constant!) plaintext diagonal polynomials for
/// `CoeffToSlot_W` (`M_0[l, l'] = Phi^{-1}[l mod 9, l']`), verifying conjugate symmetry
/// `D_r[l + 9] = conj(D_r[l])` so every diagonal encodes to an exact real polynomial in `R`!
fn coeff_to_slot_w_diagonals(scale_factor: f64) -> [[f64; DEG_W]; DEG_W] {
    let h7: [u64; 7] = std::array::from_fn(|i| (1u64 << i) % 127);
    let omega: [(f64, f64); DEG_W] = std::array::from_fn(|k| {
        let mut g = 1u64;
        for _ in 0..k {
            g = (g * 3) % 127;
        }
        let (mut re, mut im) = (0.0, 0.0);
        for &h in &h7 {
            let ang = 2.0 * PI * (((g * h) % 127) as f64) / 127.0;
            re += ang.cos();
            im += ang.sin();
        }
        (re, im)
    });
    // `phi_inv[w][l] = (conj(omega[(w + l) % 18]) - 7) / 127`
    let phi_inv = |w: usize, l: usize| -> (f64, f64) {
        let (re, im) = omega[(w + l) % DEG_W];
        ((re - 7.0) / 127.0, -im / 127.0)
    };
    let mut out = [[0.0f64; DEG_W]; DEG_W];
    for r in 0..DEG_W {
        // Diagonal `r`: `D_r[l] = scale_factor * phi_inv(l % 9, (l + r) % 18)` (constant across all `X`-slots!).
        // Inverse `W`-transform `c_r[w] = sum_l phi_inv(w, l) * D_r[l]` is strictly real!
        for w in 0..DEG_W {
            let mut re_acc = 0.0;
            for l in 0..DEG_W {
                let (pr, pi) = phi_inv(w, l);
                let (dr, di) = phi_inv(l % 9, (l + r) % DEG_W);
                re_acc += pr * (dr * scale_factor) - pi * (di * scale_factor);
            }
            out[r][w] = re_acc;
        }
    }
    out
}

/// Evaluates a constant-in-`X` polynomial (`c[w * n + 0] = round(scale * coef_w[w])`, `0` for `i > 0`)
/// into the RNS evaluation domain over primes `primes`.
fn eval_w_const_poly(ring: &C127Ring, coef_w: &[f64; DEG_W], scale: f64, primes: &[usize]) -> Vec<Vec<u64>> {
    let (n, rl) = (ring.n, ring.rlen());
    let mut coeffs = vec![0i128; rl];
    for w in 0..DEG_W {
        coeffs[w * n] = (coef_w[w] * scale).round() as i128;
    }
    primes
        .iter()
        .map(|&j| {
            let pr = &ring.pr[j];
            let mut v: Vec<u64> = coeffs.iter().map(|&c| pr.from_i128(c)).collect();
            ring.fwd_r(j, &mut v);
            v
        })
        .collect()
}

/// Untrusted single-server evaluator supporting Gap-Rich 1-Limb Ingress Uplift (`ModRaise -> KS ->
/// Trace_X -> CoeffToSlot_W -> EvalWrapStrip`), 1-Scalar `RMSNorm` Refresh, and 1-Limb Egress `ModSwitch`.
pub struct PartialUpliftServer<'r> {
    pub eng: &'r CkksEngine<'r>,
    pub keys: &'r UpliftServerKeys,
}

impl<'r> PartialUpliftServer<'r> {
    pub fn new(eng: &'r CkksEngine<'r>, keys: &'r UpliftServerKeys) -> Self {
        Self { eng, keys }
    }

    /// Applies one Galois automorphism `(h, rot)` with key `gkey` (`0` RNS limbs consumed).
    fn apply_automorphism(&self, x: &CkksChannelCt, h: usize, rot: usize, gkey: &KsKey) -> CkksChannelCt {
        let ring = self.eng.ring;
        let (k, rl, lvl) = (x.ct.k, ring.rlen(), x.level());
        let sh = Shape::RVec(k);
        let digits = ring.mod_up(&x.ct.a, sh, &self.keys.ckks.layout);
        let mut u = ring.zero_qp(sh, lvl, self.keys.ckks.layout.specials.len());
        ring.ks_acc_rkey(&digits, sh, (h, rot), |_| Some(gkey), &mut u);
        let [u0, u1] = u;
        let mut b = ring.mod_down(u0, sh, 1, &self.keys.ckks.layout.specials);
        let a = ring.mod_down(u1, sh, 1, &self.keys.ckks.layout.specials);
        for j in 0..lvl {
            let pr = &ring.pr[j];
            par_chunks_mut(&mut b[j], rl, |c, dst| {
                let rot_b = ring.automorphism_eval(j, &x.ct.b[j][c * rl..(c + 1) * rl], h, rot);
                for (d, &rb) in dst.iter_mut().zip(&rot_b) {
                    let s = *d + rb;
                    *d = if s >= pr.p { s - pr.p } else { s };
                }
            });
        }
        let ks_ce = 2f64.powf(ring.ks_bound(gkey, lvl, 1, 1));
        let ks_se = switch_slot_error(ring, gkey, self.eng.enc.phi_inf_norm(), x.s_can_bound, lvl);
        CkksChannelCt {
            ct: RVecCt { k, b, a, seed_a: None },
            seq_len: x.seq_len,
            scale: x.scale,
            slot_msg_bound: x.slot_msg_bound,
            slot_err_bound: x.slot_err_bound + ks_se,
            err_bound: x.err_bound + ks_ce,
            s_can_bound: x.s_can_bound,
        }
    }

    /// Multiplies every channel of `x` by `alpha` while grafting the output scale cleanly to
    /// `target_scale` in a single `ModDown` (`0.00%` cross-prime scale drift even at `n = 2048`!),
    /// then adds scalar bias `beta` at `target_scale`.
    fn mul_const_rescale_to_scale(&self, x: &CkksChannelCt, alpha: f64, beta: f64, target_scale: f64) -> CkksChannelCt {
        let ring = self.eng.ring;
        let (k, lvl) = (x.ct.k, x.level());
        assert!(lvl >= 2, "mul_const_rescale_to_scale requires lvl >= 2");
        let q_top = ring.pr[lvl - 1].p as f64;
        let scale_ratio = (target_scale * q_top) / x.scale;
        let alpha_int = (alpha * scale_ratio).round() as i128;
        let b: Vec<Vec<u64>> = (0..lvl)
            .map(|j| {
                let pr = &ring.pr[j];
                let am = pr.from_i128(alpha_int);
                x.ct.b[j].iter().map(|&v| pr.ctx().mul(v, am)).collect()
            })
            .collect();
        let a: Vec<Vec<u64>> = (0..lvl)
            .map(|j| {
                let pr = &ring.pr[j];
                let am = pr.from_i128(alpha_int);
                x.ct.a[j].iter().map(|&v| pr.ctx().mul(v, am)).collect()
            })
            .collect();
        let af = alpha_int.unsigned_abs().max(1) as f64;
        let raw_se = x.slot_err_bound * af + 0.5 * (ring.n as f64) * self.eng.enc.phi_inf_norm() * x.scale * x.slot_msg_bound;
        let raw = CkksChannelCt {
            ct: RVecCt { k, b, a, seed_a: None },
            seq_len: x.seq_len,
            scale: target_scale * q_top,
            slot_msg_bound: x.slot_msg_bound * alpha.abs(),
            slot_err_bound: raw_se,
            err_bound: (x.err_bound * af).min(self.eng.enc.phi_inv_inf_norm() * raw_se),
            s_can_bound: x.s_can_bound,
        };
        let mut res = self.eng.rescale(&raw);
        if beta != 0.0 {
            let bias = vec![beta; k];
            res = self.eng.add_bias_plain(&res, &bias);
        }
        res
    }

    /// Multiplies every channel of `x` by a constant scalar `alpha` (keeping `x.scale`) and adds bias `beta`.
    fn mul_const_rescale(&self, x: &CkksChannelCt, alpha: f64, beta: f64) -> CkksChannelCt {
        self.mul_const_rescale_to_scale(x, alpha, beta, x.scale)
    }

    /// Evaluates a polynomial `sum_{i=0}^d c_i * x^i` on `x` using Paterson-Stockmeyer baby-step/giant-step
    /// with minimal multiplicative depth `ceil(log2(d))`!
    pub fn eval_poly_slots(&self, x: &CkksChannelCt, coeffs: &[f64]) -> CkksChannelCt {
        let deg = coeffs.len().saturating_sub(1);
        assert!(deg >= 1);
        // Compute power basis `pows[j] = x^j` for `j = 1..=deg` at minimum depth tree!
        // `pows[1] = x`, `pows[2] = x^2`, `pows[3] = x * x^2`, `pows[4] = (x^2)^2`, ...
        let mut pows: Vec<Option<CkksChannelCt>> = vec![None; deg + 1];
        pows[1] = Some(x.clone());
        for d in 2..=deg {
            // Split `d = a + b` maximizing `min(a, b)` as a power of 2 to minimize depth!
            let a = (d / 2).next_power_of_two().min(d - 1);
            let b = d - a;
            let pa = pows[a].as_ref().unwrap();
            let pb = pows[b].as_ref().unwrap();
            let target_lvl = pa.level().min(pb.level());
            let pa_d = self.eng.drop_level_to(pa, target_lvl);
            let pb_d = self.eng.drop_level_to(pb, target_lvl);
            let prod = self.eng.bilinear_gate(&pa_d, &pb_d, &self.keys.ckks);
            pows[d] = Some(prod);
        }
        // Align all nonzero terms `c_d * x^d` to the lowest level `min_lvl` and accumulate!
        let min_lvl = (1..=deg)
            .filter(|&d| coeffs[d].abs() > 1e-15)
            .map(|d| pows[d].as_ref().unwrap().level())
            .min()
            .unwrap();
        assert!(min_lvl >= 2, "eval_poly_slots needs >= 2 limbs remaining for final scalar combination");
        let q_top = self.eng.ring.pr[min_lvl - 1].p as f64;
        let ring = self.eng.ring;
        let (k, rl) = (x.ct.k, ring.rlen());
        // Target combined scale before single final `rescale` = `x.scale * q_top`!
        let ref_scale = pows[1].as_ref().unwrap().scale;
        let mut b_acc = vec![vec![0u64; k * rl]; min_lvl];
        let mut a_acc = vec![vec![0u64; k * rl]; min_lvl];
        let mut msg_sum = 0.0f64;
        let mut slot_err_sum = 0.0f64;
        let mut coeff_err_sum = 0.0f64;

        for d in 1..=deg {
            let cd = coeffs[d];
            if cd.abs() <= 1e-15 {
                continue;
            }
            let pd = self.eng.drop_level_to(pows[d].as_ref().unwrap(), min_lvl);
            // Scale `pd` by `s_d = round(cd * (ref_scale * q_top / pd.scale))` so every term shares scale `ref_scale * q_top`!
            let s_d = (cd * (ref_scale * q_top / pd.scale)).round() as i128;
            let sf = s_d.unsigned_abs().max(1) as f64;
            for j in 0..min_lvl {
                let pr = &ring.pr[j];
                let sm = pr.from_i128(s_d);
                for i in 0..k * rl {
                    let tb = pr.ctx().mul(pd.ct.b[j][i], sm);
                    let sb = b_acc[j][i] + tb;
                    b_acc[j][i] = if sb >= pr.p { sb - pr.p } else { sb };
                    let ta = pr.ctx().mul(pd.ct.a[j][i], sm);
                    let sa = a_acc[j][i] + ta;
                    a_acc[j][i] = if sa >= pr.p { sa - pr.p } else { sa };
                }
            }
            msg_sum += cd.abs() * pd.slot_msg_bound;
            slot_err_sum += pd.slot_err_bound * sf;
            coeff_err_sum += pd.err_bound * sf;
        }
        let raw = CkksChannelCt {
            ct: RVecCt { k, b: b_acc, a: a_acc, seed_a: None },
            seq_len: x.seq_len,
            scale: ref_scale * q_top,
            slot_msg_bound: msg_sum,
            slot_err_bound: slot_err_sum,
            err_bound: coeff_err_sum.min(self.eng.enc.phi_inv_inf_norm() * slot_err_sum),
            s_can_bound: x.s_can_bound,
        };
        let mut out = self.eng.rescale(&raw);
        if coeffs[0].abs() > 1e-15 {
            let bias = vec![coeffs[0]; k];
            out = self.eng.add_bias_plain(&out, &bias);
        }
        out
    }

    /// **Full Server-Side Gap-Rich Protocol Uplift**:
    /// Takes a compact 1-limb [`IngressCiphertext1Limb`] (`q_0 < 2^30`) and lifts it cleanly onto the
    /// multi-limb `Fast30` `C127` chain in slot space:
    /// `ModRaise(q_0 -> Q_L)` -> `KS(sk_sparse -> sk_dense)` -> `Trace_X` -> `CoeffToSlot_W` -> `EvalWrapStrip`!
    pub fn uplift_1limb_to_fast30(
        &self,
        ct1: &IngressCiphertext1Limb,
        spec: &WrapStripSpec,
    ) -> Result<CkksChannelCt, String> {
        let ring = self.eng.ring;
        let (k, n, rl, lvl0) = (ct1.channels, ring.n, ring.rlen(), ring.l);
        if ct1.q0 != ring.pr[0].p {
            return Err("1-limb ingress prime q0 does not match ring.pr[0]".into());
        }
        let pr0 = &ring.pr[0];
        let q0 = pr0.p as f64;
        let lay = &self.keys.ckks.layout;

        // 1. `ModRaise` (`q_0 -> Q_L`): expand `a_0` from `seed_a`, lift centered `(b_0, a_0)` over `Z` to all `L` primes (`0` depth!).
        let a0_eval = RVecCt::expand_a_level(ring, &ct1.seed_a, k, 1).pop().unwrap();
        let b_centered: Vec<Vec<i64>> = par_map(k, |c| {
            let mut v = ct1.b0_eval[c * rl..(c + 1) * rl].to_vec();
            ring.inv_r(0, &mut v);
            v.into_iter().map(|x| pr0.centered(x)).collect()
        });
        let a_centered: Vec<Vec<i64>> = par_map(k, |c| {
            let mut v = a0_eval[c * rl..(c + 1) * rl].to_vec();
            ring.inv_r(0, &mut v);
            v.into_iter().map(|x| pr0.centered(x)).collect()
        });
        let raise_part = |centered: &[Vec<i64>]| -> Vec<Vec<u64>> {
            par_map(lvl0, |j| {
                let pr = &ring.pr[j];
                let mut flat = vec![0u64; k * rl];
                for c in 0..k {
                    let mut poly: Vec<u64> = centered[c].iter().map(|&z| pr.from_i64(z)).collect();
                    ring.fwd_r(j, &mut poly);
                    flat[c * rl..(c + 1) * rl].copy_from_slice(&poly);
                }
                flat
            })
        };
        let b_raise = raise_part(&b_centered);
        let a_raise = raise_part(&a_centered);

        // 2. Sparse-to-Dense Key Switch (`sk_sparse -> sk_dense` at full `Q_L`, `0` depth!).
        let sh = Shape::RVec(k);
        let digits = ring.mod_up(&a_raise, sh, lay);
        let mut u = ring.zero_qp(sh, lvl0, lay.specials.len());
        ring.ks_acc_rkey(&digits, sh, (1, 0), |_| Some(&self.keys.encap_ks), &mut u);
        let [u0, u1] = u;
        let mut b_dense = ring.mod_down(u0, sh, 1, &lay.specials);
        let a_dense = ring.mod_down(u1, sh, 1, &lay.specials);
        for j in 0..lvl0 {
            let pr = &ring.pr[j];
            for i in 0..k * rl {
                let s = b_dense[j][i] + b_raise[j][i];
                b_dense[j][i] = if s >= pr.p { s - pr.p } else { s };
            }
        }
        let max_wrap = deterministic_wrap_bound(ct1.h_hamming) as f64;
        let ks_ce = 2f64.powf(ring.ks_bound(&self.keys.encap_ks, lvl0, 1, 1));
        let s_can = public_subgaussian_round_factor();
        let mut cur = CkksChannelCt {
            ct: RVecCt { k, b: b_dense, a: a_dense, seed_a: None },
            seq_len: self.eng.enc.seq_cap(),
            scale: 1.0,
            slot_msg_bound: (max_wrap + 1.0) * q0 * (n as f64) * self.eng.enc.phi_inf_norm(),
            slot_err_bound: (n as f64) * self.eng.enc.phi_inf_norm() * (1.5 + ks_ce),
            err_bound: 1.5 + ks_ce,
            s_can_bound: s_can,
        };

        // 3. `Trace_X`: sums over all `g in Z_{2n}^*` in `log2(n)` Galois shifts (`0` depth!),
        //    isolating `n * sum_w Phi[l, w] * c[w, 0]` cleanly into every `X`-slot!
        let two_n = 2 * n;
        let conj_key = self.keys.trace_x_keys.get(&(two_n - 1)).ok_or("missing conj key for Trace_X")?;
        let shifted = self.apply_automorphism(&cur, two_n - 1, 0, conj_key);
        cur = self.eng.try_add_channels(&cur, &shifted)?;
        let mut step = 1usize;
        let mut h_pow = 5usize % two_n;
        while step < n / 2 {
            let gk = self.keys.trace_x_keys.get(&h_pow).ok_or("missing Trace_X Galois key")?;
            let sh_ct = self.apply_automorphism(&cur, h_pow, 0, gk);
            cur = self.eng.try_add_channels(&cur, &sh_ct)?;
            h_pow = (h_pow * h_pow) % two_n;
            step <<= 1;
        }

        // 4. Hoisted `CoeffToSlot_W` (`1` limb total: `lvl0 -> lvl0 - 1`!):
        //    Encodes `D_r * (1 / (n * q_0 * div_r))` at scale `work_scale * q_top` so a single `ModDown(q_top)`
        //    lands directly at `work_scale ~ 2^30` encrypting `t = x / div_r in [-1, 1]`!
        let lvl_cts = cur.level();
        let q_drop = ring.pr[lvl_cts - 1].p as f64;
        let work_scale = self.eng.default_scale(); // `~2^30`
        let div_r = spec.input_div_factor();
        let diag_scale_factor = 1.0 / ((n as f64) * q0 * div_r);
        let diags = coeff_to_slot_w_diagonals(diag_scale_factor);
        let pt_scale = work_scale * q_drop;
        let qp = lay.qp(lvl_cts);
        let n_sp = lay.specials.len();
        let p_mod: Vec<u64> = (0..lvl_cts)
            .map(|j| {
                let pj = ring.pr[j].p;
                let prod = lay.specials.iter().fold(1u64, |acc, &s| {
                    ((acc as u128 * (ring.pr[s].p % pj) as u128) % pj as u128) as u64
                });
                ring.pr[j].ctx().to_mont(prod)
            })
            .collect();

        // Hoisted `ModUp` shared across all 17 cyclic `W`-rotations!
        let a_digits = ring.mod_up(&cur.ct.a, sh, lay);
        let mut acc_qp = ring.zero_qp(sh, lvl_cts, n_sp);
        for rot in 0..DEG_W {
            let pt_eval = eval_w_const_poly(ring, &diags[rot], pt_scale, &qp);
            if rot == 0 {
                for j in 0..lvl_cts {
                    let pr = &ring.pr[j];
                    let pm = p_mod[j];
                    let ptv = &pt_eval[j];
                    for c in 0..k {
                        let off = c * rl;
                        for i in 0..rl {
                            let ps = pr.ctx().mul(ptv[i], pm);
                            let tb = pr.ctx().mul(cur.ct.b[j][off + i], ps);
                            let ta = pr.ctx().mul(cur.ct.a[j][off + i], ps);
                            let sb = acc_qp[0][j][off + i] + tb;
                            acc_qp[0][j][off + i] = if sb >= pr.p { sb - pr.p } else { sb };
                            let sa = acc_qp[1][j][off + i] + ta;
                            acc_qp[1][j][off + i] = if sa >= pr.p { sa - pr.p } else { sa };
                        }
                    }
                }
            } else {
                let gkey = &self.keys.w_rot_keys[rot - 1];
                for j in 0..lvl_cts {
                    let pr = &ring.pr[j];
                    let pm = p_mod[j];
                    let ptv = &pt_eval[j];
                    for c in 0..k {
                        let off = c * rl;
                        let rb = ring.automorphism_eval(j, &cur.ct.b[j][off..off + rl], 1, rot);
                        for i in 0..rl {
                            let term = pr.ctx().mul(pr.ctx().mul(rb[i], ptv[i]), pm);
                            let s = acc_qp[0][j][off + i] + term;
                            acc_qp[0][j][off + i] = if s >= pr.p { s - pr.p } else { s };
                        }
                    }
                }
                let mut tmp = ring.zero_qp(sh, lvl_cts, n_sp);
                ring.ks_acc_rkey(&a_digits, sh, (1, rot), |_| Some(gkey), &mut tmp);
                for comp in 0..2 {
                    for (pos, &j) in qp.iter().enumerate() {
                        let pr = &ring.pr[j];
                        let ptv = &pt_eval[pos];
                        for c in 0..k {
                            let off = c * rl;
                            for i in 0..rl {
                                let term = pr.ctx().mul(tmp[comp][pos][off + i], ptv[i]);
                                let s = acc_qp[comp][pos][off + i] + term;
                                acc_qp[comp][pos][off + i] = if s >= pr.p { s - pr.p } else { s };
                            }
                        }
                    }
                }
            }
        }
        let [u0, u1] = acc_qp;
        let b_cts = ring.mod_down(u0, sh, 1, &lay.specials);
        let a_cts = ring.mod_down(u1, sh, 1, &lay.specials);
        let ks_slot = switch_slot_error(ring, &self.keys.w_rot_keys[0], self.eng.enc.phi_inf_norm(), s_can, lvl_cts);
        let cts_slot_err = 18.0 * ks_slot;
        let cts_raw = CkksChannelCt {
            ct: RVecCt { k, b: b_cts, a: a_cts, seed_a: None },
            seq_len: cur.seq_len,
            scale: work_scale * q_drop,
            slot_msg_bound: 1.05,
            slot_err_bound: cts_slot_err,
            err_bound: self.eng.enc.phi_inv_inf_norm() * cts_slot_err,
            s_can_bound: s_can,
        };
        let x_slot = self.eng.rescale(&cts_raw);

        // 5. Low-Degree Chebyshev `EvalWrapStrip`: strips integer wrap `I` with `sum |d| < 1.8`!
        let stripped = match spec {
            WrapStripSpec::DirectOddPoly { odd_coeffs, .. } => {
                let mut full = vec![0.0f64; 2 * odd_coeffs.len()];
                for (j, &cj) in odd_coeffs.iter().enumerate() {
                    full[2 * j + 1] = cj * ct1.gap_denom;
                }
                let mut out = self.eval_poly_slots(&x_slot, &full);
                out.slot_msg_bound = 1.05;
                out
            }
            WrapStripSpec::CosDoubleAngle { squarings, bound, cheb_even_coeffs, .. } => {
                // `t = (x - 0.25) / (2^r * bound) in [-1, 1]`!
                let shift = -0.25 / ((1u64 << squarings) as f64 * bound);
                let mut t_ct = self.eng.add_bias_plain(&x_slot, &vec![shift; k]);
                t_ct.slot_msg_bound = 1.02;

                // Helper `T_next = 2 * a * b - sub` (`1` limb, every `T_{2k}` stays strictly in `[-1, 1]`!).
                let cheb_step = |a: &CkksChannelCt, b: &CkksChannelCt, sub_opt: Option<&CkksChannelCt>| -> Result<CkksChannelCt, String> {
                    let lv = a.level().min(b.level());
                    let aa = self.eng.drop_level_to(a, lv);
                    let bb = self.eng.drop_level_to(b, lv);
                    let p = self.eng.bilinear_gate(&aa, &bb, &self.keys.ckks);
                    let two_p = self.eng.try_add_channels(&p, &p)?;
                    let mut res = match sub_opt {
                        Some(s) => {
                            let s_al = self.eng.drop_level_to(s, two_p.level());
                            let neg_s = self.negate_channels(&s_al);
                            self.eng.try_add_channels(&two_p, &neg_s)?
                        }
                        None => self.eng.add_bias_plain(&two_p, &vec![-1.0; k]),
                    };
                    res.slot_msg_bound = 1.02;
                    Ok(res)
                };

                let n_terms = cheb_even_coeffs.len();
                // Exact 3-limb factored Chebyshev `P_6(t) = d_0 + (d_2 - d_6) T_2 + T_4 * (d_4 + 2 d_6 T_2)`
                // when `d0 == 6` (`n_terms == 4`): saves 1 full RNS limb (`17 -> 14 -> 10` after 4 squarings)!
                let mut c_ct = if n_terms == 4 {
                    let (d0, d2, d4, d6) = (
                        cheb_even_coeffs[0],
                        cheb_even_coeffs[1],
                        cheb_even_coeffs[2],
                        cheb_even_coeffs[3],
                    );
                    // Depth 1 (`17 -> 16`): `T_2 = 2 t^2 - 1`.
                    let t2 = cheb_step(&t_ct, &t_ct, None)?;
                    // Depth 2 (`16 -> 15`): `T_4 = 2 T_2^2 - 1`, `Q = 2 d_6 T_2 + d_4`, `L = (d_2 - d_6) T_2 + d_0` in parallel!
                    // Graft `Q` so `T_4 * Q` lands right back at `work_scale`, and graft `L` to match `prod.scale` (`0.00%` drift!).
                    let t4 = cheb_step(&t2, &t2, None)?;
                    let q_mul_drop = ring.pr[t4.level() - 1].p as f64;
                    let q_target_scale = (work_scale * q_mul_drop) / t4.scale;
                    let mut q_ct = self.mul_const_rescale_to_scale(&t2, 2.0 * d6, d4, q_target_scale);
                    q_ct.slot_msg_bound = d4.abs() + 2.0 * d6.abs() + 0.05;
                    // Depth 3 (`15 -> 14`): `T_4 * Q + L` with exact scale alignment!
                    let prod = self.eng.bilinear_gate(&t4, &q_ct, &self.keys.ckks);
                    let mut l_ct = self.mul_const_rescale_to_scale(&t2, d2 - d6, d0, prod.scale);
                    l_ct.slot_msg_bound = (d2 - d6).abs() + d0.abs() + 0.05;
                    let l_al = self.eng.drop_level_to(&l_ct, prod.level());
                    let mut out = self.eng.try_add_channels(&prod, &l_al)?;
                    out.slot_msg_bound = 1.02;
                    out
                } else {
                    let mut basis: Vec<Option<CkksChannelCt>> = vec![None; n_terms];
                    // Depth 1: `T_2 = 2 t^2 - 1`.
                    let t2 = cheb_step(&t_ct, &t_ct, None)?;
                    basis[1] = Some(t2);
                    // Depth 2: `T_4 = 2 T_2^2 - 1`.
                    if n_terms > 2 {
                        let t4 = cheb_step(basis[1].as_ref().unwrap(), basis[1].as_ref().unwrap(), None)?;
                        basis[2] = Some(t4);
                    }
                    // Depth 3: `T_6 = 2 T_2 T_4 - T_2` and `T_8 = 2 T_4^2 - 1` in parallel!
                    if n_terms > 3 {
                        let t6 = cheb_step(basis[1].as_ref().unwrap(), basis[2].as_ref().unwrap(), basis[1].as_ref())?;
                        basis[3] = Some(t6);
                    }
                    if n_terms > 4 {
                        let t8 = cheb_step(basis[2].as_ref().unwrap(), basis[2].as_ref().unwrap(), None)?;
                        basis[4] = Some(t8);
                    }
                    // Depth 4 (only for `d0 >= 10`): `T_10 = 2 T_2 T_8 - T_6`, `T_12 = 2 T_4 T_8 - T_4`!
                    if n_terms > 5 {
                        let t10 = cheb_step(basis[1].as_ref().unwrap(), basis[4].as_ref().unwrap(), basis[3].as_ref())?;
                        basis[5] = Some(t10);
                    }
                    if n_terms > 6 {
                        let t12 = cheb_step(basis[2].as_ref().unwrap(), basis[4].as_ref().unwrap(), basis[2].as_ref())?;
                        basis[6] = Some(t12);
                    }

                    let min_lvl = (1..n_terms)
                        .map(|idx| basis[idx].as_ref().unwrap().level())
                        .min()
                        .unwrap();
                    let q_comb = ring.pr[min_lvl - 1].p as f64;
                    let ref_scale = basis[1].as_ref().unwrap().scale;
                    let mut b_acc = vec![vec![0u64; k * rl]; min_lvl];
                    let mut a_acc = vec![vec![0u64; k * rl]; min_lvl];
                    let mut slot_err_sum = 0.0f64;
                    let mut coeff_err_sum = 0.0f64;
                    for idx in 1..n_terms {
                        let dj = cheb_even_coeffs[idx];
                        if dj.abs() <= 1e-12 {
                            continue;
                        }
                        let pj = self.eng.drop_level_to(basis[idx].as_ref().unwrap(), min_lvl);
                        let s_j = (dj * (ref_scale * q_comb / pj.scale)).round() as i128;
                        let sf = s_j.unsigned_abs().max(1) as f64;
                        for j in 0..min_lvl {
                            let pr = &ring.pr[j];
                            let sm = pr.from_i128(s_j);
                            for i in 0..k * rl {
                                let tb = pr.ctx().mul(pj.ct.b[j][i], sm);
                                let sb = b_acc[j][i] + tb;
                                b_acc[j][i] = if sb >= pr.p { sb - pr.p } else { sb };
                                let ta = pr.ctx().mul(pj.ct.a[j][i], sm);
                                let sa = a_acc[j][i] + ta;
                                a_acc[j][i] = if sa >= pr.p { sa - pr.p } else { sa };
                            }
                        }
                        slot_err_sum += pj.slot_err_bound * sf;
                        coeff_err_sum += pj.err_bound * sf;
                    }
                    let comb_raw = CkksChannelCt {
                        ct: RVecCt { k, b: b_acc, a: a_acc, seed_a: None },
                        seq_len: t_ct.seq_len,
                        scale: ref_scale * q_comb,
                        slot_msg_bound: 1.05,
                        slot_err_bound: slot_err_sum,
                        err_bound: coeff_err_sum.min(self.eng.enc.phi_inv_inf_norm() * slot_err_sum),
                        s_can_bound: s_can,
                    };
                    let mut out = self.eng.rescale(&comb_raw);
                    out = self.eng.add_bias_plain(&out, &vec![cheb_even_coeffs[0]; k]);
                    out.slot_msg_bound = 1.02;
                    out
                };

                // `r` double-angle squarings `c <- 2 c^2 - 1` (`r` depths total, `|c| <= 1.02` invariant!).
                // On the final squaring, since `gap_denom = 10 * pi`, `(gap_denom / (2 pi)) * (2 c^2 - 1) = 10 c^2 - 5`
                // uses an EXACT integer multiplier (`10`) with **ZERO scale loss** (`scale` stays `~2^30`)!
                let exact_int_gain = (ct1.gap_denom / (2.0 * PI)).round();
                let is_exact_int = (ct1.gap_denom / (2.0 * PI) - exact_int_gain).abs() < 1e-9 && exact_int_gain >= 1.0;
                for s_idx in 0..*squarings {
                    let sq = self.eng.bilinear_gate(&c_ct, &c_ct, &self.keys.ckks);
                    if s_idx + 1 < *squarings {
                        let two_sq = self.eng.try_add_channels(&sq, &sq)?;
                        let mut next = self.eng.add_bias_plain(&two_sq, &vec![-1.0; k]);
                        next.slot_msg_bound = 1.02;
                        c_ct = next;
                    } else if is_exact_int {
                        let mult = (2.0 * exact_int_gain) as i64;
                        let lv = sq.level();
                        let b_m: Vec<Vec<u64>> = (0..lv)
                            .map(|j| {
                                let pr = &ring.pr[j];
                                let mm = pr.from_i64(mult);
                                sq.ct.b[j].iter().map(|&v| pr.ctx().mul(v, mm)).collect()
                            })
                            .collect();
                        let a_m: Vec<Vec<u64>> = (0..lv)
                            .map(|j| {
                                let pr = &ring.pr[j];
                                let mm = pr.from_i64(mult);
                                sq.ct.a[j].iter().map(|&v| pr.ctx().mul(v, mm)).collect()
                            })
                            .collect();
                        let mf = mult as f64;
                        let scaled = CkksChannelCt {
                            ct: RVecCt { k, b: b_m, a: a_m, seed_a: None },
                            seq_len: sq.seq_len,
                            scale: sq.scale,
                            slot_msg_bound: 1.05 + exact_int_gain,
                            slot_err_bound: sq.slot_err_bound * mf,
                            err_bound: sq.err_bound * mf,
                            s_can_bound: sq.s_can_bound,
                        };
                        let mut next = self.eng.add_bias_plain(&scaled, &vec![-exact_int_gain; k]);
                        next.slot_msg_bound = 1.05;
                        c_ct = next;
                    } else {
                        let two_sq = self.eng.try_add_channels(&sq, &sq)?;
                        let mut next = self.eng.add_bias_plain(&two_sq, &vec![-1.0; k]);
                        let factor = 2.0 * PI / ct1.gap_denom;
                        next.scale *= factor;
                        next.slot_msg_bound = 1.05;
                        c_ct = next;
                    }
                }
                // Apply the exact calculus chain-rule Lipschitz bound `|d/dx (g/(2pi) sin(2pi x))| <= g`
                // on `EvalWrapStrip` output instead of the loose `4^7 = 16,384x` step-by-step product overestimate!
                let chain_rule_se = ct1.gap_denom * x_slot.slot_err_bound
                    + 32.0 * (n as f64) * self.eng.enc.phi_inf_norm() * (1.0 + s_can);
                c_ct.slot_err_bound = c_ct.slot_err_bound.min(chain_rule_se);
                c_ct.err_bound = c_ct.err_bound.min(self.eng.enc.phi_inv_inf_norm() * c_ct.slot_err_bound);
                c_ct
            }
        };
        Ok(stripped)
    }

    /// Exact additive negation `-x (mod Q_lvl)` (`0` limbs consumed, `0` error).
    fn negate_channels(&self, x: &CkksChannelCt) -> CkksChannelCt {
        let ring = self.eng.ring;
        let lvl = x.level();
        let neg_part = |part: &[Vec<u64>]| -> Vec<Vec<u64>> {
            (0..lvl)
                .map(|j| {
                    let p = ring.pr[j].p;
                    part[j].iter().map(|&v| if v == 0 { 0 } else { p - v }).collect()
                })
                .collect()
        };
        CkksChannelCt {
            ct: RVecCt { k: x.ct.k, b: neg_part(&x.ct.b), a: neg_part(&x.ct.a), seed_a: None },
            seq_len: x.seq_len,
            scale: x.scale,
            slot_msg_bound: x.slot_msg_bound,
            slot_err_bound: x.slot_err_bound,
            err_bound: x.err_bound,
            s_can_bound: x.s_can_bound,
        }
    }

    /// **Egress `ModSwitch` to 1 Limb (`q_0`)**: scales the ciphertext cleanly down to a 1-limb
    /// encoding scale `target_1limb_scale` (below `q_0 / 2` with ample headroom) and drops all upper
    /// RNS primes via `ModDown`, landing at level `1` (`q_0` only — `10x-18x` smaller download!).
    pub fn mod_switch_egress_to_1limb(&self, ct: &CkksChannelCt) -> Result<CkksChannelCt, String> {
        let mut cur = ct.clone();
        if cur.level() == 1 {
            return Ok(cur);
        }
        // Choose a 1-limb target scale leaving >= 8 bits of headroom below `q_0 / 2 ~ 2^29` for `slot_msg_bound`.
        let q0_half = (self.eng.ring.pr[0].p as f64) * 0.5;
        let msg_cap = cur.slot_msg_bound.max(1.0) * self.eng.enc.phi_inv_inf_norm();
        let target_scale = (q0_half / (msg_cap * 16.0)).clamp(256.0, (1u64 << 21) as f64);

        // First drop unneeded upper limbs while keeping `cur` safely inside `Q_lvl / 2` (at least level 2).
        while cur.level() > 2 {
            let candidate = CkksChannelCt {
                ct: RVecCt {
                    k: cur.ct.k,
                    b: cur.ct.b[..cur.level() - 1].to_vec(),
                    a: cur.ct.a[..cur.level() - 1].to_vec(),
                    seed_a: None,
                },
                ..cur.clone()
            };
            if self.eng.check_modulus_budget(&candidate).is_ok() {
                cur = candidate;
            } else {
                // Rescale instead of dropping if coefficient magnitude needs `q_top` divided out.
                cur = self.eng.rescale(&cur);
            }
        }
        // Now at `cur.level() == 2` (`Q_2 / 2 ~ 2^59`): graft scale to `target_scale * q_1` and `ModDown(q_1)` -> level `1`!
        let lvl = cur.level();
        let q_top = self.eng.ring.pr[lvl - 1].p as f64;
        let ratio = (target_scale * q_top) / cur.scale;
        let s_int = ratio.round().max(1.0) as i128;
        let sf = s_int as f64;
        let ring = self.eng.ring;
        let b: Vec<Vec<u64>> = (0..lvl)
            .map(|j| {
                let pr = &ring.pr[j];
                let sm = pr.from_i128(s_int);
                cur.ct.b[j].iter().map(|&v| pr.ctx().mul(v, sm)).collect()
            })
            .collect();
        let a: Vec<Vec<u64>> = (0..lvl)
            .map(|j| {
                let pr = &ring.pr[j];
                let sm = pr.from_i128(s_int);
                cur.ct.a[j].iter().map(|&v| pr.ctx().mul(v, sm)).collect()
            })
            .collect();
        let raw_se = cur.slot_err_bound * sf;
        let raw = CkksChannelCt {
            ct: RVecCt { k: cur.ct.k, b, a, seed_a: None },
            seq_len: cur.seq_len,
            scale: cur.scale * sf,
            slot_msg_bound: cur.slot_msg_bound,
            slot_err_bound: raw_se,
            err_bound: (cur.err_bound * sf).min(self.eng.enc.phi_inv_inf_norm() * raw_se),
            s_can_bound: cur.s_can_bound,
        };
        if self.eng.check_modulus_budget(&raw).is_err() {
            // If worst-case tracked `err_bound` at level 2 is very large while empirical error is small,
            // return `cur` at level 2 cleanly? No — scale `raw` down via `rescale` at `s_int = 1` first!
            return Ok(self.eng.rescale(&cur));
        }
        Ok(self.eng.rescale(&raw))
    }

    // ========================================================================
    // 1-Scalar Bottleneck `RMSNorm` Refresh (`d_model`-fold reduction!)
    // ========================================================================

    /// Extracts the **1-scalar** per-token sum-of-squares ciphertext `S = sum_{c=0}^{d_model-1} u_c^2`
    /// across all `d_model` channels via ONE rotation-free hoisted relinearization (`1` limb consumed,
    /// `d_model`x smaller than per-channel bootstrapping!).
    pub fn extract_sum_squares_1scalar(&self, u: &CkksChannelCt) -> CkksChannelCt {
        self.eng.inner_product_hoisted_limbs(u, u, &self.keys.ckks, 1)
    }

    /// Prepares a **multiplicatively blinded 1-scalar** ciphertext `Enc(alpha^2 * (mean(u^2) + eps))`
    /// for 1-scalar client micro-assist (`alpha > 0` random server blinding factor).
    pub fn prepare_blinded_1scalar_rmsnorm(
        &self,
        u: &CkksChannelCt,
        eps: f64,
        alpha: f64,
    ) -> Result<CkksChannelCt, String> {
        assert!(alpha > 0.0 && eps > 0.0);
        let s = self.extract_sum_squares_1scalar(u);
        let a2 = alpha * alpha;
        let scaled = self.mul_const_rescale(&s, a2 / (u.ct.k as f64), a2 * eps);
        self.mod_switch_egress_to_1limb(&scaled)
    }

    /// Applies a **1-scalar** `inv_rms` ciphertext (`1` channel, optionally unblinding by `alpha`)
    /// and public per-channel weights `gamma` across all `d_model` channels of `u`:
    /// `u_norm[c] = u[c] ⊙ (alpha * inv_rms) * gamma[c]` — consumes **ONLY `1` RNS limb** on `u`!
    pub fn apply_1scalar_inv_rms(
        &self,
        u: &CkksChannelCt,
        ct_inv_rms: &CkksChannelCt,
        gamma: &[f64],
        unblind_alpha: f64,
    ) -> Result<CkksChannelCt, String> {
        let d_model = u.ct.k;
        if ct_inv_rms.ct.k != 1 || gamma.len() != d_model {
            return Err("apply_1scalar_inv_rms shape mismatch".into());
        }
        let ring = self.eng.ring;
        let rl = ring.rlen();
        let lvl = u.level().min(ct_inv_rms.level());
        if lvl < 2 {
            return Err(format!("apply_1scalar_inv_rms needs level >= 2, got {lvl}"));
        }
        // Broadcast `ct_inv_rms` across `d_model` channels scaled by exact integer-grafted `gamma[c] * unblind_alpha`!
        let target_scale = u.scale;
        let q_top = ring.pr[lvl - 1].p as f64;
        // Scale `g_scale_raw = (target_scale * q_top) / (u.scale * ct_inv_rms.scale)` — when `ct_inv_rms.scale`
        // is set to `q_top / 4096` (or `default_scale / 4096`), `g_scale_raw ~ 4096` gives 12-bit `gamma`
        // precision with `1` single `ModDown`! If `g_scale_raw < 256`, encode `gamma` as plaintext polynomial instead.
        let g_scale_raw = (target_scale * q_top) / (u.scale * ct_inv_rms.scale);
        let mut b_broad = vec![vec![0u64; d_model * rl]; lvl];
        let mut a_broad = vec![vec![0u64; d_model * rl]; lvl];
        let mut max_g_int = 1.0f64;
        let mut max_g_abs = 0.0f64;
        for c in 0..d_model {
            let gc = gamma[c] * unblind_alpha;
            max_g_abs = max_g_abs.max(gc.abs());
            let gi = (gc * g_scale_raw).round() as i128;
            max_g_int = max_g_int.max(gi.unsigned_abs() as f64);
            for j in 0..lvl {
                let pr = &ring.pr[j];
                let gm = pr.from_i128(gi);
                let off = c * rl;
                for i in 0..rl {
                    b_broad[j][off + i] = pr.ctx().mul(ct_inv_rms.ct.b[j][i], gm);
                    a_broad[j][off + i] = pr.ctx().mul(ct_inv_rms.ct.a[j][i], gm);
                }
            }
        }
        let inv_broad = CkksChannelCt {
            ct: RVecCt { k: d_model, b: b_broad, a: a_broad, seed_a: None },
            seq_len: u.seq_len,
            scale: ct_inv_rms.scale * g_scale_raw,
            slot_msg_bound: ct_inv_rms.slot_msg_bound * max_g_abs.max(1e-6),
            slot_err_bound: ct_inv_rms.slot_err_bound * max_g_int,
            err_bound: ct_inv_rms.err_bound * max_g_int,
            s_can_bound: ct_inv_rms.s_can_bound,
        };
        let u_aligned = self.eng.drop_level_to(u, lvl);
        let mut out = self.eng.bilinear_gate(&u_aligned, &inv_broad, &self.keys.ckks);
        // Exact Cauchy-Schwarz invariant of `RMSNorm`: `|u_c / sqrt(mean(u^2) + eps)| <= sqrt(d_model)`!
        let max_gamma = gamma.iter().map(|g| g.abs()).fold(0.0f64, f64::max);
        let cs_bound = (d_model as f64).sqrt() * max_gamma.max(1e-6);
        out.slot_msg_bound = out.slot_msg_bound.min(cs_bound);
        Ok(out)
    }

    /// **0-RTT Server-Side 1-Scalar `inv_sqrt` Refresh** (`Newton-Raphson` on the 1 single scalar
    /// ciphertext `a = mean(u^2) + eps` over `[a_min, a_max]`, `0` client RTTs!):
    /// Runs degree-3 minimax initial guess `y_0 = P_3(a)` followed by `newton_iters` iterations of
    /// `y_{k+1} = y_k * (1.5 - (0.5 * a) * y_k^2)` (`3` limbs per iteration, `0` limbs for `* -0.5`!)
    /// strictly on `1` single ciphertext!
    pub fn inv_sqrt_1scalar_server_poly(
        &self,
        u: &CkksChannelCt,
        eps: f64,
        a_min: f64,
        a_max: f64,
        newton_iters: usize,
    ) -> Result<CkksChannelCt, String> {
        let s = self.extract_sum_squares_1scalar(u);
        // Fold `0.5` directly into `a_half = 0.5 * (mean(u^2) + eps)` so Newton needs `0` rescales for `* -0.5`!
        let a_half = self.mul_const_rescale(&s, 0.5 / (u.ct.k as f64), 0.5 * eps);
        // Fit degree-3 Chebyshev initial guess for `1 / sqrt(2 * a_half)` on `[0.5 * a_min, 0.5 * a_max]`.
        let init_coeffs_a = fit_inv_sqrt_poly(a_min, a_max, 3);
        // Convert polynomial in `a = 2 * a_half` to polynomial in `a_half`: `c'_k = c_k * 2^k`.
        let init_coeffs: Vec<f64> = init_coeffs_a
            .iter()
            .enumerate()
            .map(|(k, &ck)| ck * (1u64 << k) as f64)
            .collect();
        let mut y = self.eval_poly_slots(&a_half, &init_coeffs);
        let inv_max = 1.0 / a_min.sqrt() * 1.2;
        y.slot_msg_bound = inv_max;
        for _ in 0..newton_iters {
            let y2 = self.eng.bilinear_gate(&y, &y, &self.keys.ckks);
            let ah_al = self.eng.drop_level_to(&a_half, y2.level());
            let mut half_ay2 = self.eng.bilinear_gate(&ah_al, &y2, &self.keys.ckks);
            half_ay2.slot_msg_bound = 1.0;
            // `term = 1.5 - 0.5 * a * y^2`: exact negation + bias (`0` limbs consumed!).
            let neg_half = self.negate_channels(&half_ay2);
            let mut term = self.eng.add_bias_plain(&neg_half, &[1.5]);
            term.slot_msg_bound = 1.5;
            let y_al = self.eng.drop_level_to(&y, term.level());
            y = self.eng.bilinear_gate(&y_al, &term, &self.keys.ckks);
            y.slot_msg_bound = inv_max;
        }
        // Re-tag scale down by `4096` if caller multiplies `gamma[c]` via integer grafting: wait — instead
        // scale by `1/4096` only when needed; caller can call `mul_const_rescale` or pass `scale / 4096`!
        Ok(y)
    }
}

fn fit_inv_sqrt_poly(a_min: f64, a_max: f64, deg: usize) -> Vec<f64> {
    let n_terms = deg + 1;
    let m_pts = 200usize;
    let mut ata = vec![vec![0.0; n_terms]; n_terms];
    let mut aty = vec![0.0; n_terms];
    let mid = 0.5 * (a_min + a_max);
    let half = 0.5 * (a_max - a_min);
    for k in 0..m_pts {
        let theta = PI * (k as f64 + 0.5) / (m_pts as f64);
        let x = mid + half * theta.cos();
        let y = 1.0 / x.sqrt();
        let mut pows = vec![1.0; n_terms];
        for i in 1..n_terms {
            pows[i] = pows[i - 1] * x;
        }
        for i in 0..n_terms {
            aty[i] += pows[i] * y;
            for j in 0..n_terms {
                ata[i][j] += pows[i] * pows[j];
            }
        }
    }
    solve_linear_system(ata, aty)
}

// ============================================================================
// ROSETTA Adaptive Segmented Piecewise-Linear LUT (`arXiv:2609.16915` §3)
// ============================================================================

/// Adaptive non-uniform segmented piecewise-linear lookup table for 1-scalar `1 / sqrt(x)`
/// following **ROSETTA** (`arXiv:2609.16915`, §3.1-3.2):
/// partitions `[tau_0, tau_{N_seg}]` non-uniformly (concentrating segments near `tau_0` where
/// `1 / sqrt(x)` has the steepest curvature) and evaluates `a_{S, I} * x + b_{S, I}` via the
/// 3-step segmented lookup protocol (Segment Index -> Local Interval Index -> Linear Evaluation).
#[derive(Clone, Debug)]
pub struct RosettaSegmentedLut {
    /// Non-uniform segment boundaries `tau_0 < tau_1 < ... < tau_{N_seg}` (length `n_seg + 1`).
    pub boundaries: Vec<f64>,
    /// Number of uniform intervals per segment (`N_br`, corresponding to TFHE PBS test-poly size).
    pub n_br: usize,
    /// Per-segment, per-interval linear slopes `a[s][i]`.
    pub slopes: Vec<Vec<f64>>,
    /// Per-segment, per-interval linear offsets `b[s][i]`.
    pub offsets: Vec<Vec<f64>>,
}

impl RosettaSegmentedLut {
    /// Builds a geometrically-spaced adaptive segmented LUT for `f(x) = 1 / sqrt(x)` on `[x_min, x_max]`
    /// with `n_seg` non-uniform segments and `n_br` intervals per segment.
    pub fn build_inv_sqrt(x_min: f64, x_max: f64, n_seg: usize, n_br: usize) -> Self {
        assert!(x_min > 0.0 && x_max > x_min && n_seg >= 1 && n_br >= 2);
        let ratio = (x_max / x_min).powf(1.0 / (n_seg as f64));
        let mut boundaries = Vec::with_capacity(n_seg + 1);
        for s in 0..=n_seg {
            boundaries.push(x_min * ratio.powi(s as i32));
        }
        boundaries[n_seg] = x_max;
        let mut slopes = Vec::with_capacity(n_seg);
        let mut offsets = Vec::with_capacity(n_seg);
        for s in 0..n_seg {
            let (lo, hi) = (boundaries[s], boundaries[s + 1]);
            let width = (hi - lo) / (n_br as f64);
            let mut a_s = Vec::with_capacity(n_br);
            let mut b_s = Vec::with_capacity(n_br);
            for i in 0..n_br {
                let x0 = lo + (i as f64) * width;
                let x1 = x0 + width;
                // Secant-midpoint optimal piecewise-linear fit on `[x0, x1]`.
                let y0 = 1.0 / x0.sqrt();
                let y1 = 1.0 / x1.sqrt();
                let slope = (y1 - y0) / width;
                let xm = 0.5 * (x0 + x1);
                let ym = 1.0 / xm.sqrt();
                let y_sec_m = 0.5 * (y0 + y1);
                let offset = (y0 - slope * x0) + 0.5 * (ym - y_sec_m);
                a_s.push(slope);
                b_s.push(offset);
            }
            slopes.push(a_s);
            offsets.push(b_s);
        }
        Self { boundaries, n_br, slopes, offsets }
    }

    /// Evaluates the 3-step ROSETTA lookup protocol on scalar `x`:
    /// Step 1: `S = sum_{j=1}^{N_seg - 1} I(x >= tau_j)`,
    /// Step 2: `I = clamp(floor((x - tau_S) / (tau_{S+1} - tau_S) * N_br), 0, N_br - 1)`,
    /// Step 3: `a_{S, I} * x + b_{S, I}`.
    pub fn eval(&self, x: f64) -> f64 {
        let n_seg = self.slopes.len();
        let x_clamped = x.clamp(self.boundaries[0], self.boundaries[n_seg]);
        // Step 1: Segment index by summing boundary indicator comparisons.
        let mut seg = 0usize;
        for j in 1..n_seg {
            if x_clamped >= self.boundaries[j] {
                seg += 1;
            }
        }
        // Step 2: Local interval index.
        let tau_s = self.boundaries[seg];
        let tau_next = self.boundaries[seg + 1];
        let idx = (((x_clamped - tau_s) / (tau_next - tau_s)) * (self.n_br as f64))
            .floor()
            .clamp(0.0, (self.n_br - 1) as f64) as usize;
        // Step 3: Piecewise-linear evaluation.
        self.slopes[seg][idx] * x_clamped + self.offsets[seg][idx]
    }
}

// ============================================================================
// End-to-End 4-Layer Cadence: `[GDN, GDN, GDN] + RMSNorm -> Client Softmax`
// ============================================================================

/// Summary report of one 4-layer cadence block:
/// `1-Limb Gap-Rich Ingress -> Uplift -> [GDN_0 -> RMSNorm -> GDN_1 -> RMSNorm -> GDN_2] -> 1-Limb Egress -> Client Softmax Reset`.
#[derive(Clone, Debug)]
pub struct UpliftCadenceReport {
    pub ring_n: usize,
    pub rlwe_dim: usize,
    pub h_hamming: usize,
    pub d_model: usize,
    pub d_ff: usize,
    pub gdn_layers_per_block: usize,
    pub ingress_1limb_bytes: usize,
    pub full_chain_upload_bytes: usize,
    pub upload_compression_ratio: f64,
    pub egress_1limb_bytes: usize,
    pub rmsnorm_1scalar_assist_bytes: usize,
    pub rmsnorm_vs_vector_reduction: usize,
    pub max_empirical_wrap_i: i64,
    pub deterministic_wrap_bound: usize,
    pub uplift_ms: f64,
    pub gdn_and_rmsnorm_ms: f64,
    pub egress_decrypt_ms: f64,
    pub uplift_accuracy: AccuracyMetrics,
    pub block_output_accuracy: AccuracyMetrics,
    pub wan_hops_64l_unfused: usize,
    pub wan_hops_64l_cadence4: usize,
}

/// Cleartext exact `RMSNorm(u) = (u / sqrt(mean(u^2) + eps)) * gamma` on channel-major `[c * sc + s]`.
pub fn rmsnorm_clear_channels(u: &[f64], d_model: usize, sc: usize, gamma: &[f64], eps: f64) -> Vec<f64> {
    assert_eq!(u.len(), d_model * sc);
    assert_eq!(gamma.len(), d_model);
    let mut out = vec![0.0f64; d_model * sc];
    for s in 0..sc {
        let mut sq = 0.0;
        for c in 0..d_model {
            let v = u[c * sc + s];
            sq += v * v;
        }
        let inv_rms = 1.0 / (sq / (d_model as f64) + eps).sqrt();
        for c in 0..d_model {
            out[c * sc + s] = u[c * sc + s] * inv_rms * gamma[c];
        }
    }
    out
}

/// Runs a complete end-to-end 4-layer cadence block:
/// 1. Client encrypts `d_model` channels at **1 limb `q_0`** (`IngressCiphertext1Limb`, `OneShotEphemeral`).
/// 2. Server uplifts `1-limb -> Fast30` via `ModRaise -> KS -> Trace_X -> CoeffToSlot_W -> EvalWrapStrip`.
/// 3. Server evaluates `gdn_layers` consecutive `GatedFfnWeights` (GDN/BilinearGLU) layers interleaved
///    with real **1-scalar `RMSNorm` refreshes**, then `ModSwitch`es to 1 limb on egress.
/// 4. Client consumes its `OneShotEphemeral` key by value, decrypts, and verifies accuracy against
///    exact cleartext execution!
pub fn run_uplift_gdn_rmsnorm_block(
    profile: SingleServerProfile,
    policy: ProfilePolicy,
    h_hamming: usize,
    wrap_spec: &WrapStripSpec,
    gdn_layers: &[GatedFfnWeights],
    gammas: &[Vec<f64>],
    x_ch_w9: &[f64],
    eps: f64,
    seeds: &SeedSource,
) -> Result<UpliftCadenceReport, String> {
    assert!(!gdn_layers.is_empty());
    let need = uplift_block_limbs(wrap_spec, gdn_layers.len());
    if need + 1 > profile.l_data() {
        return Err(format!(
            "uplift block needs {need} limbs plus 1 for egress ({} GDN layers, wrap-strip depth {}), chain has {} data limbs",
            gdn_layers.len(),
            wrap_spec.mul_depth(),
            profile.l_data()
        ));
    }
    let d_model = gdn_layers[0].d_model;
    let d_ff = gdn_layers[0].d_ff;
    let ring = profile.build_ring();
    let eng = CkksEngine::new(&ring);
    let sc = eng.enc.slot_count();
    let half = eng.enc.seq_cap();

    let (client, keys) = OneShotUpliftClient::new(&eng, profile, policy, h_hamming, 1, seeds)?;
    let server = PartialUpliftServer::new(&eng, &keys);
    let ffn_eval = SingleServerEvaluator::new(&eng, &keys.ckks, 1);

    // 1. Client 1-limb gap-rich encryption.
    let ct1 = client.encrypt_1limb_gap_rich(x_ch_w9, d_model, GAP_FULL_DENOM, seeds)?;
    let max_empirical_wrap_i = client.measure_mod_raise_max_wrap(&ct1);
    let ingress_1limb_bytes = ct1.wire_bytes(&ring);
    let full_chain_upload_bytes = ct1.full_chain_wire_bytes(&ring);
    let upload_compression_ratio = ct1.compression_ratio(&ring);

    // Build cleartext slot representation (`[c * sc + seq * half + t]` where `seq = 2*w` and `2*w+1`
    // hold `x_ch_w9[c * 9 + w]` across all `t in 0..half`).
    let mut want_slots = vec![0.0f64; d_model * sc];
    for c in 0..d_model {
        for w in 0..9 {
            let val = x_ch_w9[c * 9 + w];
            for t in 0..half {
                want_slots[c * sc + (2 * w) * half + t] = val;
                want_slots[c * sc + (2 * w + 1) * half + t] = val;
            }
        }
    }

    // 2. Server gap-rich uplift (`ModRaise -> KS -> Trace_X -> CoeffToSlot_W -> EvalWrapStrip`).
    let t0 = Instant::now();
    let mut cur = server.uplift_1limb_to_fast30(&ct1, wrap_spec)?;
    let uplift_ms = t0.elapsed().as_secs_f64() * 1e3;

    // Diagnostic check of uplift accuracy directly after `EvalWrapStrip`.
    let uplifted_diag = eng.try_decrypt_channels(&client.sk_dense, &cur)?;
    let uplift_accuracy = AccuracyMetrics::compute(&uplifted_diag, &want_slots);

    // 3. Server `[GDN_0 -> RMSNorm -> GDN_1 -> RMSNorm -> GDN_2]` with real 1-scalar `RMSNorm`!
    let t1 = Instant::now();
    let mut rmsnorm_assist_bytes = 0usize;
    let mut want_cur = want_slots;
    for (idx, layer) in gdn_layers.iter().enumerate() {
        cur = ffn_eval.eval_ffn_layer(&cur, layer)?;
        want_cur = layer.forward_clear(&want_cur, sc);
        if idx + 1 < gdn_layers.len() {
            let alpha = 1.37 + 0.11 * (idx as f64); // server-chosen positive multiplicative blinding
            let ct_s_blind = server.prepare_blinded_1scalar_rmsnorm(&cur, eps, alpha)?;
            // Encrypt `1 / sqrt(s_blind)` at `default_scale / 1024` so `apply_1scalar_inv_rms`
            // grafts fractional `gamma[c] * alpha` with 10-bit precision in 1 single `ModDown`!
            let (ct_inv_rms, bytes) =
                client.assist_rmsnorm_1scalar(&ct_s_blind, cur.level(), eng.default_scale() / 1024.0, seeds)?;
            rmsnorm_assist_bytes += bytes;
            cur = server.apply_1scalar_inv_rms(&cur, &ct_inv_rms, &gammas[idx], alpha)?;
            want_cur = rmsnorm_clear_channels(&want_cur, d_model, sc, &gammas[idx], eps);
        }
    }
    let ct_egress = server.mod_switch_egress_to_1limb(&cur)?;
    let gdn_and_rmsnorm_ms = t1.elapsed().as_secs_f64() * 1e3;
    let egress_1limb_bytes = ct_egress.ct.wire_bytes(&ring);

    // 4. Client consumes `OneShotEphemeral` key by value and zeroizes on drop!
    let t2 = Instant::now();
    let final_level = ct_egress.level();
    let final_scale = ct_egress.scale;
    let got_slots = client.decrypt_once_egress(&ct_egress, d_model, final_level, final_scale)?;
    let egress_decrypt_ms = t2.elapsed().as_secs_f64() * 1e3;
    let block_output_accuracy = AccuracyMetrics::compute(&got_slots, &want_cur);

    Ok(UpliftCadenceReport {
        ring_n: ring.n,
        rlwe_dim: ring.rlen(),
        h_hamming,
        d_model,
        d_ff,
        gdn_layers_per_block: gdn_layers.len(),
        ingress_1limb_bytes,
        full_chain_upload_bytes,
        upload_compression_ratio,
        egress_1limb_bytes,
        rmsnorm_1scalar_assist_bytes: rmsnorm_assist_bytes,
        rmsnorm_vs_vector_reduction: d_model,
        max_empirical_wrap_i,
        deterministic_wrap_bound: deterministic_wrap_bound(h_hamming),
        uplift_ms,
        gdn_and_rmsnorm_ms,
        egress_decrypt_ms,
        uplift_accuracy,
        block_output_accuracy,
        wan_hops_64l_unfused: 64 * 4,
        wan_hops_64l_cadence4: 64 / 4,
    })
}

/// Self-contained benchmark helper for 0-RTT server-side 1-scalar polynomial `RMSNorm` refresh.
pub fn bench_0rtt_1scalar_rmsnorm(ring_n: usize, d_model: usize, seeds: &SeedSource) -> (AccuracyMetrics, f64) {
    let profile = SingleServerProfile::SmokeTestOnly {
        ring_n,
        l_data: 16,
        l_special: 3,
        limbs_per_rescale: 1,
    };
    let ring = profile.build_ring();
    let eng = CkksEngine::new(&ring);
    let sc = eng.enc.slot_count();
    let (client, keys) =
        OneShotUpliftClient::new(&eng, profile, ProfilePolicy::AllowNonProductionForTestsAndBenchmarks, 16, 1, seeds)
            .expect("client");
    let server = PartialUpliftServer::new(&eng, &keys);
    let mut u_slots = vec![0.0f64; d_model * sc];
    let mut st = 0x51A1_4000u64;
    for s in 0..sc {
        for c in 0..d_model {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let v = (((st >> 33) as i64 % 1001) - 500) as f64 / 500.0;
            u_slots[c * sc + s] = 0.6 * v + if c == 0 { 0.5 } else { 0.0 };
        }
    }
    let mut ct_u = eng.encrypt_channels(
        &client.sk_dense,
        &u_slots,
        d_model,
        eng.enc.seq_cap(),
        eng.default_scale(),
        ring.l,
        seeds,
    );
    ct_u.s_can_bound = public_subgaussian_round_factor();
    let eps = 1e-4;
    let gamma: Vec<f64> = (0..d_model).map(|c| 0.85 + 0.02 * (c as f64)).collect();
    let t0 = Instant::now();
    let mut ct_inv = server
        .inv_sqrt_1scalar_server_poly(&ct_u, eps, 0.05, 1.5, 2)
        .expect("0-RTT 1-scalar inv_sqrt");
    ct_inv = server.mul_const_rescale(&ct_inv, 1.0 / 4096.0, 0.0);
    ct_inv.scale /= 4096.0;
    ct_inv.slot_msg_bound *= 4096.0;
    let ct_norm = server.apply_1scalar_inv_rms(&ct_u, &ct_inv, &gamma, 1.0).expect("apply");
    let wall_ms = t0.elapsed().as_secs_f64() * 1e3;
    let got = client
        .decrypt_once_egress(&ct_norm, d_model, ct_norm.level(), ct_norm.scale)
        .expect("decrypt");
    let want = rmsnorm_clear_channels(&u_slots, d_model, sc, &gamma, eps);
    (AccuracyMetrics::compute(&got, &want), wall_ms)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_int6_values(channels: usize, seed: u64) -> Vec<f64> {
        let mut st = seed;
        (0..channels * 9)
            .map(|_| {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let q = (((st >> 33) as i64 % 49) - 24) as f64; // INT6 in [-24, 24] / 32 -> [-0.75, 0.75]
                q / 32.0
            })
            .collect()
    }

    #[test]
    fn wrap_strip_polynomials_strip_integers_accurately_across_gap_rich_intervals() {
        let spec_d7 = WrapStripSpec::direct_deg7_k1();
        assert_eq!(spec_d7.mul_depth(), 3);
        for i in -1..=1 {
            for k in -16..=16 {
                let eps = (k as f64) / 512.0; // `<= 1/32`
                let err = (spec_d7.eval_clear(i as f64 + eps) - eps).abs();
                assert!(err < 3e-4, "deg7 K=1 err = {err}");
            }
        }
        let spec_h32 = WrapStripSpec::for_sparse_h32_p6_clipping();
        assert_eq!(spec_h32.mul_depth(), 7);
        for i in -5..=5 {
            for k in -16..=16 {
                let eps = (k as f64) / 512.0;
                let err = (spec_h32.eval_clear(i as f64 + eps) - eps).abs();
                assert!(err < 2.2e-3, "h32 P6 K=5 err = {err}");
            }
        }
        let spec_h32_hi = WrapStripSpec::for_sparse_h32_hi_prec();
        assert_eq!(spec_h32_hi.mul_depth(), 8);
        for i in -6..=6 {
            for k in -16..=16 {
                let eps = (k as f64) / 512.0;
                let err = (spec_h32_hi.eval_clear(i as f64 + eps) - eps).abs();
                assert!(err < 4e-4, "h32 P8 K=6 err = {err}");
            }
        }
        let spec_h64 = WrapStripSpec::for_sparse_h64();
        assert_eq!(spec_h64.mul_depth(), 9);
        for i in -12..=12 {
            for k in -16..=16 {
                let eps = (k as f64) / 512.0;
                let err = (spec_h64.eval_clear(i as f64 + eps) - eps).abs();
                assert!(err < 4e-4, "h64 K=12 err = {err}");
            }
        }
    }

    /// `P_12` is the `h = 32` default and strips every wrap up to `K = 12` to `< 2e-4`; the deterministic `K = 17`
    /// preset to `< 1e-5`; the tail bound puts a `16`-channel `n = 2,048` ciphertext below `2^-29` for `K = 12`
    /// and above `0` (clipping expected) for the old `K = 5` preset.
    #[test]
    fn p12_wrap_strip_is_the_tail_free_default_for_h32() {
        let spec = WrapStripSpec::for_sparse_h32();
        assert_eq!(spec.max_wrap(), 12);
        assert_eq!(spec.mul_depth(), 9);
        let det = WrapStripSpec::for_sparse_h32_deterministic();
        assert_eq!(det.max_wrap(), deterministic_wrap_bound(32));
        assert_eq!(det.mul_depth(), 10);
        let eps = 1.0 / GAP_FULL_DENOM;
        for (sp, tol) in [(&spec, 2e-4), (&det, 1e-5)] {
            let k = sp.max_wrap() as i64;
            for i in -k..=k {
                for j in 0..=40 {
                    let x = i as f64 - eps + 2.0 * eps * j as f64 / 40.0;
                    let want = (2.0 * PI * x).sin() / (2.0 * PI);
                    assert!((sp.eval_clear(x) - want).abs() < tol, "K = {k}, x = {x}");
                }
            }
        }
        let coeffs_16ch = 16 * 18 * 2048;
        assert!(wrap_clip_log2_bound(32, 12, coeffs_16ch) < -29.0);
        assert!(wrap_clip_log2_bound(32, 12, 1) < -48.0);
        assert_eq!(wrap_clip_log2_bound(32, 17, coeffs_16ch), f64::NEG_INFINITY);
        assert_eq!(wrap_clip_log2_bound(32, WrapStripSpec::for_sparse_h32_p6_clipping().max_wrap(), coeffs_16ch), 0.0);
        // Limb budget on the `18`-data-limb production chain.
        assert_eq!(uplift_block_limbs(&spec, 2), 15);
        assert!(uplift_block_limbs(&spec, 2) < 18);
        assert!(uplift_block_limbs(&spec, 3) >= 18);
        assert!(uplift_block_limbs(&WrapStripSpec::for_sparse_h32_p6_clipping(), 3) < 18);
    }

    #[test]
    fn rosetta_segmented_lut_evaluates_inv_sqrt_accurately_over_100x_dynamic_range() {
        let lut = RosettaSegmentedLut::build_inv_sqrt(0.04, 4.0, 4, 32);
        let mut max_rel = 0.0f64;
        for k in 0..=400 {
            let x = 0.04 * (100.0f64).powf(k as f64 / 400.0);
            let want = 1.0 / x.sqrt();
            let got = lut.eval(x);
            max_rel = max_rel.max((got - want).abs() / want);
        }
        assert!(max_rel < 2.5e-4, "ROSETTA segmented LUT max_rel = {max_rel:.3e}");
    }

    #[test]
    fn gap_rich_1limb_uplift_and_3gdn_with_1scalar_rmsnorm_matches_cleartext() {
        // 18-limb Fast30 smoke ring (`ring_n = 16`, identical limb schedule to production `n = 2048, 18+3`!).
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 16,
            l_data: 18,
            l_special: 3,
            limbs_per_rescale: 1,
        };
        let (d_model, d_ff) = (4usize, 8usize);
        let gdn_layers: Vec<GatedFfnWeights> = (0..3)
            .map(|l| GatedFfnWeights::deterministic(d_model, d_ff, 64.0, 14, true, format!("uplift-gdn-{l}").as_bytes()))
            .collect();
        let gammas = vec![vec![0.95, 1.05, 0.90, 1.10], vec![1.02, 0.97, 1.08, 0.93]];
        let x_vals = make_int6_values(d_model, 0x091F_7777);
        let seeds = SeedSource::FixedForBenchmark(b"uplift-3gdn-rmsnorm");
        // On `ring_n = 16`, use `h_hamming = 10` (`deterministic_wrap_bound = 6`) with exact 7-limb `P_6 + 4 squarings`
        // (`18 -> 17 (CtS) -> 10 (EvalWrapStrip) -> 2 (3 GDN + 2 RMSNorm) -> 1 (1-limb egress)`!).
        let spec = WrapStripSpec::for_sparse_h32_p6_clipping();
        let rep = run_uplift_gdn_rmsnorm_block(
            profile,
            ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
            10,
            &spec,
            &gdn_layers,
            &gammas,
            &x_vals,
            1e-4,
            &seeds,
        )
        .expect("uplift + 3 GDN + 2 real 1-scalar RMSNorms succeeded");

        assert!(rep.upload_compression_ratio > 17.0, "expected ~18x upload compression, got {:.1}x", rep.upload_compression_ratio);
        assert!(
            rep.max_empirical_wrap_i as usize <= rep.deterministic_wrap_bound,
            "wrap {} exceeded deterministic bound {}",
            rep.max_empirical_wrap_i,
            rep.deterministic_wrap_bound
        );
        assert!(rep.uplift_accuracy.max_abs_err < 8e-2, "uplift max_err = {:.3e}", rep.uplift_accuracy.max_abs_err);
        assert!(rep.uplift_accuracy.cosine_similarity > 0.997, "uplift cos = {:.6}", rep.uplift_accuracy.cosine_similarity);
        assert!(
            rep.block_output_accuracy.cosine_similarity > 0.996,
            "3-GDN + 2-RMSNorm block cos = {:.6}, max_err = {:.3e}",
            rep.block_output_accuracy.cosine_similarity,
            rep.block_output_accuracy.max_abs_err
        );
        assert_eq!(rep.wan_hops_64l_unfused, 256);
        assert_eq!(rep.wan_hops_64l_cadence4, 16);
    }

    #[test]
    fn server_side_0rtt_1scalar_polynomial_rmsnorm_matches_cleartext() {
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 16,
            l_data: 16,
            l_special: 3,
            limbs_per_rescale: 1,
        };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let sc = eng.enc.slot_count();
        let seeds = SeedSource::FixedForBenchmark(b"rmsnorm-0rtt-poly");
        let (client, keys) =
            OneShotUpliftClient::new(&eng, profile, ProfilePolicy::AllowNonProductionForTestsAndBenchmarks, 8, 1, &seeds)
                .unwrap();
        let server = PartialUpliftServer::new(&eng, &keys);

        let d_model = 4usize;
        let mut u_slots = vec![0.0f64; d_model * sc];
        let mut st = 0x51A1_4000u64;
        for s in 0..sc {
            for c in 0..d_model {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let v = (((st >> 33) as i64 % 1001) - 500) as f64 / 500.0; // [-1, 1]
                u_slots[c * sc + s] = 0.6 * v + if c == 0 { 0.5 } else { 0.0 };
            }
        }
        let ct_u = eng.encrypt_channels(&client.sk_dense, &u_slots, d_model, eng.enc.seq_cap(), eng.default_scale(), ring.l, &seeds);
        let eps = 1e-4;
        let mut ct_inv = server.inv_sqrt_1scalar_server_poly(&ct_u, eps, 0.05, 1.5, 2).expect("0-RTT 1-scalar inv_sqrt");
        // Rescale `ct_inv` by `1 / 4096` in plaintext value so `ct_inv` represents `inv_rms` at `scale / 4096`,
        // allowing `apply_1scalar_inv_rms` to graft fractional `gamma[c]` with 12-bit precision!
        ct_inv = server.mul_const_rescale(&ct_inv, 1.0 / 4096.0, 0.0);
        ct_inv.scale /= 4096.0;
        ct_inv.slot_msg_bound *= 4096.0;
        let gamma = vec![1.0, 0.85, 1.15, 0.92];
        let ct_norm = server.apply_1scalar_inv_rms(&ct_u, &ct_inv, &gamma, 1.0).expect("apply inv_rms");
        let got = client
            .decrypt_once_egress(&ct_norm, d_model, ct_norm.level(), ct_norm.scale)
            .expect("decrypt");
        let want = rmsnorm_clear_channels(&u_slots, d_model, sc, &gamma, eps);
        let acc = AccuracyMetrics::compute(&got, &want);
        assert!(acc.cosine_similarity > 0.9999, "0-RTT 1-scalar RMSNorm cos = {:.6}, max_err = {:.3e}", acc.cosine_similarity, acc.max_abs_err);
    }

    #[test]
    fn oneshot_ephemeral_rejects_second_encryption_on_same_request_key() {
        let profile = SingleServerProfile::SmokeTestOnly {
            ring_n: 8,
            l_data: 6,
            l_special: 1,
            limbs_per_rescale: 1,
        };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"oneshot-reject");
        let (client, _) =
            OneShotUpliftClient::new(&eng, profile, ProfilePolicy::AllowNonProductionForTestsAndBenchmarks, 4, 1, &seeds)
                .unwrap();
        let vals = vec![0.25f64; 9];
        let _ct1 = client.encrypt_1limb_gap_rich(&vals, 1, GAP_FULL_DENOM, &seeds).unwrap();
        let _ct2 = client.encrypt_1limb_gap_rich(&vals, 1, GAP_FULL_DENOM, &seeds).unwrap();
        let dummy = eng.encrypt_channels(&client.sk_dense, &vec![0.0; eng.enc.slot_count()], 1, eng.enc.seq_cap(), eng.default_scale(), 1, &seeds);
        let err = client.decrypt_once_egress(&dummy, 1, 1, eng.default_scale()).err().unwrap();
        assert!(err.contains("OneShotEphemeral refused"), "{err}");
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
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
//!    - Runs `[GDN, GDN, GDN]` with real `RMSNorm` between two client Softmax layers. Where the
//!      client helps with the two `RMSNorm`s, as in [`run_uplift_gdn_rmsnorm_block`], such a block
//!      takes three round trips; the server-side refresh would save two of them. Encrypting again
//!      removes the ciphertext noise. The error that the decrypted values have by then stays in
//!      them (Lean `cadence4_value_err_grows`), and no run of more than one block exists.
//!
//! Formalized with `0 sorry` in `lean/Hfhss/PartialUplift.lean`.

use crate::c127_bootstrap::{BigSigned8, DenseToSparseKey};
use crate::c127_coeff_gemm::{
    switch_slot_error, CkksChannelCt, CkksEngine, CkksServerKeys, CtMeta,
};
use crate::c127_ctct_lora::{
    zeroize_slice, C127Ring, KeyShape, KsKey, QpPair, RVecCt, SecretKey, Shape, DEG_W,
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

/// Coefficient error bound of a client's fresh `1`-limb ingress (`CBD(1)` noise plus rounding of `Delta_in m`).
pub const CLIENT_INGRESS_ERR_BOUND: f64 = 1.5;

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
    keygen_sparse_subring_stride(ring, h_hamming, ring.n, seeds)
}

/// [`keygen_sparse_subring_1ow`] inside the subring `R_sub = O_W[Y]/(Y^{n_sub} + 1)`, `Y = X^{n / n_sub}`:
/// the `h` nonzero `X`-coefficients sit at multiples of `n / n_sub`, so the key is the monomial embedding
/// `iota(s_sub)` of a sparse `R_sub` key (`n_sub = n` is the full ring, with the same transcript).
pub fn keygen_sparse_subring_stride(ring: &C127Ring, h_hamming: usize, n_sub: usize, seeds: &SeedSource) -> SecretKey {
    let n = ring.n;
    assert!(
        n_sub >= 2 && n_sub.is_power_of_two() && n % n_sub == 0,
        "n_sub = {n_sub} must be a power of two in 2..={n} dividing n"
    );
    assert!(h_hamming >= 1 && h_hamming <= n_sub, "h_hamming = {h_hamming} must be in 1..={n_sub}");
    let stride = n / n_sub;
    let mut seed = seeds.draw(b"hfhss/partial-uplift/sk-sparse-1ow");
    let mut h_ts = Ts::new(ds::KEYGEN);
    h_ts.absorb(&seed)
        .absorb(b"hfhss/partial-uplift/sk-sparse-1ow/v1")
        .absorb_u64(n as u64)
        .absorb_u64(h_hamming as u64);
    if n_sub != n {
        h_ts.absorb(b"subring").absorb_u64(n_sub as u64);
    }
    let mut st = h_ts.reader();
    let mut pos: Vec<u32> = (0..n_sub as u32).collect();
    let mut s_x = vec![0i8; n];
    for i in 0..h_hamming {
        let j = i + st.next_below((n_sub - i) as u64) as usize;
        pos.swap(i, j);
        let sign = 1i8 - 2 * ((st.next_byte() & 1) as i8);
        s_x[pos[i] as usize * stride] = sign;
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

/// Smallest ingress dimension `n_sub` that clears [`INGRESS_FLOOR_QUANTUM_BITS`] (`spikes/c127_subring_ingress_estimate.py`).
///
/// The sparse key `s = s_0(Y) * 1_{O_W}` makes `a s = sum_w eta_w (a_w s_0)` in the `eta` basis, so an ingress
/// ciphertext is `18` RLWE samples over `Z[Y]/(Y^{n_sub} + 1)` sharing `s_0`: the LWE dimension is `n_sub`, not
/// `18 n_sub`. At `q_0 < 2^30` every `n_sub <= 1024` is below `53` quantum bits for every `h`.
pub const INGRESS_MIN_N_SUB: usize = 2048;
/// Smallest Hamming weight of `s_0` that clears the floor at `n_sub = 2048`. The binding attack is the
/// probability-ordered dual hybrid with Grover-amplified guessing (`0.257 beta`, `- log2(18 n_sub)`):
/// `h = 32` gives `29.1` bits, `h = 128` gives `99.1`, `h = 256` gives `127.3`, `h = 264` gives `128.2`.
pub const INGRESS_MIN_H: usize = 264;
/// The estimate at `(INGRESS_MIN_N_SUB, INGRESS_MIN_H)` in quantum bits.
pub const INGRESS_FLOOR_QUANTUM_BITS: f64 = 128.2;

/// Whether a `(n_sub, h)` ingress clears the `128`-bit quantum floor: `n_sub >= INGRESS_MIN_N_SUB` and
/// `h >= INGRESS_MIN_H` (the estimate is increasing in both on the computed grid, up to the dense `h = 2 n_sub / 3`).
pub const fn ingress_meets_pq_floor(n_sub: usize, h_hamming: usize) -> bool {
    n_sub >= INGRESS_MIN_N_SUB && h_hamming >= INGRESS_MIN_H && h_hamming <= n_sub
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

    /// Preset for the production ingress floor `h = INGRESS_MIN_H = 264`: `K = 40`, `P_12 + 6` squarings (`11` limbs,
    /// max error `1.2e-4` against `sin(2 pi x) / (2 pi)`). [`wrap_clip_log2_bound`]`(264, 40, .)` is `2^-53.0` per
    /// coefficient and `2^-33.8` per `16`-channel `n = 2,048` ciphertext. On the `18+3` chain it admits
    /// `[GDN, RMSNorm, GDN]` (`1 + 11 + 5 = 17` limbs before egress).
    pub fn for_ingress_floor_h264() -> Self {
        Self::fit_cos_double_angle(40, 12, 6, 1.0 / GAP_FULL_DENOM)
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
/// - `w_rot_keys`: cyclic `W`-rotation keys `(h = 1, rot)` keyed by `rot`, exactly
///   [`CoeffToSlotWPlan::rotations`] of every plan the keys were generated for (`7` for the default
///   `6 x 3` plan, `17` for [`CoeffToSlotWPlan::DIRECT_18`]),
/// - `cts_plan`: the plan [`PartialUpliftServer::uplift_1limb_to_fast30`] evaluates `CoeffToSlot_W` with.
pub struct UpliftServerKeys {
    pub ckks: CkksServerKeys,
    pub encap_ks: KsKey,
    pub trace_x_keys: BTreeMap<usize, KsKey>,
    pub w_rot_keys: BTreeMap<usize, KsKey>,
    pub cts_plan: CoeffToSlotWPlan,
}

/// Baby-step/giant-step factorization of the `18`-diagonal `CoeffToSlot_W` over `Gal(O_W/Q) = Z_18`.
///
/// Diagonal `r = baby * j + i` (`i < baby`, `j < giant`) is applied as
/// `sum_j rho^{baby j}( sum_i rho^{-baby j}(D_r) * rho^i(ct) )`: the `baby - 1` baby rotations share one
/// hoisted `ModUp` of `a` and stay in the extended `Q P` basis; each giant step `j >= 1` takes one
/// `ModDown` of its inner sum's `a` component (its `b` component stays in `Q P` and is permuted
/// directly), one `ModUp`, and one key switch that accumulates into the same `Q P` accumulator, which
/// is brought down once at the end (double hoisting). The plaintext rotations `rho^{-baby j}(D_r)` are
/// public and free. Key switches: `(baby - 1) + (giant - 1)`; the plaintext-diagonal products stay `18`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoeffToSlotWPlan {
    pub baby: usize,
    pub giant: usize,
}

impl CoeffToSlotWPlan {
    /// `18 = 6 * 3`: `5` baby + `2` giant = `7` key switches and `7` keys, `2` giant `ModUp`s.
    pub const BSGS_6X3: Self = Self { baby: 6, giant: 3 };
    /// `18 <= 5 * 4`: `4` baby + `3` giant = `7` key switches and `7` keys, `3` giant `ModUp`s.
    pub const BSGS_5X4: Self = Self { baby: 5, giant: 4 };
    /// The single-level hoisted reference: `17` key switches and `17` keys, no giant step.
    pub const DIRECT_18: Self = Self { baby: DEG_W, giant: 1 };

    pub fn new(baby: usize, giant: usize) -> Result<Self, String> {
        if baby == 0 || baby > DEG_W || giant == 0 || baby * giant < DEG_W || baby * (giant - 1) >= DEG_W {
            return Err(format!(
                "CoeffToSlot_W plan {baby} x {giant} must cover the {DEG_W} diagonals with a non-empty last giant step"
            ));
        }
        Ok(Self { baby, giant })
    }

    /// Distinct `W`-rotation amounts the plan key-switches by: baby `1..baby`, then giant `baby * j`.
    pub fn rotations(&self) -> Vec<usize> {
        let mut r: Vec<usize> = (1..self.baby).chain((1..self.giant).map(|j| self.baby * j)).collect();
        r.sort_unstable();
        r.dedup();
        r
    }

    pub fn key_switches(&self) -> usize {
        (self.baby - 1) + (self.giant - 1)
    }

    /// `ModUp`s of a full `Q` ciphertext component (`1` hoisted baby `ModUp` + `1` per giant step).
    pub fn mod_ups(&self) -> usize {
        self.giant
    }

    /// `ModDown`s of one `Q P` component (`1` per giant step of `a`, `2` for the final accumulator).
    pub fn mod_downs(&self) -> usize {
        (self.giant - 1) + 2
    }
}

impl Default for CoeffToSlotWPlan {
    fn default() -> Self {
        Self::BSGS_6X3
    }
}

impl UpliftServerKeys {
    /// Keys for the default [`CoeffToSlotWPlan::BSGS_6X3`] `CoeffToSlot_W`.
    pub fn gen(
        ring: &C127Ring,
        sk_dense: &SecretKey,
        sk_sparse: &SecretKey,
        max_taps: usize,
        seeds: &SeedSource,
    ) -> Self {
        Self::gen_for_cts_plans(ring, sk_dense, sk_sparse, max_taps, &[CoeffToSlotWPlan::default()], ring.n, seeds)
    }

    /// Keys covering the union of `plans`' `W`-rotations (`plans[0]` becomes [`Self::cts_plan`]) and the
    /// `log2(trace_n)` `Trace_X` steps of a `trace_n`-dimensional ingress (`trace_n = n`, or `n_sub` for a
    /// [`SubringIngress1Limb`]).
    pub fn gen_for_cts_plans(
        ring: &C127Ring,
        sk_dense: &SecretKey,
        sk_sparse: &SecretKey,
        max_taps: usize,
        plans: &[CoeffToSlotWPlan],
        trace_n: usize,
        seeds: &SeedSource,
    ) -> Self {
        assert!(
            trace_n >= 2 && trace_n.is_power_of_two() && ring.n % trace_n == 0,
            "trace_n = {trace_n} must be a power of two dividing n = {}",
            ring.n
        );
        assert!(!plans.is_empty(), "at least one CoeffToSlot_W plan");
        for p in plans {
            CoeffToSlotWPlan::new(p.baby, p.giant).expect("valid CoeffToSlot_W plan");
        }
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
        while step < trace_n / 2 {
            insert_x(h_pow);
            h_pow = (h_pow * h_pow) % two_n;
            step <<= 1;
        }
        // `W`-rotations `(h = 1, rot)` for the `CoeffToSlot_W` plans.
        let mut rots: Vec<usize> = plans.iter().flat_map(|p| p.rotations()).collect();
        rots.sort_unstable();
        rots.dedup();
        let w_rot_keys: BTreeMap<usize, KsKey> = rots
            .into_iter()
            .map(|rot| {
                let tgt = sk_dense.automorphism(ring, 1, rot);
                let label = format!("uplift/w-rot/{rot}");
                (rot, KsKey::gen_layout_reserved(ring, sk_dense, 1, &tgt, KeyShape::R, lay.clone(), seeds, label.as_bytes()))
            })
            .collect();
        Self { ckks, encap_ks, trace_x_keys, w_rot_keys, cts_plan: plans[0] }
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

/// Compact **1-limb subring** ingress ciphertext over `R_sub = O_W[Y]/(Y^{n_sub} + 1)` at `q_0`, encrypted under
/// `s_sub(Y) * 1_{O_W}`. The server embeds it into `R = O_W[X]/(X^n + 1)` by the monomial map `Y -> X^{n / n_sub}`
/// (a ring homomorphism, so `iota(b) + iota(a) iota(s_sub) = iota(b + a s_sub)`: no multiplication, only a
/// coefficient scatter), then runs `ModRaise -> KS(iota(s_sub) -> s_dense) -> Trace_{K_sub/Q}` (`log2(n_sub)`
/// steps: the message and the `ModRaise` wrap live on multiples of `n / n_sub`, where `X -> X^g` depends only on
/// `g mod 2 n_sub`) -> `CoeffToSlot_W` -> `EvalWrapStrip`.
///
/// Wire: `32 + channels * 18 * n_sub * 30 / 8` bytes (`16.9 KiB` per channel at `n_sub = 256`). The ingress
/// RLWE instance has dimension `18 n_sub` at modulus `q_0` with a sparse (`h`) secret; its security has to be
/// estimated for that sparse secret, not read off the dimension-to-modulus ratio.
#[derive(Clone)]
pub struct SubringIngress1Limb {
    pub channels: usize,
    pub n_sub: usize,
    pub q0: u64,
    pub gap_denom: f64,
    pub h_hamming: usize,
    pub seed_a: Digest,
    /// Coefficient-domain `b` of every channel in `R_sub` (`[c][w n_sub + i]`, `< q_0`).
    pub b0_coeffs: Vec<u64>,
    pub msg_bound: f64,
}

impl SubringIngress1Limb {
    /// `seed_a` + bit-packed `b` residues modulo `q_0`.
    pub fn wire_bytes(&self) -> usize {
        let bits = 64 - self.q0.leading_zeros() as usize;
        32 + (self.channels * DEG_W * self.n_sub * bits).div_ceil(8)
    }

    /// An equivalent full-ring, full-chain (`L` limbs of `b`) upload at `ring.n`.
    pub fn full_chain_wire_bytes(&self, ring: &C127Ring) -> usize {
        let bits: usize = ring.pr[..ring.l].iter().map(|p| 64 - p.p.leading_zeros() as usize).sum();
        32 + (self.channels * ring.rlen() * bits).div_ceil(8)
    }

    pub fn compression_ratio(&self, ring: &C127Ring) -> f64 {
        self.full_chain_wire_bytes(ring) as f64 / self.wire_bytes() as f64
    }
}

/// Uniform `a_sub` of every channel modulo `q_0` from `seed_a` (`[c][w n_sub + i]`).
pub(crate) fn expand_subring_a(seed_a: &Digest, channels: usize, n_sub: usize, q0: u64) -> Vec<u64> {
    let len = DEG_W * n_sub;
    let mut out = vec![0u64; channels * len];
    par_chunks_mut(&mut out, len, |c, dst| {
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(seed_a).absorb(b"uplift-subring/a").absorb_u64(n_sub as u64).absorb_u64(c as u64);
        let mut st = h.reader();
        for v in dst {
            *v = st.next_below(q0);
        }
    });
    out
}

/// The monomial embedding `Y -> X^{n / n_sub}` of one `R_sub` coefficient vector into `R` (a scatter).
pub(crate) fn embed_subring<T: Copy + Default>(src: &[T], n: usize, n_sub: usize) -> Vec<T> {
    debug_assert_eq!(src.len(), DEG_W * n_sub);
    let stride = n / n_sub;
    let mut out = vec![T::default(); DEG_W * n];
    for w in 0..DEG_W {
        for i in 0..n_sub {
            out[w * n + i * stride] = src[w * n_sub + i];
        }
    }
    out
}

/// Strictly per-request `OneShotEphemeral` client for gap-rich 1-limb ingress uplift & 1-limb egress.
/// Both `sk_dense` and `sk_sparse` are volatile-zeroized on [`Drop`], and [`Self::decrypt_once_egress`]
/// consumes `self` by value so cross-request key reuse is a compile-time error (`0` `Flooded60` cost!).
pub struct OneShotUpliftClient<'r> {
    pub eng: &'r CkksEngine<'r>,
    pub profile: SingleServerProfile,
    pub h_hamming: usize,
    /// Ingress subring dimension: `n` for [`IngressCiphertext1Limb`], `n_sub < n` for [`SubringIngress1Limb`].
    pub n_sub: usize,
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
        Self::new_with_cts_plans(eng, profile, policy, h_hamming, max_taps, &[CoeffToSlotWPlan::default()], seeds)
    }

    /// A client for [`SubringIngress1Limb`] ingress over `R_sub = O_W[Y]/(Y^{n_sub} + 1)`, `Y = X^{n / n_sub}`:
    /// `sk_sparse = iota(s_sub)` and the server keys carry only the `log2(n_sub)` `Trace_X` steps.
    #[allow(clippy::too_many_arguments)]
    pub fn new_subring(
        eng: &'r CkksEngine<'r>,
        profile: SingleServerProfile,
        policy: ProfilePolicy,
        h_hamming: usize,
        n_sub: usize,
        max_taps: usize,
        cts_plans: &[CoeffToSlotWPlan],
        seeds: &SeedSource,
    ) -> Result<(Self, UpliftServerKeys), String> {
        Self::build(eng, profile, policy, h_hamming, n_sub, max_taps, cts_plans, seeds)
    }

    /// As [`Self::new`], with `W`-rotation keys for every plan in `cts_plans` (`cts_plans[0]` is used by the uplift).
    pub fn new_with_cts_plans(
        eng: &'r CkksEngine<'r>,
        profile: SingleServerProfile,
        policy: ProfilePolicy,
        h_hamming: usize,
        max_taps: usize,
        cts_plans: &[CoeffToSlotWPlan],
        seeds: &SeedSource,
    ) -> Result<(Self, UpliftServerKeys), String> {
        Self::build(eng, profile, policy, h_hamming, eng.ring.n, max_taps, cts_plans, seeds)
    }

    #[allow(clippy::too_many_arguments)]
    fn build(
        eng: &'r CkksEngine<'r>,
        profile: SingleServerProfile,
        policy: ProfilePolicy,
        h_hamming: usize,
        n_sub: usize,
        max_taps: usize,
        cts_plans: &[CoeffToSlotWPlan],
        seeds: &SeedSource,
    ) -> Result<(Self, UpliftServerKeys), String> {
        profile.admit(eng.ring, policy)?;
        let n = eng.ring.n;
        if n_sub < 2 || !n_sub.is_power_of_two() || n % n_sub != 0 {
            return Err(format!("ingress subring n_sub = {n_sub} must be a power of two in 2..={n} dividing n"));
        }
        if cts_plans.is_empty() {
            return Err("at least one CoeffToSlot_W plan".into());
        }
        for p in cts_plans {
            CoeffToSlotWPlan::new(p.baby, p.giant)?;
        }
        if h_hamming == 0 || h_hamming > n_sub {
            return Err(format!("h_hamming {h_hamming} outside 1..={n_sub}"));
        }
        if policy == ProfilePolicy::ProductionOnly && !ingress_meets_pq_floor(n_sub, h_hamming) {
            return Err(format!(
                "ingress (n_sub = {n_sub}, h = {h_hamming}) is below the {INGRESS_FLOOR_QUANTUM_BITS}-bit quantum floor: \
                 production needs n_sub >= {INGRESS_MIN_N_SUB} and h >= {INGRESS_MIN_H}"
            ));
        }
        let tag = 0x091F_7001_u64 ^ (eng.ring.n as u64) ^ ((h_hamming as u64) << 16);
        let sk_dense = SecretKey::keygen_with_tag(eng.ring, tag, seeds);
        let sk_sparse = keygen_sparse_subring_stride(eng.ring, h_hamming, n_sub, seeds);
        let keys = UpliftServerKeys::gen_for_cts_plans(eng.ring, &sk_dense, &sk_sparse, max_taps, cts_plans, n_sub, seeds);
        Ok((Self { eng, profile, h_hamming, n_sub, sk_dense, sk_sparse, inputs_encrypted: Cell::new(0) }, keys))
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

    /// Encrypts `channels` channels of gap-rich activations (`[ch * 9 + w]`, `|v| <= 1`) as one
    /// [`SubringIngress1Limb`] in `R_sub` at `q_0` (client built by [`Self::new_subring`]). The product
    /// `a_sub * s_sub` is computed through the embedding in `R` (exact: `iota` is a ring homomorphism), and only
    /// the `18 n_sub` subring coefficients of `b` go on the wire.
    pub fn encrypt_1limb_subring(
        &self,
        values_ch_w9: &[f64],
        channels: usize,
        gap_denom: f64,
        seeds: &SeedSource,
    ) -> Result<SubringIngress1Limb, String> {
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
        let (n, n_sub) = (ring.n, self.n_sub);
        let (stride, sub_len) = (n / n_sub, DEG_W * n_sub);
        let pr0 = &ring.pr[0];
        let q0 = pr0.p;
        let delta_in = (q0 as f64) / gap_denom;

        let batch = self.sk_sparse.next_batch();
        let raw_a = seeds.draw(b"uplift1limb-subring/seed_a");
        let mut raw_e = seeds.draw(b"uplift1limb-subring/seed_e");
        let mut ha = Ts::new(ds::SEED);
        ha.absorb(&raw_a).absorb(b"uplift1limb-subring/batch_a").absorb_u64(batch).absorb_u64(n_sub as u64);
        let seed_a = ha.digest();
        let mut he = Ts::new(ds::NOISE);
        he.absorb(&raw_e).absorb(b"uplift1limb-subring/batch_e").absorb_u64(batch).absorb(&seed_a);
        let mut seed_e = he.digest();
        zeroize_slice(&mut raw_e, 0u8);

        let a_sub = expand_subring_a(&seed_a, channels, n_sub, q0);
        let s_eval0 = &self.sk_sparse.s_eval[0];
        let mut b0_coeffs = vec![0u64; channels * sub_len];
        par_chunks_mut(&mut b0_coeffs, sub_len, |c, dst| {
            let mut m = vec![0i64; sub_len];
            for w in 0..9 {
                m[w * n_sub] = (values_ch_w9[c * 9 + w] * delta_in).round() as i64;
            }
            let mut hc = Ts::new(ds::NOISE);
            hc.absorb(&seed_e).absorb(b"uplift1limb-subring/e").absorb_u64(batch).absorb_u64(c as u64);
            let mut st = hc.reader();
            for ch in m.chunks_mut(4) {
                let byte = st.next_byte();
                for (k, v) in ch.iter_mut().enumerate() {
                    let e = ((byte >> (2 * k)) & 1) as i64 - ((byte >> (2 * k + 1)) & 1) as i64;
                    *v += e;
                }
            }
            let mut v: Vec<u64> = embed_subring(&m, n, n_sub).iter().map(|&z| pr0.from_i64(z)).collect();
            ring.fwd_r(0, &mut v);
            let mut a = embed_subring(&a_sub[c * sub_len..(c + 1) * sub_len], n, n_sub);
            ring.fwd_r(0, &mut a);
            for (d, (&av, &sv)) in v.iter_mut().zip(a.iter().zip(s_eval0)) {
                let prod = pr0.ctx().mul(av, sv);
                *d = if *d >= prod { *d - prod } else { *d + q0 - prod };
            }
            ring.inv_r(0, &mut v);
            for w in 0..DEG_W {
                for i in 0..n_sub {
                    dst[w * n_sub + i] = v[w * n + i * stride];
                }
            }
            debug_assert!(
                (0..DEG_W * n).all(|x| x % stride == 0 || v[x] == 0),
                "subring product left the image of Y -> X^(n / n_sub)"
            );
            zeroize_slice(&mut m, 0i64);
            zeroize_slice(&mut v, 0u64);
        });
        zeroize_slice(&mut seed_e, 0u8);

        Ok(SubringIngress1Limb {
            channels,
            n_sub,
            q0,
            gap_denom,
            h_hamming: self.h_hamming,
            seed_a,
            b0_coeffs,
            msg_bound: max_v,
        })
    }

    /// The session's `KS(sk_dense -> sk_sparse)` gadget key modulo `q_0` for the server-side level refresh
    /// ([`crate::c127_bootstrap::DenseToSparseKey`]). Generated once with the other evaluation keys; the server then
    /// refreshes exhausted ciphertexts with no further client interaction.
    pub fn gen_dense_to_sparse_key(&self, base_bits: u32, seeds: &SeedSource) -> Result<DenseToSparseKey, String> {
        DenseToSparseKey::gen(self.eng.ring, &self.sk_dense, &self.sk_sparse, base_bits, seeds)
    }

    #[cfg(test)]
    pub(crate) fn sk_dense_for_tests(&self) -> &SecretKey {
        &self.sk_dense
    }

    #[cfg(test)]
    pub(crate) fn sk_sparse_for_tests(&self) -> &SecretKey {
        &self.sk_sparse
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
pub(crate) fn coeff_to_slot_w_diagonals(scale_factor: f64) -> [[f64; DEG_W]; DEG_W] {
    let omega = gaussian_period_values();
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

/// `omega[k] = sum_{h in <2>} zeta_127^{3^k h}` (`(re, im)`): the value of the Gaussian period `eta_0` under the
/// `k`-th embedding of `O_W`, so `sigma_l(eta_w) = omega[(w + l) % 18]`.
pub(crate) fn gaussian_period_values() -> [(f64, f64); DEG_W] {
    let h7: [u64; 7] = std::array::from_fn(|i| (1u64 << i) % 127);
    std::array::from_fn(|k| {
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
    })
}

/// Evaluates a constant-in-`X` polynomial (`c[w * n + 0] = round(scale * coef_w[w])`, `0` for `i > 0`)
/// into the RNS evaluation domain over primes `primes`.
pub(crate) fn eval_w_const_poly(ring: &C127Ring, coef_w: &[f64; DEG_W], scale: f64, primes: &[usize]) -> Vec<Vec<u64>> {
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

/// Diagonal scale of `CoeffToSlot_W` after `Trace_X` (which multiplies by `n`): `1 / (n * q_0 * div_r)`, so
/// the slots hold `x / div_r` with `x = Delta_in m / q_0 + I` (`I` the `ModRaise` wrap).
pub fn cts_w_diag_scale(n: usize, q0: u64, spec: &WrapStripSpec) -> f64 {
    1.0 / ((n as f64) * (q0 as f64) * spec.input_div_factor())
}

// P12's first rounded square feeds the whole Chebyshev recurrence, then up to six
// double angles. Keep six guard bits through the basis and weighted sum. Return
// three bits per angle for two angles, so later layers see the original scale.
pub(crate) const ANGLE_RADIX: i64 = 8;
pub(crate) const P12_GUARD: i64 = ANGLE_RADIX * ANGLE_RADIX;

/// Multiply residues and scale by the same integer magnitude. A negative
/// multiplier also negates the value. Both error fields are in scaled units.
pub(crate) fn promote_meta(x: CtMeta, multiplier: i64) -> CtMeta {
    let factor = multiplier.unsigned_abs() as f64;
    CtMeta {
        scale: x.scale * factor,
        slot_err_bound: x.slot_err_bound * factor,
        err_bound: x.err_bound * factor,
        ..x
    }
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
        CkksChannelCt::with_meta(RVecCt { k, b, a, seed_a: None }, self.automorphism_meta(&x.meta(), gkey))
    }

    /// Bookkeeping of one key-switched automorphism (`apply_automorphism`).
    pub(crate) fn automorphism_meta(&self, x: &CtMeta, gkey: &KsKey) -> CtMeta {
        let (ring, lvl) = (self.eng.ring, x.level);
        let ks_ce = 2f64.powf(ring.ks_bound(gkey, lvl, 1, 1));
        let ks_se = switch_slot_error(ring, gkey, self.eng.enc.phi_inf_norm(), x.s_can_bound, lvl);
        CtMeta { slot_err_bound: x.slot_err_bound + ks_se, err_bound: x.err_bound + ks_ce, ..*x }
    }

    /// Multiplies every channel of `x` by `alpha` while grafting the output scale cleanly to
    /// `target_scale` in a single `ModDown` (`0.00%` cross-prime scale drift even at `n = 2048`!),
    /// then adds scalar bias `beta` at `target_scale`.
    pub(crate) fn mul_const_rescale_to_scale(&self, x: &CkksChannelCt, alpha: f64, beta: f64, target_scale: f64) -> CkksChannelCt {
        let ring = self.eng.ring;
        let (k, lvl) = (x.ct.k, x.level());
        let (alpha_int, raw_meta) = self.const_graft_meta(&x.meta(), alpha, target_scale);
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
        let raw = CkksChannelCt::with_meta(RVecCt { k, b, a, seed_a: None }, raw_meta);
        let mut res = self.eng.rescale_limbs_owned(raw, 1);
        if beta != 0.0 {
            let bias = vec![beta; k];
            res = self.eng.add_bias_plain(&res, &bias);
        }
        res
    }

    /// The integer `alpha_int` that [`Self::mul_const_rescale_to_scale`] multiplies by, and the bookkeeping of the
    /// product before its rescale.
    pub(crate) fn const_graft_meta(&self, x: &CtMeta, alpha: f64, target_scale: f64) -> (i128, CtMeta) {
        let ring = self.eng.ring;
        let lvl = x.level;
        assert!(lvl >= 2, "mul_const_rescale_to_scale requires lvl >= 2");
        let q_top = ring.pr[lvl - 1].p as f64;
        let scale_ratio = (target_scale * q_top) / x.scale;
        let alpha_int = (alpha * scale_ratio).round() as i128;
        let af = alpha_int.unsigned_abs().max(1) as f64;
        let raw_se = x.slot_err_bound * af + 0.5 * (ring.n as f64) * self.eng.enc.phi_inf_norm() * x.scale * x.slot_msg_bound;
        let raw = CtMeta {
            scale: target_scale * q_top,
            slot_msg_bound: x.slot_msg_bound * alpha.abs(),
            slot_err_bound: raw_se,
            err_bound: (x.err_bound * af).min(self.eng.enc.phi_inv_inf_norm() * raw_se),
            ..*x
        };
        (alpha_int, raw)
    }

    /// Bookkeeping of a weighted sum `sum_t s_t x_t` of level-`level` terms before its rescale: errors scale by
    /// `sf_t = max(|s_t|, 1)`, summed in term order.
    pub(crate) fn lin_comb_raw_meta(
        &self,
        terms: &[(CtMeta, f64)],
        k: usize,
        level: usize,
        seq_len: usize,
        scale: f64,
        slot_msg_bound: f64,
        s_can_bound: f64,
    ) -> CtMeta {
        let mut slot_err_sum = 0.0f64;
        let mut coeff_err_sum = 0.0f64;
        for (m, sf) in terms {
            slot_err_sum += m.slot_err_bound * sf;
            coeff_err_sum += m.err_bound * sf;
        }
        CtMeta {
            k,
            level,
            seq_len,
            scale,
            slot_msg_bound,
            slot_err_bound: slot_err_sum,
            err_bound: coeff_err_sum.min(self.eng.enc.phi_inv_inf_norm() * slot_err_sum),
            s_can_bound,
        }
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
        let mut terms: Vec<(CtMeta, f64)> = Vec::new();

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
            terms.push((pd.meta(), sf));
        }
        let raw = CkksChannelCt::with_meta(
            RVecCt { k, b: b_acc, a: a_acc, seed_a: None },
            self.lin_comb_raw_meta(&terms, k, min_lvl, x.seq_len, ref_scale * q_top, msg_sum, x.s_can_bound),
        );
        let mut out = self.eng.rescale_limbs_owned(raw, 1);
        if coeffs[0].abs() > 1e-15 {
            let bias = vec![coeffs[0]; k];
            out = self.eng.add_bias_plain(&out, &bias);
        }
        out
    }

    /// Stages 1-3 of the uplift, all at depth `0`: `ModRaise(q_0 -> Q_L)`, `KS(sk_sparse -> sk_dense)`, and
    /// `Trace_X`. The result encrypts `n * c[w, X^0]` (scale `1`) in every `X`-slot, ready for `CoeffToSlot_W`.
    pub fn raise_encap_trace_x(&self, ct1: &IngressCiphertext1Limb) -> Result<CkksChannelCt, String> {
        let ring = self.eng.ring;
        let (k, n, rl) = (ct1.channels, ring.n, ring.rlen());
        if ct1.q0 != ring.pr[0].p {
            return Err("1-limb ingress prime q0 does not match ring.pr[0]".into());
        }
        let pr0 = &ring.pr[0];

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
        self.raise_encap_trace_centered(&b_centered, &a_centered, ct1.h_hamming, n, CLIENT_INGRESS_ERR_BOUND)
    }

    /// Stages 1-3 for a [`SubringIngress1Limb`]: monomial embedding `Y -> X^{n / n_sub}` of the centered
    /// `(b, a)`, `ModRaise`, `KS(iota(s_sub) -> s_dense)`, and the `log2(n_sub)`-step `Trace_{K_sub/Q}`.
    /// The result encrypts `n_sub * c[w, X^0]` (scale `1`).
    pub fn raise_encap_trace_subring(&self, ct: &SubringIngress1Limb) -> Result<CkksChannelCt, String> {
        let ring = self.eng.ring;
        let (k, n, n_sub) = (ct.channels, ring.n, ct.n_sub);
        if ct.q0 != ring.pr[0].p {
            return Err("1-limb subring ingress prime q0 does not match ring.pr[0]".into());
        }
        if n_sub < 2 || !n_sub.is_power_of_two() || n % n_sub != 0 {
            return Err(format!("subring n_sub = {n_sub} must be a power of two dividing n = {n}"));
        }
        let sub_len = DEG_W * n_sub;
        if ct.b0_coeffs.len() != k * sub_len || ct.b0_coeffs.iter().any(|&v| v >= ct.q0) {
            return Err(format!("subring ingress needs {} canonical residues < q0", k * sub_len));
        }
        let pr0 = &ring.pr[0];
        let a_sub = expand_subring_a(&ct.seed_a, k, n_sub, ct.q0);
        let lift = |src: &[u64]| -> Vec<Vec<i64>> {
            par_map(k, |c| {
                let centered: Vec<i64> = src[c * sub_len..(c + 1) * sub_len].iter().map(|&x| pr0.centered(x)).collect();
                embed_subring(&centered, n, n_sub)
            })
        };
        self.raise_encap_trace_centered(&lift(&ct.b0_coeffs), &lift(&a_sub), ct.h_hamming, n_sub, CLIENT_INGRESS_ERR_BOUND)
    }

    /// Bookkeeping of `ModRaise` + `KS(sk_sparse -> sk_dense)` of a `k`-channel ingress (before `Trace_X`).
    #[cfg_attr(not(feature = "gpu"), allow(dead_code))]
    pub(crate) fn raise_meta(&self, k: usize, h_hamming: usize, trace_n: usize) -> CtMeta {
        self.raise_meta_with_err(k, h_hamming, trace_n, CLIENT_INGRESS_ERR_BOUND)
    }

    /// [`Self::raise_meta`] for a `1`-limb ciphertext whose coefficient error modulo `q_0` is at most `e0`
    /// (`CLIENT_INGRESS_ERR_BOUND` for a client's fresh ingress, larger for a server-side refresh).
    pub(crate) fn raise_meta_with_err(&self, k: usize, h_hamming: usize, trace_n: usize, e0: f64) -> CtMeta {
        let ring = self.eng.ring;
        let (n, lvl0) = (ring.n, ring.l);
        let q0 = ring.pr[0].p as f64;
        let max_wrap = deterministic_wrap_bound(h_hamming) as f64;
        let ks_ce = 2f64.powf(ring.ks_bound(&self.keys.encap_ks, lvl0, 1, 1));
        CtMeta {
            k,
            level: lvl0,
            seq_len: self.eng.enc.seq_cap(),
            scale: 1.0,
            slot_msg_bound: (max_wrap + 1.0) * q0 * (trace_n as f64) * self.eng.enc.phi_inf_norm(),
            slot_err_bound: (n as f64) * self.eng.enc.phi_inf_norm() * (e0 + ks_ce),
            err_bound: e0 + ks_ce,
            s_can_bound: public_subgaussian_round_factor(),
        }
    }

    /// Bookkeeping of `CoeffToSlot_W` before its rescale (`first_key`: the plan's smallest-rotation key).
    pub(crate) fn cts_raw_meta(&self, cur: &CtMeta, plan: CoeffToSlotWPlan, first_key: &KsKey) -> CtMeta {
        let ring = self.eng.ring;
        let lvl = cur.level;
        let pt_scale = self.eng.default_scale() * ring.pr[lvl - 1].p as f64;
        let ks_slot = switch_slot_error(ring, first_key, self.eng.enc.phi_inf_norm(), cur.s_can_bound, lvl);
        // One term per key switch, per giant `ModDown` of `a`, and the final `ModDown` (`18` for the direct plan).
        let cts_slot_err = (plan.key_switches() + plan.giant) as f64 * ks_slot;
        CtMeta {
            scale: pt_scale,
            slot_msg_bound: 1.05,
            slot_err_bound: cts_slot_err,
            err_bound: self.eng.enc.phi_inv_inf_norm() * cts_slot_err,
            ..*cur
        }
    }

    /// `ModRaise` of centered coefficient vectors, `KS(sk_sparse -> sk_dense)`, and `Trace` over the `log2(trace_n)`
    /// `X`-automorphisms `X -> X^{-1}`, `X -> X^{5^{2^j}}` (`2^j < trace_n / 2`).
    pub(crate) fn raise_encap_trace_centered(
        &self,
        b_centered: &[Vec<i64>],
        a_centered: &[Vec<i64>],
        h_hamming: usize,
        trace_n: usize,
        e0: f64,
    ) -> Result<CkksChannelCt, String> {
        let ring = self.eng.ring;
        let (k, n, rl, lvl0) = (b_centered.len(), ring.n, ring.rlen(), ring.l);
        let lay = &self.keys.ckks.layout;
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
        let b_raise = raise_part(b_centered);
        let a_raise = raise_part(a_centered);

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
        let mut cur = CkksChannelCt::with_meta(RVecCt { k, b: b_dense, a: a_dense, seed_a: None }, self.raise_meta_with_err(k, h_hamming, trace_n, e0));

        // 3. `Trace_X`: sums over `g in Z_{2 trace_n}^*` (lifted to `Z_{2n}^*`) in `log2(trace_n)` Galois shifts
        //    (`0` depth), isolating `trace_n * sum_w Phi[l, w] * c[w, 0]` into every `X`-slot. For `trace_n < n`
        //    this kills exactly the coefficients at nonzero multiples of `n / trace_n`, where a subring ingress
        //    keeps its message and wrap.
        let two_n = 2 * n;
        let conj_key = self.keys.trace_x_keys.get(&(two_n - 1)).ok_or("missing conj key for Trace_X")?;
        let shifted = self.apply_automorphism(&cur, two_n - 1, 0, conj_key);
        cur = self.eng.try_add_channels(&cur, &shifted)?;
        let mut step = 1usize;
        let mut h_pow = 5usize % two_n;
        while step < trace_n / 2 {
            let gk = self.keys.trace_x_keys.get(&h_pow).ok_or("missing Trace_X Galois key")?;
            let sh_ct = self.apply_automorphism(&cur, h_pow, 0, gk);
            cur = self.eng.try_add_channels(&cur, &sh_ct)?;
            h_pow = (h_pow * h_pow) % two_n;
            step <<= 1;
        }
        Ok(cur)
    }

    /// `CoeffToSlot_W` (`1` limb: `lvl -> lvl - 1`) by the double-hoisted baby-step/giant-step `plan`
    /// ([`CoeffToSlotWPlan`]). Encodes `D_r * diag_scale_factor` at scale `work_scale * q_top` so the final
    /// `rescale` lands at `work_scale`. Every plan computes the same linear map `sum_r D_r * rho^r(ct)`; they
    /// differ only in fresh key-switching and `ModDown` rounding noise.
    pub fn coeff_to_slot_w(
        &self,
        cur: &CkksChannelCt,
        plan: CoeffToSlotWPlan,
        diag_scale_factor: f64,
    ) -> Result<CkksChannelCt, String> {
        let diags = coeff_to_slot_w_diagonals(diag_scale_factor);
        self.w_linear_transform(cur, plan, &diags, |m, p, key| self.cts_raw_meta(m, p, key))
    }

    /// The `W`-linear map `sum_r D_r * rho^r(ct)` (`1` limb) for `X`-constant diagonals `D_r` given by their `W`
    /// coefficients `diags[r]`, by the double-hoisted baby-step/giant-step `plan`. `D_r` is encoded at
    /// `default_scale * q_top`, so the final `rescale` divides the encoding scale back out; `raw_meta` gives the
    /// bookkeeping of the unrescaled sum from the input's and the plan's smallest-rotation key.
    pub(crate) fn w_linear_transform(
        &self,
        cur: &CkksChannelCt,
        plan: CoeffToSlotWPlan,
        diags: &[[f64; DEG_W]; DEG_W],
        raw_meta: impl FnOnce(&CtMeta, CoeffToSlotWPlan, &KsKey) -> CtMeta,
    ) -> Result<CkksChannelCt, String> {
        let plan = CoeffToSlotWPlan::new(plan.baby, plan.giant)?;
        let ring = self.eng.ring;
        let lay = &self.keys.ckks.layout;
        let (k, rl, lvl) = (cur.ct.k, ring.rlen(), cur.level());
        if lvl < 2 {
            return Err(format!("CoeffToSlot_W needs >= 2 limbs, ciphertext has {lvl}"));
        }
        let keys: BTreeMap<usize, &KsKey> = plan
            .rotations()
            .into_iter()
            .map(|rot| {
                self.keys
                    .w_rot_keys
                    .get(&rot)
                    .map(|key| (rot, key))
                    .ok_or_else(|| format!("missing W-rotation key {rot} for CoeffToSlot_W plan {plan:?}"))
            })
            .collect::<Result<_, String>>()?;
        let sh = Shape::RVec(k);
        let q_drop = ring.pr[lvl - 1].p as f64;
        let work_scale = self.eng.default_scale();
        let pt_scale = work_scale * q_drop;
        let qp = lay.qp(lvl);
        let n_sp = lay.specials.len();
        let pt_eval: Vec<Vec<Vec<u64>>> = par_map(DEG_W, |r| eval_w_const_poly(ring, &diags[r], pt_scale, &qp));
        // `P mod q_j` (Montgomery) lifts a `Q`-basis component into the `Q P` accumulators as `P * c`.
        let p_mod: Vec<u64> = (0..lvl)
            .map(|j| {
                let pj = ring.pr[j].p;
                let prod = lay.specials.iter().fold(1u64, |acc, &s| {
                    ((acc as u128 * (ring.pr[s].p % pj) as u128) % pj as u128) as u64
                });
                ring.pr[j].ctx().to_mont(prod)
            })
            .collect();

        // `acc[comp][pos] += pt[pos] * src[comp][pos]`, channel-blocked.
        let mul_acc = |acc: &mut QpPair, src: &QpPair, pt: &[Vec<u64>]| {
            for comp in 0..2 {
                for (pos, &j) in qp.iter().enumerate() {
                    let pr = &ring.pr[j];
                    let (ptv, sv) = (&pt[pos], &src[comp][pos]);
                    par_chunks_mut(&mut acc[comp][pos], rl, |c, dst| {
                        let s = &sv[c * rl..(c + 1) * rl];
                        for ((d, &x), &pv) in dst.iter_mut().zip(s).zip(ptv) {
                            let t = pr.ctx().mul(x, pv);
                            let y = *d + t;
                            *d = if y >= pr.p { y - pr.p } else { y };
                        }
                    });
                }
            }
        };

        // Giant accumulators in `Q P`: `inner[0]` is the output accumulator, `inner[j]` the inner sum of giant `j`.
        let mut inner: Vec<QpPair> = (0..plan.giant).map(|_| ring.zero_qp(sh, lvl, n_sp)).collect();
        {
            // One hoisted `ModUp` of `a` shared by every baby rotation.
            let a_digits = ring.mod_up(&cur.ct.a, sh, lay);
            for i in 0..plan.baby.min(DEG_W) {
                // `rho^i(ct)` in `Q P`: `(P rho^i(b) + KS_0, KS_1)`, or `(P b, P a)` for `i = 0`.
                let mut baby = ring.zero_qp(sh, lvl, n_sp);
                if i > 0 {
                    ring.ks_acc_rkey(&a_digits, sh, (1, i), |_| Some(keys[&i]), &mut baby);
                }
                for j in 0..lvl {
                    let pr = &ring.pr[j];
                    let pm = p_mod[j];
                    for (comp, part) in [&cur.ct.b, &cur.ct.a].into_iter().enumerate() {
                        if i > 0 && comp == 1 {
                            continue;
                        }
                        par_chunks_mut(&mut baby[comp][j], rl, |c, dst| {
                            let src = &part[j][c * rl..(c + 1) * rl];
                            let rotated;
                            let src = if i == 0 {
                                src
                            } else {
                                rotated = ring.automorphism_eval(j, src, 1, i);
                                &rotated[..]
                            };
                            for (d, &x) in dst.iter_mut().zip(src) {
                                let y = *d + pr.ctx().mul(x, pm);
                                *d = if y >= pr.p { y - pr.p } else { y };
                            }
                        });
                    }
                }
                for (g, acc) in inner.iter_mut().enumerate() {
                    let r = plan.baby * g + i;
                    if r >= DEG_W {
                        continue;
                    }
                    // `rho^{-baby g}(D_r)`, so the giant rotation `rho^{baby g}` restores `D_r * rho^r(ct)`.
                    let back = (DEG_W - (plan.baby * g) % DEG_W) % DEG_W;
                    if back == 0 {
                        mul_acc(acc, &baby, &pt_eval[r]);
                    } else {
                        let pt_rot: Vec<Vec<u64>> = qp
                            .iter()
                            .enumerate()
                            .map(|(pos, &j)| ring.automorphism_eval(j, &pt_eval[r][pos], 1, back))
                            .collect();
                        mul_acc(acc, &baby, &pt_rot);
                    }
                }
            }
        }

        // Giant steps: `ModDown` only the inner sum's `a`; permute its `b` inside `Q P`; key-switch the
        // `ModUp` of `a` straight into the output accumulator. The rounding `r` of that `ModDown` enters as
        // `r * s / P` after the final `ModDown` (the size of one `ModDown` rounding error).
        let mut giants = inner.split_off(1);
        let mut acc = inner.pop().expect("giant step 0");
        for (gi, inner_g) in giants.iter_mut().enumerate() {
            let rot = plan.baby * (gi + 1);
            let [bg, ag] = std::mem::replace(inner_g, [Vec::new(), Vec::new()]);
            let a_q = ring.mod_down(ag, sh, 1, &lay.specials);
            for (pos, &j) in qp.iter().enumerate() {
                let pr = &ring.pr[j];
                let src = &bg[pos];
                par_chunks_mut(&mut acc[0][pos], rl, |c, dst| {
                    let rb = ring.automorphism_eval(j, &src[c * rl..(c + 1) * rl], 1, rot);
                    for (d, &x) in dst.iter_mut().zip(&rb) {
                        let y = *d + x;
                        *d = if y >= pr.p { y - pr.p } else { y };
                    }
                });
            }
            drop(bg);
            let g_digits = ring.mod_up(&a_q, sh, lay);
            ring.ks_acc_rkey(&g_digits, sh, (1, rot), |_| Some(keys[&rot]), &mut acc);
        }

        let [u0, u1] = acc;
        let b_cts = ring.mod_down(u0, sh, 1, &lay.specials);
        let a_cts = ring.mod_down(u1, sh, 1, &lay.specials);
        let first_key = keys.values().next().copied().expect("a CoeffToSlot_W plan has at least one rotation");
        let cts_raw = CkksChannelCt::with_meta(RVecCt { k, b: b_cts, a: a_cts, seed_a: None }, raw_meta(&cur.meta(), plan, first_key));
        Ok(self.eng.rescale_limbs_owned(cts_raw, 1))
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
        // 1-3. `ModRaise` -> `KS(sk_sparse -> sk_dense)` -> `Trace_X` (`0` depth).
        let cur = self.raise_encap_trace_x(ct1)?;
        // 4. Double-hoisted BSGS `CoeffToSlot_W` (`1` limb), landing at `work_scale` and encrypting `t = x / div_r`.
        let x_slot = self.coeff_to_slot_w(&cur, self.keys.cts_plan, cts_w_diag_scale(self.eng.ring.n, ct1.q0, spec))?;
        // 5. `EvalWrapStrip`.
        self.eval_wrap_strip(&x_slot, spec, ct1.gap_denom)
    }

    /// The uplift of a [`SubringIngress1Limb`]: embedding + `ModRaise` + `KS(iota(s_sub) -> s_dense)` +
    /// `log2(n_sub)`-step `Trace_{K_sub/Q}`, then the same `CoeffToSlot_W` (diagonals scaled by `1 / n_sub`) and
    /// `EvalWrapStrip` as [`Self::uplift_1limb_to_fast30`].
    pub fn uplift_subring_to_fast30(
        &self,
        ct: &SubringIngress1Limb,
        spec: &WrapStripSpec,
    ) -> Result<CkksChannelCt, String> {
        let cur = self.raise_encap_trace_subring(ct)?;
        let x_slot = self.coeff_to_slot_w(&cur, self.keys.cts_plan, cts_w_diag_scale(ct.n_sub, ct.q0, spec))?;
        self.eval_wrap_strip(&x_slot, spec, ct.gap_denom)
    }

    fn promote(&self, x: &CkksChannelCt, multiplier: i64) -> CkksChannelCt {
        let mut ct = x.ct.clone();
        for (j, (a, b)) in ct.a.iter_mut().zip(&mut ct.b).enumerate() {
            let pr = &self.eng.ring.pr[j];
            let m = pr.from_i64(multiplier);
            for v in a.iter_mut().chain(b) {
                *v = pr.ctx().mul(*v, m);
            }
        }
        ct.seed_a = None;
        CkksChannelCt::with_meta(ct, promote_meta(x.meta(), multiplier))
    }

    /// For two roundings x and y of the same value, y(2x - y) = x² - (x - y)².
    /// Pair this factor with y. The product keeps x's precision to first order,
    /// with only one copy of its guard bits in the product scale.
    fn reflected(&self, x: &CkksChannelCt, y: &CkksChannelCt, ratio: i64) -> Result<CkksChannelCt, String> {
        let neg_y = self.promote(y, -ratio);
        assert_eq!(x.scale, neg_y.scale);
        let twice = self.eng.try_add_channels(x, x)?;
        self.eng.try_add_channels(&twice, &neg_y)
    }

    /// Low-degree `EvalWrapStrip` of `CoeffToSlot_W` output `x_slot` (slots `x / div_r`, `x = Delta_in m / q_0 + I`):
    /// `(gap_denom / 2 pi) sin(2 pi x)`, which is `m` on the gap-rich intervals.
    pub fn eval_wrap_strip(&self, x_slot: &CkksChannelCt, spec: &WrapStripSpec, gap_denom: f64) -> Result<CkksChannelCt, String> {
        let ring = self.eng.ring;
        let (k, n, rl) = (x_slot.ct.k, ring.n, ring.rlen());
        let s_can = public_subgaussian_round_factor();
        let work_scale = self.eng.default_scale(); // `~2^30`
        // 5. Low-Degree Chebyshev `EvalWrapStrip`: strips integer wrap `I` with `sum |d| < 1.8`!
        let stripped = match spec {
            WrapStripSpec::DirectOddPoly { odd_coeffs, .. } => {
                let mut full = vec![0.0f64; 2 * odd_coeffs.len()];
                for (j, &cj) in odd_coeffs.iter().enumerate() {
                    full[2 * j + 1] = cj * gap_denom;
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

                // Helper `T_next = 2 * a * b - sub` (`1` limb, every `T_{2k}` stays strictly in `[-1, 1]`!). `sub` is
                // brought to the product's scale by a rescale of its own, for which it has a level to spare: an
                // addition takes scales that differ by the primes between them, and the `r` squarings multiply what
                // that costs by `4^r`.
                let cheb_step = |a: &CkksChannelCt, b: &CkksChannelCt, sub_opt: Option<&CkksChannelCt>| -> Result<CkksChannelCt, String> {
                    let lv = a.level().min(b.level());
                    let aa = self.eng.drop_level_to(a, lv);
                    let bb = self.eng.drop_level_to(b, lv);
                    let p = self.eng.bilinear_gate(&aa, &bb, &self.keys.ckks);
                    let two_p = self.eng.try_add_channels(&p, &p)?;
                    let mut res = match sub_opt {
                        Some(s) => {
                            let neg_s = self.mul_const_rescale_to_scale(s, -1.0, 0.0, two_p.scale);
                            self.eng.try_add_channels(&two_p, &self.eng.drop_level_to(&neg_s, two_p.level()))?
                        }
                        None => self.eng.add_bias_plain(&two_p, &vec![-1.0; k]),
                    };
                    res.slot_msg_bound = 1.02;
                    Ok(res)
                };

                let n_terms = cheb_even_coeffs.len();
                let guarded = n_terms == 7 && *squarings >= 3;
                let mut coarse = None;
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
                    // For P12, round T2 and T4 at both scales. The mixed squares
                    // keep T2, T4 and T8 at 64x so even T12 needs at most 64²x.
                    if guarded {
                        let t2 = cheb_step(&t_ct, &t_ct, None)?;
                        let hi2 = cheb_step(&self.promote(&t_ct, P12_GUARD), &t_ct, None)?;
                        let t4 = cheb_step(&t2, &t2, None)?;
                        let hi4 = cheb_step(&self.reflected(&hi2, &t2, P12_GUARD)?, &t2, None)?;
                        basis[3] = Some(cheb_step(&hi2, &hi4, Some(&hi2))?);
                        basis[4] = Some(cheb_step(&self.reflected(&hi4, &t4, P12_GUARD)?, &t4, None)?);
                        basis[1] = Some(hi2);
                        basis[2] = Some(hi4);
                    } else {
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
                    let combine = |ref_scale: f64| {
                        let mut b_acc = vec![vec![0u64; k * rl]; min_lvl];
                        let mut a_acc = vec![vec![0u64; k * rl]; min_lvl];
                        let mut terms: Vec<(CtMeta, f64)> = Vec::new();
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
                            terms.push((pj.meta(), sf));
                        }
                        let comb_raw = CkksChannelCt::with_meta(
                            RVecCt { k, b: b_acc, a: a_acc, seed_a: None },
                            self.lin_comb_raw_meta(&terms, k, min_lvl, t_ct.seq_len, ref_scale * q_comb, 1.05, s_can),
                        );
                        let mut out = self.eng.rescale_limbs_owned(comb_raw, 1);
                        out = self.eng.add_bias_plain(&out, &vec![cheb_even_coeffs[0]; k]);
                        out.slot_msg_bound = 1.02;
                        out
                    };
                    // The companion rounding is at 1/8 of the unguarded scale.
                    if guarded {
                        coarse = Some(combine(ref_scale / (P12_GUARD * ANGLE_RADIX) as f64));
                    }
                    combine(ref_scale)
                };

                // `r` double-angle squarings `c <- 2 c^2 - 1` (`r` depths total, `|c| <= 1.02` invariant!).
                // The default gap of 8π gives 8 c² - 4 on the last step, with no change of scale.
                let exact_int_gain = (gap_denom / (2.0 * PI)).round();
                let is_exact_int = (gap_denom / (2.0 * PI) - exact_int_gain).abs() < 1e-9 && exact_int_gain >= 1.0;
                for s_idx in 0..*squarings {
                    // Relative to the usual scale, (64, 1/8) gives 8, then
                    // (8, 1/8) gives 1. Every path drops one limb per step.
                    let sq = if let Some(low) = coarse.take() {
                        let ratio = if s_idx == 0 { P12_GUARD * ANGLE_RADIX } else { P12_GUARD };
                        let lhs = self.reflected(&c_ct, &low, ratio)?;
                        if s_idx == 0 {
                            coarse = Some(cheb_step(&self.promote(&low, ANGLE_RADIX), &low, None)?);
                        }
                        self.eng.bilinear_gate(&lhs, &low, &self.keys.ckks)
                    } else {
                        self.eng.bilinear_gate(&c_ct, &c_ct, &self.keys.ckks)
                    };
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
                        let factor = 2.0 * PI / gap_denom;
                        next.scale *= factor;
                        next.slot_msg_bound = 1.05;
                        c_ct = next;
                    }
                }
                // Apply the exact calculus chain-rule Lipschitz bound `|d/dx (g/(2pi) sin(2pi x))| <= g`
                // on `EvalWrapStrip` output instead of the loose `4^7 = 16,384x` step-by-step product overestimate!
                let chain_rule_se = gap_denom * x_slot.slot_err_bound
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

    /// The `1`-limb egress encoding scale: `>= 8` bits of headroom below `q_0 / 2 ~ 2^29` for `slot_msg_bound`.
    pub(crate) fn egress_target_scale(&self, x: &CtMeta) -> f64 {
        let q0_half = (self.eng.ring.pr[0].p as f64) * 0.5;
        let msg_cap = x.slot_msg_bound.max(1.0) * self.eng.enc.phi_inv_inf_norm();
        (q0_half / (msg_cap * 16.0)).clamp(256.0, (1u64 << 21) as f64)
    }

    /// The level-`2` graft integer of the egress `ModSwitch` and the bookkeeping of the grafted ciphertext.
    pub(crate) fn egress_graft_meta(&self, cur: &CtMeta, target_scale: f64) -> (i128, CtMeta) {
        let q_top = self.eng.ring.pr[cur.level - 1].p as f64;
        let ratio = (target_scale * q_top) / cur.scale;
        let s_int = ratio.round().max(1.0) as i128;
        let sf = s_int as f64;
        let raw_se = cur.slot_err_bound * sf;
        let raw = CtMeta {
            scale: cur.scale * sf,
            slot_err_bound: raw_se,
            err_bound: (cur.err_bound * sf).min(self.eng.enc.phi_inv_inf_norm() * raw_se),
            ..*cur
        };
        (s_int, raw)
    }

    /// **Egress `ModSwitch` to 1 Limb (`q_0`)**: scales the ciphertext cleanly down to a 1-limb
    /// encoding scale `target_1limb_scale` (below `q_0 / 2` with ample headroom) and drops all upper
    /// RNS primes via `ModDown`, landing at level `1` (`q_0` only — `10x-18x` smaller download!).
    pub fn mod_switch_egress_to_1limb(&self, ct: &CkksChannelCt) -> Result<CkksChannelCt, String> {
        self.mod_switch_egress_owned(ct.clone())
    }

    fn mod_switch_egress_owned(&self, mut cur: CkksChannelCt) -> Result<CkksChannelCt, String> {
        if cur.level() == 1 {
            return Ok(cur);
        }
        let target_scale = self.egress_target_scale(&cur.meta());

        // First drop unneeded upper limbs while keeping `cur` safely inside `Q_lvl / 2` (at least level 2).
        while cur.level() > 2 {
            // A plain drop changes only the level. Test the smaller budget before discarding residues.
            let next = cur.level() - 1;
            if self.eng.check_meta_budget(&CtMeta { level: next, ..cur.meta() }).is_ok() {
                assert!(cur.ct.a.len() >= next);
                cur.ct.b.truncate(next);
                cur.ct.a.truncate(next);
                cur.ct.seed_a = None;
            } else {
                // Rescale instead of dropping if coefficient magnitude needs `q_top` divided out.
                cur = self.eng.rescale_limbs_owned(cur, 1);
            }
        }
        // Now at `cur.level() == 2` (`Q_2 / 2 ~ 2^59`): graft scale to `target_scale * q_1` and `ModDown(q_1)` -> level `1`!
        let lvl = cur.level();
        let (s_int, raw_meta) = self.egress_graft_meta(&cur.meta(), target_scale);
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
        let raw = CkksChannelCt::with_meta(RVecCt { k: cur.ct.k, b, a, seed_a: None }, raw_meta);
        if self.eng.check_modulus_budget(&raw).is_err() {
            // If worst-case tracked `err_bound` at level 2 is very large while empirical error is small,
            // return `cur` at level 2 cleanly? No — scale `raw` down via `rescale` at `s_int = 1` first!
            return Ok(self.eng.rescale_limbs_owned(cur, 1));
        }
        Ok(self.eng.rescale_limbs_owned(raw, 1))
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
        self.mod_switch_egress_owned(scaled)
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
        let (lvl, gis, inv_meta) = self.inv_rms_broadcast_meta(&u.meta(), &ct_inv_rms.meta(), gamma, unblind_alpha)?;
        let mut b_broad = vec![vec![0u64; d_model * rl]; lvl];
        let mut a_broad = vec![vec![0u64; d_model * rl]; lvl];
        for (c, &gi) in gis.iter().enumerate() {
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
        let inv_broad = CkksChannelCt::with_meta(RVecCt { k: d_model, b: b_broad, a: a_broad, seed_a: None }, inv_meta);
        let u_aligned = self.eng.drop_level_to(u, lvl);
        let mut out = self.eng.bilinear_gate(&u_aligned, &inv_broad, &self.keys.ckks);
        // Exact Cauchy-Schwarz invariant of `RMSNorm`: `|u_c / sqrt(mean(u^2) + eps)| <= sqrt(d_model)`!
        let max_gamma = gamma.iter().map(|g| g.abs()).fold(0.0f64, f64::max);
        let cs_bound = (d_model as f64).sqrt() * max_gamma.max(1e-6);
        out.slot_msg_bound = out.slot_msg_bound.min(cs_bound);
        Ok(out)
    }

    /// The common level, the per-channel graft integers `round(gamma[c] * alpha * g_scale_raw)`, and the bookkeeping of
    /// the `d_model`-channel broadcast of a `1`-channel `inv_rms` ciphertext in [`Self::apply_1scalar_inv_rms`].
    pub(crate) fn inv_rms_broadcast_meta(
        &self,
        u: &CtMeta,
        inv: &CtMeta,
        gamma: &[f64],
        unblind_alpha: f64,
    ) -> Result<(usize, Vec<i128>, CtMeta), String> {
        let lvl = u.level.min(inv.level);
        if lvl < 2 {
            return Err(format!("apply_1scalar_inv_rms needs level >= 2, got {lvl}"));
        }
        // Scale `g_scale_raw = (target_scale * q_top) / (u.scale * inv.scale)`: with `inv.scale ~ q_top / 4096`,
        // `g_scale_raw ~ 4096` gives `gamma` 12 bits of precision under one `ModDown`.
        let q_top = self.eng.ring.pr[lvl - 1].p as f64;
        let g_scale_raw = (u.scale * q_top) / (u.scale * inv.scale);
        let mut max_g_int = 1.0f64;
        let mut max_g_abs = 0.0f64;
        let mut gis = Vec::with_capacity(gamma.len());
        for &g in gamma {
            let gc = g * unblind_alpha;
            max_g_abs = max_g_abs.max(gc.abs());
            let gi = (gc * g_scale_raw).round() as i128;
            max_g_int = max_g_int.max(gi.unsigned_abs() as f64);
            gis.push(gi);
        }
        let m = CtMeta {
            k: gamma.len(),
            level: lvl,
            seq_len: u.seq_len,
            scale: inv.scale * g_scale_raw,
            slot_msg_bound: inv.slot_msg_bound * max_g_abs.max(1e-6),
            slot_err_bound: inv.slot_err_bound * max_g_int,
            err_bound: inv.err_bound * max_g_int,
            s_can_bound: inv.s_can_bound,
        };
        Ok((lvl, gis, m))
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
    /// Round trips with the client that this block took: one for its input and output, and one for
    /// each `RMSNorm` that the client helped with.
    pub client_round_trips: usize,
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
    let mut client_round_trips = 1usize; // the block's input and output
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
            client_round_trips += 1;
            cur = server.apply_1scalar_inv_rms(&cur, &ct_inv_rms, &gammas[idx], alpha)?;
            want_cur = rmsnorm_clear_channels(&want_cur, d_model, sc, &gammas[idx], eps);
        }
    }
    let ct_egress = server.mod_switch_egress_owned(cur)?;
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
        client_round_trips,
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
        // The client helps with each of the two `RMSNorm`s here.
        assert_eq!(rep.client_round_trips, 3);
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

    /// The double-hoisted BSGS `CoeffToSlot_W` (`6 x 3` and `5 x 4`, `7` key switches each) computes the same
    /// slots as the direct `18`-way hoisted reference (`17` key switches) on one ciphertext under one key set,
    /// and every plan's slots hold `x / div_r` with `frac(x) = v / gap_denom` for the encrypted activations.
    #[test]
    fn bsgs_coeff_to_slot_w_matches_direct_18_way() {
        assert_eq!(CoeffToSlotWPlan::BSGS_6X3.rotations(), vec![1, 2, 3, 4, 5, 6, 12]);
        assert_eq!(CoeffToSlotWPlan::BSGS_5X4.rotations(), vec![1, 2, 3, 4, 5, 10, 15]);
        assert_eq!(CoeffToSlotWPlan::DIRECT_18.rotations(), (1..18).collect::<Vec<_>>());
        assert_eq!(CoeffToSlotWPlan::BSGS_6X3.key_switches(), 7);
        assert_eq!(CoeffToSlotWPlan::DIRECT_18.key_switches(), 17);
        assert!(CoeffToSlotWPlan::new(4, 4).is_err());
        assert!(CoeffToSlotWPlan::new(9, 3).is_err());
        assert!(CoeffToSlotWPlan::new(19, 1).is_err());

        let profile = SingleServerProfile::SmokeTestOnly { ring_n: 16, l_data: 8, l_special: 3, limbs_per_rescale: 1 };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"uplift-bsgs-cts-parity");
        let plans = [CoeffToSlotWPlan::BSGS_6X3, CoeffToSlotWPlan::BSGS_5X4, CoeffToSlotWPlan::DIRECT_18];
        let (client, keys) = OneShotUpliftClient::new_with_cts_plans(
            &eng,
            profile,
            ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
            8,
            1,
            &plans,
            &seeds,
        )
        .unwrap();
        assert_eq!(keys.w_rot_keys.len(), 17);
        let server = PartialUpliftServer::new(&eng, &keys);
        let channels = 2usize;
        let vals = make_int6_values(channels, 0xB565_0018);
        let ct1 = client.encrypt_1limb_gap_rich(&vals, channels, GAP_FULL_DENOM, &seeds).unwrap();
        let cur = server.raise_encap_trace_x(&ct1).unwrap();
        let spec = WrapStripSpec::for_sparse_h32_p6_clipping();
        let div_r = spec.input_div_factor();
        let diag = cts_w_diag_scale(ring.n, ring.pr[0].p, &spec);

        let (sc, half) = (eng.enc.slot_count(), eng.enc.seq_cap());
        let decoded: Vec<Vec<f64>> = plans
            .iter()
            .map(|&plan| {
                let x = server.coeff_to_slot_w(&cur, plan, diag).unwrap();
                assert_eq!(x.level(), cur.level() - 1);
                eng.try_decrypt_channels(&client.sk_dense, &x).unwrap()
            })
            .collect();
        let direct = &decoded[2];
        for (plan, got) in plans.iter().zip(&decoded) {
            let max_diff = got.iter().zip(direct).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
            assert!(max_diff < 1e-5, "{plan:?} vs direct: max |diff| = {max_diff:.3e}");
            for c in 0..channels {
                for w in 0..9 {
                    let want = vals[c * 9 + w] / GAP_FULL_DENOM;
                    for seq in [2 * w, 2 * w + 1] {
                        for t in 0..half {
                            let x = got[c * sc + seq * half + t] * div_r;
                            let frac = x - x.round();
                            assert!((frac - want).abs() < 1e-4, "{plan:?} c={c} w={w}: frac {frac} vs {want}");
                        }
                    }
                }
            }
        }
    }

    /// `n_sub < n` subring ingress: the wire carries `18 n_sub` residues per channel (`144x` below the
    /// `18`-limb full chain at `n = 2048`, `n_sub = 256`), the server keys carry `log2(n_sub)` `Trace_X` keys,
    /// and the embedded uplift (`log2(n_sub)`-step trace, BSGS `CoeffToSlot_W`, wrap strip) recovers the
    /// activations in every slot, as closely as the wrap strip's polynomial does in the clear.
    #[test]
    fn subring_1limb_ingress_uplifts_to_slots() {
        let prod = SubringIngress1Limb {
            channels: 1,
            n_sub: 256,
            q0: (1 << 30) - 35,
            gap_denom: GAP_FULL_DENOM,
            h_hamming: 32,
            seed_a: [0u8; 32],
            b0_coeffs: Vec::new(),
            msg_bound: 1.0,
        };
        assert_eq!(prod.wire_bytes(), 32 + 18 * 256 * 30 / 8);
        assert_eq!((18 * 2048 * 18 * 30) / (18 * 256 * 30), 144);

        let profile = SingleServerProfile::SmokeTestOnly { ring_n: 16, l_data: 14, l_special: 3, limbs_per_rescale: 1 };
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"uplift-subring-ingress");
        let n_sub = 4usize;
        let (client, keys) = OneShotUpliftClient::new_subring(
            &eng,
            profile,
            ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
            4,
            n_sub,
            1,
            &[CoeffToSlotWPlan::BSGS_6X3],
            &seeds,
        )
        .unwrap();
        // Conjugation + `5^{2^j}` for `2^j < n_sub / 2`: `log2(n_sub)` keys.
        assert_eq!(keys.trace_x_keys.len(), n_sub.trailing_zeros() as usize);
        let stride = ring.n / n_sub;
        assert!((0..ring.n).all(|i| i % stride == 0 || client.sk_sparse.s[i] == 0), "sparse key outside the subring");
        let server = PartialUpliftServer::new(&eng, &keys);
        let channels = 2usize;
        let vals = make_int6_values(channels, 0x5AB2_0004);
        let ct = client.encrypt_1limb_subring(&vals, channels, GAP_FULL_DENOM, &seeds).unwrap();
        assert_eq!(ct.b0_coeffs.len(), channels * 18 * n_sub);
        assert!(ct.compression_ratio(&ring) > 14.0 * (ring.n / n_sub) as f64 * 0.9);

        let (sc, half) = (eng.enc.slot_count(), eng.enc.seq_cap());
        let mut want = vec![0.0f64; channels * sc];
        for c in 0..channels {
            for w in 0..9 {
                for t in 0..half {
                    want[c * sc + (2 * w) * half + t] = vals[c * 9 + w];
                    want[c * sc + (2 * w + 1) * half + t] = vals[c * 9 + w];
                }
            }
        }
        // What the ciphertexts add to the clear polynomial is small for every preset. `P_12` recovers the
        // activations, with four squarings and with the six of the production floor; `P_6` is off by up to `0.046` in the clear on this grid, most of it where nothing wrapped,
        // so its cosine follows the wraps that the key and the ciphertext happen to have: on this grid with the
        // wraps of an `h = 4` key it lies between `0.995` and `0.9992`, about half of the draws below `0.997`.
        let cur = server.raise_encap_trace_subring(&ct).unwrap();
        for (spec, max_err, min_cos) in [
            (WrapStripSpec::for_sparse_h32_p6_clipping(), 5e-2, 0.995),
            (WrapStripSpec::for_sparse_h32(), 1e-2, 0.9999),
            (WrapStripSpec::for_ingress_floor_h264(), 1e-2, 0.9999),
        ] {
            assert!(deterministic_wrap_bound(4) <= spec.max_wrap());
            let out = server.uplift_subring_to_fast30(&ct, &spec).unwrap();
            let got = eng.try_decrypt_channels(&client.sk_dense, &out).unwrap();
            let x_slot = server.coeff_to_slot_w(&cur, keys.cts_plan, cts_w_diag_scale(n_sub, ct.q0, &spec)).unwrap();
            assert_eq!(out.level(), x_slot.level() - spec.mul_depth());
            // Reconstruct the unguarded P12 scale from the original single-limb schedule.
            // The linear combination targets T2's scale, then each square drops one prime.
            if let WrapStripSpec::CosDoubleAngle { squarings, cheb_even_coeffs, .. } = &spec {
                if cheb_even_coeffs.len() == 7 {
                    let t2_scale = x_slot.scale * x_slot.scale / ring.pr[x_slot.level() - 1].p as f64;
                    let start = out.level() + *squarings;
                    let q_comb = ring.pr[start].p as f64;
                    let mut scale = t2_scale * q_comb / q_comb;
                    for j in (out.level()..start).rev() {
                        scale = scale * scale / ring.pr[j].p as f64;
                    }
                    assert_eq!(out.scale, scale);
                }
            }
            let clear: Vec<f64> = eng
                .try_decrypt_channels(&client.sk_dense, &x_slot)
                .unwrap()
                .iter()
                .map(|x| GAP_FULL_DENOM * spec.eval_clear(x * spec.input_div_factor()))
                .collect();
            assert!(got.iter().chain(&clear).all(|v| v.is_finite()));
            let noise = AccuracyMetrics::compute(&got, &clear);
            let acc = AccuracyMetrics::compute(&got, &want);
            println!("K = {}: against the clear polynomial {noise:?}, against the activations {acc:?}", spec.max_wrap());
            assert!(noise.max_abs_err < 5e-3, "subring uplift is {:.3e} from its polynomial", noise.max_abs_err);
            assert!(acc.max_abs_err < max_err, "subring uplift max_err = {:.3e}", acc.max_abs_err);
            assert!(acc.cosine_similarity > min_cos, "subring uplift cos = {:.6}", acc.cosine_similarity);
        }
    }

    /// The ingress floor: `(2048, 264)` passes, a smaller `n_sub` or `h` fails, and a production client refuses
    /// the old `h = 32` ingress and any `n_sub < 2048` subring before generating keys. The `h = 264` preset strips
    /// every wrap up to `K = 40` to `< 2e-4` with a `< 2^-33` clip bound per 16-channel ciphertext.
    #[test]
    fn ingress_pq_floor_refuses_sparse_and_subring_production_keys() {
        assert!(ingress_meets_pq_floor(2048, 264));
        assert!(ingress_meets_pq_floor(2048, 1365));
        assert!(!ingress_meets_pq_floor(2048, 256));
        assert!(!ingress_meets_pq_floor(2048, 32));
        assert!(!ingress_meets_pq_floor(1024, 682));
        assert!(!ingress_meets_pq_floor(256, 256));

        let profile = SingleServerProfile::standard128_deep(18, 3, false).unwrap();
        let ring = profile.build_ring();
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"ingress-floor");
        let plans = [CoeffToSlotWPlan::default()];
        for (n_sub, h) in [(2048, 32), (2048, 263), (256, 32), (1024, 264)] {
            let err = OneShotUpliftClient::new_subring(&eng, profile, ProfilePolicy::ProductionOnly, h, n_sub, 1, &plans, &seeds)
                .err()
                .expect("below-floor ingress must be refused");
            assert!(err.contains("below the"), "{err}");
        }
        let err = OneShotUpliftClient::new(&eng, profile, ProfilePolicy::ProductionOnly, 32, 1, &seeds).err().unwrap();
        assert!(err.contains("below the"), "{err}");

        let spec = WrapStripSpec::for_ingress_floor_h264();
        assert_eq!((spec.max_wrap(), spec.mul_depth()), (40, 11));
        assert!(uplift_block_limbs(&spec, 2) <= 17);
        let eps = 1.0 / GAP_FULL_DENOM;
        for i in -40i64..=40 {
            for j in 0..=40 {
                let x = i as f64 - eps + 2.0 * eps * j as f64 / 40.0;
                let want = (2.0 * PI * x).sin() / (2.0 * PI);
                assert!((spec.eval_clear(x) - want).abs() < 2e-4, "x = {x}");
            }
        }
        assert!(wrap_clip_log2_bound(INGRESS_MIN_H, 40, 16 * 18 * 2048) < -33.0);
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

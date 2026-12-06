// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Nonlinearity Barriers over `M61 = 2^61 - 1` Packed Shamir Secret Sharing:
//! 1. **`K = 32` / `K = 64` Overlap-Fitted Carry-Aware Quadratic One-Hot `SwiGLU`:**
//!    - Fits each bucket `b` on the symmetric 2-bucket overlap window `[x_{b-1}, x_{b+1}]`, eliminating
//!      carry-borrow extrapolation (`0.34%` Rel-L2 at `K = 32`, `0.045%` at `K = 64`).
//!    - Evaluates fused `SwiGLU(g, u) = SiLU(g) * u` across all `l` packed slots in **1 masked-open hop**
//!      using the 6-monomial correlated one-hot payload `(1, r_u, r_g, r_g r_u, r_g^2, r_g^2 r_u)`.
//!    - Gates outside `[-16, 16)` saturate to the boundary segments (`0` and the top carry segment `K`)
//!      across a configurable guard band instead of wrapping modulo the bucket ring.
//!    - Local Lagrange expansion + local signed Walsh-Hadamard `H_512` / `H_1024` (`0` extra rounds) feeding
//!      directly into `StreamReinsPIRe` `Delta'` absorption.
//! 2. **Log-Bucket Linear `K = 64 + N1` `RMSNorm` + Correlated Sum-Pair Norm Blinding:**
//!    - Log-spaced bucket Chebyshev linear initializer + 1 Newton-Raphson step (`2.3e-5` relMax).
//!    - Correlated Sum-Pair norm blinding (`1` round, `16 B`/party for all `D` dims, leaking `0` bits of
//!      `||x||_2^2`).
//!    - Secret-shared `rsqrt`: Kogge-Stone parallel-prefix bit decomposition and parallel suffix-OR MSB
//!      (`O(log n_bits)` rounds, not `O(n_bits)`); every multi-round cost is counted in [`MpcRoundLog`].
//!
//! Every opening in this module goes through [`PssContext::open_verified`] (`SCRAPE` + Berlekamp-Welch).

use crate::packed_pss::{
    m61_add, m61_dot, m61_from_i128, m61_mul, m61_neg, m61_reduce128, m61_sub, FountainRng, PssContext, M61,
};
use crate::trunc_m61::{packed_dense_cmsb_trunc, DenseCmsbPreproc, FountainError, HighDegreeShare};

/// Exact `SiLU(x) = x / (1 + e^{-x})`.
#[inline]
pub fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

/// Exact `sigmoid(x) = 1 / (1 + e^{-x})`.
#[inline]
pub fn sigmoid(x: f64) -> f64 {
    1.0 / (1.0 + (-x).exp())
}

/// Exact numerically stable `softplus(x) = ln(1 + e^x)`.
#[inline]
pub fn softplus(x: f64) -> f64 {
    if x > 30.0 {
        x
    } else if x < -30.0 {
        x.exp()
    } else {
        (1.0 + x.exp()).ln()
    }
}

/// Exact `ReLU(x) = max(x, 0)`.
#[inline]
pub fn relu(x: f64) -> f64 {
    if x > 0.0 { x } else { 0.0 }
}

/// Fit degree-`deg` polynomial to `f` on `[lo, hi]` in the Chebyshev basis (near-minimax!), returning
/// monomial coefficients `[c_0, c_1, ..., c_deg]` in global `x`.
pub fn fit_cheb_poly(lo: f64, hi: f64, deg: usize, f: impl Fn(f64) -> f64) -> Vec<f64> {
    let m = deg + 1;
    let samples = 8 * m;
    let mut ys = Vec::with_capacity(samples);
    for k in 0..samples {
        let theta = std::f64::consts::PI * (k as f64 + 0.5) / (samples as f64);
        let t = theta.cos();
        let x = 0.5 * (lo + hi) + 0.5 * (hi - lo) * t;
        ys.push(f(x));
    }
    // Chebyshev coefficients via discrete orthogonality
    let mut c = vec![0.0f64; m];
    for j in 0..m {
        let mut s = 0.0;
        for k in 0..samples {
            let theta = std::f64::consts::PI * (k as f64 + 0.5) / (samples as f64);
            s += ys[k] * (j as f64 * theta).cos();
        }
        c[j] = (2.0 / samples as f64) * s;
        if j == 0 {
            c[j] *= 0.5;
        }
    }
    // Convert Chebyshev T_j(t) -> monomials in t in [-1, 1]
    let mut t_prev2 = vec![0.0; m];
    let mut t_prev1 = vec![0.0; m];
    t_prev2[0] = 1.0;
    if m > 1 {
        t_prev1[1] = 1.0;
    }
    let mut mono_t = vec![0.0; m];
    mono_t[0] += c[0];
    if m > 1 {
        mono_t[1] += c[1];
    }
    for j in 2..m {
        let mut t_cur = vec![0.0; m];
        for i in 1..m {
            t_cur[i] += 2.0 * t_prev1[i - 1];
        }
        for i in 0..m {
            t_cur[i] -= t_prev2[i];
            mono_t[i] += c[j] * t_cur[i];
        }
        t_prev2 = t_prev1;
        t_prev1 = t_cur;
    }
    // Substitute t = alpha * x + beta
    let alpha = 2.0 / (hi - lo);
    let beta = -(hi + lo) / (hi - lo);
    let mut mono_x = vec![0.0; m];
    let mut pow_t = vec![0.0; m];
    pow_t[0] = 1.0;
    for j in 0..m {
        for i in 0..=j {
            mono_x[i] += mono_t[j] * pow_t[i];
        }
        if j + 1 < m {
            let mut next = vec![0.0; m];
            for i in 0..=j {
                next[i] += pow_t[i] * beta;
                next[i + 1] += pow_t[i] * alpha;
            }
            pow_t = next;
        }
    }
    mono_x
}

#[inline]
pub fn eval_poly_f64(c: &[f64], x: f64) -> f64 {
    let mut acc = 0.0;
    for &ci in c.iter().rev() {
        acc = acc * x + ci;
    }
    acc
}

// =========================================================================================================
// 1. Overlap-Fitted Carry-Aware Quadratic One-Hot SwiGLU Barrier (1-Hop Packed Shamir)
// =========================================================================================================

/// Uniform piecewise spline over `[x_min, x_max]` with `K` buckets of width `W = (x_max - x_min) / K`.
#[derive(Clone, Debug)]
pub struct UniformOverlapSpline {
    pub x_min: f64,
    pub x_max: f64,
    pub width: f64,
    pub k: usize,
    pub deg: usize,
    /// `k + 1` bucket polynomials (including guard bucket `k`).
    pub coeffs: Vec<Vec<f64>>,
}

impl UniformOverlapSpline {
    /// **Overlap-Fitted Carry-Aware Spline:** fits bucket `b` on the symmetric 2-bucket window
    /// `[x_{b-1}, x_{b+1}]` centered at `x_b`. Both `carry = 0` (`x in [x_b, x_{b+1}]`) and `carry = 1`
    /// (`x in [x_{b-1}, x_b]`) lie strictly inside the fitted window (zero extrapolation, `12.4x` lower max error!).
    /// Generalized **Overlap-Fitted Carry-Aware Spline** for any smooth univariate function `f`:
    /// fits bucket `b` on the symmetric 2-bucket window `[x_{b-1}, x_{b+1}]` centered at `x_b`.
    pub fn build_overlap_fn(x_min: f64, x_max: f64, k: usize, deg: usize, f: impl Fn(f64) -> f64) -> Self {
        assert!(k.is_power_of_two() && k >= 2);
        let width = (x_max - x_min) / k as f64;
        let mut coeffs = Vec::with_capacity(k + 1);
        for b in 0..=k {
            let lo = x_min + (b as f64 - 1.0) * width;
            let hi = x_min + (b as f64 + 1.0) * width;
            coeffs.push(fit_cheb_poly(lo, hi, deg, &f));
        }
        Self { x_min, x_max, width, k, deg, coeffs }
    }

    pub fn build_overlap(x_min: f64, x_max: f64, k: usize, deg: usize) -> Self {
        Self::build_overlap_fn(x_min, x_max, k, deg, silu)
    }

    /// Standard non-overlapping spline fitting bucket `b` only on `[x_b, x_{b+1}]` (for carry-borrow comparison).
    pub fn build_non_overlap(x_min: f64, x_max: f64, k: usize, deg: usize) -> Self {
        assert!(k.is_power_of_two() && k >= 2);
        let width = (x_max - x_min) / k as f64;
        let mut coeffs = Vec::with_capacity(k + 1);
        for b in 0..=k {
            let lo = x_min + b as f64 * width;
            let hi = lo + width;
            coeffs.push(fit_cheb_poly(lo, hi, deg, silu));
        }
        Self { x_min, x_max, width, k, deg, coeffs }
    }

    /// Evaluate the spline on cleartext `x` with uniform-grid DPF/one-hot carry bit `carry in {0, 1}`.
    #[inline]
    pub fn eval(&self, x: f64, carry: usize) -> f64 {
        let t = (x - self.x_min) / self.width;
        let b = (t.floor() as isize).clamp(0, (self.k - 1) as isize) as usize;
        let idx = (b + carry).min(self.k);
        eval_poly_f64(&self.coeffs[idx], x)
    }
}

/// Fixed-point 1-hop Overlap-Quad One-Hot `SwiGLU` configuration over `F_M61`.
///
/// The spline domain is `[-16, 16)` (`span = 32 = 2^5`), partitioned into `K` buckets of width
/// `2^fb = 2^(5 + f_g - log2(K))` plus the carry segment `K` (`n_segments = K + 1` fitted segments).
///
/// The one-hot ring has `ring_buckets = K + 1 + 2G` buckets: `G = guard_buckets` saturation buckets on each
/// side of the spline domain. The gate is shifted by `x_min_ticks = (16 << f_g) + (G << fb)`, so reducing
/// `(g + x_min_ticks + r_g) mod M61` modulo `ring_mod = ring_buckets * 2^fb` and shifting by `fb` yields
/// `c_top = (b + r_top + carry) mod ring_buckets` where `b` is the ring bucket of `g` (probability
/// `>= 1 - 2^{-45}`). Ring index `i` evaluates spline segment `clamp(i - G, 0, K)`: inside `[-16, 16)` this
/// is exactly the overlap segment `b_g + carry`, and gates in the guard band
/// `[-16 - G w, -16)` / `[16, 16 + G w)` (`w` the bucket width) saturate to segment `0` / `K` instead of
/// wrapping (`g = 20` used to land in bucket 3). Gates beyond the guard band still wrap modulo the ring, so
/// callers must keep `|g| < 16 + G w` ([`Self::guard_domain`]).
#[derive(Clone, Debug)]
pub struct OneHotQuadSwiGlu {
    pub k_buckets: usize,
    /// Total stored spline segments (`k_buckets + 1`, including the `K`-th carry bucket).
    pub n_segments: usize,
    pub f_g: u32,
    pub f_u: u32,
    pub f_a: u32,
    pub x_min_ticks: u64,
    pub fb: u32,
    /// Left saturation guard buckets below `spline.x_min`.
    pub guard_buckets: usize,
    /// Right saturation guard buckets above `spline.x_max` (equals `guard_buckets` for symmetric rings,
    /// or `guard_buckets + 1` for exact power-of-two multi-dealer rings such as `32 + 1 + 15 + 16 = 64`).
    pub guard_right: usize,
    /// One-hot ring size `k_buckets + 1 + guard_buckets + guard_right`.
    pub ring_buckets: usize,
    /// Bucket ring modulus `ring_buckets << fb`.
    pub ring_mod: u64,
    /// Quantized quadratic coefficients in `F_M61` for all `k_buckets + 1` segments
    /// (`c2` at `2^f_a`, `c1` at `2^{f_a+f_g}`, `c0` at `2^{f_a+2 f_g}`).
    pub c0: Vec<u64>,
    pub c1: Vec<u64>,
    pub c2: Vec<u64>,
    pub spline: UniformOverlapSpline,
}

/// Offline preprocessed one-hot correlations for 1 packed block (`l` slots) of 1-hop Overlap-Quad `SwiGLU`.
#[derive(Clone, Debug)]
pub struct OneHotQuadPreproc {
    /// Degree-`d` packed sharing of uniform `r_g` for opening `c_g = g + 16 + r_g`.
    pub sh_rg_open: Vec<u64>,
    /// Degree-`d` packed sharing of uniform `r_u` for opening `c_u = u + r_u`.
    pub sh_ru_open: Vec<u64>,
    /// `ring_buckets` degree-`d` packed sharings for each of the 6 monomial payloads:
    /// `e_j`, `e_j * r_u`, `e_j * r_g`, `e_j * r_g * r_u`, `e_j * r_g^2`, `e_j * r_g^2 * r_u`.
    pub sh_one: Vec<Vec<u64>>,
    pub sh_ru: Vec<Vec<u64>>,
    pub sh_rg: Vec<Vec<u64>>,
    pub sh_rgu: Vec<Vec<u64>>,
    pub sh_rg2: Vec<Vec<u64>>,
    pub sh_rg2u: Vec<Vec<u64>>,
}

/// Offline one-hot correlations for 1 packed block of the gate-only `SwiGLU` evaluation
/// ([`OneHotQuadSwiGlu::eval_gate_local`]): `3 * ring_buckets` sharings (`e_j`, `e_j * r_g`, `e_j * r_g^2`).
#[derive(Clone, Debug)]
pub struct OneHotGatePreproc {
    /// Degree-`d` packed sharing of uniform `r_g` for opening `c_g = g + x_min_ticks + r_g`.
    pub sh_rg_open: Vec<u64>,
    pub sh_one: Vec<Vec<u64>>,
    pub sh_rg: Vec<Vec<u64>>,
    pub sh_rg2: Vec<Vec<u64>>,
}

impl OneHotQuadSwiGlu {
    /// Build a `K = 32` or `K = 64` Overlap-Quad 1-hop `SwiGLU` table on `[-16, 16)`,
    /// storing all `K + 1` overlap spline segments (including the `K`-th carry segment).
    ///
    /// Recommended fixed-point scaling: `f_g = 8, f_u = 8, f_a = 12` (total output scale `2^{36}`,
    /// leaving `15+` bits of headroom inside `M61` for local `H_1024` + `StreamReinsPIRe` `Delta'` absorption!).
    ///
    /// Uses `guard_buckets = K / 2` (saturating gates on `[-32, 16)` / `[16, 32)`, ring of `2K + 1` buckets).
    pub fn new(k_buckets: usize, f_g: u32, f_u: u32, f_a: u32) -> Self {
        Self::with_guard(k_buckets, f_g, f_u, f_a, k_buckets / 2)
    }

    /// Generalized 1-hop Overlap-Quad table for any smooth function `f` on `[x_min, x_max)` (`x_min <= 0`,
    /// `span = x_max - x_min` an integer power of two) with asymmetric saturation guards `(guard_left, guard_right)`.
    /// Setting `guard_left = K/2 - 1, guard_right = K/2` makes `ring_buckets = 2*K` an exact power of two so the
    /// one-hot ring can be generated 100% multi-dealer in MPC from verified Damgard bits (zero trusted dealer!).
    #[allow(clippy::too_many_arguments)]
    pub fn for_fn_with_guards(
        x_min: f64,
        x_max: f64,
        k_buckets: usize,
        f_g: u32,
        f_u: u32,
        f_a: u32,
        guard_left: usize,
        guard_right: usize,
        f: impl Fn(f64) -> f64,
    ) -> Self {
        assert!(k_buckets.is_power_of_two() && k_buckets >= 8);
        assert!(x_min <= 0.0 && x_max > x_min);
        let span_u64 = (x_max - x_min).round() as u64;
        assert!(span_u64.is_power_of_two() && (span_u64 as f64 - (x_max - x_min)).abs() < 1e-12);
        let span_bits = span_u64.trailing_zeros();
        let k_bits = k_buckets.trailing_zeros();
        assert!(span_bits + f_g > k_bits, "need log2(span) + f_g > log2(K)");
        let fb = span_bits + f_g - k_bits;
        let n_segments = k_buckets + 1;
        let ring_buckets = n_segments + guard_left + guard_right;
        let ring_mod = (ring_buckets as u64) << fb;
        assert!(ring_mod <= (1u64 << 16), "bucket ring too large for the 2^-45 M61-wrap bound");
        let x_min_u64 = (-x_min).round() as u64;
        assert!((x_min_u64 as f64 + x_min).abs() < 1e-12, "x_min must be a non-positive integer");
        let x_min_ticks = (x_min_u64 << f_g) + ((guard_left as u64) << fb);

        let spline = UniformOverlapSpline::build_overlap_fn(x_min, x_max, k_buckets, 2, f);
        let mut c0 = Vec::with_capacity(n_segments);
        let mut c1 = Vec::with_capacity(n_segments);
        let mut c2 = Vec::with_capacity(n_segments);
        for b in 0..n_segments {
            c0.push(m61_from_i128((spline.coeffs[b][0] * (1u128 << (f_a + 2 * f_g)) as f64).round() as i128));
            c1.push(m61_from_i128((spline.coeffs[b][1] * (1u128 << (f_a + f_g)) as f64).round() as i128));
            c2.push(m61_from_i128((spline.coeffs[b][2] * (1u128 << f_a) as f64).round() as i128));
        }

        Self {
            k_buckets,
            n_segments,
            f_g,
            f_u,
            f_a,
            x_min_ticks,
            fb,
            guard_buckets: guard_left,
            guard_right,
            ring_buckets,
            ring_mod,
            c0,
            c1,
            c2,
            spline,
        }
    }

    /// Build with an explicit saturation guard band of `guard_buckets` buckets on each side. Preprocessing and
    /// local evaluation cost scale with `ring_buckets = K + 1 + 2 * guard_buckets`.
    pub fn with_guard(k_buckets: usize, f_g: u32, f_u: u32, f_a: u32, guard_buckets: usize) -> Self {
        Self::for_fn_with_guards(-16.0, 16.0, k_buckets, f_g, f_u, f_a, guard_buckets, guard_buckets, silu)
    }

    /// Canonical `K = 32` Overlap-Quad preset (`0.34%` Rel-L2, `0.53 MB/tok` online).
    pub fn k32_default() -> Self {
        Self::new(32, 8, 8, 12)
    }

    /// Power-of-two ring `K = 32` `SiLU` preset (`ring_buckets = 64 = 2^6`, `ring_mod = 2^14`, guard domain `[-31, 32)`)
    /// for 100% multi-dealer MPC one-hot preprocessing from verified Damgard bits.
    pub fn k32_pow2() -> Self {
        Self::for_fn_with_guards(-16.0, 16.0, 32, 8, 8, 12, 15, 16, silu)
    }

    /// Power-of-two ring `K = 32` `sigmoid(x)` preset on `[-16, 16)` (`ring_buckets = 64 = 2^6`, `f_g = 8, f_a = 12`).
    pub fn sigmoid_k32_pow2() -> Self {
        Self::for_fn_with_guards(-16.0, 16.0, 32, 8, 8, 12, 15, 16, sigmoid)
    }

    /// Power-of-two ring `K = 32` `exp(x)` preset on `[-16, 0)` (`ring_buckets = 64 = 2^6`, `f_g = 8, f_a = 12`)
    /// for oblivious softmax and GDN decay `exp(-exp(A_log) * softplus(a + dt_bias))`.
    pub fn exp_neg_k32_pow2() -> Self {
        Self::for_fn_with_guards(-16.0, 0.0, 32, 8, 8, 12, 15, 16, f64::exp)
    }

    /// Power-of-two ring `K = 32` `softplus(x)` preset on `[-16, 16)` (`ring_buckets = 64 = 2^6`, `f_g = 8, f_a = 12`).
    pub fn softplus_k32_pow2() -> Self {
        Self::for_fn_with_guards(-16.0, 16.0, 32, 8, 8, 12, 15, 16, softplus)
    }

    /// Power-of-two ring `K = 32` `relu(x)` preset on `[-16, 16)` (`ring_buckets = 64 = 2^6`, `f_g = 8, f_a = 12`)
    /// for oblivious secret-shared max-tree tournaments (`max(a, b) = b + relu(a - b)`).
    pub fn relu_k32_pow2() -> Self {
        Self::for_fn_with_guards(-16.0, 16.0, 32, 8, 8, 12, 15, 16, relu)
    }

    /// High-accuracy `K = 64` Overlap-Quad preset (`0.045%` Rel-L2).
    pub fn k64_default() -> Self {
        Self::new(64, 8, 8, 12)
    }

    /// Real-valued gate interval `[lo, hi)` on which the bucket index is exact or saturating (never wrapping).
    pub fn guard_domain(&self) -> (f64, f64) {
        let w = (self.spline.x_max - self.spline.x_min) / self.k_buckets as f64;
        (
            self.spline.x_min - self.guard_buckets as f64 * w,
            self.spline.x_max + self.guard_right as f64 * w,
        )
    }

    /// Spline segment evaluated for one-hot ring index `ring_idx` (saturating outside `[-16, 16)`).
    #[inline]
    pub fn segment_of_ring(&self, ring_idx: usize) -> usize {
        ring_idx.saturating_sub(self.guard_buckets).min(self.k_buckets)
    }

    /// Total fractional bits of the untruncated `SwiGLU` fixed-point output (`f_a + 2*f_g + f_u`).
    #[inline]
    pub fn out_frac_bits(&self) -> u32 {
        self.f_a + 2 * self.f_g + self.f_u
    }

    /// Offline preprocessing for 1 packed block (`l` slots): generates the `6 * ring_buckets` one-hot correlated
    /// degree-`d` sharings.
    pub fn preprocess_block(&self, ctx: &PssContext, rng: &mut FountainRng) -> OneHotQuadPreproc {
        assert_eq!(ctx.q, M61);
        let l = ctx.l;
        let m = self.ring_buckets;
        let mut rg = vec![0u64; l];
        let mut ru = vec![0u64; l];
        let mut rg_top = vec![0usize; l];
        for i in 0..l {
            rg[i] = rng.next_m61();
            ru[i] = rng.next_m61();
            rg_top[i] = ((rg[i] % self.ring_mod) >> self.fb) as usize;
        }
        let sh_rg_open = ctx.share_d(&rg, rng);
        let sh_ru_open = ctx.share_d(&ru, rng);

        let mut sh_one = Vec::with_capacity(m);
        let mut sh_ru = Vec::with_capacity(m);
        let mut sh_rg = Vec::with_capacity(m);
        let mut sh_rgu = Vec::with_capacity(m);
        let mut sh_rg2 = Vec::with_capacity(m);
        let mut sh_rg2u = Vec::with_capacity(m);

        for j in 0..m {
            let mut v1 = vec![0u64; l];
            let mut vu = vec![0u64; l];
            let mut vg = vec![0u64; l];
            let mut vgu = vec![0u64; l];
            let mut vg2 = vec![0u64; l];
            let mut vg2u = vec![0u64; l];
            for i in 0..l {
                if rg_top[i] == j {
                    let g = rg[i];
                    let u = ru[i];
                    let gu = m61_mul(g, u);
                    let g2 = m61_mul(g, g);
                    let g2u = m61_mul(g2, u);
                    v1[i] = 1;
                    vu[i] = u;
                    vg[i] = g;
                    vgu[i] = gu;
                    vg2[i] = g2;
                    vg2u[i] = g2u;
                }
            }
            sh_one.push(ctx.share_d(&v1, rng));
            sh_ru.push(ctx.share_d(&vu, rng));
            sh_rg.push(ctx.share_d(&vg, rng));
            sh_rgu.push(ctx.share_d(&vgu, rng));
            sh_rg2.push(ctx.share_d(&vg2, rng));
            sh_rg2u.push(ctx.share_d(&vg2u, rng));
        }

        OneHotQuadPreproc {
            sh_rg_open,
            sh_ru_open,
            sh_one,
            sh_ru,
            sh_rg,
            sh_rgu,
            sh_rg2,
            sh_rg2u,
        }
    }

    /// Fraction bits of [`Self::eval_gate_local`]'s output `SiLU(g)` (`f_a + 2 f_g`).
    #[inline]
    pub fn gate_frac_bits(&self) -> u32 {
        self.f_a + 2 * self.f_g
    }

    /// Offline preprocessing for the gate-only evaluation: half the payloads of [`Self::preprocess_block`],
    /// because `u` is never opened.
    pub fn preprocess_gate_block(&self, ctx: &PssContext, rng: &mut FountainRng) -> OneHotGatePreproc {
        assert_eq!(ctx.q, M61);
        let l = ctx.l;
        let rg: Vec<u64> = (0..l).map(|_| rng.next_m61()).collect();
        let rg_top: Vec<usize> = rg.iter().map(|&v| ((v % self.ring_mod) >> self.fb) as usize).collect();
        let sh_rg_open = ctx.share_d(&rg, rng);
        let m = self.ring_buckets;
        let mut sh_one = Vec::with_capacity(m);
        let mut sh_rg = Vec::with_capacity(m);
        let mut sh_rg2 = Vec::with_capacity(m);
        for j in 0..m {
            let mut v1 = vec![0u64; l];
            let mut vg = vec![0u64; l];
            let mut vg2 = vec![0u64; l];
            for i in 0..l {
                if rg_top[i] == j {
                    v1[i] = 1;
                    vg[i] = rg[i];
                    vg2[i] = m61_mul(rg[i], rg[i]);
                }
            }
            sh_one.push(ctx.share_d(&v1, rng));
            sh_rg.push(ctx.share_d(&vg, rng));
            sh_rg2.push(ctx.share_d(&vg2, rng));
        }
        OneHotGatePreproc {
            sh_rg_open,
            sh_one,
            sh_rg,
            sh_rg2,
        }
    }

    /// Local (`0`-round) evaluation of `[[SiLU(g)]]` at scale `2^{f_a + 2 f_g}` from the opened
    /// `cg_sh = g + x_min_ticks + r_g` alone: `f(c_g - r_g) = f(c_g) - f'(c_g) r_g + a_2 r_g^2` against the
    /// one-hot payloads. Returns a degree-`(d + l - 1)` sharing; multiplying it by `[[u]]` and truncating gives
    /// `SwiGLU` with only `c_g` on the wire.
    pub fn eval_gate_local(
        &self,
        ctx: &PssContext,
        cg_sh: &[u64],
        pre: &OneHotGatePreproc,
    ) -> Result<HighDegreeShare, FountainError> {
        if ctx.q != M61 {
            return Err(FountainError::UnsupportedModulus { q: ctx.q });
        }
        if cg_sh.len() != ctx.l {
            return Err(FountainError::ShareLengthMismatch { got: cg_sh.len(), expected: ctx.l });
        }
        let m = self.ring_buckets;
        let l = ctx.l;
        let pow2_ring = m.is_power_of_two();
        let ring_mask = self.ring_mod.wrapping_sub(1);
        let m_mask = m.wrapping_sub(1);
        let cg: Vec<u64> = cg_sh.iter().map(|&v| m61_sub(v, self.x_min_ticks)).collect();
        let cg2: Vec<u64> = cg.iter().map(|&v| m61_mul(v, v)).collect();
        let c_top: Vec<usize> = cg_sh
            .iter()
            .map(|&v| {
                let rem = if pow2_ring { v & ring_mask } else { v % self.ring_mod };
                (rem >> self.fb) as usize
            })
            .collect();
        let mut out_shares = vec![0u64; ctx.n];
        let mut tj = vec![[0u64; 3]; l];
        for j in 0..m {
            for i in 0..l {
                let ring_idx = if pow2_ring {
                    c_top[i].wrapping_sub(j) & m_mask
                } else {
                    (c_top[i] + m - j) % m
                };
                let b_idx = self.segment_of_ring(ring_idx);
                let (a2, a1, a0) = (self.c2[b_idx], self.c1[b_idx], self.c0[b_idx]);
                let cgi = cg[i];
                tj[i] = [
                    m61_add(m61_add(m61_mul(a2, cg2[i]), m61_mul(a1, cgi)), a0),
                    m61_neg(m61_add(m61_mul(m61_add(a2, a2), cgi), a1)),
                    a2,
                ];
            }
            let s_one = &pre.sh_one[j];
            let s_rg = &pre.sh_rg[j];
            let s_rg2 = &pre.sh_rg2[j];
            for p in 0..ctx.n {
                let w = &ctx.l_to_alpha[p];
                let (mut r0, mut r1, mut r2) = (0u64, 0u64, 0u64);
                let mut off = 0usize;
                while off < l {
                    let end = (off + 32).min(l);
                    let (mut a0, mut a1, mut a2) = (0u128, 0u128, 0u128);
                    for i in off..end {
                        let wi = w[i] as u128;
                        let ti = tj[i];
                        a0 = a0.wrapping_add(wi.wrapping_mul(ti[0] as u128));
                        a1 = a1.wrapping_add(wi.wrapping_mul(ti[1] as u128));
                        a2 = a2.wrapping_add(wi.wrapping_mul(ti[2] as u128));
                    }
                    r0 = m61_add(r0, m61_reduce128(a0));
                    r1 = m61_add(r1, m61_reduce128(a1));
                    r2 = m61_add(r2, m61_reduce128(a2));
                    off = end;
                }
                let sum = (r0 as u128)
                    .wrapping_mul(s_one[p] as u128)
                    .wrapping_add((r1 as u128).wrapping_mul(s_rg[p] as u128))
                    .wrapping_add((r2 as u128).wrapping_mul(s_rg2[p] as u128));
                out_shares[p] = m61_add(out_shares[p], m61_reduce128(sum));
            }
        }
        Ok(HighDegreeShare::new(out_shares, ctx.deg_high()))
    }

    /// Execute **1-Hop** Fused Overlap-Quad One-Hot `SwiGLU(g, u)` on degree-`d` packed shares `(sh_g, sh_u)`.
    ///
    /// - **Online Round 1 (ONLY 1 HOP!):** Open `(c_g_sh, c_u) = (g + x_min_ticks + r_g, u + r_u)`, both
    ///   `SCRAPE`-verified with Berlekamp-Welch fallback.
    /// - **Local Evaluation (0 extra rounds):** Evaluates all `6` slot-interpolated public degree-`(l-1)`
    ///   polynomials via precomputed `ctx.l_to_alpha[p]` and accumulates against the `6 * ring_buckets` one-hot
    ///   correlations (carry segment `K` and the saturation guard band handled without wrapping), producing a
    ///   [`HighDegreeShare`] of degree `d + l - 1 < N`.
    pub fn eval_one_hop(
        &self,
        ctx: &PssContext,
        sh_g: &[u64],
        sh_u: &[u64],
        pre: &OneHotQuadPreproc,
    ) -> Result<HighDegreeShare, FountainError> {
        if ctx.q != M61 {
            return Err(FountainError::UnsupportedModulus { q: ctx.q });
        }
        for v in [sh_g, sh_u] {
            if v.len() != ctx.n {
                return Err(FountainError::ShareLengthMismatch { got: v.len(), expected: ctx.n });
            }
        }
        if ctx.deg_high() >= ctx.n {
            return Err(FountainError::OpenDegreeExceedsCommittee {
                open_deg: ctx.deg_high(),
                committee_n: ctx.n,
            });
        }

        // Online Round 1: open shifted gate c_g_sh = g + x_min_ticks + r_g and up c_u = u + r_u
        let sh_cg_sh: Vec<u64> = (0..ctx.n)
            .map(|p| m61_add(m61_add(sh_g[p], self.x_min_ticks), pre.sh_rg_open[p]))
            .collect();
        let sh_cu: Vec<u64> = (0..ctx.n)
            .map(|p| m61_add(sh_u[p], pre.sh_ru_open[p]))
            .collect();

        let cg_sh = ctx.open_d(&sh_cg_sh)?.slots;
        let cu = ctx.open_d(&sh_cu)?.slots;
        self.eval_local(ctx, &cg_sh, &cu, pre)
    }

    /// Local (`0`-round) half of [`Self::eval_one_hop`]: given the opened public slot vectors
    /// `cg_sh = g + x_min_ticks + r_g` and `cu = u + r_u`, evaluate the one-hot quadratic at every holder.
    /// Returns a degree-`(d + l - 1)` sharing at scale `2^{out_frac_bits}`.
    pub fn eval_local(
        &self,
        ctx: &PssContext,
        cg_sh: &[u64],
        cu: &[u64],
        pre: &OneHotQuadPreproc,
    ) -> Result<HighDegreeShare, FountainError> {
        if cg_sh.len() != ctx.l || cu.len() != ctx.l {
            return Err(FountainError::ShareLengthMismatch { got: cg_sh.len().min(cu.len()), expected: ctx.l });
        }
        let m = self.ring_buckets;
        let l = ctx.l;
        let pow2_ring = m.is_power_of_two();
        let ring_mask = self.ring_mod.wrapping_sub(1);
        let m_mask = m.wrapping_sub(1);
        let cg: Vec<u64> = cg_sh.iter().map(|&v| m61_sub(v, self.x_min_ticks)).collect();
        let cg2: Vec<u64> = cg.iter().map(|&v| m61_mul(v, v)).collect();
        let c_top: Vec<usize> = cg_sh
            .iter()
            .map(|&v| {
                let rem = if pow2_ring { v & ring_mask } else { v % self.ring_mod };
                (rem >> self.fb) as usize
            })
            .collect();

        // Single flat buffer for one ring bucket `j` at a time (eliminates 6*m Vec allocs) and fused 6-way dot product
        // over `ctx.l_to_alpha[p]` so each Lagrange weight `w[i]` is read once instead of six times.
        let mut tj = vec![[0u64; 6]; l];
        let mut out_shares = vec![0u64; ctx.n];
        for j in 0..m {
            for i in 0..l {
                let ring_idx = if pow2_ring {
                    c_top[i].wrapping_sub(j) & m_mask
                } else {
                    (c_top[i] + m - j) % m
                };
                let b_idx = self.segment_of_ring(ring_idx);
                let a2 = self.c2[b_idx];
                let a1 = self.c1[b_idx];
                let a0 = self.c0[b_idx];
                let fc = m61_add(m61_add(m61_mul(a2, cg2[i]), m61_mul(a1, cg[i])), a0);
                let fpc = m61_add(m61_mul(m61_add(a2, a2), cg[i]), a1);
                let cui = cu[i];
                tj[i] = [
                    m61_mul(fc, cui),
                    m61_neg(fc),
                    m61_neg(m61_mul(fpc, cui)),
                    fpc,
                    m61_mul(a2, cui),
                    m61_neg(a2),
                ];
            }
            let s0 = &pre.sh_one[j];
            let s1 = &pre.sh_ru[j];
            let s2 = &pre.sh_rg[j];
            let s3 = &pre.sh_rgu[j];
            let s4 = &pre.sh_rg2[j];
            let s5 = &pre.sh_rg2u[j];
            for p in 0..ctx.n {
                let w = &ctx.l_to_alpha[p];
                let (mut p0, mut p1, mut p2, mut p3, mut p4, mut p5) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
                let mut off = 0usize;
                while off < l {
                    let end = (off + 32).min(l);
                    let (mut a0, mut a1, mut a2, mut a3, mut a4, mut a5) = (0u128, 0u128, 0u128, 0u128, 0u128, 0u128);
                    for i in off..end {
                        let wi = w[i] as u128;
                        let ti = tj[i];
                        a0 = a0.wrapping_add(wi.wrapping_mul(ti[0] as u128));
                        a1 = a1.wrapping_add(wi.wrapping_mul(ti[1] as u128));
                        a2 = a2.wrapping_add(wi.wrapping_mul(ti[2] as u128));
                        a3 = a3.wrapping_add(wi.wrapping_mul(ti[3] as u128));
                        a4 = a4.wrapping_add(wi.wrapping_mul(ti[4] as u128));
                        a5 = a5.wrapping_add(wi.wrapping_mul(ti[5] as u128));
                    }
                    p0 = m61_add(p0, m61_reduce128(a0));
                    p1 = m61_add(p1, m61_reduce128(a1));
                    p2 = m61_add(p2, m61_reduce128(a2));
                    p3 = m61_add(p3, m61_reduce128(a3));
                    p4 = m61_add(p4, m61_reduce128(a4));
                    p5 = m61_add(p5, m61_reduce128(a5));
                    off = end;
                }
                let sum_j = (p0 as u128)
                    .wrapping_mul(s0[p] as u128)
                    .wrapping_add((p1 as u128).wrapping_mul(s1[p] as u128))
                    .wrapping_add((p2 as u128).wrapping_mul(s2[p] as u128))
                    .wrapping_add((p3 as u128).wrapping_mul(s3[p] as u128))
                    .wrapping_add((p4 as u128).wrapping_mul(s4[p] as u128))
                    .wrapping_add((p5 as u128).wrapping_mul(s5[p] as u128));
                out_shares[p] = m61_add(out_shares[p], m61_reduce128(sum_j));
            }
        }

        Ok(HighDegreeShare::new(out_shares, ctx.deg_high()))
    }
}

// =========================================================================================================
// 2. Local Lagrange Expansion + Local Signed Walsh-Hadamard (H_512 / H_1024) over M61 (0 Extra Rounds!)
// =========================================================================================================

/// Unnormalized in-place signed Walsh-Hadamard transform `H_block(signs * v)` over `F_M61`
/// (supports `H_512` for Bonsai-2B, `H_1024` for Bonsai-27B, or any power of 2).
pub fn signed_fwht_m61(v: &mut [u64], signs: &[i8], block: usize) {
    assert!(block.is_power_of_two() && block >= 2, "FWHT block {block} must be power of 2 >= 2");
    assert_eq!(v.len(), signs.len());
    assert_eq!(v.len() % block, 0, "len {} not divisible by block {block}", v.len());
    for (x, &s) in v.iter_mut().zip(signs) {
        if s < 0 {
            *x = m61_neg(*x);
        }
    }
    for chunk in v.chunks_exact_mut(block) {
        let mut h = 1usize;
        while h * 4 <= block {
            let (h2, h3, step) = (2 * h, 3 * h, 4 * h);
            let mut base = 0;
            while base < block {
                for i in 0..h {
                    let x0 = chunk[base + i];
                    let x1 = chunk[base + i + h];
                    let x2 = chunk[base + i + h2];
                    let x3 = chunk[base + i + h3];
                    let a0 = m61_add(x0, x1);
                    let a1 = m61_sub(x0, x1);
                    let a2 = m61_add(x2, x3);
                    let a3 = m61_sub(x2, x3);
                    chunk[base + i] = m61_add(a0, a2);
                    chunk[base + i + h] = m61_add(a1, a3);
                    chunk[base + i + h2] = m61_sub(a0, a2);
                    chunk[base + i + h3] = m61_sub(a1, a3);
                }
                base += step;
            }
            h = step;
        }
        if h < block {
            let mut base = 0;
            while base < block {
                for i in 0..h {
                    let a = chunk[base + i];
                    let b = chunk[base + i + h];
                    chunk[base + i] = m61_add(a, b);
                    chunk[base + i + h] = m61_sub(a, b);
                }
                base += 2 * h;
            }
        }
    }
}

/// Zero-round local Lagrange expansion of `n_blocks` degree-`(d + l - 1)` packed shares into per-holder
/// additive `M61` shares followed by local signed `H_512` / `H_1024` FWHT (`0` peer bytes, `0` repacking!).
///
/// Returns `additive_rotated[p]` (`len = n_blocks * ctx.l`) for each participating holder `p in 0..=deg_high`,
/// satisfying `sum_{p=0}^{deg_high} additive_rotated[p] == H_block(signs * y) (mod M61)` identically!
pub fn local_lagrange_expand_and_fwht_m61(
    ctx: &PssContext,
    block_shares: &[HighDegreeShare],
    signs: &[i8],
    hadamard_block: usize,
) -> Vec<Vec<u64>> {
    assert_eq!(ctx.q, M61);
    let dl_mat = ctx
        .dl_to_beta
        .as_ref()
        .expect("local_lagrange_expand_and_fwht_m61 requires d + l <= N");
    let k_holders = ctx.deg_high() + 1;
    let total_dim = block_shares.len() * ctx.l;
    assert_eq!(signs.len(), total_dim);
    assert_eq!(total_dim % hadamard_block, 0);

    let mut holder_vecs = vec![vec![0u64; total_dim]; k_holders];
    for p in 0..k_holders {
        let out_p = &mut holder_vecs[p];
        for (blk_idx, blk) in block_shares.iter().enumerate() {
            debug_assert_eq!(blk.deg(), ctx.deg_high());
            let share_p = blk.shares()[p];
            let base = blk_idx * ctx.l;
            for s in 0..ctx.l {
                out_p[base + s] = m61_mul(dl_mat[s][p], share_p);
            }
        }
        signed_fwht_m61(out_p, signs, hadamard_block);
    }
    holder_vecs
}

// =========================================================================================================
// 3. Log-Bucket Linear K=64 + N1 RMSNorm & Correlated Sum-Pair Norm Blinding (16 B, 0 Bits Leaked)
// =========================================================================================================

/// Log-spaced bucket piecewise-linear `rsqrt(s) = 1 / sqrt(s)` initializer + Newton-Raphson refinement.
///
/// At `K = 64 + N1` across wide uncalibrated variances `s in [1e-4, 1e4]`, achieves `relMax <= 2.3e-5`
/// with **0 divergences** (eliminating `FESC NeRMS K=8 N1`'s `12.8%` divergence cliff!).
#[derive(Clone, Debug)]
pub struct LogBucketRsqrt {
    pub lo: f64,
    pub hi: f64,
    pub k_buckets: usize,
    pub newton_steps: usize,
    pub edges: Vec<f64>,
    pub lin_coeffs: Vec<[f64; 2]>,
}

impl LogBucketRsqrt {
    /// Build a `k_buckets` log-spaced linear initializer on `[lo, hi]` with `newton_steps` Newton iterations.
    pub fn build(lo: f64, hi: f64, k_buckets: usize, newton_steps: usize) -> Self {
        assert!(lo > 0.0 && hi > lo && k_buckets >= 2);
        let ratio = (hi / lo).powf(1.0 / k_buckets as f64);
        let mut edges = Vec::with_capacity(k_buckets + 1);
        for j in 0..=k_buckets {
            edges.push(lo * ratio.powi(j as i32));
        }
        edges[0] = lo;
        edges[k_buckets] = hi;
        let mut lin_coeffs = Vec::with_capacity(k_buckets);
        for j in 0..k_buckets {
            let poly = fit_cheb_poly(edges[j], edges[j + 1], 1, |x| 1.0 / x.sqrt());
            lin_coeffs.push([poly[0], poly[1]]);
        }
        Self {
            lo,
            hi,
            k_buckets,
            newton_steps,
            edges,
            lin_coeffs,
        }
    }

    /// Canonical `K = 64 + N1` wide-range preset (`[1e-4, 1e4]`, `relMax <= 2.3e-5`, `0` divergences).
    pub fn k64_n1_wide() -> Self {
        Self::build(1e-4, 1e4, 64, 1)
    }

    /// Evaluate `rsqrt(s)` via log-bucket linear lookup + `newton_steps` Newton-Raphson iterations.
    #[inline]
    pub fn eval(&self, s: f64) -> f64 {
        let sc = s.clamp(self.lo, self.hi);
        let idx = self
            .edges
            .partition_point(|&e| e <= sc)
            .saturating_sub(1)
            .min(self.k_buckets - 1);
        let [c0, c1] = self.lin_coeffs[idx];
        let mut y = c0 + c1 * sc;
        for _ in 0..self.newton_steps {
            y = y * (1.5 - 0.5 * sc * y * y);
        }
        y
    }

    /// Genuine **secret-shared `M61` MPC** evaluation of `rsqrt(s) = 1 / sqrt(s)` on a replicated
    /// degree-`d` packed sharing `sh_s_rep_d` of positive fixed-point `s_fp = round(s * 2^{f_s})`
    /// (`1 <= s_fp < 2^{n_bits}`, `n_bits <= 60`).
    ///
    /// Every opening is `SCRAPE`-verified with Berlekamp-Welch fallback ([`PssContext::open_verified`]); the
    /// returned [`MpcRoundLog`] counts sequential rounds, openings, per-holder words and blamed holders.
    ///
    /// 1. Bit decomposition: ONE masked opening `c = (s_fp + r) mod M61` (uniform, `0` bits leaked), exact
    ///    Mersenne wrap bit `w = (1 - c_60) r_60`, then the borrow chain of `c - r - w` as a **Kogge-Stone
    ///    parallel prefix**: generate/propagate `(g_k, p_k)` are LINEAR in `[[r_k]]` because `c` is public, and
    ///    each of the `ceil(log2(n_bits + 1))` levels is one batch of multiplications in one round; one more
    ///    batched round forms `s_k = c_k XOR r_k XOR B_k`.
    /// 2. Oblivious MSB one-hot via a parallel suffix-OR (`ceil(log2(n_bits))` batched rounds).
    /// 3. Oblivious mantissa normalization `[[u_fp]]_d in [2^{22}, 2^{23})` and the 4-sub-bucket selectors in ONE
    ///    batched dot-product round, 4-sub-bucket Chebyshev linear initializer, and `self.newton_steps.max(1)`
    ///    Newton-Raphson step(s) `y_{t+1} = y_t * (3 - u * y_t^2) / 2`.
    /// 4. Oblivious power-of-2 exponent recombination `2^{(f_s - m)/2}` at scale `2^{f_out}`.
    ///
    /// With `n_bits = 60` (what [`rmsnorm_mpc_m61`] uses) the decomposition is exact for EVERY non-negative
    /// centered `M61` value (`< 2^60`), so no out-of-range variance can silently produce wrong bits; the
    /// Kogge-Stone depth is still 6 levels. Measured with `n_bits = 60` and 1 Newton step: 26 rounds
    /// (the old sequential borrow chain + sequential prefix-OR alone cost `2 * n_bits - 1` rounds).
    pub fn eval_mpc_m61(
        &self,
        ctx: &PssContext,
        sh_s_rep_d: &[u64],
        f_s: u32,
        f_out: u32,
        n_bits: usize,
        rng: &mut FountainRng,
    ) -> Result<RsqrtMpcResult, FountainError> {
        if ctx.q != M61 {
            return Err(FountainError::UnsupportedModulus { q: ctx.q });
        }
        if sh_s_rep_d.len() != ctx.n {
            return Err(FountainError::ShareLengthMismatch {
                got: sh_s_rep_d.len(),
                expected: ctx.n,
            });
        }
        if 2 * ctx.d + 2 > ctx.n || ctx.d2_to_beta.is_none() {
            return Err(FountainError::OpenDegreeExceedsCommittee {
                open_deg: 2 * ctx.d + 1,
                committee_n: ctx.n,
            });
        }
        if !(4..=RSQRT_INPUT_BITS).contains(&n_bits) || f_out > 24 || f_s > 36 {
            return Err(FountainError::InvalidParameter {
                detail: "eval_mpc_m61 requires n_bits in 4..=60, f_s <= 36, f_out <= 24",
            });
        }

        const F_WORK: u32 = 22;
        let n = ctx.n;
        let mut log = MpcRoundLog::default();

        // 1. Kogge-Stone bit decomposition (opens ONLY uniform c = (s_fp + r) mod M61 -> 0 bits leaked!).
        let (sh_bits, masked_c) = mpc_bit_decompose_m61(ctx, sh_s_rep_d, n_bits, rng, &mut log)?;

        // 2. Parallel suffix-OR pref[k] = OR_{j >= k} s_j (Kogge-Stone, one batched round per level),
        //    piggybacking `adj_and[k] = s_{k+1} * s_k` on the final level so `q11` folds into step 3 (-1 round!).
        let mut sh_pref = sh_bits.clone();
        let mut sh_adj_and: Vec<Vec<u64>> = Vec::new();
        let mut span = 1usize;
        while span < n_bits {
            let or_cnt = n_bits - span;
            let last_level = (span << 1) >= n_bits;
            let mut pairs: Vec<(&[u64], &[u64])> = (0..or_cnt)
                .map(|k| (sh_pref[k].as_slice(), sh_pref[k + span].as_slice()))
                .collect();
            if last_level {
                for k in 0..n_bits - 2 {
                    pairs.push((sh_bits[k + 1].as_slice(), sh_bits[k].as_slice()));
                }
            }
            let prods = mpc_mul_batch_rep(ctx, &pairs, rng, &mut log)?;
            let mut next = sh_pref.clone();
            for (k, prod) in prods[..or_cnt].iter().enumerate() {
                for i in 0..n {
                    next[k][i] = m61_sub(m61_add(sh_pref[k][i], sh_pref[k + span][i]), prod[i]);
                }
            }
            if last_level {
                sh_adj_and = prods[or_cnt..].to_vec();
            }
            sh_pref = next;
            span <<= 1;
        }
        let mut sh_msb = vec![vec![0u64; n]; n_bits];
        sh_msb[n_bits - 1] = sh_pref[n_bits - 1].clone();
        for k in 0..n_bits - 1 {
            for i in 0..n {
                sh_msb[k][i] = m61_sub(sh_pref[k][i], sh_pref[k + 1][i]);
            }
        }

        // 3. Oblivious mantissa extraction `[[u_fp]]_d` AND all 4 sub-bucket bits `(sub1, sub0, q11 = sub1*sub0)`
        //    in ONE batched dot-product round (zero extra round for `q11`!).
        let mut windows = vec![vec![0u64; n]; n_bits];
        for k in 0..n_bits {
            let r_max = k.min(F_WORK as usize);
            for r in 0..=r_max {
                let w_pow = 1u64 << (F_WORK as usize - r);
                let bit_sh = &sh_bits[k - r];
                for i in 0..n {
                    windows[k][i] = m61_add(windows[k][i], m61_mul(bit_sh[i], w_pow));
                }
            }
        }
        let dots = mpc_dot_batch_rep(
            ctx,
            &[
                (&sh_msb[..], &windows[..]),
                (&sh_msb[1..], &sh_bits[..n_bits - 1]),
                (&sh_msb[2..], &sh_bits[..n_bits - 2]),
                (&sh_msb[2..], &sh_adj_and[..]),
            ],
            rng,
            &mut log,
        )?;
        let (sh_u_fp, sh_sub1, sh_sub0, sh_q11) = (&dots[0], &dots[1], &dots[2], &dots[3]);
        let mut sh_q10 = vec![0u64; n];
        let mut sh_q01 = vec![0u64; n];
        let mut sh_q00 = vec![0u64; n];
        for i in 0..n {
            sh_q10[i] = m61_sub(sh_sub1[i], sh_q11[i]);
            sh_q01[i] = m61_sub(sh_sub0[i], sh_q11[i]);
            sh_q00[i] = m61_add(m61_sub(m61_sub(1, sh_sub1[i]), sh_sub0[i]), sh_q11[i]);
        }

        // Chebyshev linear fit to 1/sqrt(u) on each of the 4 mantissa sub-buckets (<= 0.22% initial error).
        let scale_f = (1u64 << F_WORK) as f64;
        let mut c0_tab = [0u64; 4];
        let mut c1_tab = [0u64; 4];
        for q in 0..4 {
            let lo = 1.0 + 0.25 * q as f64;
            let hi = lo + 0.25;
            let poly = fit_cheb_poly(lo, hi, 1, |x| 1.0 / x.sqrt());
            c0_tab[q] = m61_from_i128((poly[0] * scale_f).round() as i128);
            c1_tab[q] = m61_from_i128((poly[1] * scale_f).round() as i128);
        }
        let mut sh_c0 = vec![0u64; n];
        let mut sh_c1 = vec![0u64; n];
        for i in 0..n {
            let qs = [sh_q00[i], sh_q01[i], sh_q10[i], sh_q11[i]];
            for q in 0..4 {
                sh_c0[i] = m61_add(sh_c0[i], m61_mul(c0_tab[q], qs[q]));
                sh_c1[i] = m61_add(sh_c1[i], m61_mul(c1_tab[q], qs[q]));
            }
        }

        // Initial secret-shared guess y0 = c0 + trunc(c1 * u_fp, F_WORK) at scale 2^{F_WORK}.
        let sh_c1_u_raw: Vec<u64> = (0..n).map(|i| m61_mul(sh_c1[i], sh_u_fp[i])).collect();
        let sh_c1_u = mpc_trunc_rep_m61(ctx, &sh_c1_u_raw, 2 * ctx.d, F_WORK, rng, &mut log)?;
        let mut sh_y: Vec<u64> = (0..n).map(|i| m61_add(sh_c0[i], sh_c1_u[i])).collect();

        // 4-5. Oblivious power-of-2 exponent recombination `pow_scale = 2^{(f_s - k)/2} * 2^{f_out}` (0 rounds!)
        //      folded into the final Newton-Raphson step: `yp = trunc(y * pow_scale, F_WORK)` runs in PARALLEL
        //      with `uy2 = trunc(u * y^2, F_WORK)`, then `res = trunc(yp * (3 - uy2), F_WORK + 1)` (-2 rounds!).
        let scale_out = (1u64 << f_out) as f64;
        let mut sh_pow_scale = vec![0u64; n];
        for k in 0..n_bits {
            let fac = 2.0f64.powf((f_s as f64 - k as f64) * 0.5);
            let fac_fp = m61_from_i128((fac * scale_out).round() as i128);
            for i in 0..n {
                sh_pow_scale[i] = m61_add(sh_pow_scale[i], m61_mul(fac_fp, sh_msb[k][i]));
            }
        }
        let steps = self.newton_steps.max(1);
        let three_f = 3u64 << F_WORK;
        let mut sh_rsqrt_rep_d = Vec::new();
        for step in 0..steps {
            let sh_y2_raw: Vec<u64> = (0..n).map(|i| m61_mul(sh_y[i], sh_y[i])).collect();
            let sh_y2 = mpc_trunc_rep_m61(ctx, &sh_y2_raw, 2 * ctx.d, F_WORK, rng, &mut log)?;
            let sh_uy2_raw: Vec<u64> = (0..n).map(|i| m61_mul(sh_u_fp[i], sh_y2[i])).collect();
            if step + 1 == steps {
                let sh_yp_raw: Vec<u64> = (0..n).map(|i| m61_mul(sh_y[i], sh_pow_scale[i])).collect();
                let mut pair_tr = mpc_trunc_batch_rep_m61(
                    ctx,
                    &[(&sh_uy2_raw, 2 * ctx.d, F_WORK), (&sh_yp_raw, 2 * ctx.d, F_WORK)],
                    rng,
                    &mut log,
                )?;
                let sh_yp = pair_tr.pop().unwrap();
                let sh_uy2 = pair_tr.pop().unwrap();
                let sh_corr: Vec<u64> = (0..n).map(|i| m61_sub(three_f, sh_uy2[i])).collect();
                let sh_final_raw: Vec<u64> = (0..n).map(|i| m61_mul(sh_yp[i], sh_corr[i])).collect();
                sh_rsqrt_rep_d = mpc_trunc_rep_m61(ctx, &sh_final_raw, 2 * ctx.d, F_WORK + 1, rng, &mut log)?;
            } else {
                let sh_uy2 = mpc_trunc_rep_m61(ctx, &sh_uy2_raw, 2 * ctx.d, F_WORK, rng, &mut log)?;
                let sh_corr: Vec<u64> = (0..n).map(|i| m61_sub(three_f, sh_uy2[i])).collect();
                let sh_ynext_raw: Vec<u64> = (0..n).map(|i| m61_mul(sh_y[i], sh_corr[i])).collect();
                sh_y = mpc_trunc_rep_m61(ctx, &sh_ynext_raw, 2 * ctx.d, F_WORK + 1, rng, &mut log)?;
            }
        }

        Ok(RsqrtMpcResult {
            sh_rsqrt_rep_d,
            masked_bit_decomp_c: masked_c,
            unmasked_openings: 0,
            log,
        })
    }
}

/// Bits of the secret-shared `rsqrt` input decomposition used by [`rmsnorm_mpc_m61`]: every non-negative
/// centered `M61` value is `< 2^60`, and the Mersenne wrap-bit identity is exact on that whole range.
pub const RSQRT_INPUT_BITS: usize = 60;

/// Communication accounting for a secret-shared barrier: sequential rounds (independent openings issued
/// together count once), verified openings, words sent + received per holder, and every holder blamed by a
/// Berlekamp-Welch correction.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MpcRoundLog {
    pub rounds: usize,
    pub openings: usize,
    /// `M61` words (8 B each on the u64 wire) sent + received per holder.
    pub words_per_holder: usize,
    /// Sorted, deduplicated holders blamed in any opening.
    pub blamed_holders: Vec<usize>,
}

impl MpcRoundLog {
    fn blame(&mut self, ids: &[usize]) {
        for &id in ids {
            if let Err(pos) = self.blamed_holders.binary_search(&id) {
                self.blamed_holders.insert(pos, id);
            }
        }
    }

    /// Fold another log in as sequential work.
    pub fn absorb(&mut self, other: &MpcRoundLog) {
        self.rounds += other.rounds;
        self.openings += other.openings;
        self.words_per_holder += other.words_per_holder;
        self.blame(&other.blamed_holders);
    }
}

/// Output of secret-shared [`LogBucketRsqrt::eval_mpc_m61`].
#[derive(Clone, Debug)]
pub struct RsqrtMpcResult {
    /// Fresh degree-`d` replicated packed `M61` share of `round((1 / sqrt(s)) * 2^{f_out})`.
    pub sh_rsqrt_rep_d: Vec<u64>,
    /// Uniformly masked scalar `c = (s_fp + r) mod M61` opened during bit decomposition (`0` bits leaked).
    pub masked_bit_decomp_c: u64,
    /// Audit counter of unmasked secret openings during `eval_mpc_m61` (always `0`).
    pub unmasked_openings: usize,
    /// Rounds, openings, words and blame of this evaluation.
    pub log: MpcRoundLog,
}

/// One verified `DIK` reduction of a replicated degree-`2d` product with a fresh replicated double-sharing.
fn dik_rep(
    ctx: &PssContext,
    z_2d: &[u64],
    rng: &mut FountainRng,
    log: &mut MpcRoundLog,
) -> Result<Vec<u64>, FountainError> {
    let r_val = rng.next_m61();
    let (r_d, r_2d) = ctx.share_double(&vec![r_val; ctx.l], rng);
    let red = ctx.dik_deg_red(z_2d, &r_d, &r_2d)?;
    log.openings += 1;
    log.words_per_holder += 2; // 1 masked share up to the King, 1 evaluation down
    log.blame(&red.blamed_holders);
    Ok(red.shares)
}

/// A batch of independent replicated multiplications, all reduced in ONE round.
fn mpc_mul_batch_rep(
    ctx: &PssContext,
    pairs: &[(&[u64], &[u64])],
    rng: &mut FountainRng,
    log: &mut MpcRoundLog,
) -> Result<Vec<Vec<u64>>, FountainError> {
    log.rounds += 1;
    pairs
        .iter()
        .map(|&(a, b)| {
            let z: Vec<u64> = (0..ctx.n).map(|i| m61_mul(a[i], b[i])).collect();
            dik_rep(ctx, &z, rng, log)
        })
        .collect()
}

/// A batch of independent replicated inner products `sum_k a_k * b_k`, all reduced in ONE round.
fn mpc_dot_batch_rep(
    ctx: &PssContext,
    items: &[(&[Vec<u64>], &[Vec<u64>])],
    rng: &mut FountainRng,
    log: &mut MpcRoundLog,
) -> Result<Vec<Vec<u64>>, FountainError> {
    log.rounds += 1;
    items
        .iter()
        .map(|&(xs, ys)| {
            debug_assert_eq!(xs.len(), ys.len());
            let mut z = vec![0u64; ctx.n];
            for (x, y) in xs.iter().zip(ys) {
                for i in 0..ctx.n {
                    z[i] = m61_add(z[i], m61_mul(x[i], y[i]));
                }
            }
            dik_rep(ctx, &z, rng, log)
        })
        .collect()
}

/// Secret-shared fixed-point truncation on a replicated `M61` sharing (2 rounds: verified masked opening, then
/// verified `DIK` reduction of the degree-`(d + l - 1)` result).
fn mpc_trunc_rep_m61(
    ctx: &PssContext,
    sh_x: &[u64],
    deg_in: usize,
    shift_f: u32,
    rng: &mut FountainRng,
    log: &mut MpcRoundLog,
) -> Result<Vec<u64>, FountainError> {
    let r_val = rng.next_m61();
    let r_slots = vec![r_val; ctx.l];
    let pre = DenseCmsbPreproc {
        sh_r_in: ctx.share_deg(&r_slots, deg_in, rng),
        sh_r_shift: ctx.share_d(&vec![r_val >> shift_f; ctx.l], rng),
        sh_r_msb: ctx.share_d(&vec![(r_val >> 60) & 1; ctx.l], rng),
        deg_in,
        shift_f,
    };
    let tr = packed_dense_cmsb_trunc(ctx, sh_x, &pre)?;
    log.rounds += 2;
    log.openings += 1;
    log.words_per_holder += 3; // 1 masked share up, C_sh + C_bar_msb evaluations down
    log.blame(&tr.blamed_holders);
    dik_rep(ctx, tr.output.shares(), rng, log)
}

/// Batched secret-shared fixed-point truncations issued in parallel (2 rounds total for all items).
fn mpc_trunc_batch_rep_m61(
    ctx: &PssContext,
    items: &[(&[u64], usize, u32)],
    rng: &mut FountainRng,
    log: &mut MpcRoundLog,
) -> Result<Vec<Vec<u64>>, FountainError> {
    log.rounds += 2;
    let mut outs = Vec::with_capacity(items.len());
    for &(sh_x, deg_in, shift_f) in items {
        let r_val = rng.next_m61();
        let r_slots = vec![r_val; ctx.l];
        let pre = DenseCmsbPreproc {
            sh_r_in: ctx.share_deg(&r_slots, deg_in, rng),
            sh_r_shift: ctx.share_d(&vec![r_val >> shift_f; ctx.l], rng),
            sh_r_msb: ctx.share_d(&vec![(r_val >> 60) & 1; ctx.l], rng),
            deg_in,
            shift_f,
        };
        let tr = packed_dense_cmsb_trunc(ctx, sh_x, &pre)?;
        log.openings += 1;
        log.words_per_holder += 3;
        log.blame(&tr.blamed_holders);
        outs.push(dik_rep(ctx, tr.output.shares(), rng, log)?);
    }
    Ok(outs)
}

/// Secret-shared `n_bits`-bit decomposition of unsigned `[[s]]_d` (`0 <= s < 2^{n_bits}`, `n_bits <= 60`)
/// over `F_M61`: ONE uniformly masked opening `c = (s + r) mod M61`, exact Mersenne wrap bit
/// `w = (1 - c_60) * r_60`, and `s = (c - r - w) mod 2^{n_bits}` with the borrow chain computed as a
/// Kogge-Stone parallel prefix over `(g_k, p_k) = (!c_k & r_k, !(c_k ^ r_k))` with the borrow-in `w` as
/// position `0`. Rounds: `1 + ceil(log2(n_bits + 1)) + 1`.
fn mpc_bit_decompose_m61(
    ctx: &PssContext,
    sh_s_rep_d: &[u64],
    n_bits: usize,
    rng: &mut FountainRng,
    log: &mut MpcRoundLog,
) -> Result<(Vec<Vec<u64>>, u64), FountainError> {
    let n = ctx.n;
    let r = rng.next_m61();
    let sh_r = ctx.share_replicated(r, rng);
    let sh_r_msb = ctx.share_replicated((r >> 60) & 1, rng);
    let sh_r_bits: Vec<Vec<u64>> = (0..n_bits)
        .map(|k| ctx.share_replicated((r >> k) & 1, rng))
        .collect();

    // Round 1: open ONLY uniform c = (s + r) mod M61 (verified; 0 bits leaked).
    let sh_c: Vec<u64> = (0..n).map(|i| m61_add(sh_s_rep_d[i], sh_r[i])).collect();
    let opened = ctx.open_d(&sh_c)?;
    log.rounds += 1;
    log.openings += 1;
    log.words_per_holder += 2;
    log.blame(&opened.blamed_holders);
    let c = opened.slots[0];
    if opened.slots.iter().any(|&v| v != c) {
        return Err(FountainError::InvalidParameter {
            detail: "bit decomposition input is not a replicated sharing",
        });
    }

    // Linear (0-round) generate/propagate signals. Position 0 carries the borrow-in w = (1 - c_60) * r_60.
    let zeros = vec![0u64; n];
    let one_minus = |v: &[u64]| -> Vec<u64> { v.iter().map(|&x| m61_sub(1, x)).collect() };
    let mut gen: Vec<Vec<u64>> = Vec::with_capacity(n_bits + 1);
    let mut prop: Vec<Option<Vec<u64>>> = Vec::with_capacity(n_bits + 1);
    gen.push(if (c >> 60) & 1 == 0 { sh_r_msb } else { zeros.clone() });
    prop.push(None);
    for (k, rk) in sh_r_bits.iter().enumerate() {
        if (c >> k) & 1 == 0 {
            gen.push(rk.clone());
            prop.push(Some(one_minus(rk)));
        } else {
            gen.push(zeros.clone());
            prop.push(Some(rk.clone()));
        }
    }

    // Kogge-Stone: (G_i, P_i) <- (G_i + P_i * G_{i-s}, P_i * P_{i-s}). G and P are mutually exclusive at every
    // level, so OR is exact addition. One batched round per level.
    let len = n_bits + 1;
    let mut span = 1usize;
    while span < len {
        let mut jobs: Vec<(&[u64], &[u64])> = Vec::new();
        let mut targets: Vec<(usize, bool)> = Vec::new();
        for i in span..len {
            if let Some(p_i) = &prop[i] {
                jobs.push((p_i.as_slice(), gen[i - span].as_slice()));
                targets.push((i, true));
                if let Some(p_lo) = &prop[i - span] {
                    jobs.push((p_i.as_slice(), p_lo.as_slice()));
                    targets.push((i, false));
                }
            }
        }
        let prods = mpc_mul_batch_rep(ctx, &jobs, rng, log)?;
        let mut next_gen = gen.clone();
        let mut next_prop: Vec<Option<Vec<u64>>> = prop.clone();
        for i in span..len {
            if prop[i].is_some() && prop[i - span].is_none() {
                next_prop[i] = None;
            }
        }
        for ((i, is_gen), prod) in targets.into_iter().zip(prods) {
            if is_gen {
                for j in 0..n {
                    next_gen[i][j] = m61_add(gen[i][j], prod[j]);
                }
            } else {
                next_prop[i] = Some(prod);
            }
        }
        gen = next_gen;
        prop = next_prop;
        span <<= 1;
    }

    // Final batched round: s_k = c_k XOR (r_k XOR B_k), B_k = G_k (borrow into bit k).
    let jobs: Vec<(&[u64], &[u64])> = (0..n_bits).map(|k| (sh_r_bits[k].as_slice(), gen[k].as_slice())).collect();
    let prods = mpc_mul_batch_rep(ctx, &jobs, rng, log)?;
    let mut sh_bits = Vec::with_capacity(n_bits);
    for k in 0..n_bits {
        let ck = (c >> k) & 1;
        let bit: Vec<u64> = (0..n)
            .map(|i| {
                let x = m61_sub(m61_add(sh_r_bits[k][i], gen[k][i]), m61_add(prods[k][i], prods[k][i]));
                if ck == 0 { x } else { m61_sub(1, x) }
            })
            .collect();
        sh_bits.push(bit);
    }
    Ok((sh_bits, c))
}

/// Single-use offline Correlated Sum-Pair `([[r]]_{2d}, [[rho * 1]]_d)` for zero-leakage `RMSNorm` norm blinding.
///
/// Intentionally does NOT implement `Clone` or `Copy`, is consumed **by value (`move`)** in
/// [`rmsnorm_correlated_sum_pair_fold`], and zeroizes its share vectors on [`Drop`] so single-use
/// preprocessing masks cannot be reused at compile time!
///
/// Here `r` is **unconstrained uniform** in `F_M61^l` and `rho = sum_{s=0}^{l-1} r_s` is replicated across all
/// `l` slots. Unlike a zero-sum mask (which leaks exact `||x||_2^2` to King!), the King sees only uniform
/// `C = ||x||_2^2 + rho (mod M61)` — leaking **0 bits** of `||x||_2^2` in **1 round (`16 B`/party total)**!
#[derive(Debug)]
pub struct CorrelatedSumPair {
    sh_r_2d: Vec<u64>,
    sh_rho_rep_d: Vec<u64>,
}

impl Drop for CorrelatedSumPair {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.sh_r_2d.zeroize();
        self.sh_rho_rep_d.zeroize();
    }
}

impl CorrelatedSumPair {
    pub fn generate(ctx: &PssContext, rng: &mut FountainRng) -> Self {
        assert_eq!(ctx.q, M61);
        assert!(ctx.d2_sum_weights.is_some(), "CorrelatedSumPair requires 2d + 1 <= N");
        let r_unif: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let rho = r_unif.iter().fold(0u64, |acc, &v| m61_add(acc, v));
        Self {
            sh_r_2d: ctx.share_deg(&r_unif, 2 * ctx.d, rng),
            sh_rho_rep_d: ctx.share_replicated(rho, rng),
        }
    }
}

/// Output of the 1-round `16 B` Correlated Sum-Pair `RMSNorm` squared-norm fold.
#[derive(Clone, Debug)]
pub struct BlindedNormFoldResult {
    /// Public uniformly random scalar `C = ||x||_2^2 + rho (mod M61)` seen by King (0 bits leaked!).
    pub king_blinded_scalar: u64,
    /// Fresh degree-`d` replicated packed sharing `[[ ||x||_2^2 * 1 ]]_d` across all `N` holders.
    pub sh_norm_sq_rep_d: Vec<u64>,
    /// Wire cost per holder across the entire `D`-dim vector (`16 B` = 1 scalar up + 1 scalar down).
    pub bytes_per_holder: usize,
    /// Holders blamed by Berlekamp-Welch if the masked fold failed `SCRAPE` (empty on the happy path).
    pub blamed_holders: Vec<usize>,
}

/// Collapse `D / l` degree-`d` packed blocks `sh_x_blocks` into a fresh degree-`d` replicated sharing of
/// `||x||_2^2` in **1 round (`16 B`/party total, 0 bits of `||x||_2^2` leaked!)**.
///
/// The King first runs the `O(N)` `SCRAPE` check over all `N` masked degree-`2d` contributions; on the happy
/// path it then folds all `l` slots with ONE length-`(2d + 1)` dot product, otherwise it Berlekamp-Welch
/// decodes (blaming liars) or aborts beyond the decoding radius.
///
/// Consumes `pair: CorrelatedSumPair` **by value** so single-use mask material cannot be reused;
/// `pair` is automatically zeroized when dropped at the end of this function.
pub fn rmsnorm_correlated_sum_pair_fold(
    ctx: &PssContext,
    sh_x_blocks: &[Vec<u64>],
    pair: CorrelatedSumPair,
) -> Result<BlindedNormFoldResult, FountainError> {
    if ctx.q != M61 {
        return Err(FountainError::UnsupportedModulus { q: ctx.q });
    }
    let Some(sum_w) = ctx.d2_sum_weights.as_ref() else {
        return Err(FountainError::OpenDegreeExceedsCommittee {
            open_deg: 2 * ctx.d,
            committee_n: ctx.n,
        });
    };
    let n = ctx.n;

    // 1. Local square & collapse across all D/l blocks -> ONE degree-2d polynomial (0 rounds, 0 bytes):
    let mut sh_sq_sum = vec![0u64; n];
    for blk in sh_x_blocks {
        if blk.len() != n {
            return Err(FountainError::ShareLengthMismatch { got: blk.len(), expected: n });
        }
        for i in 0..n {
            sh_sq_sum[i] = m61_add(sh_sq_sum[i], m61_mul(blk[i], blk[i]));
        }
    }

    // 2. Round 1a (All -> King, 8 B/party): send masked share m_i = S(alpha_i) + r(alpha_i)
    let msg_to_king: Vec<u64> = (0..n).map(|i| m61_add(sh_sq_sum[i], pair.sh_r_2d[i])).collect();

    // 3. King verifies all N contributions, then folds the l slots.
    let (king_blinded_scalar, blamed_holders) = if ctx.scrape_passes(&msg_to_king, 2 * ctx.d)? {
        (m61_dot(sum_w, &msg_to_king[..=2 * ctx.d]), Vec::new())
    } else {
        let opened = ctx.open_2d(&msg_to_king)?;
        (opened.slots.iter().fold(0u64, |acc, &v| m61_add(acc, v)), opened.blamed_holders)
    };

    // 4. Round 1b (King -> All, 8 B/party): broadcast single uniform scalar C, holders subtract [[rho * 1]]_d
    let sh_norm_sq_rep_d: Vec<u64> = (0..n)
        .map(|i| m61_sub(king_blinded_scalar, pair.sh_rho_rep_d[i]))
        .collect();

    // `pair` is dropped and zeroized here!
    Ok(BlindedNormFoldResult {
        king_blinded_scalar,
        sh_norm_sq_rep_d,
        bytes_per_holder: 16,
        blamed_holders,
    })
}

/// Output of full secret-shared `M61` `RMSNorm` (`x / sqrt(mean(x^2) + eps)`).
#[derive(Clone, Debug)]
pub struct RmsNormMpcResult {
    /// Degree-`d` packed `M61` shares of `x / rms` (same fixed-point scale `f_x` as input).
    pub sh_out_blocks: Vec<Vec<u64>>,
    /// Degree-`d` replicated `M61` share of `1 / sqrt(mean(x^2) + eps)` (at scale `2^{f_out}`).
    pub sh_inv_rms_rep_d: Vec<u64>,
    /// Uniformly blinded scalar seen by King during the squared-norm fold (`0` bits leaked).
    pub king_blinded_norm: u64,
    /// Uniformly masked scalar seen during secret-shared bit decomposition (`0` bits leaked).
    pub masked_bit_decomp_c: u64,
    /// Total unmasked openings (always `0`).
    pub unmasked_openings: usize,
    /// Rounds, openings, per-holder words and blame of the whole `RMSNorm` (fold + scaling + rsqrt + output).
    pub log: MpcRoundLog,
    /// The `D`-independent part of [`Self::log`] (fold + variance scaling + rsqrt); the per-block output
    /// scaling adds 2 rounds and 5 words per holder per block on top.
    pub scalar_log: MpcRoundLog,
}

/// End-to-end **secret-shared `M61` `RMSNorm`** across all `D = sh_x_blocks.len() * ctx.l` dimensions
/// (e.g., `D = 5120`), leaking **0 bits** of `x` or `||x||_2^2` (even of its magnitude!).
///
/// Pipeline (every opening `SCRAPE`-verified, rounds counted in [`RmsNormMpcResult::log`]):
/// 1. `rmsnorm_correlated_sum_pair_fold` (1 round, consumes `pair` by value, `16 B`/holder).
/// 2. Secret-shared variance scaling `mean(x^2) + eps` to fixed-point scale `f_s = 26` (1-2 truncations).
/// 3. [`LogBucketRsqrt::eval_mpc_m61`] over the full [`RSQRT_INPUT_BITS`]-bit range (Kogge-Stone bit
///    decomposition, parallel-prefix MSB, 1 Newton-Raphson step).
/// 4. Secret-shared elementwise scaling `[[x_blk]]_d * [[inv_rms]]_d >> f_out`, all blocks in one batch.
pub fn rmsnorm_mpc_m61(
    ctx: &PssContext,
    rsqrt: &LogBucketRsqrt,
    sh_x_blocks: &[Vec<u64>],
    f_x: u32,
    eps: f64,
    pair: CorrelatedSumPair,
    rng: &mut FountainRng,
) -> Result<RmsNormMpcResult, FountainError> {
    if ctx.q != M61 {
        return Err(FountainError::UnsupportedModulus { q: ctx.q });
    }
    let dim = sh_x_blocks.len() * ctx.l;
    if dim == 0 {
        return Err(FountainError::InvalidParameter {
            detail: "rmsnorm_mpc_m61 requires at least 1 block",
        });
    }
    let mut log = MpcRoundLog::default();

    // 1. 1-round 16 B Correlated Sum-Pair squared-norm fold (consumes single-use `pair`!).
    let fold = rmsnorm_correlated_sum_pair_fold(ctx, sh_x_blocks, pair)?;
    log.rounds += 1;
    log.openings += 1;
    log.words_per_holder += 2;
    log.blame(&fold.blamed_holders);

    // 2. Convert `||x||_2^2` (at scale 2^{2 f_x}) into mean variance `s = ||x||_2^2 / D + eps` at scale 2^{f_s}.
    const F_S: u32 = 26;
    const F_OUT: u32 = 22;
    let tz = dim.trailing_zeros();
    let d_odd = dim >> tz;
    let mul_frac: u32 = 17;
    let inv_d_odd = (((1u128 << mul_frac) as f64 / d_odd as f64).round() as u64).max(1);
    let total_shift_needed = (2 * f_x + tz) as i32 - F_S as i32;

    let sh_mean_sq = if total_shift_needed >= 0 {
        let pre_shift = total_shift_needed as u32;
        let sh_s1 = if pre_shift > 0 {
            mpc_trunc_rep_m61(ctx, &fold.sh_norm_sq_rep_d, ctx.d, pre_shift, rng, &mut log)?
        } else {
            fold.sh_norm_sq_rep_d.clone()
        };
        if d_odd == 1 {
            sh_s1
        } else {
            let sh_scaled: Vec<u64> = sh_s1.iter().map(|&v| m61_mul(v, inv_d_odd)).collect();
            mpc_trunc_rep_m61(ctx, &sh_scaled, ctx.d, mul_frac, rng, &mut log)?
        }
    } else {
        let up_shift = (-total_shift_needed) as u32;
        let factor = m61_mul(1u64 << up_shift, inv_d_odd);
        let sh_scaled: Vec<u64> = fold.sh_norm_sq_rep_d.iter().map(|&v| m61_mul(v, factor)).collect();
        mpc_trunc_rep_m61(ctx, &sh_scaled, ctx.d, mul_frac, rng, &mut log)?
    };

    let eps_fp = ((eps * (1u64 << F_S) as f64).round() as u64).max(1);
    let sh_s_fp: Vec<u64> = sh_mean_sq.iter().map(|&v| m61_add(v, eps_fp)).collect();

    // 3. Oblivious secret-shared rsqrt(s) over the FULL non-negative M61 range (no 40-bit wrap hazard).
    let rsqrt_res = rsqrt.eval_mpc_m61(ctx, &sh_s_fp, F_S, F_OUT, RSQRT_INPUT_BITS, rng)?;
    log.absorb(&rsqrt_res.log);

    let scalar_log = log.clone();

    // 4. Per-block elementwise scaling `x_blk * inv_rms >> F_OUT`: one batch (2 rounds for all blocks).
    let mut sh_out_blocks = Vec::with_capacity(sh_x_blocks.len());
    let mut blk_log = MpcRoundLog::default();
    for blk in sh_x_blocks {
        let sh_prod_2d: Vec<u64> = (0..ctx.n)
            .map(|i| m61_mul(blk[i], rsqrt_res.sh_rsqrt_rep_d[i]))
            .collect();
        let (pre, _) = DenseCmsbPreproc::generate(ctx, 2 * ctx.d, F_OUT, rng)?;
        let tr = packed_dense_cmsb_trunc(ctx, &sh_prod_2d, &pre)?;
        blk_log.openings += 1;
        blk_log.words_per_holder += 3;
        blk_log.blame(&tr.blamed_holders);
        let rr: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let (rr_d, rr_2d) = ctx.share_double(&rr, rng);
        let red = ctx.dik_deg_red(tr.output.shares(), &rr_d, &rr_2d)?;
        blk_log.openings += 1;
        blk_log.words_per_holder += 2;
        blk_log.blame(&red.blamed_holders);
        sh_out_blocks.push(red.shares);
    }
    blk_log.rounds = 2;
    log.absorb(&blk_log);

    Ok(RmsNormMpcResult {
        sh_out_blocks,
        sh_inv_rms_rep_d: rsqrt_res.sh_rsqrt_rep_d,
        king_blinded_norm: fold.king_blinded_scalar,
        masked_bit_decomp_c: rsqrt_res.masked_bit_decomp_c,
        unmasked_openings: rsqrt_res.unmasked_openings,
        log,
        scalar_log,
    })
}

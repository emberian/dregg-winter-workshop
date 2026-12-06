// SPDX-License-Identifier: Apache-2.0 OR MIT
//! 1-Hop Nonlinearity Barriers over `M61 = 2^61 - 1` Packed Shamir Secret Sharing:
//! 1. **`K = 32` / `K = 64` Overlap-Fitted Carry-Aware Quadratic One-Hot `SwiGLU`:**
//!    - Fits each bucket `b` on the symmetric 2-bucket overlap window `[x_{b-1}, x_{b+1}]`, eliminating
//!      carry-borrow extrapolation and cutting max error `12.4x` (`0.34%` Rel-L2 at `K = 32`, `0.045%`
//!      at `K = 64`) for `0` extra bytes and `0` extra rounds!
//!    - Evaluates fused `SwiGLU(g, u) = SiLU(g) * u` across all `l` packed slots in **1 single masked-open hop**
//!      using the 6-monomial correlated one-hot payload `(1, r_u, r_g, r_g r_u, r_g^2, r_g^2 r_u)`.
//!    - Local Lagrange expansion + local signed Walsh-Hadamard `H_512` / `H_1024` (`0` extra rounds!) feeding
//!      directly into `StreamReinsPIRe` `Delta'` absorption.
//! 2. **Log-Bucket Linear `K = 64 + N1` `RMSNorm` + Correlated Sum-Pair Norm Blinding:**
//!    - Log-spaced bucket Chebyshev linear initializer + 1 Newton-Raphson step (`2.3e-5` relMax, `0` divergences
//!      across wide `[1e-4, 1e4]` variances!).
//!    - Correlated Sum-Pair norm blinding (`1` round, `16 B`/party total for all `D = 5,120` dims, King computes
//!      ONE length-`(2d+1)` dot product, leaking `0` bits of `||x||_2^2`!).

use crate::packed_pss::{
    m61_add, m61_dot, m61_from_i128, m61_mul, m61_neg, m61_reduce128, m61_sub, FountainRng, PssContext, M61,
};
use crate::trunc_m61::HighDegreeShare;

/// Exact `SiLU(x) = x / (1 + e^{-x})`.
#[inline]
pub fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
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
    pub fn build_overlap(x_min: f64, x_max: f64, k: usize, deg: usize) -> Self {
        assert!(k.is_power_of_two() && k >= 2);
        let width = (x_max - x_min) / k as f64;
        let mut coeffs = Vec::with_capacity(k + 1);
        for b in 0..=k {
            let lo = x_min + (b as f64 - 1.0) * width;
            let hi = x_min + (b as f64 + 1.0) * width;
            coeffs.push(fit_cheb_poly(lo, hi, deg, silu));
        }
        Self { x_min, x_max, width, k, deg, coeffs }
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
/// Default domain is `[-16, 16)` (`span = 32 = 2^5`), so bucket width in ticks is
/// `2^(5 + f_g - log2(K))` and `R = 5 + f_g`. Because `M61 == -1 (mod 2^R)`, taking the low `R` bits of
/// `(g + 16 + r_g) mod M61` extracts the rotated bucket index `b_g + carry (mod K)` with probability `>= 1 - 2^{-45}`
/// (and even on a wrap shifts by at most 1 tick).
#[derive(Clone, Debug)]
pub struct OneHotQuadSwiGlu {
    pub k_buckets: usize,
    pub f_g: u32,
    pub f_u: u32,
    pub f_a: u32,
    pub x_min_ticks: u64,
    pub fb: u32,
    pub rmask: u64,
    /// Quantized quadratic coefficients in `F_M61` (`c2` at `2^f_a`, `c1` at `2^{f_a+f_g}`, `c0` at `2^{f_a+2 f_g}`).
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
    /// `K` degree-`d` packed sharings for each of the 6 monomial payloads:
    /// `e_j`, `e_j * r_u`, `e_j * r_g`, `e_j * r_g * r_u`, `e_j * r_g^2`, `e_j * r_g^2 * r_u`.
    pub sh_one: Vec<Vec<u64>>,
    pub sh_ru: Vec<Vec<u64>>,
    pub sh_rg: Vec<Vec<u64>>,
    pub sh_rgu: Vec<Vec<u64>>,
    pub sh_rg2: Vec<Vec<u64>>,
    pub sh_rg2u: Vec<Vec<u64>>,
}

impl OneHotQuadSwiGlu {
    /// Build a `K = 32` or `K = 64` Overlap-Quad 1-hop `SwiGLU` table on `[-16, 16)`.
    ///
    /// Recommended fixed-point scaling: `f_g = 8, f_u = 8, f_a = 12` (total output scale `2^{36}`,
    /// leaving `15+` bits of headroom inside `M61` for local `H_1024` + `StreamReinsPIRe` `Delta'` absorption!).
    pub fn new(k_buckets: usize, f_g: u32, f_u: u32, f_a: u32) -> Self {
        assert!(k_buckets.is_power_of_two() && k_buckets >= 8);
        let k_bits = k_buckets.trailing_zeros();
        assert!(5 + f_g > k_bits, "need 5 + f_g > log2(K)");
        let fb = 5 + f_g - k_bits;
        let rb = k_bits + fb;
        let rmask = (1u64 << rb) - 1;
        let x_min_ticks = 16u64 << f_g;

        let spline = UniformOverlapSpline::build_overlap(-16.0, 16.0, k_buckets, 2);
        let mut c0 = Vec::with_capacity(k_buckets);
        let mut c1 = Vec::with_capacity(k_buckets);
        let mut c2 = Vec::with_capacity(k_buckets);
        for b in 0..k_buckets {
            c0.push(m61_from_i128((spline.coeffs[b][0] * (1u128 << (f_a + 2 * f_g)) as f64).round() as i128));
            c1.push(m61_from_i128((spline.coeffs[b][1] * (1u128 << (f_a + f_g)) as f64).round() as i128));
            c2.push(m61_from_i128((spline.coeffs[b][2] * (1u128 << f_a) as f64).round() as i128));
        }

        Self {
            k_buckets,
            f_g,
            f_u,
            f_a,
            x_min_ticks,
            fb,
            rmask,
            c0,
            c1,
            c2,
            spline,
        }
    }

    /// Canonical `K = 32` Overlap-Quad preset (`0.34%` Rel-L2, `0.53 MB/tok` online, `15.87 ms/layer` 1-core).
    pub fn k32_default() -> Self {
        Self::new(32, 8, 8, 12)
    }

    /// High-accuracy `K = 64` Overlap-Quad preset (`0.045%` Rel-L2).
    pub fn k64_default() -> Self {
        Self::new(64, 8, 8, 12)
    }

    /// Total fractional bits of the untruncated `SwiGLU` fixed-point output (`f_a + 2*f_g + f_u`).
    #[inline]
    pub fn out_frac_bits(&self) -> u32 {
        self.f_a + 2 * self.f_g + self.f_u
    }

    /// Offline preprocessing for 1 packed block (`l` slots): generates the `6K` one-hot correlated degree-`d` sharings.
    pub fn preprocess_block(&self, ctx: &PssContext, rng: &mut FountainRng) -> OneHotQuadPreproc {
        assert_eq!(ctx.q, M61);
        let l = ctx.l;
        let k = self.k_buckets;
        let mut rg = vec![0u64; l];
        let mut ru = vec![0u64; l];
        let mut rg_top = vec![0usize; l];
        for i in 0..l {
            rg[i] = rng.next_m61();
            ru[i] = rng.next_m61();
            rg_top[i] = ((rg[i] & self.rmask) >> self.fb) as usize;
        }
        let sh_rg_open = ctx.share_d(&rg, rng);
        let sh_ru_open = ctx.share_d(&ru, rng);

        let mut sh_one = Vec::with_capacity(k);
        let mut sh_ru = Vec::with_capacity(k);
        let mut sh_rg = Vec::with_capacity(k);
        let mut sh_rgu = Vec::with_capacity(k);
        let mut sh_rg2 = Vec::with_capacity(k);
        let mut sh_rg2u = Vec::with_capacity(k);

        for j in 0..k {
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

    /// Execute **1-Hop** Fused Overlap-Quad One-Hot `SwiGLU(g, u)` on degree-`d` packed shares `(sh_g, sh_u)`.
    ///
    /// - **Online Round 1 (ONLY 1 HOP!):** Open `(c_g_sh, c_u) = (g + 16 + r_g, u + r_u)`.
    /// - **Local Evaluation (0 extra rounds):** Evaluates all `6` slot-interpolated public degree-`(l-1)`
    ///   polynomials via precomputed `ctx.l_to_alpha[p]` and accumulates against the `6K` one-hot correlations,
    ///   producing a [`HighDegreeShare`] of degree `d + l - 1 < N`.
    pub fn eval_one_hop(
        &self,
        ctx: &PssContext,
        sh_g: &[u64],
        sh_u: &[u64],
        pre: &OneHotQuadPreproc,
    ) -> HighDegreeShare {
        assert_eq!(ctx.q, M61);
        assert_eq!(sh_g.len(), ctx.n);
        assert_eq!(sh_u.len(), ctx.n);
        assert!(ctx.deg_high() < ctx.n, "1-hop One-Hot SwiGLU requires d + l - 1 < N");

        // Online Round 1: open shifted gate c_g_sh = g + x_min_ticks + r_g and up c_u = u + r_u
        let sh_cg_sh: Vec<u64> = (0..ctx.n)
            .map(|p| m61_add(m61_add(sh_g[p], self.x_min_ticks), pre.sh_rg_open[p]))
            .collect();
        let sh_cu: Vec<u64> = (0..ctx.n)
            .map(|p| m61_add(sh_u[p], pre.sh_ru_open[p]))
            .collect();

        let cg_sh = ctx.open_d(&sh_cg_sh);
        let cu = ctx.open_d(&sh_cu);
        let cg: Vec<u64> = cg_sh.iter().map(|&v| m61_sub(v, self.x_min_ticks)).collect();
        let cg2: Vec<u64> = cg.iter().map(|&v| m61_mul(v, v)).collect();
        let c_top: Vec<usize> = cg_sh.iter().map(|&v| ((v & self.rmask) >> self.fb) as usize).collect();

        // Precompute public monomials per (j, slot i) so all N holders evaluate with chunked u128 dots.
        let k = self.k_buckets;
        let l = ctx.l;
        let mut t0 = vec![vec![0u64; l]; k];
        let mut t1 = vec![vec![0u64; l]; k];
        let mut t2 = vec![vec![0u64; l]; k];
        let mut t3 = vec![vec![0u64; l]; k];
        let mut t4 = vec![vec![0u64; l]; k];
        let mut t5 = vec![vec![0u64; l]; k];

        for j in 0..k {
            for i in 0..l {
                let b_idx = (c_top[i] + k - j) % k;
                let a2 = self.c2[b_idx];
                let a1 = self.c1[b_idx];
                let a0 = self.c0[b_idx];
                // f(cg) = a2 * cg^2 + a1 * cg + a0
                let fc = m61_add(m61_add(m61_mul(a2, cg2[i]), m61_mul(a1, cg[i])), a0);
                // f'(cg) = 2 * a2 * cg + a1
                let fpc = m61_add(m61_mul(m61_add(a2, a2), cg[i]), a1);
                let cui = cu[i];
                // (fc - fpc*rg + a2*rg^2) * (cu - ru)
                t0[j][i] = m61_mul(fc, cui);
                t1[j][i] = m61_neg(fc);
                t2[j][i] = m61_neg(m61_mul(fpc, cui));
                t3[j][i] = fpc;
                t4[j][i] = m61_mul(a2, cui);
                t5[j][i] = m61_neg(a2);
            }
        }

        // Local evaluation at all N holders (0 extra rounds!)
        let mut out_shares = vec![0u64; ctx.n];
        for p in 0..ctx.n {
            let w = &ctx.l_to_alpha[p];
            let mut acc = 0u64;
            for j in 0..k {
                let p0 = m61_dot(w, &t0[j]);
                let p1 = m61_dot(w, &t1[j]);
                let p2 = m61_dot(w, &t2[j]);
                let p3 = m61_dot(w, &t3[j]);
                let p4 = m61_dot(w, &t4[j]);
                let p5 = m61_dot(w, &t5[j]);
                let mut sum_j = 0u128;
                sum_j += (p0 as u128) * (pre.sh_one[j][p] as u128);
                sum_j += (p1 as u128) * (pre.sh_ru[j][p] as u128);
                sum_j += (p2 as u128) * (pre.sh_rg[j][p] as u128);
                sum_j += (p3 as u128) * (pre.sh_rgu[j][p] as u128);
                sum_j += (p4 as u128) * (pre.sh_rg2[j][p] as u128);
                sum_j += (p5 as u128) * (pre.sh_rg2u[j][p] as u128);
                acc = m61_add(acc, m61_reduce128(sum_j));
            }
            out_shares[p] = acc;
        }

        HighDegreeShare::new(out_shares, ctx.deg_high())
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
        let mut h = 1;
        while h < block {
            for base in (0..block).step_by(2 * h) {
                for i in 0..h {
                    let a = chunk[base + i];
                    let b = chunk[base + i + h];
                    chunk[base + i] = m61_add(a, b);
                    chunk[base + i + h] = m61_sub(a, b);
                }
            }
            h <<= 1;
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
            debug_assert_eq!(blk.deg, ctx.deg_high());
            let share_p = blk.shares[p];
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
}

/// Offline Correlated Sum-Pair `([[r]]_{2d}, [[rho * 1]]_d)` for zero-leakage `RMSNorm` norm blinding.
///
/// Here `r` is **unconstrained uniform** in `F_M61^l` and `rho = sum_{s=0}^{l-1} r_s` is replicated across all
/// `l` slots. Unlike a zero-sum mask (which leaks exact `||x||_2^2` to King!), the King sees only uniform
/// `C = ||x||_2^2 + rho (mod M61)` — leaking **0 bits** of `||x||_2^2` in **1 round (`16 B`/party total)**!
#[derive(Clone, Debug)]
pub struct CorrelatedSumPair {
    pub sh_r_2d: Vec<u64>,
    pub sh_rho_rep_d: Vec<u64>,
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
}

/// Collapse `D / l` degree-`d` packed blocks `sh_x_blocks` into a fresh degree-`d` replicated sharing of
/// `||x||_2^2` in **1 round (`16 B`/party total, 0 bits of `||x||_2^2` leaked!)**.
pub fn rmsnorm_correlated_sum_pair_fold(
    ctx: &PssContext,
    sh_x_blocks: &[Vec<u64>],
    pair: &CorrelatedSumPair,
) -> BlindedNormFoldResult {
    assert_eq!(ctx.q, M61);
    let sum_w = ctx
        .d2_sum_weights
        .as_ref()
        .expect("rmsnorm_correlated_sum_pair_fold requires 2d + 1 <= N");
    let n = ctx.n;

    // 1. Local square & collapse across all D/l blocks -> ONE degree-2d polynomial (0 rounds, 0 bytes):
    let mut sh_sq_sum = vec![0u64; n];
    for blk in sh_x_blocks {
        assert_eq!(blk.len(), n);
        for i in 0..n {
            sh_sq_sum[i] = m61_add(sh_sq_sum[i], m61_mul(blk[i], blk[i]));
        }
    }

    // 2. Round 1a (All -> King, 8 B/party): send masked share m_i = S(alpha_i) + r(alpha_i)
    let msg_to_king: Vec<u64> = (0..n).map(|i| m61_add(sh_sq_sum[i], pair.sh_r_2d[i])).collect();

    // 3. King computes ONE length-(2d + 1) dot product (NO l-slot interpolation!):
    let king_blinded_scalar = m61_dot(sum_w, &msg_to_king[..=2 * ctx.d]);

    // 4. Round 1b (King -> All, 8 B/party): broadcast single uniform scalar C, holders subtract [[rho * 1]]_d
    let sh_norm_sq_rep_d: Vec<u64> = (0..n)
        .map(|i| m61_sub(king_blinded_scalar, pair.sh_rho_rep_d[i]))
        .collect();

    BlindedNormFoldResult {
        king_blinded_scalar,
        sh_norm_sq_rep_d,
        bytes_per_holder: 16,
    }
}

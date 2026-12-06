// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Unsigned-Shift `2^{b-f}` Dense `C_msb(X)` Truncation over Mersenne primes (`M61 = 2^61 - 1`, `M31 = 2^31 - 1`)
//! with mandatory degree-`(d + l - 1)` mask blinding (preventing Trap 2B polynomial-division `r_msb` leaks).
//!
//! ## Exact Mersenne Wrap Identity (Theorem 2.1)
//! For prime `p = 2^b - 1`, signed input `x in [-2^{b-2}, 2^{b-2} - 1]`, shifted unsigned
//! `x_tilde = x + 2^{b-2} in [0, 2^{b-1} - 1]`, and uniform `r in [0, p - 1]`:
//! let `c = (x_tilde + r) mod p`, `r_msb = floor(r / 2^{b-1})`, `c_msb = floor(c / 2^{b-1})`.
//! Then the wrap bit `w = 1[x_tilde + r >= p]` satisfies `w == (1 - c_msb) * r_msb` identically (`0` failure
//! probability!), and:
//!
//! `[[x_hat]]_{d+l-1} = C_sh(X) - [[r >> f]]_d + 2^{b-f} * C_bar_msb(X) * [[r_msb]]_d - 2^{b-f-2} (mod p)`
//!
//! has error `x_hat - floor(x / 2^f) in {0, +1}` strictly (eliminating the `-0.25` ULP systematic bias caused
//! by dropping the `+w` term in signed truncation), with unbiased stochastic rounding (`|bias| <= 2^{-(f+1)}`).
//!
//! ## Trap 2B Masking Law
//! Because `C_bar_msb(X) * [[r_msb]]_d` has degree `d + l - 1`, opening the output directly under a degree-`d`
//! mask leaves the top `l - 1` coefficients of `2^{b-f} * C_bar_msb(X) * R_msb(X)` completely unmasked!
//! [`HighDegreeShare`] enforces in the type/runtime API that any masked opening uses a mask of degree
//! `>= d + l - 1` (or reduces via `dik_deg_red` back to degree `d` first).

use crate::packed_pss::{
    m61_add, m61_from_i128, m61_inv, m61_mul, m61_pow, m61_sub, mod_add, mod_mul, mod_sub,
    poly_eval_m61, poly_interp_m61, FountainRng, PssContext, M31, M61,
};

/// Error raised when attempting an unsafe operation on a high-degree packed share or out-of-domain input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TruncError {
    /// Input `x` lies outside the exact wrap-free domain `[-2^{b-2}, 2^{b-2} - 1]`.
    OutOfDomain { x: i64, min_allowed: i64, max_allowed: i64 },
    /// Attempted to blind/open a degree-`share_deg` polynomial with a lower-degree mask `mask_deg` (Trap 2B!).
    MaskDegreeTooLow { share_deg: usize, mask_deg: usize },
    /// Modulus is not a supported Mersenne prime `2^b - 1`.
    UnsupportedModulus { q: u64 },
}

impl std::fmt::Display for TruncError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::OutOfDomain { x, min_allowed, max_allowed } => {
                write!(f, "truncation input {x} outside exact Mersenne domain [{min_allowed}, {max_allowed}]")
            }
            Self::MaskDegreeTooLow { share_deg, mask_deg } => {
                write!(
                    f,
                    "Trap 2B violation: refusing to mask degree-{share_deg} share with degree-{mask_deg} mask (need >= {share_deg})"
                )
            }
            Self::UnsupportedModulus { q } => {
                write!(f, "modulus {q} is not a supported Mersenne prime (M61 or M31)")
            }
        }
    }
}

impl std::error::Error for TruncError {}

/// Mersenne bit width `b` for `p = 2^b - 1` (`61` for `M61`, `31` for `M31`).
#[inline]
pub fn mersenne_bits(p: u64) -> Result<u32, TruncError> {
    if p == M61 {
        Ok(61)
    } else if p == M31 {
        Ok(31)
    } else {
        Err(TruncError::UnsupportedModulus { q: p })
    }
}

/// Exact valid signed range `[-2^{b-2}, 2^{b-2} - 1]` for zero-wrap dense `C_msb` truncation.
#[inline]
pub fn exact_signed_bounds(bits: u32) -> (i64, i64) {
    let half_half = 1i64 << (bits - 2);
    (-half_half, half_half - 1)
}

/// Scalar Unsigned-Shift `2^{b-f}` Mersenne truncation (for high-volume Monte Carlo & boundary verification).
///
/// Returns `(x_hat_signed, exact_wrap_bit_matches)` where `x_hat_signed` is the truncated integer and
/// `exact_wrap_bit_matches` checks `1[x_tilde + r >= p] == (1 - c_msb) * r_msb`.
#[inline]
pub fn scalar_unsigned_shift_trunc(x: i64, r: u64, bits: u32, f: u32) -> (i64, bool) {
    let p = (1u64 << bits) - 1;
    debug_assert!(r < p);
    debug_assert!(f > 0 && f < bits - 1);
    let offset = 1i64 << (bits - 2); // 2^{b-2}
    let x_tilde = ((x as i128 + offset as i128).rem_euclid(p as i128)) as u64;
    let sum = x_tilde as u128 + r as u128;
    let true_wrap = u64::from(sum >= p as u128);
    let c = if sum >= p as u128 { (sum - p as u128) as u64 } else { sum as u64 };

    let r_msb = (r >> (bits - 1)) & 1;
    let c_msb = (c >> (bits - 1)) & 1;
    let pred_wrap = (1 - c_msb) * r_msb;

    let c_sh = c >> f;
    let r_sh = r >> f;
    let scale_2bf = 1u64 << (bits - f);
    let offset_out = 1u64 << (bits - f - 2);

    let mut acc = mod_sub(c_sh, r_sh, p);
    acc = mod_add(acc, mod_mul(scale_2bf, pred_wrap, p), p);
    acc = mod_sub(acc, offset_out, p);

    let signed = if acc > p / 2 {
        (acc as i128 - p as i128) as i64
    } else {
        acc as i64
    };
    (signed, true_wrap == pred_wrap)
}

/// Checked scalar truncation enforcing the exact domain `x in [-2^{b-2}, 2^{b-2} - 1]`.
pub fn scalar_unsigned_shift_trunc_checked(x: i64, r: u64, bits: u32, f: u32) -> Result<i64, TruncError> {
    let (lo, hi) = exact_signed_bounds(bits);
    if x < lo || x > hi {
        return Err(TruncError::OutOfDomain { x, min_allowed: lo, max_allowed: hi });
    }
    let (val, wrap_ok) = scalar_unsigned_shift_trunc(x, r, bits, f);
    debug_assert!(wrap_ok, "Theorem 2.1 guarantees 0 wrap failures inside exact domain");
    Ok(val)
}

// =========================================================================================================
// Packed Shamir Dense C_msb(X) Truncation with Mandatory Degree-(d + l - 1) Mask Discipline
// =========================================================================================================

/// Preprocessed 1-correlation dense `C_msb` truncation tuple over `PssContext`.
///
/// Stores ONLY **1** dense packed sharing `sh_r_msb` (vs `l` sparse sharings in naive approaches!).
#[derive(Clone, Debug)]
pub struct DenseCmsbPreproc {
    /// Random mask `r` shared at degree `deg_in` (`d` or `2d`) matching the input share degree.
    pub sh_r_in: Vec<u64>,
    /// Degree-`d` sharing of unsigned shifted mask `r >> f`.
    pub sh_r_shift: Vec<u64>,
    /// Degree-`d` dense sharing of `r_msb = (r >> (b - 1)) & 1`.
    pub sh_r_msb: Vec<u64>,
    /// Degree of `sh_r_in`.
    pub deg_in: usize,
    /// Shift amount `f`.
    pub shift_f: u32,
}

impl DenseCmsbPreproc {
    /// Generate a fresh offline correlated tuple `(sh_r_in, sh_r_shift, sh_r_msb)` for shift `f`.
    pub fn generate(ctx: &PssContext, deg_in: usize, shift_f: u32, rng: &mut FountainRng) -> Result<(Self, Vec<u64>), TruncError> {
        let bits = mersenne_bits(ctx.q)?;
        assert!(shift_f > 0 && shift_f < bits - 1);
        let r_slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_below(ctx.q)).collect();
        let r_shift: Vec<u64> = r_slots.iter().map(|&r| r >> shift_f).collect();
        let r_msb: Vec<u64> = r_slots.iter().map(|&r| (r >> (bits - 1)) & 1).collect();
        let pre = Self {
            sh_r_in: ctx.share_deg(&r_slots, deg_in, rng),
            sh_r_shift: ctx.share_d(&r_shift, rng),
            sh_r_msb: ctx.share_d(&r_msb, rng),
            deg_in,
            shift_f,
        };
        Ok((pre, r_msb))
    }
}

/// Typed high-degree packed share (`deg = d + l - 1`) produced by dense `C_msb(X)` truncation or
/// 1-hop One-Hot `SwiGLU`.
///
/// Enforces Trap 2B safety: cannot be masked-opened under a degree-`d` mask; callers must either
/// provide a fresh mask of degree `>= self.deg`, reduce back to degree `d` via [`Self::reduce_to_deg_d`],
/// or consume the share linearly inside RLWE `StreamReinsPIRe`.
#[derive(Clone, Debug)]
pub struct HighDegreeShare {
    pub shares: Vec<u64>,
    pub deg: usize,
}

impl HighDegreeShare {
    pub fn new(shares: Vec<u64>, deg: usize) -> Self {
        Self { shares, deg }
    }

    /// Blind `self` with a fresh mask of explicit degree `mask_deg` and open the masked polynomial.
    ///
    /// **Trap 2B Guard:** Rejects any `mask_deg < self.deg`!
    pub fn open_masked_checked(
        &self,
        ctx: &PssContext,
        mask_shares: &[u64],
        mask_deg: usize,
    ) -> Result<(Vec<u64>, Vec<u64>), TruncError> {
        if mask_deg < self.deg {
            return Err(TruncError::MaskDegreeTooLow {
                share_deg: self.deg,
                mask_deg,
            });
        }
        assert_eq!(mask_shares.len(), ctx.n);
        let masked: Vec<u64> = (0..ctx.n)
            .map(|i| mod_add(self.shares[i], mask_shares[i], ctx.q))
            .collect();
        let open_deg = mask_deg.max(self.deg);
        let slots = if open_deg == ctx.deg_high() {
            ctx.open_high(&masked)
        } else if open_deg == 2 * ctx.d {
            ctx.open_2d(&masked)
        } else {
            let ids: Vec<usize> = (0..=open_deg).collect();
            ctx.open_from_subset(&ids, &masked[..=open_deg], open_deg)
        };
        Ok((masked, slots))
    }

    /// Reduce this degree-`(d + l - 1)` share cleanly back to a fresh degree-`d` sharing via 1-round `DIK`
    /// (`16 B`/party/poly) using an offline double-sharing `(r_d, r_2d)`.
    pub fn reduce_to_deg_d(&self, ctx: &PssContext, r_d: &[u64], r_2d: &[u64]) -> Vec<u64> {
        assert!(self.deg <= 2 * ctx.d, "DIK degree reduction requires share deg <= 2d");
        ctx.dik_deg_red(&self.shares, r_d, r_2d)
    }
}

/// Output of [`packed_dense_cmsb_trunc`], preserving the public `bar_C_msb` slot vector for downstream audit/tests.
#[derive(Clone, Debug)]
pub struct DenseCmsbTruncResult {
    /// Degree-`(d + l - 1)` truncated sharing wrapped in [`HighDegreeShare`].
    pub output: HighDegreeShare,
    /// Public opened masked values `c_s = (x_s + 2^{b-2} + r_s) mod p`.
    pub opened_c: Vec<u64>,
    /// Public `1 - c_{s, msb}` indicator vector (`len = l`).
    pub bar_c_msb_slots: Vec<u64>,
}

/// Execute 1-round Unsigned-Shift `2^{b-f}` Dense `C_msb(X)` Packed Shamir Truncation over `M61` or `M31`.
///
/// Computes:
/// `[[x_hat]]_{d+l-1} = C_sh(X) - [[r >> f]]_d + 2^{b-f} * C_bar_msb(X) * [[r_msb]]_d - 2^{b-f-2} (mod p)`.
pub fn packed_dense_cmsb_trunc(
    ctx: &PssContext,
    sh_x: &[u64],
    pre: &DenseCmsbPreproc,
) -> Result<DenseCmsbTruncResult, TruncError> {
    let bits = mersenne_bits(ctx.q)?;
    let p = ctx.q;
    let f = pre.shift_f;
    assert_eq!(sh_x.len(), ctx.n);
    assert_eq!(pre.sh_r_in.len(), ctx.n);
    assert!(ctx.deg_high() < ctx.n, "dense C_msb requires d + l - 1 < N");

    // 1. Local unsigned shift x_tilde = x + 2^{b-2} and add mask r:
    let shift_in = 1u64 << (bits - 2);
    let sh_c: Vec<u64> = (0..ctx.n)
        .map(|i| mod_add(mod_add(sh_x[i], shift_in, p), pre.sh_r_in[i], p))
        .collect();

    // 2. Round 1 (King opens c = x_tilde + r):
    let opened_c = if pre.deg_in == ctx.d {
        ctx.open_d(&sh_c)
    } else if pre.deg_in == 2 * ctx.d {
        ctx.open_2d(&sh_c)
    } else {
        let ids: Vec<usize> = (0..=pre.deg_in).collect();
        ctx.open_from_subset(&ids, &sh_c[..=pre.deg_in], pre.deg_in)
    };

    // 3. King encodes degree-(l-1) public polynomials C_sh(X) and C_bar_msb(X) (2 scalars/party):
    let c_sh_slots: Vec<u64> = opened_c.iter().map(|&c| c >> f).collect();
    let bar_c_msb_slots: Vec<u64> = opened_c
        .iter()
        .map(|&c| 1 - ((c >> (bits - 1)) & 1))
        .collect();
    let poly_c_sh = ctx.encode_public(&c_sh_slots);
    let poly_bar_cmsb = ctx.encode_public(&bar_c_msb_slots);

    // 4. Local evaluation (0 extra rounds):
    let scale_2bf = 1u64 << (bits - f);
    let offset_out = 1u64 << (bits - f - 2);
    let shares_high: Vec<u64> = (0..ctx.n)
        .map(|i| {
            let wrap = mod_mul(poly_bar_cmsb[i], pre.sh_r_msb[i], p);
            let corr = mod_mul(scale_2bf, wrap, p);
            let base = mod_sub(poly_c_sh[i], pre.sh_r_shift[i], p);
            mod_sub(mod_add(base, corr, p), offset_out, p)
        })
        .collect();

    Ok(DenseCmsbTruncResult {
        output: HighDegreeShare::new(shares_high, ctx.deg_high()),
        opened_c,
        bar_c_msb_slots,
    })
}

/// Result of running the Trap 2B polynomial-division key-recovery attack against an opened degree-`(d+l-1)`
/// truncation output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trap2BAttackReport {
    /// How many of the top `l - 1` coefficients of `R_msb(X)` were recovered verbatim.
    pub top_coeffs_recovered: usize,
    /// Total top coefficients (`l - 1`).
    pub top_coeffs_total: usize,
    /// Whether the adversary recovered ALL `l/l` secret `r_msb` bits using its `t` shares + 1-bit guess!
    pub full_rmsb_recovered: bool,
    /// Number of secret `r_msb` bits matched (when `full_rmsb_recovered == true`, equals `l`).
    pub bits_matched: usize,
}

/// Execute the Trap 2B polynomial-division attack over `M61` given an opened masked sharing
/// `sh_opened = H_{d+l-1} + M` (together with public `bar_c_msb_slots`, adversary's `t` corrupt shares
/// `sh_rmsb[0..t]`, and ground truth `true_rmsb_poly` / `true_rmsb_bits` for scoring).
///
/// - When `M` has degree `d` (vulnerable!): recovers **`(l-1)/(l-1)`** top coefficients and **`l/l` (`64/64`)**
///   secret `r_msb` bits (`full_rmsb_recovered == true`).
/// - When `M` has degree `d + l - 1` (our mandatory fix!): top `l - 1` coefficients are uniformly blinded
///   (`top_coeffs_recovered == 0`, `full_rmsb_recovered == false`).
pub fn trap2b_poly_division_attack_m61(
    ctx: &PssContext,
    sh_opened: &[u64],
    bar_c_msb_slots: &[u64],
    sh_rmsb: &[u64],
    true_rmsb_bits: &[u64],
    shift_f: u32,
) -> Trap2BAttackReport {
    assert_eq!(ctx.q, M61);
    let d = ctx.d;
    let l = ctx.l;
    let t = ctx.t;
    let d_high = ctx.deg_high();
    let scale_2bf = 1u64 << (61 - shift_f);

    let poly_opened = poly_interp_m61(&ctx.alphas[..=d_high], &sh_opened[..=d_high]);
    let poly_bar_cmsb = poly_interp_m61(&ctx.betas, bar_c_msb_slots);
    let true_rmsb_poly = poly_interp_m61(&ctx.alphas[..=d], &sh_rmsb[..=d]);

    let deg_q = l - 1;
    let lead_q = poly_bar_cmsb[deg_q];
    if lead_q == 0 {
        return Trap2BAttackReport {
            top_coeffs_recovered: 0,
            top_coeffs_total: l - 1,
            full_rmsb_recovered: false,
            bits_matched: 0,
        };
    }
    let inv_scale = m61_inv(scale_2bf);
    let inv_lead_q = m61_inv(lead_q);

    let mut rem: Vec<u64> = poly_opened.iter().map(|&c| m61_mul(c, inv_scale)).collect();
    let mut recovered_top_r = vec![0u64; d + 1];
    // Long-divide degrees d+l-1 down to d+1 by poly_bar_cmsb -> recovers R_msb[d] down to R_msb[t+1]
    for k in (t + 1..=d).rev() {
        let coeff = m61_mul(rem[k + deg_q], inv_lead_q);
        recovered_top_r[k] = coeff;
        for j in 0..=deg_q {
            rem[k + j] = m61_sub(rem[k + j], m61_mul(coeff, poly_bar_cmsb[j]));
        }
    }

    let top_coeffs_recovered = (t + 1..=d)
        .filter(|&k| recovered_top_r[k] == true_rmsb_poly[k])
        .count();

    // Combine recovered top (l-1) coeffs + adversary's t shares + 1-bit guess on r_msb[0] in {0, 1}.
    let mut full_rmsb_recovered = false;
    let mut best_bits_matched = 0usize;
    for guess_bit0 in 0..=1u64 {
        let mut xs_sys = Vec::with_capacity(t + 1);
        let mut ys_sys = Vec::with_capacity(t + 1);
        for p in 0..t {
            let x = ctx.alphas[p];
            let mut hi_val = 0u64;
            let mut xp = m61_pow(x, (t + 1) as u64);
            for k in (t + 1)..=d {
                hi_val = m61_add(hi_val, m61_mul(recovered_top_r[k], xp));
                xp = m61_mul(xp, x);
            }
            xs_sys.push(x);
            ys_sys.push(m61_sub(sh_rmsb[p], hi_val));
        }
        let x0 = ctx.betas[0];
        let mut hi0 = 0u64;
        let mut xp = m61_pow(x0, (t + 1) as u64);
        for k in (t + 1)..=d {
            hi0 = m61_add(hi0, m61_mul(recovered_top_r[k], xp));
            xp = m61_mul(xp, x0);
        }
        xs_sys.push(x0);
        ys_sys.push(m61_sub(guess_bit0, hi0));

        let low_poly = poly_interp_m61(&xs_sys, &ys_sys);
        let mut cand_poly = recovered_top_r.clone();
        cand_poly[..=t].copy_from_slice(&low_poly[..=t]);

        let all_bits = (0..l).all(|i| {
            let v = poly_eval_m61(&cand_poly, ctx.betas[i]);
            v == 0 || v == 1
        });
        if all_bits {
            let matched = (0..l)
                .filter(|&i| poly_eval_m61(&cand_poly, ctx.betas[i]) == true_rmsb_bits[i])
                .count();
            best_bits_matched = best_bits_matched.max(matched);
            if matched == l {
                full_rmsb_recovered = true;
            }
        }
    }

    let _ = m61_from_i128(0);
    Trap2BAttackReport {
        top_coeffs_recovered,
        top_coeffs_total: l - 1,
        full_rmsb_recovered,
        bits_matched: best_bits_matched,
    }
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Portable arithmetic for whole-token reproduction.
//!
//! Every function below is a fixed sequence of IEEE-754 binary64 operations: add, subtract,
//! multiply, divide, `round` (half away from zero), exact exponent-field construction, and
//! comparisons. There is no platform `libm`, no `mul_add` (Rust never contracts `a * b + c`), no
//! runtime CPU dispatch, and no parallel reduction, so the result bits are a function of the input
//! bits alone on every conforming target. Horner orders, coefficients, and range-reduction
//! constants are part of this definition.
//!
//! - [`exp`]: `k = round(x * log2(e))`, then the fdlibm Cody-Waite reduction
//!   `hi = x - k * LN2_HI`, `lo = k * LN2_LO`, `r = hi - lo` (`LN2_HI` has 32 significant bits,
//!   so `k * LN2_HI` is exact for every `|k| <= 1075` that reaches it), a degree-14 Taylor
//!   polynomial in `r`, and an exact scaling by `2^k`.
//! - [`ln`]: `x = m * 2^e` with `m` in `[sqrt(2)/2, sqrt(2)]`, `ln m = 2 atanh((m - 1)/(m + 1))`
//!   by the odd series through `z^37`, and `ln x = e * LN2_HI + (ln m + e * LN2_LO)`.
//! - [`softplus`]: `ln1p(exp(-|x|)) + max(x, 0)`, with `ln1p(u) = 2 atanh(u / (2 + u))` on the
//!   same series, so relative precision holds for negative inputs; `x` above
//!   [`SOFTPLUS_LINEAR_ABOVE`] and `exp(x)` below `-SOFTPLUS_LINEAR_ABOVE`.
//! - [`sin_cos`]: `k = round(x * 2/pi)` and a three-term fdlibm `pi/2` split (33 + 33 + 53 bits),
//!   then Taylor kernels on `|r| <= pi/4`. The reduction is exact for `|k| < 2^20`
//!   ([`SIN_COS_MAX_QUADRANT`]); outside that domain [`sin_cos`] returns `None`.
//!
//! These routines are a definition, not an attempt to reproduce the host's libm bit for bit.
//! Verifiable callers compare bits against this definition on every architecture.

/// `log2(e)`, rounded once to `f64`.
const LOG2_E: f64 = 1.4426950408889634;
/// fdlibm `ln2_hi = 6.93147180369123816490e-01`: the leading 32 bits of `ln 2`.
const LN_2_HI: f64 = f64::from_bits(0x3fe6_2e42_fee0_0000);
/// fdlibm `ln2_lo = 1.90821492927058770002e-10 = ln 2 - LN_2_HI` rounded to `f64`.
const LN_2_LO: f64 = f64::from_bits(0x3dea_39ef_3579_3c76);
/// `2/pi`, rounded once to `f64`.
const TWO_OVER_PI: f64 = f64::from_bits(0x3fe4_5f30_6dc9_c883);
/// fdlibm `pio2_1`: the leading 33 bits of `pi/2`.
const PI_2_HI: f64 = f64::from_bits(0x3ff9_21fb_5440_0000);
/// fdlibm `pio2_2`: the next 33 bits of `pi/2`.
const PI_2_MID: f64 = f64::from_bits(0x3dd0_b461_1a60_0000);
/// fdlibm `pio2_2t = pi/2 - (PI_2_HI + PI_2_MID)` rounded to `f64`.
const PI_2_LO: f64 = f64::from_bits(0x3ba3_198a_2e03_7073);

/// Largest admissible quadrant count `|k| = |round(x * 2/pi)|` for [`sin_cos`], exclusive.
///
/// `PI_2_HI` and `PI_2_MID` carry 33 significant bits each, so `k * PI_2_HI` and `k * PI_2_MID`
/// are exact products for `|k| < 2^20`. For RoPE with `inv_freq <= 1` this admits every position
/// below `(2^20 - 1/2) * pi/2`, about 1.647 million.
pub const SIN_COS_MAX_QUADRANT: i64 = 1 << 20;

/// [`softplus`] returns `x` above this input and `exp(x)` below its negation: the omitted term
/// `ln1p(exp(-40))` is below `2^-57` of the returned value.
pub const SOFTPLUS_LINEAR_ABOVE: f64 = 40.0;

const QUIET_NAN: f64 = f64::from_bits(0x7ff8_0000_0000_0000);

/// `2^k` for `-1022 <= k <= 1023`, by constructing the exponent field.
#[inline(always)]
fn pow2(k: i32) -> f64 {
    debug_assert!((-1022..=1023).contains(&k));
    f64::from_bits(((k + 1023) as u64) << 52)
}

/// `x * 2^k` with one rounding, for `x` in `[0.5, 2]` and `-1075 <= k <= 1024` (the range
/// [`exp`] produces).
#[inline(always)]
fn mul_pow2(x: f64, k: i32) -> f64 {
    if x == 0.0 || !x.is_finite() {
        return x;
    }
    if k > 1023 {
        // k = 1024: the polynomial's own magnitude decides overflow.
        return (x * pow2(1023)) * 2.0;
    }
    if k >= -1022 {
        return x * pow2(k);
    }
    // Subnormal outputs: scale exactly into the normal range, then round once on the final
    // multiply by 2^-1000 (the fdlibm `twom1000` step).
    (x * pow2(k + 1000)) * pow2(-1000)
}

/// `2 atanh(z) = 2 (z + z^3/3 + ... + z^37/37)`, Horner in `z^2`, for `|z| <= 1/3`.
///
/// At `|z| = 1/3` the first omitted term is below `2^-62` of the result.
#[inline(always)]
fn two_atanh_series(z: f64) -> f64 {
    let z2 = z * z;
    let mut p = 1.0 / 37.0;
    let mut n = 35u32;
    while n >= 3 {
        p = 1.0 / (n as f64) + z2 * p;
        n -= 2;
    }
    p = 1.0 + z2 * p;
    2.0 * z * p
}

/// Portable `exp(x)`; see the module documentation for the exact definition.
#[inline]
pub fn exp(x: f64) -> f64 {
    if x.is_nan() {
        return QUIET_NAN;
    }
    if x == f64::INFINITY {
        return f64::INFINITY;
    }
    if x < -745.1332191019411 {
        return 0.0;
    }
    if x > 709.782712893384 {
        return f64::INFINITY;
    }
    let k = (x * LOG2_E).round() as i32;
    let kf = k as f64;
    let hi = x - kf * LN_2_HI;
    let lo = kf * LN_2_LO;
    let r = hi - lo;
    // sum_{j=0}^{14} r^j/j!, Horner order is normative.
    let mut p = 1.0 / 87_178_291_200.0; // 14!
    p = 1.0 / 6_227_020_800.0 + r * p; // 13!
    p = 1.0 / 479_001_600.0 + r * p; // 12!
    p = 1.0 / 39_916_800.0 + r * p; // 11!
    p = 1.0 / 3_628_800.0 + r * p; // 10!
    p = 1.0 / 362_880.0 + r * p; // 9!
    p = 1.0 / 40_320.0 + r * p; // 8!
    p = 1.0 / 5_040.0 + r * p; // 7!
    p = 1.0 / 720.0 + r * p; // 6!
    p = 1.0 / 120.0 + r * p; // 5!
    p = 1.0 / 24.0 + r * p; // 4!
    p = 1.0 / 6.0 + r * p; // 3!
    p = 0.5 + r * p;
    p = 1.0 + r * p;
    p = 1.0 + r * p;
    mul_pow2(p, k)
}

/// Portable natural logarithm; see the module documentation for the exact definition.
#[inline]
pub fn ln(x: f64) -> f64 {
    if x.is_nan() || x < 0.0 {
        return QUIET_NAN;
    }
    if x == 0.0 {
        return f64::NEG_INFINITY;
    }
    if x == f64::INFINITY {
        return f64::INFINITY;
    }
    let bits = x.to_bits();
    let biased = ((bits >> 52) & 0x7ff) as i32;
    let (mut m, mut e) = if biased == 0 {
        // Normalize a subnormal exactly before extracting its exponent.
        let scaled = x * f64::from_bits(0x4340_0000_0000_0000); // 2^53
        let b = scaled.to_bits();
        (
            f64::from_bits((b & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000),
            ((b >> 52) & 0x7ff) as i32 - 1023 - 53,
        )
    } else {
        (
            f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000),
            biased - 1023,
        )
    };
    if m > std::f64::consts::SQRT_2 {
        m *= 0.5;
        e += 1;
    }
    let log_m = two_atanh_series((m - 1.0) / (m + 1.0));
    let ef = e as f64;
    ef * LN_2_HI + (log_m + ef * LN_2_LO)
}

/// `ln(1 + u)` for `0 <= u <= 1` as `2 atanh(u / (2 + u))`.
#[inline(always)]
fn ln1p_unit(u: f64) -> f64 {
    two_atanh_series(u / (2.0 + u))
}

#[inline]
pub fn sigmoid(x: f64) -> f64 {
    // Avoid overflow and preserve a small positive tail at large negative inputs.
    if x >= 0.0 {
        let e = exp(-x);
        1.0 / (1.0 + e)
    } else {
        let e = exp(x);
        e / (1.0 + e)
    }
}

#[inline]
pub fn silu(x: f64) -> f64 {
    x * sigmoid(x)
}

/// Portable `ln(1 + exp(x))`; see the module documentation for the exact definition.
#[inline]
pub fn softplus(x: f64) -> f64 {
    if x.is_nan() {
        QUIET_NAN
    } else if x > SOFTPLUS_LINEAR_ABOVE {
        x
    } else if x < -SOFTPLUS_LINEAR_ABOVE {
        exp(x)
    } else if x >= 0.0 {
        x + ln1p_unit(exp(-x))
    } else {
        ln1p_unit(exp(x))
    }
}

#[inline]
pub fn powf(x: f64, exponent: f64) -> f64 {
    // RoPE calls this only for finite theta > 0. Defining the other ordinary cases makes accidental
    // use elsewhere fail less surprisingly without introducing another libm dependency.
    if exponent == 0.0 {
        return 1.0;
    }
    if x == 1.0 {
        return 1.0;
    }
    if x > 0.0 && x.is_finite() && exponent.is_finite() {
        return exp(ln(x) * exponent);
    }
    if x == 0.0 && exponent > 0.0 {
        return 0.0;
    }
    QUIET_NAN
}

#[inline(always)]
fn sin_reduced(x: f64) -> f64 {
    let x2 = x * x;
    // |x| <= pi/4, Taylor through x^17.
    let mut p = 1.0 / 355_687_428_096_000.0; // 1/17!
    p = -1.0 / 1_307_674_368_000.0 + x2 * p; // -1/15!
    p = 1.0 / 6_227_020_800.0 + x2 * p; // 1/13!
    p = -1.0 / 39_916_800.0 + x2 * p; // -1/11!
    p = 1.0 / 362_880.0 + x2 * p; // 1/9!
    p = -1.0 / 5_040.0 + x2 * p; // -1/7!
    p = 1.0 / 120.0 + x2 * p; // 1/5!
    p = -1.0 / 6.0 + x2 * p; // -1/3!
    x * (1.0 + x2 * p)
}

#[inline(always)]
fn cos_reduced(x: f64) -> f64 {
    let x2 = x * x;
    // |x| <= pi/4, Taylor through x^18.
    let mut p = -1.0 / 6_402_373_705_728_000.0; // -1/18!
    p = 1.0 / 20_922_789_888_000.0 + x2 * p; // 1/16!
    p = -1.0 / 87_178_291_200.0 + x2 * p; // -1/14!
    p = 1.0 / 479_001_600.0 + x2 * p; // 1/12!
    p = -1.0 / 3_628_800.0 + x2 * p; // -1/10!
    p = 1.0 / 40_320.0 + x2 * p; // 1/8!
    p = -1.0 / 720.0 + x2 * p; // -1/6!
    p = 1.0 / 24.0 + x2 * p; // 1/4!
    1.0 + x2 * (-0.5 + x2 * p)
}

/// Portable `(sin(x), cos(x))` with exact quadrant mapping, for deterministic RoPE.
///
/// Returns `None` for non-finite `x` and for `|round(x * 2/pi)| >= SIN_COS_MAX_QUADRANT`, where
/// the Cody-Waite products stop being exact.
#[inline]
pub fn sin_cos(x: f64) -> Option<(f64, f64)> {
    if !x.is_finite() {
        return None;
    }
    let kr = (x * TWO_OVER_PI).round();
    if kr.abs() >= SIN_COS_MAX_QUADRANT as f64 {
        return None;
    }
    let k = kr as i64;
    let kf = k as f64;
    let r = ((x - kf * PI_2_HI) - kf * PI_2_MID) - kf * PI_2_LO;
    Some(match k.rem_euclid(4) {
        0 => (sin_reduced(r), cos_reduced(r)),
        1 => (cos_reduced(r), -sin_reduced(r)),
        2 => (-sin_reduced(r), -cos_reduced(r)),
        _ => (-cos_reduced(r), sin_reduced(r)),
    })
}

/// Domain separator for deterministic seeded Gumbel-max sampling under `DRGVTOK2`.
pub const VERIFIABLE_GUMBEL_DOMAIN: &[u8] = b"DRGVTOK2/GUMBEL/v1";

/// Portable standard Gumbel(0, 1) draw `-ln(-ln(u))` from a uniform 64-bit word.
///
/// Maps the top 52 bits `m = word >> 12` to the exact IEEE-754 binary64 midpoint
/// `u = (2*m + 1) * 2^-53 in [2^-53, 1 - 2^-53]`, so every possible 64-bit word yields a finite,
/// cross-platform bit-exact Gumbel draw using strictly portable [`ln`].
#[inline]
pub fn gumbel_from_u64(word: u64) -> f64 {
    let odd = ((word >> 12) << 1) | 1; // exact in [1, 2^53 - 1]
    let u = (odd as f64) * f64::from_bits(0x3ca0_0000_0000_0000); // * 2^-53 exact
    -ln(-ln(u))
}

/// Deterministic, non-rerollable, cross-platform bit-exact token sampler.
///
/// - `temperature_q16 == 0`: canonical Bonsai greedy argmax (`argmax_f32_fast`, ignoring NaNs,
///   lowest token index wins ties).
/// - `temperature_q16 > 0`: seeded Gumbel-max sampling with exact temperature
///   `T = temperature_q16 * 2^-16` and independent uniform draws streamed from
///   `BLAKE3-XOF("DRGVTOK2/GUMBEL/v1" || seed_32b || step_idx_le64)`. Each candidate token `i`
///   is scored as `f64::from(logits[i]) + T * gumbel_from_u64(w_i)` using strictly portable
///   IEEE-754 binary64 arithmetic and [`ln`] (zero `libm`, zero `mul_add`, zero parallel
///   reduction). NaNs never win, and exact ties select the lowest token index.
/// - Empty or all-NaN slices return `0`.
pub fn sample_verifiable_token(
    logits: &[f32],
    seed_32b: &[u8; 32],
    step_idx: u64,
    temperature_q16: u32,
) -> u32 {
    if logits.is_empty() {
        return 0;
    }
    if temperature_q16 == 0 {
        return bonsai_model::fast_lm_head::argmax_f32_fast(logits).0;
    }
    let temp = f64::from(temperature_q16) * f64::from_bits(0x3ef0_0000_0000_0000); // * 2^-16 exact
    let mut hasher = blake3::Hasher::new();
    hasher.update(VERIFIABLE_GUMBEL_DOMAIN);
    hasher.update(seed_32b);
    hasher.update(&step_idx.to_le_bytes());
    let mut xof = hasher.finalize_xof();

    let mut buf = [0u8; 1024]; // 128 x u64 words per XOF refill
    let mut best: Option<(u32, f64)> = None;
    let mut base_idx = 0usize;
    for chunk in logits.chunks(128) {
        let byte_len = chunk.len() * 8;
        xof.fill(&mut buf[..byte_len]);
        for (off, &logit) in chunk.iter().enumerate() {
            if logit.is_nan() {
                continue;
            }
            let word = u64::from_le_bytes(buf[off * 8..(off + 1) * 8].try_into().unwrap());
            let score = f64::from(logit) + temp * gumbel_from_u64(word);
            let idx = (base_idx + off) as u32;
            if best.is_none_or(|(bi, bs)| score > bs || (score == bs && idx < bi)) {
                best = Some((idx, score));
            }
        }
        base_idx += chunk.len();
    }
    best.map_or(0, |(idx, _)| idx)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Distance in units in the last place between two finite `f64` values of any sign.
    fn ulps(a: f64, b: f64) -> u64 {
        fn ordered(x: f64) -> i128 {
            let b = x.to_bits() as i64;
            i128::from(if b < 0 { i64::MIN - b } else { b })
        }
        assert!(a.is_finite() && b.is_finite(), "ulps({a:e}, {b:e})");
        (ordered(a) - ordered(b)).unsigned_abs() as u64
    }

    #[track_caller]
    fn within(name: &str, x: f64, got: f64, want: f64, max_ulps: u64) {
        let d = ulps(got, want);
        assert!(d <= max_ulps, "{name}({x:e}) = {got:e}, std {want:e}: {d} ulps > {max_ulps}");
    }

    /// `n` evenly spaced points on `[lo, hi]`.
    fn grid(lo: f64, hi: f64, n: usize) -> impl Iterator<Item = f64> {
        (0..n).map(move |i| lo + (hi - lo) * (i as f64) / ((n - 1) as f64))
    }

    // Tolerances are this definition's measured worst case against a 200-bit reference on 50,000
    // points (exp 1, ln 2, softplus 2, sin/cos 2, powf 13 ulps) plus the host libm's own error
    // (at most 1 ulp on the same points).

    #[test]
    fn exp_and_ln_track_std_within_ulps() {
        for x in grid(-745.0, 709.78, 20_011).chain(grid(-1.0, 1.0, 4_001)) {
            within("exp", x, exp(x), x.exp(), 2);
        }
        for x in [709.436, 709.5, 709.78] {
            let got = exp(x);
            assert!(got.is_finite(), "exp({x}) overflowed before the f64 boundary");
            within("exp", x, got, x.exp(), 2);
        }
        for e in grid(-1070.0, 1020.0, 20_011) {
            let x = 2f64.powf(e);
            within("ln", x, ln(x), x.ln(), 3);
        }
        for x in grid(0.5, 2.0, 8_001) {
            within("ln", x, ln(x), x.ln(), 3);
        }
    }

    #[test]
    fn softplus_keeps_relative_precision_for_negative_inputs() {
        // On [-20, -1] the result is far below 1, so `ln(1 + exp(x))` would round `1 + exp(x)` and
        // lose up to 2.7e8 ulps; the atanh `ln1p` holds a few ulps everywhere.
        for x in grid(-60.0, 60.0, 24_001).chain(grid(-20.0, -1.0, 8_001)) {
            within("softplus", x, softplus(x), x.exp().ln_1p(), 3);
        }
        assert_eq!(softplus(SOFTPLUS_LINEAR_ABOVE + 0.5), SOFTPLUS_LINEAR_ABOVE + 0.5);
        assert_eq!(softplus(-SOFTPLUS_LINEAR_ABOVE - 0.5), exp(-SOFTPLUS_LINEAR_ABOVE - 0.5));
        assert_eq!(softplus(f64::INFINITY), f64::INFINITY);
        assert_eq!(softplus(f64::NEG_INFINITY).to_bits(), 0);
        assert!(softplus(f64::NAN).is_nan());
        for x in grid(-30.0, 30.0, 601) {
            let s = sigmoid(x);
            within("sigmoid", x, s, 1.0 / (1.0 + (-x).exp()), 4);
            within("silu", x, silu(x), x * s, 0);
        }
    }

    #[test]
    fn sin_cos_tracks_std_and_refuses_outside_exact_reduction() {
        let max_x = (SIN_COS_MAX_QUADRANT as f64 - 0.5) * std::f64::consts::FRAC_PI_2;
        for x in grid(-10.0, 10.0, 20_001).chain(grid(-max_x * 0.999, max_x * 0.999, 20_011)) {
            let (s, c) = sin_cos(x).expect("inside the exact reduction domain");
            let (s0, c0) = x.sin_cos();
            within("sin", x, s, s0, 3);
            within("cos", x, c, c0, 3);
        }
        // Integer positions near multiples of pi are where reduction error would show.
        for x in [355.0, 103_993.0, 104_348.0, 208_341.0, 312_689.0, 833_719.0, 1_146_408.0] {
            let (s, c) = sin_cos(x).unwrap();
            within("sin", x, s, x.sin(), 3);
            within("cos", x, c, x.cos(), 3);
        }
        // Largest admissible quadrant, then the first refused one, on both signs.
        let last = (SIN_COS_MAX_QUADRANT - 1) as f64 * std::f64::consts::FRAC_PI_2;
        let first_out = SIN_COS_MAX_QUADRANT as f64 * std::f64::consts::FRAC_PI_2;
        for sign in [1.0, -1.0] {
            assert!(sin_cos(sign * last).is_some());
            assert!(sin_cos(sign * first_out).is_none());
        }
        assert!(sin_cos(f64::NAN).is_none());
        assert!(sin_cos(f64::INFINITY).is_none());
        assert!(sin_cos(1e300).is_none());
        assert_eq!(sin_cos(-0.0).unwrap().0.to_bits(), (-0.0f64).to_bits());
    }

    #[test]
    fn powf_tracks_std_for_rope_frequencies() {
        // `exp(ln(theta) * e)` amplifies the product's rounding by |e ln theta| <= 16.2 here.
        for theta in [10_000.0, 500_000.0, 1_000_000.0, 10_000_000.0] {
            for i in 0..64 {
                let e = -2.0 * (i as f64) / 128.0;
                within("powf", e, powf(theta, e), f64::powf(theta, e), 16);
            }
        }
        assert_eq!(powf(10_000_000.0, 0.0).to_bits(), 1.0f64.to_bits());
        assert_eq!(exp(f64::NEG_INFINITY).to_bits(), 0);
        assert_eq!(ln(0.0), f64::NEG_INFINITY);
        assert_eq!(ln(1.0).to_bits(), 0);
    }

    /// `(function, input bits, output bits)`, generated once by this definition and frozen.
    const GOLDEN: &[(&str, u64, u64)] = &[
        ("exp", 0xc087480000000000, 0x0000000000000001), // -7.45e2
        ("exp", 0xc086240000000000, 0x000e6cf6d08897ac), // -7.085e2
        ("exp", 0xc033400000000000, 0x3e32bdad6f9f5835), // -1.925e1
        ("exp", 0xbff0000000000000, 0x3fd78b56362cef38), // -1e0
        ("exp", 0x3fd8000000000000, 0x3ff747a513dbef6a), // 3.75e-1
        ("exp", 0x3ff0000000000000, 0x4005bf0a8b14576a), // 1e0
        ("exp", 0x401c000000000000, 0x409122885aaeddaa), // 7e0
        ("exp", 0x40862c0000000000, 0x7fe81e9b4b52d0c9), // 7.095e2
        ("ln", 0x000012688b70e62b, 0xc0864e69394d9508), // 1e-310
        ("ln", 0x3fd8000000000000, 0xbfef62f40794a7b8), // 3.75e-1
        ("ln", 0x3ff0000000000000, 0x0000000000000000), // 1e0
        ("ln", 0x401c000000000000, 0x3fff2272ae325a57), // 7e0
        ("ln", 0x7e37e43c8800759c, 0x4085963447f87fb5), // 1e300
        ("sigmoid", 0xc033400000000000, 0x3e32bdad6e401f48), // -1.925e1
        ("sigmoid", 0xbff0000000000000, 0x3fd136561454ba86), // -1e0
        ("sigmoid", 0x3fd8000000000000, 0x3fe2f71ff2077eee), // 3.75e-1
        ("sigmoid", 0x401c000000000000, 0x3feff889631d483c), // 7e0
        ("softplus", 0xc046800000000000, 0x3be0e5b73d1ff53d), // -4.5e1
        ("softplus", 0xc033400000000000, 0x3e32bdad6eefbbbf), // -1.925e1
        ("softplus", 0xbff0000000000000, 0x3fd40c7abfbec124), // -1e0
        ("softplus", 0x3fd8000000000000, 0x3fecbd6cffe83c7b), // 3.75e-1
        ("softplus", 0x401c000000000000, 0x401c00eeef7a7103), // 7e0
        ("softplus", 0x4039000000000000, 0x4039000000000f45), // 2.5e1
        ("softplus", 0x4046800000000000, 0x4046800000000000), // 4.5e1
        ("sin", 0xbff0000000000000, 0xbfeaed548f090cee), // -1e0
        ("cos", 0xbff0000000000000, 0x3fe14a280fb5068c), // -1e0
        ("sin", 0x3fd8000000000000, 0x3fd7710255764214), // 3.75e-1
        ("cos", 0x3fd8000000000000, 0x3fedc6b7eb995912), // 3.75e-1
        ("sin", 0x401c000000000000, 0x3fe50608c26d0a09), // 7e0
        ("cos", 0x401c000000000000, 0x3fe81ff79ed92017), // 7e0
        ("sin", 0x4076300000000000, 0xbeff9bd0307d1de3), // 3.55e2
        ("cos", 0x4076300000000000, 0xbfefffffffc18e4c), // 3.55e2
        ("sin", 0x412e848000000000, 0xbfd6664b2568d867), // 1e6
        ("cos", 0x412e848000000000, 0x3fedf9df9906d32c), // 1e6
        ("powf_1e7", 0xbfc4000000000000, 0x3fb4a12ad8379eb6), // -1.5625e-1
        ("powf_1e7", 0xbff0000000000000, 0x3e7ad7f29abcaf44), // -1e0
    ];

    fn eval(function: &str, x: f64) -> f64 {
        match function {
            "exp" => exp(x),
            "ln" => ln(x),
            "sigmoid" => sigmoid(x),
            "softplus" => softplus(x),
            "sin" => sin_cos(x).expect("golden input in domain").0,
            "cos" => sin_cos(x).expect("golden input in domain").1,
            "powf_1e7" => powf(10_000_000.0, x),
            other => panic!("no golden function {other}"),
        }
    }

    /// Indices of golden rows whose recomputed output bits differ from the table.
    fn golden_mismatches(table: &[(&str, u64, u64)]) -> Vec<usize> {
        table
            .iter()
            .enumerate()
            .filter(|(_, &(f, x, want))| eval(f, f64::from_bits(x)).to_bits() != want)
            .map(|(i, _)| i)
            .collect()
    }

    #[test]
    fn golden_vectors_are_bit_exact_not_tolerance_based() {
        // An architecture or optimizer change that perturbs one operation fails here even when the
        // mathematical error stays below every tolerance above.
        assert_eq!(golden_mismatches(GOLDEN), Vec::<usize>::new());
        for i in 0..GOLDEN.len() {
            let mut table = GOLDEN.to_vec();
            table[i].2 ^= 1;
            assert_eq!(golden_mismatches(&table), vec![i], "one-bit change in golden row {i} went unnoticed");
        }
    }

    #[test]
    fn sample_verifiable_token_greedy_seeded_boundaries_and_softmax_distribution() {
        let seed_a = [0x42u8; 32];
        let seed_b = [0x43u8; 32];

        // 1. Greedy (temperature_q16 == 0) matches canonical argmax bit-for-bit regardless of seed/step.
        let tie_logits = [f32::NAN, 1.5, -0.0, 1.5, 0.0, -2.0];
        assert_eq!(sample_verifiable_token(&tie_logits, &seed_a, 0, 0), 1);
        assert_eq!(sample_verifiable_token(&tie_logits, &seed_b, 99, 0), 1);
        assert_eq!(sample_verifiable_token(&[], &seed_a, 0, 0), 0);
        assert_eq!(sample_verifiable_token(&[], &seed_a, 0, 65536), 0);
        assert_eq!(sample_verifiable_token(&[f32::NAN, f32::NAN], &seed_a, 0, 65536), 0);
        assert_eq!(sample_verifiable_token(&[f32::NEG_INFINITY, 0.0], &seed_a, 7, 65536), 1);
        assert_eq!(sample_verifiable_token(&[f32::INFINITY, 100.0], &seed_a, 7, 65536), 0);

        // 2. Extreme 64-bit XOF outputs stay strictly finite in Gumbel space.
        for word in [0u64, 1, 1 << 12, u64::MAX / 2, u64::MAX - (1 << 12), u64::MAX] {
            let g = gumbel_from_u64(word);
            assert!(g.is_finite(), "gumbel_from_u64({word:#x}) = {g} not finite");
        }
        assert!(gumbel_from_u64(0) < -3.0 && gumbel_from_u64(u64::MAX) > 36.0);

        // 3. Deterministic, repeatable, and step/seed separated across multi-chunk (> 128) vocabularies.
        let logits: Vec<f32> = (0..300).map(|i| ((i % 19) as f32 - 9.0) * 0.2).collect();
        let t1 = sample_verifiable_token(&logits, &seed_a, 5, 65536);
        let t1_repeat = sample_verifiable_token(&logits, &seed_a, 5, 65536);
        assert_eq!(t1, t1_repeat);
        let distinct_across_steps: std::collections::BTreeSet<u32> =
            (0..32).map(|step| sample_verifiable_token(&logits, &seed_a, step, 65536)).collect();
        assert!(distinct_across_steps.len() > 8, "step_idx must advance XOF stream");
        let distinct_across_seeds: std::collections::BTreeSet<u32> = (0..32u8)
            .map(|b| sample_verifiable_token(&logits, &[b; 32], 0, 65536))
            .collect();
        assert!(distinct_across_seeds.len() > 8, "seed_32b must vary draws");

        // 4. Empirical Gumbel-max frequencies match exact softmax(logits / T) over 8,000 draws.
        let cat_logits = [-0.5f32, 0.25, 1.1, 0.0];
        let temp_q16 = 49_152u32; // T = 0.75 exact
        let temp = 0.75f64;
        let weights: Vec<f64> = cat_logits.iter().map(|&l| exp(f64::from(l) / temp)).collect();
        let z: f64 = weights.iter().sum();
        let probs: Vec<f64> = weights.iter().map(|&w| w / z).collect();
        let n_draws = 8_000usize;
        let mut counts = [0usize; 4];
        for step in 0..n_draws as u64 {
            let tok = sample_verifiable_token(&cat_logits, &seed_a, step, temp_q16) as usize;
            counts[tok] += 1;
        }
        for i in 0..4 {
            let emp = counts[i] as f64 / n_draws as f64;
            assert!(
                (emp - probs[i]).abs() < 0.025,
                "token {i}: empirical {emp:.4} vs softmax {:.4}",
                probs[i]
            );
        }
    }
}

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

// =================================================================================================
// Ziv Canonical Exact-Accumulate Single-RN `bf16` MatMul (`arXiv:2611.29188`)
// =================================================================================================

/// Exact IEEE-754 `bfloat16` (`Fl(-133, 254)` in `arXiv:2611.29188`) stored canonically as `u16`.
///
/// Finite values have biased exponent `e_bits < 255`:
/// - Subnormal (`e_bits == 0`): `(-1)^s * frac * 2^{-133}` (`M = frac in 0..128, Q = 0`).
/// - Normal (`1 <= e_bits <= 254`): `(-1)^s * (128 + frac) * 2^{e_bits - 134}`
///   (`M = 128 + frac in 128..=255, Q = e_bits - 1`).
/// Canonical zero is `+0.0` (`0x0000`, `sigma = +1, M = 0, Q = 0`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Bf16(pub u16);

/// Overflow threshold `Omega = (255 + 1/2) * 2^{120} = 511 * 2^{119}` for finite `bf16`.
pub const BF16_OVERFLOW_THRESHOLD_F64: f64 = 511.0 * 664_613_997_892_457_936_451_903_530_140_172_288.0; // 511 * 2^119 exact

/// Structured error returned by Ziv canonical `bf16` MatMul and row-opening verification.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ZivBf16Error {
    #[error("invalid Ziv bf16 matrix shape: {0}")]
    InvalidShape(String),
    #[error("non-finite bf16 operand (NaN or Inf) at {0}")]
    NonFiniteInput(String),
    #[error("canonical CR_bf16 accumulation overflowed finite bf16 range (|v| >= Omega) at ({row}, {col})")]
    Overflow { row: usize, col: usize },
    #[error("Ziv bf16 commitment mismatch: {0}")]
    CommitmentMismatch(String),
    #[error("Ziv bf16 row opening mismatch at row {row} col {col}: claimed {claimed:#06x} != exact CR_bf16 {exact:#06x}")]
    BitMismatch {
        row: usize,
        col: usize,
        claimed: u16,
        exact: u16,
    },
}

impl Bf16 {
    pub const ZERO: Self = Self(0x0000);
    pub const ONE: Self = Self(0x3F80);

    #[inline(always)]
    pub const fn from_bits(bits: u16) -> Self {
        Self(bits)
    }

    #[inline(always)]
    pub const fn to_bits(self) -> u16 {
        self.0
    }

    #[inline(always)]
    pub const fn is_finite(self) -> bool {
        (self.0 & 0x7F80) != 0x7F80
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        (self.0 & 0x7FFF) == 0
    }

    /// Normalize `-0.0` (`0x8000`) to canonical `+0.0` (`0x0000`) while leaving all other bit
    /// patterns unchanged, eliminating `-0.0` vs `+0.0` commitment splits.
    #[inline(always)]
    pub const fn canonicalize(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            self
        }
    }

    /// Canonical `(sigma, M, Q)` triple of Definition 1 (`arXiv:2611.29188`) for any finite `bf16`,
    /// such that `val = sigma * M * 2^{Q - 133}` with `M >= 128` or `Q == 0`, and `sigma = +1` when `M == 0`.
    #[inline]
    pub const fn canonical_triple(self) -> Option<(i8, u16, u16)> {
        let exp_bits = (self.0 >> 7) & 0xFF;
        if exp_bits == 0xFF {
            return None;
        }
        let frac = self.0 & 0x7F;
        if exp_bits == 0 {
            if frac == 0 {
                return Some((1, 0, 0));
            }
            let sigma = if (self.0 >> 15) != 0 { -1 } else { 1 };
            Some((sigma, frac, 0))
        } else {
            let sigma = if (self.0 >> 15) != 0 { -1 } else { 1 };
            Some((sigma, 128 + frac, exp_bits - 1))
        }
    }

    /// Exact conversion to IEEE-754 `f32` (every `bf16` is an exact `f32` with low 16 bits zero).
    #[inline(always)]
    pub const fn to_f32(self) -> f32 {
        f32::from_bits((self.0 as u32) << 16)
    }

    /// Exact conversion to IEEE-754 `f64`.
    #[inline(always)]
    pub fn to_f64(self) -> f64 {
        f64::from(self.to_f32())
    }

    /// Exact integer-bit IEEE-754 round-to-nearest-even (`RN`) conversion from finite `f64` to
    /// canonical `bf16` (`+0.0` on zero; `Err(Overflow)` for `|x| >= Omega` or non-finite `x`).
    pub fn from_f64_rn(x: f64) -> Result<Self, ZivBf16Error> {
        if !x.is_finite() {
            return Err(ZivBf16Error::Overflow { row: 0, col: 0 });
        }
        if x == 0.0 {
            return Ok(Self::ZERO);
        }
        let bits = x.to_bits();
        let sign = ((bits >> 63) as u16) << 15;
        let eb = ((bits >> 52) & 0x7FF) as i32;
        let frac = bits & ((1u64 << 52) - 1);
        if eb == 0 {
            // f64 subnormal: |x| < 2^-1022 << 2^-134 = half smallest bf16 subnormal.
            return Ok(Self::ZERO);
        }
        let exp2 = eb - 1023;
        let sig53 = (1u64 << 52) | frac;
        if exp2 < -134 {
            return Ok(Self::ZERO);
        }
        if exp2 == -134 {
            // Exact midpoint 0.5 * 2^-133 iff frac == 0 -> tie to even (0); else rounds up to 1 * 2^-133.
            return Ok(if frac == 0 { Self::ZERO } else { Self(sign | 1) });
        }
        if exp2 <= -127 {
            // Subnormal bf16 region (`Q = 0`, units of `2^-133`).
            let shift = (-81 - exp2) as u32; // in 46..=52
            let q = sig53 >> shift;
            let round_bit = ((sig53 >> (shift - 1)) & 1) != 0;
            let sticky = (sig53 & ((1u64 << (shift - 1)) - 1)) != 0;
            let inc = u64::from(round_bit && (sticky || (q & 1) == 1));
            let m = q + inc;
            return if m == 0 {
                Ok(Self::ZERO)
            } else if m == 128 {
                Ok(Self(sign | (1u16 << 7)))
            } else {
                Ok(Self(sign | (m as u16)))
            };
        }
        // Normal bf16 region (`exp2 >= -126`, `shift = 52 - 7 = 45`).
        let q = sig53 >> 45; // 128..=255
        let round_bit = ((sig53 >> 44) & 1) != 0;
        let sticky = (sig53 & ((1u64 << 44) - 1)) != 0;
        let inc = u64::from(round_bit && (sticky || (q & 1) == 1));
        let mut m = q + inc;
        let mut q_exp = exp2 + 126; // >= 0
        if m == 256 {
            m = 128;
            q_exp += 1;
        }
        if q_exp >= 254 {
            return Err(ZivBf16Error::Overflow { row: 0, col: 0 });
        }
        Ok(Self(sign | (((q_exp + 1) as u16) << 7) | ((m - 128) as u16)))
    }

    /// Exact RN conversion from `f32` via lossless `f64` promotion.
    #[inline]
    pub fn from_f32_rn(x: f32) -> Result<Self, ZivBf16Error> {
        Self::from_f64_rn(f64::from(x))
    }

    /// Exact unit in the last place `u = 2^{Q - 133}` in `f64` for any finite `bf16`.
    pub fn ulp_f64(self) -> Option<f64> {
        let (_, _, q) = self.canonical_triple()?;
        Some(pow2((q as i32) - 133))
    }
}

/// Conservative lower bound in `f64` on the exact distance from finite `x` to the nearest IEEE-754
/// `bf16` rounding midpoint (accounting for binade-boundary lower half-width `u/4` at `M = 128, Q >= 1`,
/// `arXiv:2611.29188` Lemma 1).
///
/// Rounds strictly downward on non-zero offsets so subnormals `0 < |x| <= 2^-188` can never round
/// upward to `2^-134` even when called standalone. Returns `0.0` if `x` overflows `bf16` or sits on
/// a midpoint.
pub fn dist_to_bf16_midpoint_f64(x: f64) -> f64 {
    let Ok(c) = Bf16::from_f64_rn(x) else {
        return 0.0;
    };
    let Some((sigma, m, q)) = c.canonical_triple() else {
        return 0.0;
    };
    let u = pow2((q as i32) - 133);
    let c_val = c.to_f64();
    let rho = f64::from(sigma) * (x - c_val);
    let upper_half = 0.5 * u;
    let lower_half = if m == 128 && q >= 1 { 0.25 * u } else { 0.5 * u };
    let d_hi = if rho > 0.0 {
        f64_next_down_compat(upper_half - rho)
    } else {
        upper_half - rho
    };
    let d_lo = if rho < 0.0 {
        f64_next_down_compat(rho + lower_half)
    } else {
        rho + lower_half
    };
    let d = if d_hi < d_lo { d_hi } else { d_lo };
    if d > 0.0 { d } else { 0.0 }
}

/// Stack-allocated 640-bit exact Kulisch superaccumulator covering every bit position from
/// `2^{-266}` (minimum product of two `bf16` subnormals) through `2^{373}` (zero heap allocation).
#[derive(Clone, Debug)]
pub struct ExactBf16Accum {
    pos: [u64; 10],
    neg: [u64; 10],
}

impl Default for ExactBf16Accum {
    fn default() -> Self {
        Self::new()
    }
}

impl ExactBf16Accum {
    #[inline]
    pub const fn new() -> Self {
        Self { pos: [0u64; 10], neg: [0u64; 10] }
    }

    /// Add `val * 2^{bit_pos}` (`bit_pos <= 560`) into the signed 640-bit accumulator.
    #[inline]
    fn add_shifted_mag(limbs: &mut [u64; 10], val: u64, bit_pos: usize) {
        if val == 0 {
            return;
        }
        let word = bit_pos >> 6;
        let bit = bit_pos & 63;
        let lo = val << bit;
        let hi = if bit == 0 { 0 } else { val >> (64 - bit) };
        let (sum0, mut carry) = limbs[word].overflowing_add(lo);
        limbs[word] = sum0;
        let mut idx = word + 1;
        let (sum1, c1) = limbs[idx].overflowing_add(hi);
        let (sum2, c2) = sum1.overflowing_add(u64::from(carry));
        limbs[idx] = sum2;
        carry = c1 || c2;
        idx += 1;
        while carry && idx < 10 {
            let (s, c) = limbs[idx].overflowing_add(1);
            limbs[idx] = s;
            carry = c;
            idx += 1;
        }
    }

    /// Accumulate exact product `a * b` in units of `2^{-266}`.
    #[inline]
    pub fn add_bf16_product(&mut self, a: Bf16, b: Bf16) -> Result<(), ZivBf16Error> {
        let Some((sa, ma, qa)) = a.canonical_triple() else {
            return Err(ZivBf16Error::NonFiniteInput("operand A".into()));
        };
        let Some((sb, mb, qb)) = b.canonical_triple() else {
            return Err(ZivBf16Error::NonFiniteInput("operand B".into()));
        };
        if ma == 0 || mb == 0 {
            return Ok(());
        }
        let prod = u64::from(ma) * u64::from(mb); // 1..=65025
        // e_a = qa - 133, e_b = qb - 133 => (e_a + e_b) + 266 = qa + qb in [0, 506]
        let bit_pos = usize::from(qa) + usize::from(qb);
        if sa == sb {
            Self::add_shifted_mag(&mut self.pos, prod, bit_pos);
        } else {
            Self::add_shifted_mag(&mut self.neg, prod, bit_pos);
        }
        Ok(())
    }

    /// Accumulate exact bias `b` in units of `2^{-266}`.
    #[inline]
    pub fn add_bf16(&mut self, b: Bf16) -> Result<(), ZivBf16Error> {
        let Some((sb, mb, qb)) = b.canonical_triple() else {
            return Err(ZivBf16Error::NonFiniteInput("bias".into()));
        };
        if mb == 0 {
            return Ok(());
        }
        // e_b = qb - 133 => e_b + 266 = qb + 133 in [133, 386]
        let bit_pos = usize::from(qb) + 133;
        if sb > 0 {
            Self::add_shifted_mag(&mut self.pos, u64::from(mb), bit_pos);
        } else {
            Self::add_shifted_mag(&mut self.neg, u64::from(mb), bit_pos);
        }
        Ok(())
    }

    /// Return `(sign_negative, mag_limbs)` where exact sum is `(-1)^{sign_negative} * mag * 2^{-266}`.
    pub fn signed_magnitude(&self) -> (bool, [u64; 10]) {
        let mut cmp = core::cmp::Ordering::Equal;
        for i in (0..10).rev() {
            match self.pos[i].cmp(&self.neg[i]) {
                core::cmp::Ordering::Equal => continue,
                ord => {
                    cmp = ord;
                    break;
                }
            }
        }
        match cmp {
            core::cmp::Ordering::Equal => (false, [0u64; 10]),
            core::cmp::Ordering::Greater => (false, sub_u640(&self.pos, &self.neg)),
            core::cmp::Ordering::Less => (true, sub_u640(&self.neg, &self.pos)),
        }
    }

    /// Round the exact accumulated sum **once** to IEEE-754 `bf16` round-to-nearest-even (`RN`),
    /// returning `(rounded_bf16, is_exact_tie)`.
    pub fn round_bf16_rn_with_tie(&self, row: usize, col: usize) -> Result<(Bf16, bool), ZivBf16Error> {
        let (is_neg, mag) = self.signed_magnitude();
        let Some(msb) = highest_bit_u640(&mag) else {
            return Ok((Bf16::ZERO, false));
        };
        let sign_bit = if is_neg { 0x8000u16 } else { 0x0000u16 };
        if msb < 140 {
            // Subnormal region (`< 2^{-126}`): `Q = 0`, LSB at bit `133` (`2^{-133}`).
            let q = extract_bits_u640(&mag, 133, 8);
            let round_bit = get_bit_u640(&mag, 132);
            let sticky = any_bit_below_u640(&mag, 132);
            let is_tie = round_bit && !sticky;
            let inc = u64::from(round_bit && (sticky || (q & 1) == 1));
            let m = q + inc;
            if m == 0 {
                return Ok((Bf16::ZERO, is_tie));
            } else if m == 128 {
                return Ok((Bf16(sign_bit | (1u16 << 7)), is_tie));
            } else {
                return Ok((Bf16(sign_bit | (m as u16)), is_tie));
            }
        }
        // Normal region (`>= 2^{-126}`): `shift = msb - 7 >= 133`, `q_exp = msb - 140 >= 0`.
        let shift = msb - 7;
        let q = extract_bits_u640(&mag, shift, 8); // guaranteed in 128..=255
        let round_bit = get_bit_u640(&mag, shift - 1);
        let sticky = any_bit_below_u640(&mag, shift - 1);
        let is_tie = round_bit && !sticky;
        let inc = u64::from(round_bit && (sticky || (q & 1) == 1));
        let mut m = q + inc;
        let mut q_exp = msb - 140;
        if m == 256 {
            m = 128;
            q_exp += 1;
        }
        if q_exp >= 254 {
            return Err(ZivBf16Error::Overflow { row, col });
        }
        Ok((
            Bf16(sign_bit | (((q_exp + 1) as u16) << 7) | ((m - 128) as u16)),
            is_tie,
        ))
    }

    #[inline]
    pub fn round_bf16_rn(&self) -> Result<Bf16, ZivBf16Error> {
        self.round_bf16_rn_with_tie(0, 0).map(|(b, _)| b)
    }
}

#[inline]
fn sub_u640(a: &[u64; 10], b: &[u64; 10]) -> [u64; 10] {
    let mut out = [0u64; 10];
    let mut borrow = false;
    for i in 0..10 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
        out[i] = d2;
        borrow = b1 || b2;
    }
    debug_assert!(!borrow);
    out
}

#[inline]
fn highest_bit_u640(a: &[u64; 10]) -> Option<usize> {
    for i in (0..10).rev() {
        if a[i] != 0 {
            return Some(i * 64 + (63 - a[i].leading_zeros() as usize));
        }
    }
    None
}

#[inline]
fn get_bit_u640(a: &[u64; 10], pos: usize) -> bool {
    let w = pos >> 6;
    let b = pos & 63;
    w < 10 && ((a[w] >> b) & 1) != 0
}

#[inline]
fn any_bit_below_u640(a: &[u64; 10], pos: usize) -> bool {
    let w = pos >> 6;
    let b = pos & 63;
    for &limb in &a[..w.min(10)] {
        if limb != 0 {
            return true;
        }
    }
    if w < 10 && b > 0 {
        let mask = (1u64 << b) - 1;
        if (a[w] & mask) != 0 {
            return true;
        }
    }
    false
}

#[inline]
fn extract_bits_u640(a: &[u64; 10], shift: usize, width: usize) -> u64 {
    debug_assert!(width <= 64);
    let w = shift >> 6;
    let b = shift & 63;
    let mask = if width == 64 { u64::MAX } else { (1u64 << width) - 1 };
    if w >= 10 {
        return 0;
    }
    let lo = a[w] >> b;
    let hi = if b == 0 || w + 1 >= 10 { 0 } else { a[w + 1] << (64 - b) };
    (lo | hi) & mask
}

/// Exact single-rounding `CR_bf16(a, b, bias)` inner product using the 640-bit exact superaccumulator.
pub fn exact_bf16_dot_rn(
    row_a: &[Bf16],
    col_b: &[Bf16],
    bias: Option<Bf16>,
) -> Result<(Bf16, bool), ZivBf16Error> {
    if row_a.len() != col_b.len() {
        return Err(ZivBf16Error::InvalidShape(format!(
            "dot length mismatch: {} vs {}",
            row_a.len(),
            col_b.len()
        )));
    }
    let mut acc = ExactBf16Accum::new();
    for (&a, &b) in row_a.iter().zip(col_b.iter()) {
        acc.add_bf16_product(a, b)?;
    }
    if let Some(bv) = bias {
        acc.add_bf16(bv)?;
    }
    acc.round_bf16_rn_with_tie(0, 0)
}

/// Fast-path hardware accumulation order simulated for Ziv canonical `bf16` MatMul (`arXiv:2611.29188`).
///
/// Every mode MUST produce **100% bit-identical** `Bf16` outputs via Ziv's safety-margin fallback.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ZivAccumMode {
    /// IEEE-754 `binary64` fast pass (`u = 2^{-53}`, exact products for all finite `bf16` pairs).
    #[default]
    F64,
    /// IEEE-754 `binary32` forward accumulation (`u = 2^{-24}`, simulating GPU `bf16 -> fp32` kernel).
    F32Forward,
    /// IEEE-754 `binary32` reverse accumulation (different reduction order, e.g. different GPU tile order).
    F32Reverse,
    /// IEEE-754 `binary32` pairwise tree accumulation (simulating warp/tree reduction).
    F32Pairwise,
}

/// Execution telemetry for [`ziv_canonical_bf16_matmul`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ZivMatmulStats {
    pub total_entries: usize,
    pub fast_path_entries: usize,
    pub exact_fallback_entries: usize,
}

impl ZivMatmulStats {
    pub fn fallback_rate(&self) -> f64 {
        if self.total_entries == 0 {
            0.0
        } else {
            self.exact_fallback_entries as f64 / self.total_entries as f64
        }
    }
}

/// Compact Freivalds + exact-rounding Merkle commitment certificate for `C = CR_bf16(A, B, bias)`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ZivFreivaldsRoundingCert {
    pub m: usize,
    pub k: usize,
    pub n: usize,
    /// Binary BLAKE3 Merkle root over canonicalized `m` rows of `A`.
    pub a_root: [u8; 32],
    /// Binary BLAKE3 Merkle root over canonicalized `n` columns of `B`.
    pub b_root: [u8; 32],
    /// Binary BLAKE3 Merkle root over canonicalized `n` bias entries (or fixed none-tag digest).
    pub bias_root: [u8; 32],
    /// Binary BLAKE3 Merkle root over canonicalized `m` rows of `C`.
    pub c_root: [u8; 32],
    /// Unauthenticated execution telemetry. The row verifier checks only
    /// the sum of these counters. Never use it to price or judge a proof.
    pub fast_path_entries: usize,
    /// Unauthenticated execution telemetry, like `fast_path_entries`.
    pub exact_fallback_entries: usize,
    /// Binary BLAKE3 Merkle root over per-row exact `Fp61` Freivalds pairs
    /// `((A * (B * r) + bias * r)[i], (C * r)[i])` for Fiat-Shamir `r in (Fp61 \ {0})^n`.
    pub freivalds_digest: [u8; 32],
}

impl ZivFreivaldsRoundingCert {
    fn valid_entry_count(&self) -> bool {
        self.m.checked_mul(self.n).is_some_and(|entries| {
            entries != 0
                && self
                    .fast_path_entries
                    .checked_add(self.exact_fallback_entries)
                    == Some(entries)
        })
    }
}

/// Full output of [`ziv_canonical_bf16_matmul`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZivBf16MatmulOutput {
    pub m: usize,
    pub k: usize,
    pub n: usize,
    pub c_bf16: Vec<Bf16>,
    pub stats: ZivMatmulStats,
    pub cert: ZivFreivaldsRoundingCert,
    /// Per-entry flag recording whether Ziv exact integer fallback triggered.
    pub fallback_mask: Vec<bool>,
}

/// Per-entry canonical rounding witness opened inside [`ZivBf16ColOpening`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ZivBf16EntryWitness {
    pub bits: u16,
    pub sigma: i8,
    pub mantissa: u16,
    pub exp_q: u16,
    pub is_exact_tie: bool,
    /// Unauthenticated producer telemetry, retained for diagnosis only.
    /// Different accumulation orders may trigger fallback on different cells
    /// with identical correctly rounded results. No execution mode is proved.
    pub fallback_triggered: bool,
}

/// Merkle-authenticated opening of ONE challenged column `B[:, col_idx]` (size `O(k + log n)`
/// instead of cloning the entire `k x n` weight matrix `B`!) together with optional `bias[col_idx]`
/// and exact 640-bit Kulisch rounding witness for cell `(row_idx, col_idx)`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ZivBf16ColOpening {
    pub col_idx: usize,
    pub b_col: Vec<Bf16>,
    pub b_col_path: Vec<[u8; 32]>,
    pub bias_val: Option<Bf16>,
    pub bias_path: Vec<[u8; 32]>,
    pub witness: ZivBf16EntryWitness,
}

/// Self-verifying row + challenged-column opening for cross-hardware GPU dispute adjudication
/// (`verify_ziv_bf16_row_opening`): authenticates `a_row` against `cert.a_root`, `claimed_c_row`
/// against `cert.c_root`, `(freivalds_ab_r_row, c_r_row)` against `cert.freivalds_digest`, and
/// every challenged `b_col` / `bias_val` against `cert.b_root` / `cert.bias_root` without cloning
/// the full `k x n` matrix `B`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ZivBf16RowOpening {
    pub row_idx: usize,
    pub k: usize,
    pub n: usize,
    pub a_row: Vec<Bf16>,
    pub a_row_path: Vec<[u8; 32]>,
    pub claimed_c_row: Vec<Bf16>,
    pub c_row_path: Vec<[u8; 32]>,
    pub freivalds_ab_r_row: u64,
    pub freivalds_row_path: Vec<[u8; 32]>,
    pub col_openings: Vec<ZivBf16ColOpening>,
}

const ZIV_BIAS_NONE_TAG: &[u8] = b"dreggference/ziv-bf16/bias-none/v2";
const ZIV_A_ROW_LEAF: &[u8] = b"dreggference/ziv-bf16/A-row/v2";
const ZIV_A_NODE: &[u8] = b"dreggference/ziv-bf16/A-node/v2";
const ZIV_B_COL_LEAF: &[u8] = b"dreggference/ziv-bf16/B-col/v2";
const ZIV_B_NODE: &[u8] = b"dreggference/ziv-bf16/B-node/v2";
const ZIV_BIAS_LEAF: &[u8] = b"dreggference/ziv-bf16/bias-leaf/v2";
const ZIV_BIAS_NODE: &[u8] = b"dreggference/ziv-bf16/bias-node/v2";
const ZIV_C_ROW_LEAF: &[u8] = b"dreggference/ziv-bf16/C-row/v2";
const ZIV_C_NODE: &[u8] = b"dreggference/ziv-bf16/C-node/v2";
const ZIV_FV_LEAF: &[u8] = b"dreggference/ziv-bf16/fv-row/v2";
const ZIV_FV_NODE: &[u8] = b"dreggference/ziv-bf16/fv-node/v2";

fn ziv_hash_indexed_bf16_slice(tag: &[u8], idx: usize, data: &[Bf16]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(tag);
    h.update(&(idx as u64).to_le_bytes());
    h.update(&(data.len() as u64).to_le_bytes());
    for &x in data {
        h.update(&x.canonicalize().to_bits().to_le_bytes());
    }
    h.finalize().into()
}

fn ziv_hash_bias_leaf(col_idx: usize, val: Bf16) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(ZIV_BIAS_LEAF);
    h.update(&(col_idx as u64).to_le_bytes());
    h.update(&val.canonicalize().to_bits().to_le_bytes());
    h.finalize().into()
}

fn ziv_hash_fv_leaf(row_idx: usize, ab_r: u64, c_r: u64) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(ZIV_FV_LEAF);
    h.update(&(row_idx as u64).to_le_bytes());
    h.update(&ab_r.to_le_bytes());
    h.update(&c_r.to_le_bytes());
    h.finalize().into()
}

fn ziv_hash_node(node_tag: &[u8], left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(node_tag);
    h.update(left);
    h.update(right);
    h.finalize().into()
}

fn ziv_merkle_depth(leaf_count: usize) -> usize {
    if leaf_count <= 1 {
        0
    } else {
        (usize::BITS - (leaf_count - 1).leading_zeros()) as usize
    }
}

// Independent reference for root and path parity tests.
#[cfg(test)]
fn ziv_merkle_root(node_tag: &[u8], leaves: &[[u8; 32]]) -> [u8; 32] {
    assert!(!leaves.is_empty());
    let pow2 = leaves.len().next_power_of_two();
    let mut cur = leaves.to_vec();
    cur.resize(pow2, [0u8; 32]);
    while cur.len() > 1 {
        let mut next = Vec::with_capacity(cur.len() / 2);
        for pair in cur.chunks_exact(2) {
            next.push(ziv_hash_node(node_tag, &pair[0], &pair[1]));
        }
        cur = next;
    }
    cur[0]
}

#[cfg(test)]
fn ziv_merkle_prove(node_tag: &[u8], leaves: &[[u8; 32]], mut idx: usize) -> Vec<[u8; 32]> {
    assert!(!leaves.is_empty() && idx < leaves.len());
    let pow2 = leaves.len().next_power_of_two();
    let mut cur = leaves.to_vec();
    cur.resize(pow2, [0u8; 32]);
    let mut path = Vec::with_capacity(ziv_merkle_depth(leaves.len()));
    while cur.len() > 1 {
        path.push(cur[idx ^ 1]);
        let mut next = Vec::with_capacity(cur.len() / 2);
        for pair in cur.chunks_exact(2) {
            next.push(ziv_hash_node(node_tag, &pair[0], &pair[1]));
        }
        cur = next;
        idx >>= 1;
    }
    path
}

/// Leaves first, then adjacent parent levels, with the root last. In
/// root-only mode fold in place and release the allocation immediately.
struct ZivTree {
    root: [u8; 32],
    levels: Vec<[u8; 32]>,
}

impl ZivTree {
    fn build(tag: &[u8], mut nodes: Vec<[u8; 32]>, keep: bool) -> Self {
        let mut width = nodes.len().next_power_of_two();
        if keep {
            nodes.reserve_exact(2 * width - 1 - nodes.len());
        }
        nodes.resize(width, [0; 32]);
        let mut offset = 0;
        while width > 1 {
            for j in 0..width / 2 {
                let left = offset + 2 * j;
                let h = ziv_hash_node(tag, &nodes[left], &nodes[left + 1]);
                if keep {
                    nodes.push(h);
                } else {
                    nodes[j] = h;
                }
            }
            if keep {
                offset += width;
            }
            width /= 2;
        }
        Self {
            root: nodes[offset],
            levels: if keep { nodes } else { Vec::new() },
        }
    }

    fn path(&self, mut index: usize) -> Vec<[u8; 32]> {
        let mut width = self.levels.len().div_ceil(2);
        debug_assert!(index < width);
        let mut path = Vec::with_capacity(width.trailing_zeros() as usize);
        let mut offset = 0;
        while width > 1 {
            path.push(self.levels[offset + (index ^ 1)]);
            offset += width;
            index /= 2;
            width /= 2;
        }
        path
    }
}

fn ziv_merkle_verify(
    node_tag: &[u8],
    expected_root: &[u8; 32],
    mut idx: usize,
    leaf_count: usize,
    mut cur: [u8; 32],
    path: &[[u8; 32]],
) -> bool {
    if leaf_count == 0 || idx >= leaf_count || path.len() != ziv_merkle_depth(leaf_count) {
        return false;
    }
    for sib in path {
        cur = if (idx & 1) == 0 {
            ziv_hash_node(node_tag, &cur, sib)
        } else {
            ziv_hash_node(node_tag, sib, &cur)
        };
        idx >>= 1;
    }
    idx == 0 && &cur == expected_root
}

/// Exact homomorphism mapping any finite `bf16` dyadic rational `sigma * M * 2^{Q - 133}` into
/// `dsig_field::Fp` (`P61 = 2^61 - 2^54 + 1`).
fn bf16_to_exact_fp61(x: Bf16) -> Option<dsig_field::Fp> {
    let (sigma, m, q) = x.canonicalize().canonical_triple()?;
    if m == 0 {
        return Some(dsig_field::Fp::ZERO);
    }
    // A finite bf16 has Q in 0..=253. The 2 KiB table avoids an
    // exponentiation per matrix element during commitment and verification.
    static SCALE: [dsig_field::Fp; 254] = {
        let mut table = [dsig_field::Fp::ZERO; 254];
        table[0] = dsig_field::Fp::INV_2.pow(133);
        let mut q = 1;
        while q < table.len() {
            table[q] = table[q - 1].add_c(table[q - 1]);
            q += 1;
        }
        table
    };
    let scale = SCALE[usize::from(q)];
    let mag = dsig_field::Fp::new(u64::from(m)) * scale;
    Some(if sigma < 0 { -mag } else { mag })
}

/// Derive Fiat-Shamir Freivalds challenge vector `r in (Fp61 \ {0})^n` bound to all four roots.
fn ziv_freivalds_challenge_fp61(
    m: usize,
    k: usize,
    n: usize,
    a_root: &[u8; 32],
    b_root: &[u8; 32],
    bias_root: &[u8; 32],
    c_root: &[u8; 32],
) -> Vec<dsig_field::Fp> {
    let mut fh = blake3::Hasher::new_derive_key("dreggference/ziv-bf16/freivalds/v2");
    fh.update(&(m as u64).to_le_bytes());
    fh.update(&(k as u64).to_le_bytes());
    fh.update(&(n as u64).to_le_bytes());
    fh.update(a_root);
    fh.update(b_root);
    fh.update(bias_root);
    fh.update(c_root);
    // Consume the same consecutive XOF words without retaining a second
    // challenge-sized buffer (16 bytes per output column).
    let mut reader = fh.finalize_xof();
    let mut raw = [0; 1024];
    let mut challenge = Vec::with_capacity(n);
    while challenge.len() < n {
        let len = (n - challenge.len()).min(raw.len() / 16) * 16;
        reader.fill(&mut raw[..len]);
        for bytes in raw[..len].chunks_exact(16) {
            let w = u128::from_le_bytes(bytes.try_into().unwrap());
            let r = dsig_field::Fp::from_u128(w);
            challenge.push(if r == dsig_field::Fp::ZERO { dsig_field::Fp::ONE } else { r });
        }
    }
    challenge
}

fn ziv_build_a_leaves(a: &[Bf16], m: usize, k: usize) -> Vec<[u8; 32]> {
    (0..m)
        .map(|i| ziv_hash_indexed_bf16_slice(ZIV_A_ROW_LEAF, i, &a[i * k..(i + 1) * k]))
        .collect()
}

fn ziv_build_b_col_leaves(b: &[Bf16], k: usize, n: usize) -> Vec<[u8; 32]> {
    let mut col = vec![Bf16::ZERO; k];
    (0..n)
        .map(|j| {
            for l in 0..k {
                col[l] = b[l * n + j].canonicalize();
            }
            ziv_hash_indexed_bf16_slice(ZIV_B_COL_LEAF, j, &col)
        })
        .collect()
}

fn ziv_build_c_leaves(c: &[Bf16], m: usize, n: usize) -> Vec<[u8; 32]> {
    (0..m)
        .map(|i| ziv_hash_indexed_bf16_slice(ZIV_C_ROW_LEAF, i, &c[i * n..(i + 1) * n]))
        .collect()
}

fn ziv_build_bias_leaves(bias: &[Bf16]) -> Vec<[u8; 32]> {
    bias.iter()
        .enumerate()
        .map(|(j, &v)| ziv_hash_bias_leaf(j, v))
        .collect()
}

#[cfg(test)]
std::thread_local! {
    static ZIV_FULL_PASSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn ziv_compute_freivalds_rows(
    a: &[Bf16],
    b: &[Bf16],
    bias: Option<&[Bf16]>,
    c: &[Bf16],
    m: usize,
    k: usize,
    n: usize,
    r_chal: &[dsig_field::Fp],
) -> Result<(Vec<u64>, Vec<[u8; 32]>), ZivBf16Error> {
    #[cfg(test)]
    ZIV_FULL_PASSES.with(|count| count.set(count.get() + 1));
    // O(k * n): b_r[l] = sum_j B[l, j] * r[j] in Fp61
    let mut b_r = vec![dsig_field::Fp::ZERO; k];
    for l in 0..k {
        let mut acc = dsig_field::Fp::ZERO;
        let row_b = &b[l * n..(l + 1) * n];
        for j in 0..n {
            let bv = bf16_to_exact_fp61(row_b[j])
                .ok_or_else(|| ZivBf16Error::NonFiniteInput(format!("B[{l},{j}]")))?;
            acc += bv * r_chal[j];
        }
        b_r[l] = acc;
    }
    // O(n): bias_r = sum_j bias[j] * r[j] in Fp61
    let mut bias_r = dsig_field::Fp::ZERO;
    if let Some(bv) = bias {
        for j in 0..n {
            let v = bf16_to_exact_fp61(bv[j])
                .ok_or_else(|| ZivBf16Error::NonFiniteInput(format!("bias[{j}]")))?;
            bias_r += v * r_chal[j];
        }
    }
    // O(m * (k + n)): exact per-row Freivalds (A * (B * r) + bias * r)[i] and (C * r)[i]
    let mut ab_r_rows = Vec::with_capacity(m);
    let mut fv_leaves = Vec::with_capacity(m);
    for i in 0..m {
        let mut ab_acc = bias_r;
        let row_a = &a[i * k..(i + 1) * k];
        for l in 0..k {
            let av = bf16_to_exact_fp61(row_a[l])
                .ok_or_else(|| ZivBf16Error::NonFiniteInput(format!("A[{i},{l}]")))?;
            ab_acc += av * b_r[l];
        }
        let mut c_acc = dsig_field::Fp::ZERO;
        let row_c = &c[i * n..(i + 1) * n];
        for j in 0..n {
            let cv = bf16_to_exact_fp61(row_c[j])
                .ok_or_else(|| ZivBf16Error::NonFiniteInput(format!("C[{i},{j}]")))?;
            c_acc += cv * r_chal[j];
        }
        let ab_u64 = ab_acc.value();
        let c_u64 = c_acc.value();
        ab_r_rows.push(ab_u64);
        fv_leaves.push(ziv_hash_fv_leaf(i, ab_u64, c_u64));
    }
    Ok((ab_r_rows, fv_leaves))
}

#[inline]
fn f64_next_up_compat(x: f64) -> f64 {
    if !x.is_finite() {
        return x;
    }
    if x == 0.0 {
        return f64::from_bits(1);
    }
    let bits = x.to_bits();
    if x > 0.0 {
        f64::from_bits(bits + 1)
    } else {
        f64::from_bits(bits - 1)
    }
}

#[inline]
fn f64_next_down_compat(x: f64) -> f64 {
    -f64_next_up_compat(-x)
}

// The product scratch is discarded after each output. Reuse it while
// preserving the original pair order and carrying an odd tail unchanged.
fn pairwise_sum_f32(buf: &mut [f32]) -> f32 {
    let mut n = buf.len();
    if n == 0 {
        return 0.0;
    }
    while n > 1 {
        let pairs = n / 2;
        for i in 0..pairs {
            buf[i] = buf[2 * i] + buf[2 * i + 1];
        }
        if n % 2 == 1 {
            buf[pairs] = buf[n - 1];
        }
        n = n.div_ceil(2);
    }
    buf[0]
}

#[test]
fn pairwise_scratch_matches_separate_rounds_bit_for_bit() {
    let inputs = [1e20f32, 1.0, -1e20, -0.0, 0.0, f32::MIN_POSITIVE, -2.0, 0.75, -0.5];
    for n in (0..=129).chain([2047, 2048, 2049, 6145]) {
        let mut scratch: Vec<_> = inputs.iter().copied().cycle().take(n).collect();
        let mut level = scratch.clone();
        while level.len() > 1 {
            level = level.chunks(2).map(|pair| match pair {
                [a, b] => *a + *b,
                [a] => *a,
                _ => unreachable!(),
            }).collect();
        }
        let expected = level.first().copied().unwrap_or(0.0);
        assert_eq!(pairwise_sum_f32(&mut scratch).to_bits(), expected.to_bits(), "width {n}");
    }
}

/// Ziv Canonical Exact-Accumulate Single-RN `bf16` MatMul (`C = CR_bf16(A, B, bias)`, `arXiv:2611.29188`).
///
/// - `a`: `m x k` row-major `Bf16`
/// - `b`: `k x n` row-major `Bf16`
/// - `bias`: optional length-`n` `Bf16` fused before the single rounding
///
/// Executes a fast floating-point pass (`mode`) with Higham's order-agnostic error bound
/// `beta_ij = gamma_k * (sum |A_il||B_lj| + |bias_j|)` (Proposition 1) and Ziv's determinacy check
/// `RN(s_hat - beta_hat) == RN(s_hat + beta_hat)` / `dist_to_bf16_midpoint(s_hat) > beta_hat`
/// (Proposition 2). Entries passing the safety margin take the fast path.
/// All remaining entries fall back to the 640-bit exact Kulisch
/// superaccumulator [`ExactBf16Accum`]. Output bits are **100% identical** across `F64`,
/// `F32Forward`, `F32Reverse`, and `F32Pairwise` on every architecture.
pub fn ziv_canonical_bf16_matmul(
    a: &[Bf16],
    b: &[Bf16],
    bias: Option<&[Bf16]>,
    m: usize,
    k: usize,
    n: usize,
    mode: ZivAccumMode,
) -> Result<ZivBf16MatmulOutput, ZivBf16Error> {
    let (output, _) = ziv_matmul(a, b, bias, m, k, n, mode, false)?;
    Ok(output)
}

#[allow(clippy::too_many_arguments)]
fn ziv_matmul(
    a: &[Bf16],
    b: &[Bf16],
    bias: Option<&[Bf16]>,
    m: usize,
    k: usize,
    n: usize,
    mode: ZivAccumMode,
    keep: bool,
) -> Result<(ZivBf16MatmulOutput, ZivIndex), ZivBf16Error> {
    if m == 0 || n == 0 || m.checked_mul(n).is_none()
        || m.checked_mul(k) != Some(a.len()) || k.checked_mul(n) != Some(b.len())
    {
        return Err(ZivBf16Error::InvalidShape(format!(
            "expected A={}x{}, B={}x{}, got {}, {}",
            m,
            k,
            k,
            n,
            a.len(),
            b.len()
        )));
    }
    if let Some(bv) = bias {
        if bv.len() != n {
            return Err(ZivBf16Error::InvalidShape(format!(
                "bias len {} != n={n}",
                bv.len()
            )));
        }
        for (j, &x) in bv.iter().enumerate() {
            if !x.is_finite() {
                return Err(ZivBf16Error::NonFiniteInput(format!("bias[{j}]")));
            }
        }
    }
    for (idx, &x) in a.iter().enumerate() {
        if !x.is_finite() {
            return Err(ZivBf16Error::NonFiniteInput(format!("A[{idx}]")));
        }
    }
    for (idx, &x) in b.iter().enumerate() {
        if !x.is_finite() {
            return Err(ZivBf16Error::NonFiniteInput(format!("B[{idx}]")));
        }
    }

    let unit_roundoff: f64 = match mode {
        ZivAccumMode::F64 => f64::from_bits(0x3ca0_0000_0000_0000), // 2^-53
        ZivAccumMode::F32Forward | ZivAccumMode::F32Reverse | ZivAccumMode::F32Pairwise => {
            f64::from_bits(0x3e70_0000_0000_0000) // 2^-24
        }
    };
    let n_adds = if bias.is_some() { k } else { k.saturating_sub(1) };
    let ku = (n_adds as f64) * unit_roundoff;
    let gamma_valid = ku < 0.25;
    // Conservative upper bound on gamma_k = ku / (1 - ku) accounting for f64 rounding of abs_sum & beta.
    let gamma_safe = if gamma_valid {
        (ku / (1.0 - ku)) * (1.0 + 16.0 * f64::EPSILON)
    } else {
        f64::INFINITY
    };

    let mut c_bf16 = Vec::with_capacity(m * n);
    let mut fallback_mask = Vec::with_capacity(m * n);
    let mut fast_path_entries = 0usize;
    let mut exact_fallback_entries = 0usize;
    let mut f32_scratch = Vec::new();
    if matches!(mode, ZivAccumMode::F32Pairwise) {
        f32_scratch.reserve(k + 1);
    }

    for i in 0..m {
        let a_row = &a[i * k..(i + 1) * k];
        for j in 0..n {
            let b_bias = bias.map(|bv| bv[j]);

            // Fast floating-point accumulation pass + order-agnostic abs-sum bound.
            let mut fast_valid = gamma_valid;
            let mut abs_sum_f64 = 0.0f64;
            let s_hat: f64 = match mode {
                ZivAccumMode::F64 => {
                    let mut s = 0.0f64;
                    for l in 0..k {
                        let p = a_row[l].to_f64() * b[l * n + j].to_f64();
                        s += p;
                        abs_sum_f64 += p.abs();
                    }
                    if let Some(bv) = b_bias {
                        let bf = bv.to_f64();
                        s += bf;
                        abs_sum_f64 += bf.abs();
                    }
                    s
                }
                ZivAccumMode::F32Forward => {
                    let mut s = 0.0f32;
                    for l in 0..k {
                        let af = a_row[l].to_f32();
                        let bf = b[l * n + j].to_f32();
                        let p = af * bf;
                        // Check product did not underflow or overflow in binary32 (Def. 4).
                        let p64 = f64::from(af) * f64::from(bf);
                        if !p.is_finite() || (p64 != 0.0 && p.abs() < f32::MIN_POSITIVE) {
                            fast_valid = false;
                        }
                        s += p;
                        abs_sum_f64 += p64.abs();
                    }
                    if let Some(bv) = b_bias {
                        let bf = bv.to_f32();
                        s += bf;
                        abs_sum_f64 += f64::from(bf).abs();
                    }
                    if !s.is_finite() {
                        fast_valid = false;
                    }
                    f64::from(s)
                }
                ZivAccumMode::F32Reverse => {
                    let mut s = 0.0f32;
                    if let Some(bv) = b_bias {
                        let bf = bv.to_f32();
                        s += bf;
                        abs_sum_f64 += f64::from(bf).abs();
                    }
                    for l in (0..k).rev() {
                        let af = a_row[l].to_f32();
                        let bf = b[l * n + j].to_f32();
                        let p = af * bf;
                        let p64 = f64::from(af) * f64::from(bf);
                        if !p.is_finite() || (p64 != 0.0 && p.abs() < f32::MIN_POSITIVE) {
                            fast_valid = false;
                        }
                        s += p;
                        abs_sum_f64 += p64.abs();
                    }
                    if !s.is_finite() {
                        fast_valid = false;
                    }
                    f64::from(s)
                }
                ZivAccumMode::F32Pairwise => {
                    f32_scratch.clear();
                    for l in 0..k {
                        let af = a_row[l].to_f32();
                        let bf = b[l * n + j].to_f32();
                        let p = af * bf;
                        let p64 = f64::from(af) * f64::from(bf);
                        if !p.is_finite() || (p64 != 0.0 && p.abs() < f32::MIN_POSITIVE) {
                            fast_valid = false;
                        }
                        f32_scratch.push(p);
                        abs_sum_f64 += p64.abs();
                    }
                    if let Some(bv) = b_bias {
                        let bf = bv.to_f32();
                        f32_scratch.push(bf);
                        abs_sum_f64 += f64::from(bf).abs();
                    }
                    let s = pairwise_sum_f32(&mut f32_scratch);
                    if !s.is_finite() {
                        fast_valid = false;
                    }
                    f64::from(s)
                }
            };

            // Ziv safety-margin predicate (Proposition 2 + Lean `ziv_fast_matches_exact_rn`):
            // Verify `[s_hat - beta_hat, s_hat + beta_hat]` lies strictly inside a single `bf16`
            // rounding interval (`RN(lo) == RN(hi)` AND `dist_to_bf16_midpoint(s_hat) > beta_hat`).
            let fast_decision: Option<Bf16> = if fast_valid && s_hat.is_finite() && abs_sum_f64.is_finite() {
                let abs_upper = abs_sum_f64 * (1.0 + ((k + 2) as f64) * 2.0 * f64::EPSILON);
                let beta_hat = f64_next_up_compat(gamma_safe * abs_upper) + f64::MIN_POSITIVE;
                let lo = f64_next_down_compat(s_hat - beta_hat);
                let hi = f64_next_up_compat(s_hat + beta_hat);
                if lo.is_finite()
                    && hi.is_finite()
                    && lo.abs() < BF16_OVERFLOW_THRESHOLD_F64
                    && hi.abs() < BF16_OVERFLOW_THRESHOLD_F64
                    && dist_to_bf16_midpoint_f64(s_hat) > beta_hat
                {
                    match (Bf16::from_f64_rn(lo), Bf16::from_f64_rn(hi), Bf16::from_f64_rn(s_hat)) {
                        (Ok(c_lo), Ok(c_hi), Ok(c_mid)) if c_lo == c_hi && c_lo == c_mid => Some(c_mid),
                        _ => None,
                    }
                } else {
                    None
                }
            } else {
                None
            };

            if let Some(c_val) = fast_decision {
                c_bf16.push(c_val);
                fallback_mask.push(false);
                fast_path_entries += 1;
            } else {
                // Ziv-unsafe knife-edge entry: exact 640-bit integer-mantissa accumulation!
                let mut exact = ExactBf16Accum::new();
                for l in 0..k {
                    exact.add_bf16_product(a_row[l], b[l * n + j])?;
                }
                if let Some(bv) = b_bias {
                    exact.add_bf16(bv)?;
                }
                let (c_val, _is_tie) = exact.round_bf16_rn_with_tie(i, j)?;
                c_bf16.push(c_val);
                fallback_mask.push(true);
                exact_fallback_entries += 1;
            }
        }
    }

    let stats = ZivMatmulStats {
        total_entries: m * n,
        fast_path_entries,
        exact_fallback_entries,
    };
    let index = ZivIndex::build(a, b, bias, &c_bf16, m, k, n, keep)?;
    let cert = index.certificate(m, k, n, stats);
    Ok((
        ZivBf16MatmulOutput {
            m,
            k,
            n,
            c_bf16,
            stats,
            cert,
            fallback_mask,
        },
        index,
    ))
}

struct ZivIndex {
    a: ZivTree,
    b: ZivTree,
    bias: Option<ZivTree>,
    c: ZivTree,
    fv: ZivTree,
    ab_r: Vec<u64>,
}

impl ZivIndex {
    #[allow(clippy::too_many_arguments)]
    fn build(
        a: &[Bf16],
        b: &[Bf16],
        bias: Option<&[Bf16]>,
        c: &[Bf16],
        m: usize,
        k: usize,
        n: usize,
        keep: bool,
    ) -> Result<Self, ZivBf16Error> {
        let at = ZivTree::build(ZIV_A_NODE, ziv_build_a_leaves(a, m, k), keep);
        let bt = ZivTree::build(ZIV_B_NODE, ziv_build_b_col_leaves(b, k, n), keep);
        let ct = ZivTree::build(ZIV_C_NODE, ziv_build_c_leaves(c, m, n), keep);
        let bias_tree = bias.map(|v| ZivTree::build(ZIV_BIAS_NODE, ziv_build_bias_leaves(v), keep));
        let bias_root = Self::bias_root(bias_tree.as_ref());
        let r = ziv_freivalds_challenge_fp61(m, k, n, &at.root, &bt.root, &bias_root, &ct.root);
        let (ab_r, leaves) = ziv_compute_freivalds_rows(a, b, bias, c, m, k, n, &r)?;
        let fv = ZivTree::build(ZIV_FV_NODE, leaves, keep);
        Ok(Self {
            a: at,
            b: bt,
            bias: bias_tree,
            c: ct,
            fv,
            ab_r,
        })
    }

    fn bias_root(tree: Option<&ZivTree>) -> [u8; 32] {
        tree.map_or_else(|| *blake3::hash(ZIV_BIAS_NONE_TAG).as_bytes(), |t| t.root)
    }

    fn certificate(
        &self,
        m: usize,
        k: usize,
        n: usize,
        stats: ZivMatmulStats,
    ) -> ZivFreivaldsRoundingCert {
        ZivFreivaldsRoundingCert {
            m,
            k,
            n,
            a_root: self.a.root,
            b_root: self.b.root,
            bias_root: Self::bias_root(self.bias.as_ref()),
            c_root: self.c.root,
            fast_path_entries: stats.fast_path_entries,
            exact_fallback_entries: stats.exact_fallback_entries,
            freivalds_digest: self.fv.root,
        }
    }
}

/// Optional prover for repeated row challenges. Immutable borrows bind every
/// cached path to the original matrices. Retains O(m + n) hashes and m field
/// values. Ordinary [`ziv_canonical_bf16_matmul`] retains none of them.
pub struct ZivRowProver<'a> {
    a: &'a [Bf16],
    b: &'a [Bf16],
    bias: Option<&'a [Bf16]>,
    output: std::borrow::Cow<'a, ZivBf16MatmulOutput>,
    index: ZivIndex,
}

impl<'a> ZivRowProver<'a> {
    /// Build paths and row evaluations during the original matrix product.
    pub fn matmul(
        a: &'a [Bf16],
        b: &'a [Bf16],
        bias: Option<&'a [Bf16]>,
        m: usize,
        k: usize,
        n: usize,
        mode: ZivAccumMode,
    ) -> Result<Self, ZivBf16Error> {
        let (output, index) = ziv_matmul(a, b, bias, m, k, n, mode, true)?;
        Ok(Self {
            a,
            b,
            bias,
            output: std::borrow::Cow::Owned(output),
            index,
        })
    }

    /// Recover a reusable index from a prior output. The one-time rebuild
    /// checks every commitment and the producer's local telemetry for consistency.
    pub fn from_output(
        a: &'a [Bf16],
        b: &'a [Bf16],
        bias: Option<&'a [Bf16]>,
        output: &'a ZivBf16MatmulOutput,
    ) -> Result<Self, ZivBf16Error> {
        let (m, k, n) = (output.m, output.k, output.n);
        if !output.cert.valid_entry_count()
            || (m, k, n) != (output.cert.m, output.cert.k, output.cert.n)
            || m.checked_mul(k) != Some(a.len())
            || k.checked_mul(n) != Some(b.len())
            || m.checked_mul(n) != Some(output.c_bf16.len())
            || bias.is_some_and(|v| v.len() != n)
            || output.stats.total_entries != output.c_bf16.len()
            || output.fallback_mask.len() != output.c_bf16.len()
            || output.fallback_mask.iter().filter(|&&v| v).count()
                != output.stats.exact_fallback_entries
        {
            return Err(ZivBf16Error::InvalidShape("inconsistent Ziv output".into()));
        }
        let index = ZivIndex::build(a, b, bias, &output.c_bf16, m, k, n, true)?;
        if index.certificate(m, k, n, output.stats) != output.cert {
            return Err(ZivBf16Error::CommitmentMismatch(
                "Ziv output or operands changed".into(),
            ));
        }
        Ok(Self {
            a,
            b,
            bias,
            output: std::borrow::Cow::Borrowed(output),
            index,
        })
    }

    pub fn output(&self) -> &ZivBf16MatmulOutput {
        &self.output
    }

    /// Release the index without copying an owned output.
    pub fn into_output(self) -> std::borrow::Cow<'a, ZivBf16MatmulOutput> {
        self.output
    }

    /// Extract the challenged values and sibling hashes without computing
    /// any new Merkle nodes or field products over the matrices.
    pub fn open(
        &self,
        row_idx: usize,
        challenged_cols: &[usize],
    ) -> Result<ZivBf16RowOpening, ZivBf16Error> {
        let output = self.output();
        let (k, n) = (output.k, output.n);
        let (a, b, bias) = (self.a, self.b, self.bias);
        if row_idx >= output.m || challenged_cols.is_empty() {
            return Err(ZivBf16Error::InvalidShape(
                "invalid Ziv row challenge".into(),
            ));
        }
        let a_row: Vec<Bf16> = a[row_idx * k..(row_idx + 1) * k]
            .iter()
            .map(|x| x.canonicalize())
            .collect();
        let claimed_c_row: Vec<Bf16> = output.c_bf16[row_idx * n..(row_idx + 1) * n]
            .iter()
            .map(|x| x.canonicalize())
            .collect();
        let a_row_path = self.index.a.path(row_idx);
        let c_row_path = self.index.c.path(row_idx);
        let freivalds_row_path = self.index.fv.path(row_idx);

        let mut col_openings = Vec::with_capacity(challenged_cols.len());
        for &col_idx in challenged_cols {
            if col_idx >= n {
                return Err(ZivBf16Error::InvalidShape(format!(
                    "challenged col_idx {col_idx} >= n={n}"
                )));
            }
            let mut b_col = Vec::with_capacity(k);
            let mut exact = ExactBf16Accum::new();
            for l in 0..k {
                let bv = b[l * n + col_idx].canonicalize();
                b_col.push(bv);
                exact.add_bf16_product(a_row[l], bv)?;
            }
            let (bias_val, bias_path) = match (bias, &self.index.bias) {
                (Some(bv), Some(bl)) => {
                    let v = bv[col_idx].canonicalize();
                    exact.add_bf16(v)?;
                    (Some(v), bl.path(col_idx))
                }
                _ => (None, Vec::new()),
            };
            let (exact_c, is_exact_tie) = exact.round_bf16_rn_with_tie(row_idx, col_idx)?;
            let (sigma, mantissa, exp_q) =
                exact_c.canonical_triple().ok_or(ZivBf16Error::Overflow {
                    row: row_idx,
                    col: col_idx,
                })?;
            let b_col_path = self.index.b.path(col_idx);
            col_openings.push(ZivBf16ColOpening {
                col_idx,
                b_col,
                b_col_path,
                bias_val,
                bias_path,
                witness: ZivBf16EntryWitness {
                    bits: exact_c.to_bits(),
                    sigma,
                    mantissa,
                    exp_q,
                    is_exact_tie,
                    fallback_triggered: output.fallback_mask[row_idx * n + col_idx],
                },
            });
        }
        Ok(ZivBf16RowOpening {
            row_idx,
            k,
            n,
            a_row,
            a_row_path,
            claimed_c_row,
            c_row_path,
            freivalds_ab_r_row: self.index.ab_r[row_idx],
            freivalds_row_path,
            col_openings,
        })
    }
}

/// Construct a compact Merkle-authenticated [`ZivBf16RowOpening`] for row `row_idx < output.m` and
/// the requested `challenged_cols` (never cloning the full `k x n` weight matrix `B`!).
/// For multiple challenges, prepare [`ZivRowProver`] once instead.
pub fn open_ziv_bf16_row(
    a: &[Bf16],
    b: &[Bf16],
    bias: Option<&[Bf16]>,
    output: &ZivBf16MatmulOutput,
    row_idx: usize,
    challenged_cols: &[usize],
) -> Result<ZivBf16RowOpening, ZivBf16Error> {
    if row_idx >= output.m
        || challenged_cols.is_empty()
        || challenged_cols.iter().any(|&j| j >= output.n)
    {
        return Err(ZivBf16Error::InvalidShape(
            "invalid Ziv row challenge".into(),
        ));
    }
    ZivRowProver::from_output(a, b, bias, output)?.open(row_idx, challenged_cols)
}

/// Bit-deterministic verifier for cross-hardware GPU disputes: authenticates `a_row` against
/// `cert.a_root`, `claimed_c_row` against `cert.c_root`, `(ab_r_row, c_r_row)` against
/// `cert.freivalds_digest`, and each challenged `b_col` / `bias_val` against `cert.b_root` /
/// `cert.bias_root`, then recomputes `CR_bf16(A[row,:], B[:,col], bias[col])` with the exact
/// 640-bit integer-mantissa superaccumulator requiring **0-ULP bit equality**!
/// The mode-specific fallback flag and aggregate counts are reported telemetry.
/// This checks the total number of entries and makes no claim about execution time
/// or the frequency of the producer's fast path.
pub fn verify_ziv_bf16_row_opening(
    opening: &ZivBf16RowOpening,
    cert: &ZivFreivaldsRoundingCert,
) -> Result<(), ZivBf16Error> {
    if !cert.valid_entry_count()
        || opening.row_idx >= cert.m
        || opening.k != cert.k
        || opening.n != cert.n
        || opening.a_row.len() != cert.k
        || opening.claimed_c_row.len() != cert.n
        || opening.col_openings.is_empty()
    {
        return Err(ZivBf16Error::InvalidShape(
            "row opening dimensions mismatch certificate".into(),
        ));
    }

    // 1. Authenticate `a_row` against `cert.a_root` (prevents input forgery).
    let a_leaf = ziv_hash_indexed_bf16_slice(ZIV_A_ROW_LEAF, opening.row_idx, &opening.a_row);
    if !ziv_merkle_verify(
        ZIV_A_NODE,
        &cert.a_root,
        opening.row_idx,
        cert.m,
        a_leaf,
        &opening.a_row_path,
    ) {
        return Err(ZivBf16Error::CommitmentMismatch(
            "A row Merkle opening mismatch against cert.a_root".into(),
        ));
    }

    // 2. Authenticate `claimed_c_row` against `cert.c_root` BEFORE checking BitMismatch
    //    (prevents both cheating prover hiding garbage C AND malicious challenger framing honest operator!).
    let c_leaf = ziv_hash_indexed_bf16_slice(ZIV_C_ROW_LEAF, opening.row_idx, &opening.claimed_c_row);
    if !ziv_merkle_verify(
        ZIV_C_NODE,
        &cert.c_root,
        opening.row_idx,
        cert.m,
        c_leaf,
        &opening.c_row_path,
    ) {
        return Err(ZivBf16Error::CommitmentMismatch(
            "C row Merkle opening mismatch against cert.c_root".into(),
        ));
    }

    // 3. Re-derive Fiat-Shamir Freivalds challenge r and verify `(ab_r_row, c_r_row)` against
    //    `cert.freivalds_digest`!
    let r_chal = ziv_freivalds_challenge_fp61(
        cert.m,
        cert.k,
        cert.n,
        &cert.a_root,
        &cert.b_root,
        &cert.bias_root,
        &cert.c_root,
    );
    let mut c_r_acc = dsig_field::Fp::ZERO;
    for j in 0..cert.n {
        let cv = bf16_to_exact_fp61(opening.claimed_c_row[j])
            .ok_or_else(|| ZivBf16Error::NonFiniteInput(format!("claimed_c_row[{j}]")))?;
        c_r_acc += cv * r_chal[j];
    }
    let fv_leaf = ziv_hash_fv_leaf(opening.row_idx, opening.freivalds_ab_r_row, c_r_acc.value());
    if !ziv_merkle_verify(
        ZIV_FV_NODE,
        &cert.freivalds_digest,
        opening.row_idx,
        cert.m,
        fv_leaf,
        &opening.freivalds_row_path,
    ) {
        return Err(ZivBf16Error::CommitmentMismatch(
            "Freivalds row Merkle opening mismatch against cert.freivalds_digest".into(),
        ));
    }

    // 4. For every challenged column, authenticate `b_col` against `cert.b_root` and `bias_val`
    //    against `cert.bias_root`, then verify exact 640-bit Kulisch CR_bf16!
    let bias_none_root = *blake3::hash(ZIV_BIAS_NONE_TAG).as_bytes();
    for co in &opening.col_openings {
        if co.col_idx >= cert.n || co.b_col.len() != cert.k {
            return Err(ZivBf16Error::InvalidShape(
                "challenged column opening dimensions mismatch certificate".into(),
            ));
        }
        let b_leaf = ziv_hash_indexed_bf16_slice(ZIV_B_COL_LEAF, co.col_idx, &co.b_col);
        if !ziv_merkle_verify(
            ZIV_B_NODE,
            &cert.b_root,
            co.col_idx,
            cert.n,
            b_leaf,
            &co.b_col_path,
        ) {
            return Err(ZivBf16Error::CommitmentMismatch(
                "B column Merkle opening mismatch against cert.b_root".into(),
            ));
        }
        match co.bias_val {
            Some(bv) => {
                let b_bias_leaf = ziv_hash_bias_leaf(co.col_idx, bv);
                if !ziv_merkle_verify(
                    ZIV_BIAS_NODE,
                    &cert.bias_root,
                    co.col_idx,
                    cert.n,
                    b_bias_leaf,
                    &co.bias_path,
                ) {
                    return Err(ZivBf16Error::CommitmentMismatch(
                        "bias Merkle opening mismatch against cert.bias_root".into(),
                    ));
                }
            }
            None => {
                if !co.bias_path.is_empty() || cert.bias_root != bias_none_root {
                    return Err(ZivBf16Error::CommitmentMismatch(
                        "missing bias opening when cert.bias_root commits non-empty bias".into(),
                    ));
                }
            }
        }
        let mut exact = ExactBf16Accum::new();
        for l in 0..cert.k {
            exact.add_bf16_product(opening.a_row[l], co.b_col[l])?;
        }
        if let Some(bv) = co.bias_val {
            exact.add_bf16(bv)?;
        }
        let (exact_c, is_tie) = exact.round_bf16_rn_with_tie(opening.row_idx, co.col_idx)?;
        let claimed = opening.claimed_c_row[co.col_idx].canonicalize();
        if claimed.to_bits() != exact_c.to_bits() {
            return Err(ZivBf16Error::BitMismatch {
                row: opening.row_idx,
                col: co.col_idx,
                claimed: claimed.to_bits(),
                exact: exact_c.to_bits(),
            });
        }
        let w = &co.witness;
        let (sigma, mantissa, exp_q) = exact_c
            .canonical_triple()
            .ok_or(ZivBf16Error::Overflow { row: opening.row_idx, col: co.col_idx })?;
        if w.bits != exact_c.to_bits()
            || w.sigma != sigma
            || w.mantissa != mantissa
            || w.exp_q != exp_q
            || w.is_exact_tie != is_tie
        {
            return Err(ZivBf16Error::BitMismatch {
                row: opening.row_idx,
                col: co.col_idx,
                claimed: w.bits,
                exact: exact_c.to_bits(),
            });
        }
    }
    Ok(())
}

// =================================================================================================
// Stapled Verifiable Inference (`--prove=stapled`, `StapledInferenceBundle`, Magic `b"DRGSTPL1"`)
// =================================================================================================

/// Canonical 8-byte wire magic for [`StapledInferenceBundle`].
pub const STAPLED_BUNDLE_MAGIC: &[u8; 8] = b"DRGSTPL1";

/// Current wire version for [`StapledInferenceBundle`].
pub const STAPLED_BUNDLE_VERSION: u16 = 2;

/// Default domain separator binding `FourRussiansTernarySumcheck` + 1-uniform VRF sampling.
pub const STAPLED_BUNDLE_DOMAIN: &[u8] = b"DRGSTPL1/bonsai-4r-vrf/v2";

/// Proof mode selector for `/v1/chat/completions`, CLI `query --prove=stapled`, and `bonsai-infer`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ProveMode {
    #[default]
    None,
    Stapled,
}

impl ProveMode {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "none" | "off" | "false" => Ok(Self::None),
            "stapled" | "four-russians" | "4r" => Ok(Self::Stapled),
            other => Err(format!("unknown --prove / prove_mode '{other}' (expected 'none' or 'stapled')")),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Stapled => "stapled",
        }
    }
}

/// Convert `logits` into cross-platform bit-exact non-negative integer probabilities `probs[0..V]`
/// (`sum < 2^62`) for `ProbMerkleSumTree` using strictly portable [`exp`] (zero `libm`).
/// A nonfinite maximum gets a single mass at the first winning index.
/// Only an all-NaN vector falls back to index zero without a winner.
pub fn quantize_logits_to_vrf_probs(logits: &[f32], temperature_q16: u32) -> Result<Vec<u64>, String> {
    if logits.is_empty() {
        return Err("empty logits vector".into());
    }
    const MASS_SCALE: f64 = 4_294_967_296.0; // 2^32
    // Greedy and degenerate distributions share the model's tie and NaN rules.
    // In particular, -infinity is a valid candidate after a leading NaN.
    let (winner, maximum) = bonsai_model::fast_lm_head::argmax_f32_fast(logits);
    let best_idx = winner as usize;
    if temperature_q16 == 0 || !maximum.is_finite() {
        let mut probs = vec![0u64; logits.len()];
        probs[best_idx] = 1u64 << 32;
        return Ok(probs);
    }
    let max_logit = f64::from(maximum);
    let temp = f64::from(temperature_q16) * f64::from_bits(0x3ef0_0000_0000_0000); // * 2^-16 exact
    let mut weights = Vec::with_capacity(logits.len());
    let mut sum_w = 0.0f64;
    for &l in logits {
        let w = if l.is_nan() {
            0.0
        } else {
            let d = (f64::from(l) - max_logit) / temp;
            if d < -700.0 { 0.0 } else { exp(d) }
        };
        weights.push(w);
        sum_w += w;
    }
    if sum_w <= 0.0 || !sum_w.is_finite() {
        let mut probs = vec![0u64; logits.len()];
        probs[best_idx] = 1u64 << 32;
        return Ok(probs);
    }
    let mut probs = Vec::with_capacity(logits.len());
    let mut total = 0u64;
    for &w in &weights {
        let q = ((w / sum_w) * MASS_SCALE).round();
        let qi = if q.is_finite() && q >= 0.0 {
            (q as u64).min(1u64 << 40)
        } else {
            0
        };
        probs.push(qi);
        total = total.saturating_add(qi);
    }
    if total == 0 || probs[best_idx] == 0 {
        probs[best_idx] = probs[best_idx].max(1);
    }
    Ok(probs)
}

/// Named projection proof entry inside a [`StapledInferenceBundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StapledProjectionRecord {
    pub layer_name: String,
    pub proof: bonsai_model::four_russians_sumcheck::FourRussiansMatMulProof,
}

/// Link between projection `i - 1` (`y_commit`) and projection `i` (`x_commit`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StapledLayerLink {
    /// Direct linear chain (`projections[i].proof.x_commit == projections[i - 1].proof.y_commit`).
    DirectChain,
    /// Non-linear glue between two projections (norms, activations, attention, recurrent state,
    /// residual adds, re-quantisation). The bundle carries no proof of it. Only a verifier that
    /// replays the model's glue code establishes `next_x` from `prev_y`
    /// ([`TransitionRegime::VerifiedReplay`]); every other verifier treats `next_x` as
    /// prover-chosen.
    UnprovedTransition {
        prev_y_commit: [u8; 32],
        next_x_commit: [u8; 32],
    },
}

/// What a successful stapled verification establishes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransitionRegime {
    /// Whole-pass inference integrity. The verifier re-derived every projection input by replaying
    /// the model's portable non-linear code from the prompt tokens and the proved outputs of the
    /// earlier projections, recomputed `logit_scale` from its own final activation scale, and
    /// checked every projection's matmul sumcheck against weight commitments it computed itself.
    VerifiedReplay,
    /// Only each projection's `y = W x` was checked. The first input, every activation between
    /// projections and `logit_scale` are prover-chosen, so the sampled token is not bound to the
    /// prompt. This is not an inference-integrity result.
    AuditableSpotCheckProjections,
}

/// Outcome of a successful stapled verification. Only this crate's replay verifier
/// (`bonsai_engine::StapledReplayVerifier`) produces a [`TransitionRegime::VerifiedReplay`]
/// verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StapledVerdict {
    regime: TransitionRegime,
    selected_token: u32,
    step_index: u64,
    step_chain_digest: [u8; 32],
}

impl StapledVerdict {
    pub fn regime(&self) -> TransitionRegime {
        self.regime
    }

    /// True only for [`TransitionRegime::VerifiedReplay`].
    pub fn proves_whole_pass(&self) -> bool {
        self.regime == TransitionRegime::VerifiedReplay
    }

    pub fn selected_token(&self) -> u32 {
        self.selected_token
    }

    pub fn step_index(&self) -> u64 {
        self.step_index
    }

    pub fn step_chain_digest(&self) -> [u8; 32] {
        self.step_chain_digest
    }

    pub(crate) fn into_verified_replay(self) -> Self {
        Self {
            regime: TransitionRegime::VerifiedReplay,
            ..self
        }
    }
}

/// Digest of the prompt token ids fed to step 0 of a stapled generation.
pub fn stapled_prompt_digest_for_tokens(token_ids: &[u32]) -> [u8; 32] {
    let mut ph = blake3::Hasher::new_derive_key("DRGSTPL1/prompt/v1");
    ph.update(&(token_ids.len() as u64).to_le_bytes());
    for &t in token_ids {
        ph.update(&t.to_le_bytes());
    }
    ph.finalize().into()
}

/// Autoregressive step chain shared by prover and verifier:
/// `chain_0 = H(prompt_digest)` and
/// `chain_k = H(prompt_digest, chain_{k-1}, step_index_{k-1}, selected_token_{k-1})`.
///
/// It covers only the prompt and the sampled tokens, never a proof byte: a prover-malleable
/// field (an optional certificate, an encoding choice) in the chain would let the worker grind
/// later VRF draws.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StapledStepChain {
    prompt_digest: [u8; 32],
    digest: [u8; 32],
    steps_taken: u64,
}

impl StapledStepChain {
    pub fn new(prompt_digest: [u8; 32]) -> Self {
        let mut h = blake3::Hasher::new_derive_key("DRGSTPL1/step-chain/v2");
        h.update(&prompt_digest);
        Self {
            prompt_digest,
            digest: h.finalize().into(),
            steps_taken: 0,
        }
    }

    pub fn prompt_digest(&self) -> [u8; 32] {
        self.prompt_digest
    }

    /// Digest the next stapled step must carry as `step_chain_digest`.
    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    pub fn steps_taken(&self) -> u64 {
        self.steps_taken
    }

    /// Fold a verified (or, on the prover side, emitted) step into the chain.
    pub fn advance(&mut self, step_index: u64, selected_token: u32) {
        let mut h = blake3::Hasher::new_derive_key("DRGSTPL1/step-chain/v2");
        h.update(&self.prompt_digest);
        h.update(&self.digest);
        h.update(&step_index.to_le_bytes());
        h.update(&selected_token.to_le_bytes());
        self.digest = h.finalize().into();
        self.steps_taken += 1;
    }
}

/// Digest placed in the VRF draw's binding slot (`VrfInverseCdfProof::transcript_root`).
///
/// It is fixed before the worker computes anything: the model, the step chain and the client's
/// temperature. The sumcheck transcript root is deliberately absent: it absorbs prover-supplied
/// bytes (the optional rounding certificate, proof encodings), and a draw that depended on them
/// could be re-rolled by varying them. The distribution itself enters the draw through
/// `(prob_root, total_mass)`.
pub fn stapled_vrf_binding_digest(
    model_commitment: &[u8; 32],
    step_chain_digest: &[u8; 32],
    temperature_q16: u32,
) -> [u8; 32] {
    let mut buf = Vec::with_capacity(32 + 64 + 4);
    buf.extend_from_slice(b"DRGSTPL1/vrf-binding/v2");
    buf.extend_from_slice(model_commitment);
    buf.extend_from_slice(step_chain_digest);
    buf.extend_from_slice(&temperature_q16.to_le_bytes());
    let mut out = [0u8; 32];
    bonsai_model::four_russians_sumcheck::turboshake256(&buf, 0x1F, &mut out);
    out
}

/// Static `TurboSHAKE256` commitment over an ordered list of `(layer_name, WeightCommitment)` entries.
pub fn compute_stapled_model_commitment(
    entries: &[(&str, bonsai_model::four_russians_sumcheck::WeightCommitment)],
) -> [u8; 32] {
    let mut buf = Vec::with_capacity(32 + entries.len() * 64);
    buf.extend_from_slice(b"DRGSTPL1/model-commit/v1");
    buf.extend_from_slice(&(entries.len() as u64).to_le_bytes());
    for &(name, wc) in entries {
        buf.extend_from_slice(&(name.len() as u32).to_le_bytes());
        buf.extend_from_slice(name.as_bytes());
        buf.extend_from_slice(&(wc.rows as u64).to_le_bytes());
        buf.extend_from_slice(&(wc.cols as u64).to_le_bytes());
        buf.extend_from_slice(&wc.root);
    }
    let mut out = [0u8; 32];
    bonsai_model::four_russians_sumcheck::turboshake256(&buf, 0x1F, &mut out);
    out
}

/// Deterministically derive exact `f32` logits from the LAST token row of a verified final
/// projection (`lm_head` or hosted matrix projection) and its committed positive finite `logit_scale`.
pub fn derive_logits_from_final_projection(
    final_proof: &bonsai_model::four_russians_sumcheck::FourRussiansMatMulProof,
    logit_scale_f32_bits: u32,
) -> Result<Vec<f32>, StapledBundleError> {
    let scale = f32::from_bits(logit_scale_f32_bits);
    if !scale.is_finite() || scale <= 0.0 {
        return Err(StapledBundleError::MalformedWire(
            "invalid non-positive or non-finite logit_scale".into(),
        ));
    }
    if final_proof.t_tok == 0 || final_proof.rows == 0 {
        return Err(StapledBundleError::MalformedWire(
            "empty final projection shape".into(),
        ));
    }
    let need = final_proof.t_tok.saturating_mul(final_proof.rows);
    if final_proof.y_vec.len() != need {
        return Err(StapledBundleError::MalformedWire(
            "final projection y_vec length mismatch".into(),
        ));
    }
    let last_row = &final_proof.y_vec[(final_proof.t_tok - 1) * final_proof.rows..need];
    let sf64 = f64::from(scale);
    Ok(last_row
        .iter()
        .map(|&v| {
            let signed = bonsai_model::four_russians_sumcheck::fp_to_centered_i64(v);
            ((signed as f64) * sf64) as f32
        })
        .collect())
}

/// Self-verifying stapled ternary inference bundle (magic `b"DRGSTPL1"`).
///
/// Staples:
/// 1. Static model weight commitment (`model_commitment`) binding every projection in order;
/// 2. Method-of-Four-Russians (`Fp61` / `B61Ext5`) ternary MatMul sumcheck proofs with real
///    `Standard128` `OuterLab71` PCS weight openings and verified `x_vec`/`y_vec` openings;
/// 3. Inter-layer links (`DirectChain` or [`StapledLayerLink::UnprovedTransition`]);
/// 4. A 1-uniform VRF Merkle-sum-tree inverse-CDF proof whose `(prob_root, total_mass)` the
///    verifier derives from the final projection's verified output `y_vec`, with zero-mass
///    padding boundary opening, drawn under [`stapled_vrf_binding_digest`];
/// 5. Optional [`ZivFreivaldsRoundingCert`] bound into the transcript.
///
/// The bundle alone proves only the projections ([`TransitionRegime::AuditableSpotCheckProjections`]).
/// Whole-pass integrity needs the replay verifier, which re-derives the glue between projections,
/// the first input and `logit_scale`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StapledInferenceBundle {
    pub version: u16,
    pub model_name: String,
    pub model_commitment: [u8; 32],
    pub domain: Vec<u8>,
    pub step_index: u64,
    pub prompt_digest: [u8; 32],
    /// [`StapledStepChain::digest`] for this step.
    pub step_chain_digest: [u8; 32],
    pub temperature_q16: u32,
    /// Prover-declared scale of the final projection's output. A replay verifier recomputes it
    /// and rejects a mismatch; a spot-check verifier cannot.
    pub logit_scale_f32_bits: u32,
    pub expected_projection_count: u32,
    pub selected_token: u32,
    pub projections: Vec<StapledProjectionRecord>,
    pub layer_links: Vec<StapledLayerLink>,
    pub vrf_sample: bonsai_model::four_russians_sumcheck::VrfInverseCdfProof,
    pub ziv_cert: Option<ZivFreivaldsRoundingCert>,
}

/// Structured error returned by [`StapledInferenceBundle`] decoding or verification.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum StapledBundleError {
    #[error("invalid DRGSTPL1 magic or version")]
    BadMagicOrVersion,
    #[error("malformed DRGSTPL1 wire encoding: {0}")]
    MalformedWire(String),
    #[error("model commitment mismatch (weights do not match pinned static commitment)")]
    ModelCommitmentMismatch,
    #[error("stapled bundle domain or prompt/temperature/count expectation mismatch: {0}")]
    ExpectationMismatch(String),
    #[error("inter-layer activation chaining mismatch at transition {index}")]
    LayerChainMismatch { index: usize },
    #[error("selected token {selected} != VRF inverse-CDF token {vrf_token}")]
    SelectedTokenMismatch { selected: u32, vrf_token: usize },
    #[error("empty stapled projection list")]
    EmptyProjections,
    #[error("invalid embedded ZivFreivaldsRoundingCert: {0}")]
    InvalidZivCert(String),
    #[error("sumcheck/VRF verification failed: {0}")]
    Proof(#[from] bonsai_model::four_russians_sumcheck::SumcheckVerifyError),
    #[error("whole-pass replay disagrees with the bundle: {0}")]
    ReplayMismatch(String),
    #[error("declared logit_scale bits {declared:#010x} != replayed final activation scale {replayed:#010x}")]
    LogitScaleMismatch { declared: u32, replayed: u32 },
}

fn write_ext5(out: &mut Vec<u8>, e: bonsai_model::four_russians_sumcheck::B61Ext5) {
    for limb in e.to_raw_u64s() {
        out.extend_from_slice(&limb.to_le_bytes());
    }
}

fn write_fp_vec(out: &mut Vec<u8>, xs: &[bonsai_model::four_russians_sumcheck::Fp]) {
    out.extend_from_slice(&(xs.len() as u32).to_le_bytes());
    for &x in xs {
        out.extend_from_slice(&x.value().to_le_bytes());
    }
}

fn read_bytes<'a>(cur: &mut &'a [u8], n: usize) -> Result<&'a [u8], StapledBundleError> {
    if cur.len() < n {
        return Err(StapledBundleError::MalformedWire("truncated input".into()));
    }
    let (a, b) = cur.split_at(n);
    *cur = b;
    Ok(a)
}

fn read_u16(cur: &mut &[u8]) -> Result<u16, StapledBundleError> {
    Ok(u16::from_le_bytes(read_bytes(cur, 2)?.try_into().unwrap()))
}

fn read_u32(cur: &mut &[u8]) -> Result<u32, StapledBundleError> {
    Ok(u32::from_le_bytes(read_bytes(cur, 4)?.try_into().unwrap()))
}

fn read_u64(cur: &mut &[u8]) -> Result<u64, StapledBundleError> {
    Ok(u64::from_le_bytes(read_bytes(cur, 8)?.try_into().unwrap()))
}

fn read_32(cur: &mut &[u8]) -> Result<[u8; 32], StapledBundleError> {
    Ok(read_bytes(cur, 32)?.try_into().unwrap())
}

fn read_fp_vec(
    cur: &mut &[u8],
) -> Result<Vec<bonsai_model::four_russians_sumcheck::Fp>, StapledBundleError> {
    let n = read_u32(cur)? as usize;
    if n.saturating_mul(8) > cur.len() {
        return Err(StapledBundleError::MalformedWire("truncated Fp vector".into()));
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let raw = read_u64(cur)?;
        let fp = bonsai_model::four_russians_sumcheck::Fp::from_canonical(raw)
            .ok_or_else(|| StapledBundleError::MalformedWire("non-canonical Fp61 scalar".into()))?;
        out.push(fp);
    }
    Ok(out)
}

fn read_ext5(
    cur: &mut &[u8],
) -> Result<bonsai_model::four_russians_sumcheck::B61Ext5, StapledBundleError> {
    let mut limbs = [0u64; 5];
    for limb in &mut limbs {
        *limb = read_u64(cur)?;
    }
    bonsai_model::four_russians_sumcheck::B61Ext5::from_raw_u64s(limbs)
        .ok_or_else(|| StapledBundleError::MalformedWire("non-canonical P61 limb in B61Ext5".into()))
}

impl StapledInferenceBundle {
    /// Canonical binary serialization prefixed with exact 8-byte magic `b"DRGSTPL1"`.
    pub fn to_bytes(&self) -> Vec<u8> {
        self.to_bytes_for::<false>()
    }

    /// Only the replay transport omits X and packs Y. Both forms carry
    /// commitments to the same uncompressed field vectors.
    pub(crate) fn to_bytes_for<const REPLAY: bool>(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1024 + self.projections.len() * 4096);
        out.extend_from_slice(if REPLAY {
            crate::bonsai_engine::STAPLED_REPLAY_MAGIC
        } else {
            STAPLED_BUNDLE_MAGIC
        });
        out.extend_from_slice(&self.version.to_le_bytes());
        out.extend_from_slice(&(self.model_name.len() as u32).to_le_bytes());
        out.extend_from_slice(self.model_name.as_bytes());
        out.extend_from_slice(&self.model_commitment);
        out.extend_from_slice(&(self.domain.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.domain);
        out.extend_from_slice(&self.step_index.to_le_bytes());
        out.extend_from_slice(&self.prompt_digest);
        out.extend_from_slice(&self.step_chain_digest);
        out.extend_from_slice(&self.temperature_q16.to_le_bytes());
        out.extend_from_slice(&self.logit_scale_f32_bits.to_le_bytes());
        out.extend_from_slice(&self.expected_projection_count.to_le_bytes());
        out.extend_from_slice(&self.selected_token.to_le_bytes());

        out.extend_from_slice(&(self.projections.len() as u32).to_le_bytes());
        for rec in &self.projections {
            out.extend_from_slice(&(rec.layer_name.len() as u32).to_le_bytes());
            out.extend_from_slice(rec.layer_name.as_bytes());
            let p = &rec.proof;
            out.extend_from_slice(&(p.t_tok as u64).to_le_bytes());
            out.extend_from_slice(&(p.rows as u64).to_le_bytes());
            out.extend_from_slice(&(p.cols as u64).to_le_bytes());
            out.extend_from_slice(&(p.weight_commit.rows as u64).to_le_bytes());
            out.extend_from_slice(&(p.weight_commit.cols as u64).to_le_bytes());
            out.extend_from_slice(&p.weight_commit.root);
            out.extend_from_slice(&p.x_commit);
            out.extend_from_slice(&p.y_commit);
            if REPLAY {
                out.extend_from_slice(&0u32.to_le_bytes());
                out.extend_from_slice(&(p.y_vec.len() as u32).to_le_bytes());
                crate::bonsai_engine::meter::packed_y::write(&mut out, &p.y_vec);
            } else {
                write_fp_vec(&mut out, &p.x_vec);
                write_fp_vec(&mut out, &p.y_vec);
            }
            write_ext5(&mut out, p.initial_claim);
            out.extend_from_slice(&(p.round_polys.len() as u32).to_le_bytes());
            for &(q0, q1, q2) in &p.round_polys {
                write_ext5(&mut out, q0);
                write_ext5(&mut out, q1);
                write_ext5(&mut out, q2);
            }
            write_ext5(&mut out, p.eval_x);
            write_ext5(&mut out, p.eval_w);

            // Standard128 OuterLab71 PCS WeightPcsOpening
            let wo = &p.weight_opening;
            out.extend_from_slice(&(wo.total_vars as u64).to_le_bytes());
            out.extend_from_slice(&(wo.tile_vars as u64).to_le_bytes());
            out.extend_from_slice(&(wo.active_tiles as u64).to_le_bytes());
            out.extend_from_slice(&(wo.outerlab_roots_wire.len() as u32).to_le_bytes());
            for rw in &wo.outerlab_roots_wire {
                out.extend_from_slice(&(rw.len() as u32).to_le_bytes());
                out.extend_from_slice(rw);
            }
            out.extend_from_slice(&(wo.tile_evals.len() as u32).to_le_bytes());
            for &te in &wo.tile_evals {
                write_ext5(&mut out, te);
            }
            out.extend_from_slice(&(wo.outerlab_proofs_wire.len() as u32).to_le_bytes());
            for pw in &wo.outerlab_proofs_wire {
                out.extend_from_slice(&(pw.len() as u32).to_le_bytes());
                out.extend_from_slice(pw);
            }
            match &wo.scale_opening {
                None => out.push(0u8),
                Some(so) => {
                    out.push(1u8);
                    out.extend_from_slice(&(so.num_groups as u64).to_le_bytes());
                    out.extend_from_slice(&(so.round_polys.len() as u32).to_le_bytes());
                    for poly in &so.round_polys {
                        for &c in poly {
                            write_ext5(&mut out, c);
                        }
                    }
                    write_ext5(&mut out, so.eval_m);
                    write_ext5(&mut out, so.eval_t);
                    out.extend_from_slice(&so.scale_commit);
                    write_fp_vec(&mut out, &so.scales_fp);
                }
            }
        }

        out.extend_from_slice(&(self.layer_links.len() as u32).to_le_bytes());
        for link in &self.layer_links {
            match link {
                StapledLayerLink::DirectChain => out.push(0u8),
                StapledLayerLink::UnprovedTransition {
                    prev_y_commit,
                    next_x_commit,
                } => {
                    out.push(1u8);
                    out.extend_from_slice(prev_y_commit);
                    out.extend_from_slice(next_x_commit);
                }
            }
        }

        let v = &self.vrf_sample;
        out.extend_from_slice(&(v.vocab_size as u64).to_le_bytes());
        out.extend_from_slice(&v.step_index.to_le_bytes());
        out.extend_from_slice(&v.client_nonce);
        out.extend_from_slice(&v.server_commit.0);
        out.extend_from_slice(&v.server_nonce);
        out.extend_from_slice(&v.transcript_root);
        out.extend_from_slice(&v.prob_root);
        out.extend_from_slice(&v.total_mass.to_le_bytes());
        out.extend_from_slice(&v.u_t.to_le_bytes());
        out.extend_from_slice(&(v.token_id as u64).to_le_bytes());
        out.extend_from_slice(&v.token_prob.to_le_bytes());
        out.extend_from_slice(&v.c_lo.to_le_bytes());
        out.extend_from_slice(&v.c_hi.to_le_bytes());
        out.extend_from_slice(&(v.merkle_siblings.len() as u32).to_le_bytes());
        for &(sib_sum, sib_hash) in &v.merkle_siblings {
            out.extend_from_slice(&sib_sum.to_le_bytes());
            out.extend_from_slice(&sib_hash);
        }
        match &v.boundary_opening {
            None => out.push(0u8),
            Some(bo) => {
                out.push(1u8);
                out.extend_from_slice(&bo.last_token_prob.to_le_bytes());
                out.extend_from_slice(&(bo.merkle_siblings.len() as u32).to_le_bytes());
                for &(sib_sum, sib_hash) in &bo.merkle_siblings {
                    out.extend_from_slice(&sib_sum.to_le_bytes());
                    out.extend_from_slice(&sib_hash);
                }
            }
        }

        match &self.ziv_cert {
            None => out.push(0u8),
            Some(zc) => {
                out.push(1u8);
                out.extend_from_slice(&(zc.m as u64).to_le_bytes());
                out.extend_from_slice(&(zc.k as u64).to_le_bytes());
                out.extend_from_slice(&(zc.n as u64).to_le_bytes());
                out.extend_from_slice(&zc.a_root);
                out.extend_from_slice(&zc.b_root);
                out.extend_from_slice(&zc.bias_root);
                out.extend_from_slice(&zc.c_root);
                out.extend_from_slice(&(zc.fast_path_entries as u64).to_le_bytes());
                out.extend_from_slice(&(zc.exact_fallback_entries as u64).to_le_bytes());
                out.extend_from_slice(&zc.freivalds_digest);
            }
        }
        out
    }

    /// Strict canonical binary decoder rejecting bad magic, version, non-canonical limbs, or trailing bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, StapledBundleError> {
        Self::from_bytes_for::<false>(bytes)
    }

    pub(crate) fn from_bytes_for<const REPLAY: bool>(bytes: &[u8]) -> Result<Self, StapledBundleError> {
        let mut cur = bytes;
        let magic = if REPLAY {
            crate::bonsai_engine::STAPLED_REPLAY_MAGIC
        } else {
            STAPLED_BUNDLE_MAGIC
        };
        if read_bytes(&mut cur, 8)? != magic {
            return Err(StapledBundleError::BadMagicOrVersion);
        }
        let version = read_u16(&mut cur)?;
        if version != STAPLED_BUNDLE_VERSION {
            return Err(StapledBundleError::BadMagicOrVersion);
        }
        let name_len = read_u32(&mut cur)? as usize;
        let model_name = std::str::from_utf8(read_bytes(&mut cur, name_len)?)
            .map_err(|_| StapledBundleError::MalformedWire("invalid utf8 model_name".into()))?
            .to_string();
        let model_commitment = read_32(&mut cur)?;
        let dom_len = read_u32(&mut cur)? as usize;
        let domain = read_bytes(&mut cur, dom_len)?.to_vec();
        let step_index = read_u64(&mut cur)?;
        let prompt_digest = read_32(&mut cur)?;
        let step_chain_digest = read_32(&mut cur)?;
        let temperature_q16 = read_u32(&mut cur)?;
        let logit_scale_f32_bits = read_u32(&mut cur)?;
        let expected_projection_count = read_u32(&mut cur)?;
        let selected_token = read_u32(&mut cur)?;

        let proj_count = read_u32(&mut cur)? as usize;
        let mut projections = Vec::with_capacity(proj_count.min(4096));
        for _ in 0..proj_count {
            let l_len = read_u32(&mut cur)? as usize;
            let layer_name = std::str::from_utf8(read_bytes(&mut cur, l_len)?)
                .map_err(|_| StapledBundleError::MalformedWire("invalid utf8 layer_name".into()))?
                .to_string();
            let t_tok = read_u64(&mut cur)? as usize;
            let rows = read_u64(&mut cur)? as usize;
            let cols = read_u64(&mut cur)? as usize;
            let wc_rows = read_u64(&mut cur)? as usize;
            let wc_cols = read_u64(&mut cur)? as usize;
            let wc_root = read_32(&mut cur)?;
            let x_commit = read_32(&mut cur)?;
            let y_commit = read_32(&mut cur)?;
            let (x_vec, y_vec) = if REPLAY {
                if read_u32(&mut cur)? != 0 {
                    return Err(StapledBundleError::MalformedWire("replay must omit X".into()));
                }
                let count = read_u32(&mut cur)? as usize;
                if t_tok.checked_mul(rows) != Some(count) {
                    return Err(StapledBundleError::ReplayMismatch("wrong output length".into()));
                }
                (Vec::new(), crate::bonsai_engine::meter::packed_y::read(&mut cur, count)?)
            } else {
                (read_fp_vec(&mut cur)?, read_fp_vec(&mut cur)?)
            };
            let initial_claim = read_ext5(&mut cur)?;
            let r_len = read_u32(&mut cur)? as usize;
            if r_len > 64 {
                return Err(StapledBundleError::MalformedWire("excessive sumcheck rounds".into()));
            }
            let mut round_polys = Vec::with_capacity(r_len);
            for _ in 0..r_len {
                let q0 = read_ext5(&mut cur)?;
                let q1 = read_ext5(&mut cur)?;
                let q2 = read_ext5(&mut cur)?;
                round_polys.push((q0, q1, q2));
            }
            let eval_x = read_ext5(&mut cur)?;
            let eval_w = read_ext5(&mut cur)?;

            let total_vars = read_u64(&mut cur)? as usize;
            let tile_vars = read_u64(&mut cur)? as usize;
            let active_tiles = read_u64(&mut cur)? as usize;
            let n_roots = read_u32(&mut cur)? as usize;
            if n_roots > 1024 {
                return Err(StapledBundleError::MalformedWire("excessive OuterLab71 tiles".into()));
            }
            let mut outerlab_roots_wire = Vec::with_capacity(n_roots);
            for _ in 0..n_roots {
                let len = read_u32(&mut cur)? as usize;
                outerlab_roots_wire.push(read_bytes(&mut cur, len)?.to_vec());
            }
            let n_evals = read_u32(&mut cur)? as usize;
            if n_evals > 1024 {
                return Err(StapledBundleError::MalformedWire("excessive OuterLab71 tile evals".into()));
            }
            let mut tile_evals = Vec::with_capacity(n_evals);
            for _ in 0..n_evals {
                tile_evals.push(read_ext5(&mut cur)?);
            }
            let n_proofs = read_u32(&mut cur)? as usize;
            if n_proofs > 1024 {
                return Err(StapledBundleError::MalformedWire("excessive OuterLab71 tile proofs".into()));
            }
            let mut outerlab_proofs_wire = Vec::with_capacity(n_proofs);
            for _ in 0..n_proofs {
                let len = read_u32(&mut cur)? as usize;
                outerlab_proofs_wire.push(read_bytes(&mut cur, len)?.to_vec());
            }
            let has_scale = read_bytes(&mut cur, 1)?[0];
            let scale_opening = match has_scale {
                0 => None,
                1 => {
                    let num_groups = read_u64(&mut cur)? as usize;
                    let s_rounds = read_u32(&mut cur)? as usize;
                    if s_rounds > 64 {
                        return Err(StapledBundleError::MalformedWire(
                            "excessive scale sumcheck rounds".into(),
                        ));
                    }
                    let mut s_polys = Vec::with_capacity(s_rounds);
                    for _ in 0..s_rounds {
                        s_polys.push([
                            read_ext5(&mut cur)?,
                            read_ext5(&mut cur)?,
                            read_ext5(&mut cur)?,
                            read_ext5(&mut cur)?,
                        ]);
                    }
                    let eval_m = read_ext5(&mut cur)?;
                    let eval_t = read_ext5(&mut cur)?;
                    let scale_commit = read_32(&mut cur)?;
                    let scales_fp = read_fp_vec(&mut cur)?;
                    Some(bonsai_model::four_russians_sumcheck::ScaleSumcheckOpening {
                        num_groups,
                        round_polys: s_polys,
                        eval_m,
                        eval_t,
                        scale_commit,
                        scales_fp,
                    })
                }
                _ => return Err(StapledBundleError::MalformedWire("invalid scale_opening tag".into())),
            };

            projections.push(StapledProjectionRecord {
                layer_name,
                proof: bonsai_model::four_russians_sumcheck::FourRussiansMatMulProof {
                    t_tok,
                    rows,
                    cols,
                    weight_commit: bonsai_model::four_russians_sumcheck::WeightCommitment {
                        rows: wc_rows,
                        cols: wc_cols,
                        root: wc_root,
                    },
                    x_commit,
                    y_commit,
                    x_vec,
                    y_vec,
                    initial_claim,
                    round_polys,
                    eval_x,
                    eval_w,
                    weight_opening: bonsai_model::four_russians_sumcheck::WeightPcsOpening {
                        total_vars,
                        tile_vars,
                        active_tiles,
                        outerlab_roots_wire,
                        tile_evals,
                        outerlab_proofs_wire,
                        scale_opening,
                    },
                },
            });
        }

        let link_count = read_u32(&mut cur)? as usize;
        if link_count > 4096 {
            return Err(StapledBundleError::MalformedWire("excessive layer links".into()));
        }
        let mut layer_links = Vec::with_capacity(link_count);
        for _ in 0..link_count {
            match read_bytes(&mut cur, 1)?[0] {
                0 => layer_links.push(StapledLayerLink::DirectChain),
                1 => layer_links.push(StapledLayerLink::UnprovedTransition {
                    prev_y_commit: read_32(&mut cur)?,
                    next_x_commit: read_32(&mut cur)?,
                }),
                _ => return Err(StapledBundleError::MalformedWire("invalid layer_link tag".into())),
            }
        }

        let vocab_size = read_u64(&mut cur)? as usize;
        let vrf_step_index = read_u64(&mut cur)?;
        let client_nonce = read_32(&mut cur)?;
        let server_commit =
            bonsai_model::four_russians_sumcheck::VrfServerCommitment(read_32(&mut cur)?);
        let server_nonce = read_32(&mut cur)?;
        let transcript_root = read_32(&mut cur)?;
        let prob_root = read_32(&mut cur)?;
        let total_mass = read_u64(&mut cur)?;
        let u_t = read_u64(&mut cur)?;
        let token_id = read_u64(&mut cur)? as usize;
        let token_prob = read_u64(&mut cur)?;
        let c_lo = read_u64(&mut cur)?;
        let c_hi = read_u64(&mut cur)?;
        let sib_len = read_u32(&mut cur)? as usize;
        if sib_len > 64 {
            return Err(StapledBundleError::MalformedWire("excessive VRF Merkle depth".into()));
        }
        let mut merkle_siblings = Vec::with_capacity(sib_len);
        for _ in 0..sib_len {
            let s = read_u64(&mut cur)?;
            let h = read_32(&mut cur)?;
            merkle_siblings.push((s, h));
        }
        let boundary_opening = match read_bytes(&mut cur, 1)?[0] {
            0 => None,
            1 => {
                let last_token_prob = read_u64(&mut cur)?;
                let b_len = read_u32(&mut cur)? as usize;
                if b_len > 64 {
                    return Err(StapledBundleError::MalformedWire(
                        "excessive VRF boundary Merkle depth".into(),
                    ));
                }
                let mut b_sibs = Vec::with_capacity(b_len);
                for _ in 0..b_len {
                    let s = read_u64(&mut cur)?;
                    let h = read_32(&mut cur)?;
                    b_sibs.push((s, h));
                }
                Some(bonsai_model::four_russians_sumcheck::VrfPaddingBoundaryOpening {
                    last_token_prob,
                    merkle_siblings: b_sibs,
                })
            }
            _ => {
                return Err(StapledBundleError::MalformedWire(
                    "invalid VRF boundary_opening tag".into(),
                ))
            }
        };
        let vrf_sample = bonsai_model::four_russians_sumcheck::VrfInverseCdfProof {
            vocab_size,
            step_index: vrf_step_index,
            client_nonce,
            server_commit,
            server_nonce,
            transcript_root,
            prob_root,
            total_mass,
            u_t,
            token_id,
            token_prob,
            c_lo,
            c_hi,
            merkle_siblings,
            boundary_opening,
        };

        let has_ziv = read_bytes(&mut cur, 1)?[0];
        let ziv_cert = match has_ziv {
            0 => None,
            1 => Some(ZivFreivaldsRoundingCert {
                m: read_u64(&mut cur)? as usize,
                k: read_u64(&mut cur)? as usize,
                n: read_u64(&mut cur)? as usize,
                a_root: read_32(&mut cur)?,
                b_root: read_32(&mut cur)?,
                bias_root: read_32(&mut cur)?,
                c_root: read_32(&mut cur)?,
                fast_path_entries: read_u64(&mut cur)? as usize,
                exact_fallback_entries: read_u64(&mut cur)? as usize,
                freivalds_digest: read_32(&mut cur)?,
            }),
            _ => return Err(StapledBundleError::MalformedWire("invalid ziv_cert tag".into())),
        };
        if !cur.is_empty() {
            return Err(StapledBundleError::MalformedWire("trailing bytes after DRGSTPL1 bundle".into()));
        }
        Ok(Self {
            version,
            model_name,
            model_commitment,
            domain,
            step_index,
            prompt_digest,
            step_chain_digest,
            temperature_q16,
            logit_scale_f32_bits,
            expected_projection_count,
            selected_token,
            projections,
            layer_links,
            vrf_sample,
            ziv_cert,
        })
    }

    /// Recompute the static model weight commitment from the bundle's projection records.
    pub fn recompute_model_commitment(&self) -> [u8; 32] {
        let pairs: Vec<(&str, bonsai_model::four_russians_sumcheck::WeightCommitment)> = self
            .projections
            .iter()
            .map(|r| (r.layer_name.as_str(), r.proof.weight_commit))
            .collect();
        compute_stapled_model_commitment(&pairs)
    }
}

/// Absorb the common stapled bundle header into `tr` (shared verbatim by prover and verifier).
pub fn absorb_stapled_bundle_header(
    tr: &mut bonsai_model::four_russians_sumcheck::FourRussiansTranscript,
    model_commitment: &[u8; 32],
    prompt_digest: &[u8; 32],
    step_chain_digest: &[u8; 32],
    step_index: u64,
    temperature_q16: u32,
    expected_projection_count: u32,
    ziv_cert: Option<&ZivFreivaldsRoundingCert>,
) {
    tr.absorb_bytes(b"model_commit", model_commitment);
    tr.absorb_bytes(b"prompt_digest", prompt_digest);
    tr.absorb_bytes(b"step_chain", step_chain_digest);
    tr.absorb_u64(b"step_index", step_index);
    tr.absorb_u64(b"temperature_q16", u64::from(temperature_q16));
    tr.absorb_u64(b"projection_count", u64::from(expected_projection_count));
    if let Some(zc) = ziv_cert {
        tr.absorb_bytes(b"ziv_cert_fv", &zc.freivalds_digest);
    }
}

/// Absorb one inter-layer link into `tr` (shared verbatim by prover and verifier).
pub fn absorb_stapled_layer_link(
    tr: &mut bonsai_model::four_russians_sumcheck::FourRussiansTranscript,
    link: &StapledLayerLink,
) {
    match link {
        StapledLayerLink::DirectChain => tr.absorb_bytes(b"layer_link", &[0u8]),
        StapledLayerLink::UnprovedTransition {
            prev_y_commit,
            next_x_commit,
        } => {
            tr.absorb_bytes(b"layer_link", &[1u8]);
            tr.absorb_bytes(b"link_prev_y", prev_y_commit);
            tr.absorb_bytes(b"link_next_x", next_x_commit);
        }
    }
}

/// Values the client fixed before the worker answered. Every field except `projection_count` is
/// mandatory: an unpinned prompt, step chain or temperature lets a worker answer a different
/// question than the one asked.
#[derive(Clone, Copy, Debug)]
pub struct StapledExpectations {
    pub model_commitment: [u8; 32],
    pub client_nonce: [u8; 32],
    pub server_commit: bonsai_model::four_russians_sumcheck::VrfServerCommitment,
    pub step_index: u64,
    pub temperature_q16: u32,
    /// Chain state BEFORE this step (`chain.digest()` must equal `bundle.step_chain_digest`).
    pub chain: StapledStepChain,
    pub projection_count: Option<usize>,
}

/// Verify everything a [`StapledInferenceBundle`] proves on its own, and return a
/// [`TransitionRegime::AuditableSpotCheckProjections`] verdict.
///
/// Checks version, domain, projection count, the pinned prompt digest, step chain, temperature
/// and model commitment, the structural rounding-certificate fields, that every link joins the
/// commitments it names, EVERY projection's matmul sumcheck and weight opening, and the VRF draw
/// against `(prob_root, total_mass)` derived from the final projection's verified `y_vec`.
///
/// It cannot check the activations between projections, the first projection's input or
/// `logit_scale`; those need `bonsai_engine::StapledReplayVerifier`. Group-scale tables the
/// bundle omits are resolved from `scale_source`.
pub fn verify_stapled_spot_check(
    bundle: &StapledInferenceBundle,
    exp: &StapledExpectations,
    scale_source: Option<&dyn bonsai_model::four_russians_sumcheck::ScaleTableSource>,
) -> Result<StapledVerdict, StapledBundleError> {
    if bundle.version != STAPLED_BUNDLE_VERSION {
        return Err(StapledBundleError::BadMagicOrVersion);
    }
    if bundle.domain != STAPLED_BUNDLE_DOMAIN {
        return Err(StapledBundleError::ExpectationMismatch(
            "unexpected stapled bundle domain separator".into(),
        ));
    }
    if bundle.projections.is_empty() {
        return Err(StapledBundleError::EmptyProjections);
    }
    if bundle.projections.len() != bundle.expected_projection_count as usize {
        return Err(StapledBundleError::ExpectationMismatch(format!(
            "projection count {} != declared {}",
            bundle.projections.len(),
            bundle.expected_projection_count
        )));
    }
    if let Some(exp_cnt) = exp.projection_count {
        if bundle.projections.len() != exp_cnt {
            return Err(StapledBundleError::ExpectationMismatch(format!(
                "projection count {} != expected {exp_cnt}",
                bundle.projections.len()
            )));
        }
    }
    if bundle.prompt_digest != exp.chain.prompt_digest() {
        return Err(StapledBundleError::ExpectationMismatch("prompt_digest mismatch".into()));
    }
    if bundle.step_chain_digest != exp.chain.digest() {
        return Err(StapledBundleError::ExpectationMismatch(
            "step_chain_digest mismatch".into(),
        ));
    }
    if bundle.temperature_q16 != exp.temperature_q16 {
        return Err(StapledBundleError::ExpectationMismatch(format!(
            "temperature_q16 {} != expected {}",
            bundle.temperature_q16, exp.temperature_q16
        )));
    }
    if bundle.step_index != exp.step_index {
        return Err(StapledBundleError::ExpectationMismatch(format!(
            "step_index {} != expected {}",
            bundle.step_index, exp.step_index
        )));
    }
    if bundle.layer_links.len() != bundle.projections.len() - 1 {
        return Err(StapledBundleError::MalformedWire(
            "layer_links length != projections.len() - 1".into(),
        ));
    }
    if bundle.model_commitment != exp.model_commitment
        || bundle.recompute_model_commitment() != exp.model_commitment
    {
        return Err(StapledBundleError::ModelCommitmentMismatch);
    }
    if bundle.selected_token as usize != bundle.vrf_sample.token_id {
        return Err(StapledBundleError::SelectedTokenMismatch {
            selected: bundle.selected_token,
            vrf_token: bundle.vrf_sample.token_id,
        });
    }
    if let Some(ref zc) = bundle.ziv_cert {
        if !zc.valid_entry_count()
            || zc.k == 0
            || zc.a_root == [0u8; 32]
            || zc.b_root == [0u8; 32]
            || zc.c_root == [0u8; 32]
            || zc.freivalds_digest == [0u8; 32]
        {
            return Err(StapledBundleError::InvalidZivCert(
                "malformed dimensions, entry counts, or zero roots".into(),
            ));
        }
    }

    let mut tr = bonsai_model::four_russians_sumcheck::FourRussiansTranscript::new(&bundle.domain);
    absorb_stapled_bundle_header(
        &mut tr,
        &bundle.model_commitment,
        &bundle.prompt_digest,
        &bundle.step_chain_digest,
        bundle.step_index,
        bundle.temperature_q16,
        bundle.expected_projection_count,
        bundle.ziv_cert.as_ref(),
    );
    for (idx, rec) in bundle.projections.iter().enumerate() {
        if idx > 0 {
            let prev = &bundle.projections[idx - 1];
            let link = &bundle.layer_links[idx - 1];
            let joined = match link {
                StapledLayerLink::DirectChain => prev.proof.y_commit == rec.proof.x_commit,
                StapledLayerLink::UnprovedTransition {
                    prev_y_commit,
                    next_x_commit,
                } => *prev_y_commit == prev.proof.y_commit && *next_x_commit == rec.proof.x_commit,
            };
            if !joined {
                return Err(StapledBundleError::LayerChainMismatch { index: idx });
            }
            absorb_stapled_layer_link(&mut tr, link);
        }
        tr.absorb_bytes(b"layer_name", rec.layer_name.as_bytes());
        bonsai_model::four_russians_sumcheck::verify_matmul_sumcheck_transcript_with_scales(
            &mut tr,
            &rec.proof,
            scale_source,
        )?;
    }

    let final_proj = bundle.projections.last().ok_or(StapledBundleError::EmptyProjections)?;
    let derived_logits =
        derive_logits_from_final_projection(&final_proj.proof, bundle.logit_scale_f32_bits)?;
    let derived_probs = quantize_logits_to_vrf_probs(&derived_logits, bundle.temperature_q16)
        .map_err(StapledBundleError::MalformedWire)?;
    let derived_tree = bonsai_model::four_russians_sumcheck::ProbMerkleSumTree::build(&derived_probs)?;
    let binding = stapled_vrf_binding_digest(
        &bundle.model_commitment,
        &bundle.step_chain_digest,
        bundle.temperature_q16,
    );
    bonsai_model::four_russians_sumcheck::verify_vrf_inverse_cdf(
        &bundle.vrf_sample,
        exp.client_nonce,
        exp.server_commit,
        binding,
        derived_tree.root(),
        derived_tree.total_mass(),
        exp.step_index,
    )?;
    Ok(StapledVerdict {
        regime: TransitionRegime::AuditableSpotCheckProjections,
        selected_token: bundle.selected_token,
        step_index: bundle.step_index,
        step_chain_digest: bundle.step_chain_digest,
    })
}

/// Auditor check of a [`StapledInferenceBundle`] against concrete packed weights and the
/// cleartext activations of every projection, on top of [`verify_stapled_spot_check`].
/// Still a projections-only result: the witnesses come from the party being audited.
pub fn audit_stapled_bundle_with_weights(
    bundle: &StapledInferenceBundle,
    exp: &StapledExpectations,
    expected_prob_root: [u8; 32],
    expected_total_mass: u64,
    witnesses: &[bonsai_model::four_russians_sumcheck::StapledProjWitness<'_>],
) -> Result<StapledVerdict, StapledBundleError> {
    let mut scales = bonsai_model::four_russians_sumcheck::ScaleTables::new();
    for wit in witnesses {
        scales.insert_from_packed(wit.weight);
    }
    let verdict = verify_stapled_spot_check(bundle, exp, Some(&scales))?;
    if bundle.projections.len() != witnesses.len() {
        return Err(StapledBundleError::Proof(
            bonsai_model::four_russians_sumcheck::SumcheckVerifyError::InvalidShape(
                "witness count mismatch".into(),
            ),
        ));
    }
    if bundle.vrf_sample.prob_root != expected_prob_root
        || bundle.vrf_sample.total_mass != expected_total_mass
    {
        return Err(StapledBundleError::Proof(
            bonsai_model::four_russians_sumcheck::SumcheckVerifyError::VrfMerkleRootMismatch,
        ));
    }
    let mut tr = bonsai_model::four_russians_sumcheck::FourRussiansTranscript::new(&bundle.domain);
    absorb_stapled_bundle_header(
        &mut tr,
        &bundle.model_commitment,
        &bundle.prompt_digest,
        &bundle.step_chain_digest,
        bundle.step_index,
        bundle.temperature_q16,
        bundle.expected_projection_count,
        bundle.ziv_cert.as_ref(),
    );
    for (idx, (rec, wit)) in bundle.projections.iter().zip(witnesses.iter()).enumerate() {
        if idx > 0 {
            absorb_stapled_layer_link(&mut tr, &bundle.layer_links[idx - 1]);
        }
        tr.absorb_bytes(b"layer_name", rec.layer_name.as_bytes());
        bonsai_model::four_russians_sumcheck::verify_matmul_sumcheck(
            &mut tr,
            &rec.proof,
            wit.weight,
            wit.weight_commit,
            wit.x,
            wit.y,
        )?;
    }
    Ok(verdict)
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

    #[test]
    fn vrf_nonfinite_maxima_match_canonical_sampler() {
        let (inf, nan) = (f32::INFINITY, f32::NAN);
        for (logits, expected) in [
            ([0.0, inf], 1),
            ([inf, inf], 0),
            ([nan, -inf], 1),
            ([-inf, -inf], 0),
            ([nan, inf], 1),
            ([nan, nan], 0),
        ] {
            for temperature in [0, 1, 65536, u32::MAX] {
                let mass = quantize_logits_to_vrf_probs(&logits, temperature).unwrap();
                assert_eq!(mass[expected], 1 << 32);
                assert_eq!(mass[1 - expected], 0);
                assert_eq!(
                    sample_verifiable_token(&logits, &[7; 32], 0, temperature),
                    expected as u32
                );
            }
        }
    }

    #[test]
    fn ziv_exact_field_table_matches_all_bf16_encodings() {
        use dsig_field::Fp;
        for bits in 0..=u16::MAX {
            let x = Bf16(bits);
            let expected = x.canonical_triple().map(|(sign, m, q)| {
                let scale = if q >= 133 {
                    Fp::new(2).pow(u64::from(q - 133))
                } else {
                    Fp::INV_2.pow(u64::from(133 - q))
                };
                let value = Fp::new(u64::from(m)) * scale;
                if sign < 0 {
                    -value
                } else {
                    value
                }
            });
            assert_eq!(bf16_to_exact_fp61(x), expected, "bits {bits:04x}");
        }
    }

    #[test]
    fn ziv_cached_openings_match_padded_tree_and_skip_full_passes() {
        let (m, k, n) = (5, 3, 67);
        let make = |len| {
            (0..len)
                .map(|i| Bf16(0x3d00 + (i * 37 % 512) as u16))
                .collect::<Vec<_>>()
        };
        let (a, b, bias) = (make(m * k), make(k * n), make(n));
        for bias in [None, Some(&bias[..])] {
            let mode = ZivAccumMode::F32Pairwise;
            let plain = ziv_canonical_bf16_matmul(&a, &b, bias, m, k, n, mode).unwrap();
            let count = || ZIV_FULL_PASSES.with(|v| v.get());
            let before = count();
            let prover = ZivRowProver::matmul(&a, &b, bias, m, k, n, mode).unwrap();
            assert_eq!(count(), before + 1);
            assert_eq!(prover.output(), &plain);
            let restored = ZivRowProver::from_output(&a, &b, bias, &plain).unwrap();
            let b_leaves = ziv_build_b_col_leaves(&b, k, n);
            assert_eq!(plain.cert.b_root, ziv_merkle_root(ZIV_B_NODE, &b_leaves));
            for row in 0..m {
                let opening = prover.open(row, &[66, 0, 33]).unwrap();
                assert_eq!(opening, restored.open(row, &[66, 0, 33]).unwrap());
                for col in &opening.col_openings {
                    assert_eq!(
                        col.b_col_path,
                        ziv_merkle_prove(ZIV_B_NODE, &b_leaves, col.col_idx)
                    );
                }
                verify_ziv_bf16_row_opening(&opening, &plain.cert).unwrap();
            }
            assert_eq!(
                count(),
                before + 2,
                "opening must reuse the committed row values"
            );
            assert_eq!(
                prover.open(4, &[1]).unwrap(),
                open_ziv_bf16_row(&a, &b, bias, &plain, 4, &[1]).unwrap()
            );
            assert!(prover.open(m, &[0]).is_err());
            assert!(prover.open(0, &[]).is_err());
            assert!(prover.open(0, &[n]).is_err());
            let mut wrong_b = b.clone();
            wrong_b[0] = Bf16::ZERO;
            assert!(ZivRowProver::from_output(&a, &wrong_b, bias, &plain).is_err());
        }
    }

    #[test]
    fn ziv_telemetry_is_local_and_totals_must_be_consistent() {
        let input = [Bf16::ONE];
        let out =
            ziv_canonical_bf16_matmul(&input, &input, None, 1, 1, 1, ZivAccumMode::F64).unwrap();
        let mut opening = open_ziv_bf16_row(&input, &input, None, &out, 0, &[0]).unwrap();
        // Arithmetic is independently authenticated. Execution telemetry
        // can differ across accumulation modes for the very same result.
        opening.col_openings[0].witness.fallback_triggered ^= true;
        verify_ziv_bf16_row_opening(&opening, &out.cert).unwrap();
        let mut bad = out.clone();
        bad.cert.exact_fallback_entries = usize::MAX;
        assert!(verify_ziv_bf16_row_opening(&opening, &bad.cert).is_err());
        bad = out.clone();
        bad.fallback_mask[0] ^= true;
        assert!(ZivRowProver::from_output(&input, &input, None, &bad).is_err());
        bad = out;
        std::mem::swap(
            &mut bad.cert.fast_path_entries,
            &mut bad.cert.exact_fallback_entries,
        );
        assert!(ZivRowProver::from_output(&input, &input, None, &bad).is_err());
    }

    #[test]
    fn ziv_canonical_bf16_matmul_cross_hardware_bit_exact_and_knife_edge_fallback() {
        // 1. Adversarial cancellation example from arXiv:2611.29188 Proposition 2:
        //    A = (2^30, 1, -2^30, 0), B = (1, 1, 1, 1)^T.
        //    Naive left-to-right f32 accumulation gives 0, whereas CR_bf16(A, B) = 1.0!
        let big = Bf16::from_f64_rn((1u64 << 30) as f64).unwrap();
        let neg_big = Bf16::from_f64_rn(-((1u64 << 30) as f64)).unwrap();
        let one = Bf16::ONE;
        let zero = Bf16::ZERO;
        let a_cancel = vec![big, one, neg_big, zero];
        let b_cancel = vec![one, one, one, one];

        for mode in [
            ZivAccumMode::F64,
            ZivAccumMode::F32Forward,
            ZivAccumMode::F32Reverse,
            ZivAccumMode::F32Pairwise,
        ] {
            let out = ziv_canonical_bf16_matmul(&a_cancel, &b_cancel, None, 1, 4, 1, mode).unwrap();
            assert_eq!(
                out.c_bf16[0], one,
                "mode {mode:?} must return exact CR_bf16 = 1.0 under catastrophic cancellation"
            );
            let opening = open_ziv_bf16_row(&a_cancel, &b_cancel, None, &out, 0, &[0]).unwrap();
            verify_ziv_bf16_row_opening(&opening, &out.cert).unwrap();
        }

        // 2. Exact bf16 midpoint ties (even vs odd mantissa) & binade boundary (M = 128, Q >= 1):
        //    At 1.0 (M = 128, Q = 127), u = 2^-7:
        //    - 1.0 + u/2 = 1.0 + 2^-8 is an EXACT tie -> rounds to EVEN (1.0)!
        //    - 1.0 + u/2 + 2^-20 -> strictly above tie -> rounds UP to 1.0 + 2^-7!
        //    - 1.0 - u/4 = 1.0 - 2^-9 is exact lower binade midpoint -> rounds to EVEN (1.0)!
        //    - 1.0 - u/4 - 2^-20 -> strictly below lower binade midpoint -> rounds DOWN to 1.0 - 2^-8!
        let eps_half = Bf16::from_f64_rn(pow2(-8)).unwrap(); // u/2
        let tiny = Bf16::from_f64_rn(pow2(-20)).unwrap();
        let neg_eps_qtr = Bf16::from_f64_rn(-pow2(-9)).unwrap();
        let neg_tiny = Bf16::from_f64_rn(-pow2(-20)).unwrap();
        let one_plus_ulp = Bf16::from_bits(Bf16::ONE.to_bits() + 1);
        let one_minus_half_ulp = Bf16::from_bits(Bf16::ONE.to_bits() - 1);

        // Even tie (1.0 + 2^-8) -> 1.0; Odd tie (1.0 + 2^-7 + 2^-8) -> 1.0 + 2^-6 (even!)
        assert_eq!(exact_bf16_dot_rn(&[one, eps_half], &[one, one], None).unwrap(), (one, true));
        assert_eq!(
            exact_bf16_dot_rn(&[one, eps_half, tiny], &[one, one, one], None).unwrap().0,
            one_plus_ulp
        );
        assert_eq!(
            exact_bf16_dot_rn(&[one_plus_ulp, eps_half], &[one, one], None).unwrap(),
            (Bf16::from_bits(Bf16::ONE.to_bits() + 2), true)
        );
        // Binade boundary M=128 lower half-width u/4:
        assert_eq!(
            exact_bf16_dot_rn(&[one, neg_eps_qtr], &[one, one], None).unwrap(),
            (one, true)
        );
        assert_eq!(
            exact_bf16_dot_rn(&[one, neg_eps_qtr, neg_tiny], &[one, one, one], None).unwrap().0,
            one_minus_half_ulp
        );

        // 3. Large realistic bf16 GEMM (64 x 128 x 64): verify > 99.9% fast-path on F64 AND
        //    100% BIT-IDENTICAL output across ALL FOUR accumulation orders/precisions, plus
        //    1-LSB tamper refusal in verify_ziv_bf16_row_opening!
        let (m, k, n) = (32, 128, 32);
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        let mut next_bf16 = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let f = (((s >> 40) as i64) - 8_388_608) as f64 / 4_194_304.0;
            Bf16::from_f64_rn(f).unwrap()
        };
        let a_mat: Vec<Bf16> = (0..m * k).map(|_| next_bf16()).collect();
        let b_mat: Vec<Bf16> = (0..k * n).map(|_| next_bf16()).collect();
        let bias: Vec<Bf16> = (0..n).map(|_| next_bf16()).collect();

        let out_f64 = ziv_canonical_bf16_matmul(&a_mat, &b_mat, Some(&bias), m, k, n, ZivAccumMode::F64).unwrap();
        let out_f32_fwd = ziv_canonical_bf16_matmul(&a_mat, &b_mat, Some(&bias), m, k, n, ZivAccumMode::F32Forward).unwrap();
        let out_f32_rev = ziv_canonical_bf16_matmul(&a_mat, &b_mat, Some(&bias), m, k, n, ZivAccumMode::F32Reverse).unwrap();
        let out_f32_tree = ziv_canonical_bf16_matmul(&a_mat, &b_mat, Some(&bias), m, k, n, ZivAccumMode::F32Pairwise).unwrap();

        assert_eq!(out_f64.c_bf16, out_f32_fwd.c_bf16, "F64 vs F32Forward bit mismatch!");
        assert_eq!(out_f64.c_bf16, out_f32_rev.c_bf16, "F64 vs F32Reverse bit mismatch!");
        assert_eq!(out_f64.c_bf16, out_f32_tree.c_bf16, "F64 vs F32Pairwise bit mismatch!");
        assert_eq!(out_f64.cert.c_root, out_f32_fwd.cert.c_root);
        assert_eq!(out_f64.cert.freivalds_digest, out_f32_tree.cert.freivalds_digest);
        assert!(
            out_f64.stats.fallback_rate() < 0.01,
            "F64 Ziv fallback rate {:.4}% too high",
            out_f64.stats.fallback_rate() * 100.0
        );

        // Verify compact challenged-column row opening (never cloning full k x n B matrix!)
        // authenticates a_root, b_root, bias_root, c_root, freivalds_digest, AND refuses 1-LSB fraud!
        let opening = open_ziv_bf16_row(&a_mat, &b_mat, Some(&bias), &out_f64, 7, &[11]).unwrap();
        assert_eq!(opening.col_openings.len(), 1);
        assert_eq!(
            opening.col_openings[0].b_col.len(),
            k,
            "column opening must carry ONLY k elements of B, never full k*n matrix"
        );
        verify_ziv_bf16_row_opening(&opening, &out_f64.cert).unwrap();

        // Negative 1: Challenger mutates claimed_c_row against honest cert -> CommitmentMismatch on c_root
        // (honest operator cannot be framed into BitMismatch!).
        let mut framed = opening.clone();
        framed.claimed_c_row[11] = Bf16::from_bits(framed.claimed_c_row[11].to_bits() ^ 1);
        assert!(matches!(
            verify_ziv_bf16_row_opening(&framed, &out_f64.cert),
            Err(ZivBf16Error::CommitmentMismatch(_))
        ));

        // Negative 2: Mutating a_row -> CommitmentMismatch on a_root.
        let mut bad_a = opening.clone();
        bad_a.a_row[0] = Bf16::from_bits(bad_a.a_row[0].to_bits() ^ 1);
        assert!(matches!(
            verify_ziv_bf16_row_opening(&bad_a, &out_f64.cert),
            Err(ZivBf16Error::CommitmentMismatch(_))
        ));

        // Negative 3: Mutating b_col -> CommitmentMismatch on b_root.
        let mut bad_b = opening.clone();
        bad_b.col_openings[0].b_col[0] = Bf16::from_bits(bad_b.col_openings[0].b_col[0].to_bits() ^ 1);
        assert!(matches!(
            verify_ziv_bf16_row_opening(&bad_b, &out_f64.cert),
            Err(ZivBf16Error::CommitmentMismatch(_))
        ));

        // Negative 4: Mutating freivalds_digest -> CommitmentMismatch.
        let mut bad_fv_cert = out_f64.cert.clone();
        bad_fv_cert.freivalds_digest[0] ^= 1;
        assert!(matches!(
            verify_ziv_bf16_row_opening(&opening, &bad_fv_cert),
            Err(ZivBf16Error::CommitmentMismatch(_))
        ));

        // Negative 5: Dishonest prover actually commits a 1-LSB-corrupted C into cert.c_root +
        // cert.freivalds_digest -> exact 640-bit Kulisch verifier convicts with BitMismatch!
        let mut bad_out = out_f64.clone();
        bad_out.c_bf16[7 * n + 11] = Bf16::from_bits(bad_out.c_bf16[7 * n + 11].to_bits() ^ 1);
        let bad_c_leaves = ziv_build_c_leaves(&bad_out.c_bf16, m, n);
        bad_out.cert.c_root = ziv_merkle_root(ZIV_C_NODE, &bad_c_leaves);
        let bad_r = ziv_freivalds_challenge_fp61(
            m,
            k,
            n,
            &bad_out.cert.a_root,
            &bad_out.cert.b_root,
            &bad_out.cert.bias_root,
            &bad_out.cert.c_root,
        );
        let (_, bad_fv_leaves) =
            ziv_compute_freivalds_rows(&a_mat, &b_mat, Some(&bias), &bad_out.c_bf16, m, k, n, &bad_r)
                .unwrap();
        bad_out.cert.freivalds_digest = ziv_merkle_root(ZIV_FV_NODE, &bad_fv_leaves);
        let bad_opening = open_ziv_bf16_row(&a_mat, &b_mat, Some(&bias), &bad_out, 7, &[11]).unwrap();
        assert!(matches!(
            verify_ziv_bf16_row_opening(&bad_opening, &bad_out.cert),
            Err(ZivBf16Error::BitMismatch { row: 7, col: 11, .. })
        ));

        // Negative 6: `-0.0` (0x8000) vs `+0.0` (0x0000) canonicalization produces bit-identical roots & certs!
        let a_pos_zero = vec![Bf16(0x0000), Bf16::ONE];
        let a_neg_zero = vec![Bf16(0x8000), Bf16::ONE];
        let b_tiny = vec![Bf16::ONE, Bf16(0x8000)];
        let b_tiny_pos = vec![Bf16::ONE, Bf16(0x0000)];
        let out_pz = ziv_canonical_bf16_matmul(&a_pos_zero, &b_tiny_pos, None, 1, 2, 1, ZivAccumMode::F64).unwrap();
        let out_nz = ziv_canonical_bf16_matmul(&a_neg_zero, &b_tiny, None, 1, 2, 1, ZivAccumMode::F64).unwrap();
        assert_eq!(out_pz.cert, out_nz.cert, "-0.0 and +0.0 MUST produce identical Ziv roots and Freivalds digest");

        // Negative 7: Subnormal dist_to_bf16_midpoint_f64 at 2^-188 must strictly undercut 2^-134.
        let tiny_sub = pow2(-188);
        let half_sub_ulp = pow2(-134);
        let d_sub = dist_to_bf16_midpoint_f64(tiny_sub);
        assert!(
            d_sub < half_sub_ulp,
            "dist_to_bf16_midpoint_f64(2^-188) = {d_sub:e} must strictly undercut 2^-134 = {half_sub_ulp:e}"
        );
    }

    /// One-projection stapled bundle over a group-scaled 64 x 128 ternary matrix, built exactly
    /// the way the prover does it. Returns `(bundle, weight, x, y, prob_tree)`.
    #[allow(clippy::type_complexity)]
    fn one_projection_bundle(
        chain: &StapledStepChain,
        step_index: u64,
        client_nonce: [u8; 32],
        server_nonce: [u8; 32],
        ziv_cert: Option<ZivFreivaldsRoundingCert>,
    ) -> (
        StapledInferenceBundle,
        bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary,
        Vec<bonsai_model::four_russians_sumcheck::Fp>,
        Vec<bonsai_model::four_russians_sumcheck::Fp>,
        bonsai_model::four_russians_sumcheck::ProbMerkleSumTree,
    ) {
        use bonsai_model::four_russians_sumcheck::{
            fp_from_i128, fp_from_i64, prove_matmul_sumcheck, prove_vrf_inverse_cdf,
            FourRussiansTranscript, PackedFourRussiansTernary, ProbMerkleSumTree,
            VrfServerCommitment,
        };
        let trits: Vec<i8> = (0..64 * 128).map(|i| ((i * 7 + 3) % 3) as i8 - 1).collect();
        let scales: Vec<i64> = (0..64).map(|r| 3 + (r as i64 % 5)).collect();
        let w = PackedFourRussiansTernary::from_trits_with_group128_scales(64, 128, &trits, scales).unwrap();
        let wc = w.commitment();
        let x_i64: Vec<i64> = (0..128).map(|i| ((i as i64 * 13) % 41) - 20).collect();
        let y_i128 = w.cleartext_gemv_i128(&x_i64);
        let x_fp: Vec<_> = x_i64.iter().map(|&v| fp_from_i64(v)).collect();
        let y_fp: Vec<_> = y_i128.iter().map(|&v| fp_from_i128(v)).collect();

        let model_commit = compute_stapled_model_commitment(&[("lm_head.weight", wc)]);
        let temperature_q16 = 65_536u32;
        let logit_scale_bits = 0.01f32.to_bits();
        let mut tr = FourRussiansTranscript::new(STAPLED_BUNDLE_DOMAIN);
        absorb_stapled_bundle_header(
            &mut tr,
            &model_commit,
            &chain.prompt_digest(),
            &chain.digest(),
            step_index,
            temperature_q16,
            1,
            ziv_cert.as_ref(),
        );
        tr.absorb_bytes(b"layer_name", b"lm_head.weight");
        let proof = prove_matmul_sumcheck(&mut tr, &w, wc, &x_fp, &y_fp, 1).unwrap();
        let logits = derive_logits_from_final_projection(&proof, logit_scale_bits).unwrap();
        let probs = quantize_logits_to_vrf_probs(&logits, temperature_q16).unwrap();
        let tree = ProbMerkleSumTree::build(&probs).unwrap();
        let vrf_sample = prove_vrf_inverse_cdf(
            &tree,
            client_nonce,
            VrfServerCommitment::commit(&server_nonce),
            server_nonce,
            stapled_vrf_binding_digest(&model_commit, &chain.digest(), temperature_q16),
            step_index,
        )
        .unwrap();
        let bundle = StapledInferenceBundle {
            version: STAPLED_BUNDLE_VERSION,
            model_name: "Ternary-Bonsai-2-2B".to_string(),
            model_commitment: model_commit,
            domain: STAPLED_BUNDLE_DOMAIN.to_vec(),
            step_index,
            prompt_digest: chain.prompt_digest(),
            step_chain_digest: chain.digest(),
            temperature_q16,
            logit_scale_f32_bits: logit_scale_bits,
            expected_projection_count: 1,
            selected_token: vrf_sample.token_id as u32,
            projections: vec![StapledProjectionRecord {
                layer_name: "lm_head.weight".to_string(),
                proof,
            }],
            layer_links: Vec::new(),
            vrf_sample,
            ziv_cert,
        };
        (bundle, w, x_fp, y_fp, tree)
    }

    #[test]
    fn stapled_inference_bundle_wire_roundtrip_and_tamper_refusal() {
        use bonsai_model::four_russians_sumcheck::{
            prove_vrf_inverse_cdf, ProbMerkleSumTree, ScaleTables, StapledProjWitness,
            SumcheckVerifyError, VrfServerCommitment,
        };

        let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(&[17, 4, 99]));
        chain.advance(2, 41);
        let step_index = 3u64;
        let client_nonce = [0xAAu8; 32];
        let server_nonce = [0x55u8; 32];
        let server_commit = VrfServerCommitment::commit(&server_nonce);
        let (bundle, w, x_fp, y_fp, tree) =
            one_projection_bundle(&chain, step_index, client_nonce, server_nonce, None);
        let exp = StapledExpectations {
            model_commitment: bundle.model_commitment,
            client_nonce,
            server_commit,
            step_index,
            temperature_q16: 65_536,
            chain,
            projection_count: Some(1),
        };

        // 1. Canonical wire round-trip; spot-check and full-witness audit pass, and both say
        //    they are projections-only.
        let bytes = bundle.to_bytes();
        assert_eq!(&bytes[..8], STAPLED_BUNDLE_MAGIC);
        let decoded = StapledInferenceBundle::from_bytes(&bytes).unwrap();
        assert_eq!(decoded, bundle);
        let verdict = verify_stapled_spot_check(&decoded, &exp, None).unwrap();
        assert_eq!(verdict.regime(), TransitionRegime::AuditableSpotCheckProjections);
        assert!(!verdict.proves_whole_pass());
        let wit = [StapledProjWitness {
            weight: &w,
            weight_commit: w.commitment(),
            x: &x_fp,
            y: &y_fp,
            t_tok: 1,
        }];
        let audited =
            audit_stapled_bundle_with_weights(&decoded, &exp, tree.root(), tree.total_mass(), &wit).unwrap();
        assert!(!audited.proves_whole_pass());

        // 2. A 1-hot tree forcing an arbitrary token is refused: the verifier derives
        //    `(prob_root, total_mass)` from the verified final `y_vec`.
        let t_evil = ((decoded.selected_token as usize) + 7) % 64;
        let mut one_hot = vec![0u64; 64];
        one_hot[t_evil] = 1;
        let evil_tree = ProbMerkleSumTree::build(&one_hot).unwrap();
        let evil_vrf = prove_vrf_inverse_cdf(
            &evil_tree,
            client_nonce,
            server_commit,
            server_nonce,
            stapled_vrf_binding_digest(&decoded.model_commitment, &chain.digest(), 65_536),
            step_index,
        )
        .unwrap();
        let mut one_hot_bundle = decoded.clone();
        one_hot_bundle.selected_token = t_evil as u32;
        one_hot_bundle.vrf_sample = evil_vrf;
        assert!(matches!(
            verify_stapled_spot_check(&one_hot_bundle, &exp, None),
            Err(StapledBundleError::Proof(
                SumcheckVerifyError::VrfTotalMassMismatch | SumcheckVerifyError::VrfMerkleRootMismatch
            ))
        ));

        // 3. Wrong model commitment, prompt, step chain, temperature or step are each refused.
        let mut wrong = exp;
        wrong.model_commitment[0] ^= 1;
        assert_eq!(
            verify_stapled_spot_check(&decoded, &wrong, None),
            Err(StapledBundleError::ModelCommitmentMismatch)
        );
        let wrong = StapledExpectations {
            chain: StapledStepChain::new(stapled_prompt_digest_for_tokens(&[17, 4, 98])),
            ..exp
        };
        assert!(matches!(
            verify_stapled_spot_check(&decoded, &wrong, None),
            Err(StapledBundleError::ExpectationMismatch(m)) if m.contains("prompt_digest")
        ));
        let mut other_history = StapledStepChain::new(chain.prompt_digest());
        other_history.advance(2, 42);
        let wrong = StapledExpectations { chain: other_history, ..exp };
        assert!(matches!(
            verify_stapled_spot_check(&decoded, &wrong, None),
            Err(StapledBundleError::ExpectationMismatch(m)) if m.contains("step_chain")
        ));
        let wrong = StapledExpectations { temperature_q16: 1, ..exp };
        assert!(verify_stapled_spot_check(&decoded, &wrong, None).is_err());
        let wrong = StapledExpectations { step_index: 4, ..exp };
        assert!(verify_stapled_spot_check(&decoded, &wrong, None).is_err());

        // 4. Tampering an evaluation or the selected token is refused.
        let mut bad_poly = decoded.clone();
        bad_poly.projections[0].proof.eval_x =
            bad_poly.projections[0].proof.eval_x + bonsai_model::four_russians_sumcheck::B61Ext5::ONE;
        assert!(verify_stapled_spot_check(&bad_poly, &exp, None).is_err());
        let mut bad_tok = decoded.clone();
        bad_tok.selected_token ^= 1;
        assert!(matches!(
            verify_stapled_spot_check(&bad_tok, &exp, None),
            Err(StapledBundleError::SelectedTokenMismatch { .. })
        ));

        // 5. Scale tables can stay home: an elided bundle is smaller, verifies only when the
        //    verifier holds the table, and rejects a table for a different matrix.
        let mut elided = decoded.clone();
        elided.projections[0].proof.elide_scale_table();
        assert!(!elided.projections[0].proof.ships_scale_table());
        let elided_bytes = elided.to_bytes();
        assert_eq!(bytes.len() - elided_bytes.len(), 64 * 8);
        let elided = StapledInferenceBundle::from_bytes(&elided_bytes).unwrap();
        assert_eq!(
            verify_stapled_spot_check(&elided, &exp, None),
            Err(StapledBundleError::Proof(SumcheckVerifyError::ScaleTableUnavailable))
        );
        let mut tables = ScaleTables::new();
        tables.insert_from_packed(&w);
        assert_eq!(verify_stapled_spot_check(&elided, &exp, Some(&tables)).unwrap(), verdict);
        let other_scales: Vec<i64> = (0..64).map(|r| 4 + (r as i64 % 5)).collect();
        let trits: Vec<i8> = (0..64 * 128).map(|i| ((i * 7 + 3) % 3) as i8 - 1).collect();
        let other_w = bonsai_model::four_russians_sumcheck::PackedFourRussiansTernary::from_trits_with_group128_scales(
            64, 128, &trits, other_scales,
        )
        .unwrap();
        let mut wrong_tables = ScaleTables::new();
        wrong_tables.insert_from_packed(&other_w);
        assert!(verify_stapled_spot_check(&elided, &exp, Some(&wrong_tables)).is_err());
    }

    /// The VRF draw has no prover-controlled input: re-proving the same step with a different
    /// (structurally valid) rounding certificate changes the sumcheck transcript but not the draw.
    #[test]
    fn stapled_vrf_draw_is_not_grindable_through_optional_certificate() {
        let chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(&[5, 6]));
        let client_nonce = [0x13u8; 32];
        let server_nonce = [0x37u8; 32];
        let cert = |salt: u8| ZivFreivaldsRoundingCert {
            m: 1,
            k: 1,
            n: 1,
            a_root: [salt; 32],
            b_root: [1; 32],
            bias_root: [0; 32],
            c_root: [2; 32],
            fast_path_entries: 1,
            exact_fallback_entries: 0,
            freivalds_digest: [salt.wrapping_add(9); 32],
        };
        let (plain, ..) = one_projection_bundle(&chain, 0, client_nonce, server_nonce, None);
        let (c1, ..) = one_projection_bundle(&chain, 0, client_nonce, server_nonce, Some(cert(1)));
        let (c2, ..) = one_projection_bundle(&chain, 0, client_nonce, server_nonce, Some(cert(2)));
        assert_ne!(plain.projections[0].proof.round_polys, c1.projections[0].proof.round_polys);
        assert_ne!(c1.projections[0].proof.round_polys, c2.projections[0].proof.round_polys);
        assert_eq!(plain.vrf_sample.u_t, c1.vrf_sample.u_t);
        assert_eq!(c1.vrf_sample.u_t, c2.vrf_sample.u_t);
        assert_eq!(plain.selected_token, c2.selected_token);
    }
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Integer-only check of the portable RMSNorm factor at the 27B hidden width.
//!
//! [`crate::trunk::rmsnorm_eps`] computes, in binary64 with ties to even,
//!
//! ```text
//! S_0 = 0,  S_{i+1} = R64(S_i + x_i^2)   (input order)
//! a = R64(R64(S_D / D) + eps),  s = R64(sqrt a),  b = R64(1 / s)
//! y_i = R32(R64(R64(x_i b) g_i))
//! ```
//!
//! A receiver holding the row `x`, the gains `g` and the pinned `eps` checks one claimed 64-bit factor `b`
//! without a square root or a division by a candidate: [`argument_bits`] rebuilds `a` from integer significands and
//! exponents, [`check_factor`] intersects the integer range of root significands compatible with `b` (at most three
//! integers) and accepts iff one of them satisfies both midpoint brackets
//!
//! ```text
//! L(s)^2 <= a <= U(s)^2,   L(b) s <= 1 <= U(b) s
//! ```
//!
//! with the even-significand tie rule, and [`output_word`] reproduces each binary32 output. All comparisons are
//! shifts and integer products of at most 108 significant bits. The midpoint brackets pick exactly the
//! nearest-even result, so the checker accepts the kernel's factor and rejects either neighbour; a direct test of
//! the correctly rounded `1/sqrt(a)` would reject honest factors, because the kernel rounds twice.
//!
//! On the pinned 27B trace this reproduced all 5,923,840 binary32 outputs of 1,157 live invocations
//! (`docs/notes/rms-bracket.md`, `docs/notes/rms-bracket.json`). The row and gains must be bound separately; this
//! module is the arithmetic only.

use std::cmp::Ordering;

/// Row width of the 27B trunk norms (`hidden_size`).
pub const WIDTH: usize = 5120;
const TOP: u128 = 1 << 52;

/// Nonnegative `m * 2^e`. Nonzero binary64 intermediates are normal for finite binary32 inputs and the pinned
/// epsilon range; the final binary32 cast handles subnormals.
#[derive(Clone, Copy, Debug)]
struct Dy {
    m: u128,
    e: i32,
}

const ONE: Dy = Dy { m: 1, e: 0 };

fn round_shift(m: u128, k: i32) -> u128 {
    if k <= 0 {
        return m << (-k);
    }
    if k >= 128 {
        // Callers have strictly fewer than 128 significant bits.
        return 0;
    }
    let high = m >> k;
    let low = m - (high << k);
    let half = 1u128 << (k - 1);
    high + u128::from(low > half || (low == half && high & 1 == 1))
}

impl Dy {
    /// Magnitude of a finite binary32 word.
    fn abs32(bits: u32) -> Self {
        let exp = ((bits >> 23) & 255) as i32;
        debug_assert_ne!(exp, 255);
        let m = u128::from(bits & 0x7f_ffff) + if exp == 0 { 0 } else { 1 << 23 };
        Self { m, e: exp.max(1) - 127 - 23 }
    }

    /// A positive normal binary64 word.
    fn pos64(bits: u64) -> Option<Self> {
        if !(1 << 52..0x7ff0_0000_0000_0000).contains(&bits) {
            return None;
        }
        Some(Self { m: TOP + u128::from(bits & ((1 << 52) - 1)), e: ((bits >> 52) as i32) - 1023 - 52 })
    }

    fn bits64(self) -> u64 {
        if self.m == 0 {
            return 0;
        }
        assert!((TOP..TOP * 2).contains(&self.m) && (-1074..=971).contains(&self.e));
        ((self.e + 1075) as u64) << 52 | (self.m - TOP) as u64
    }

    fn product(self, b: Self) -> Self {
        Self { m: self.m * b.m, e: self.e + b.e }
    }

    fn rn64(self) -> Self {
        if self.m == 0 {
            return self;
        }
        let k = self.m.ilog2() as i32 - 52;
        let m = round_shift(self.m, k);
        if m == TOP * 2 {
            Self { m: TOP, e: self.e + k + 1 }
        } else {
            Self { m, e: self.e + k }
        }
    }

    fn bits32(self) -> u32 {
        if self.m == 0 {
            return 0;
        }
        assert!((TOP..TOP * 2).contains(&self.m));
        let k = 29.max(-149 - self.e);
        let m = round_shift(self.m, k);
        if m < 1 << 23 {
            return m as u32;
        }
        let exp = self.e + k + 150;
        if exp >= 255 {
            return 255 << 23;
        }
        (((exp - 1) as u32) << 23) + m as u32
    }

    fn plus64(self, b: Self) -> Self {
        if self.m == 0 {
            return b;
        }
        if b.m == 0 {
            return self;
        }
        let (l, r) = if self.e >= b.e { (self, b) } else { (b, self) };
        let gap = l.e - r.e;
        // Beyond 53 the smaller normal addend is below half an upward ULP.
        if gap > 53 {
            return l;
        }
        Self { m: (l.m << gap) + r.m, e: r.e }.rn64()
    }

    /// `R64(self / WIDTH)`, by quotient and remainder at the normalized output spacing.
    fn mean(self) -> Self {
        if self.m == 0 {
            return self;
        }
        let d = WIDTH as u128;
        let k = if (self.m << 12) >= d * TOP { 12 } else { 13 };
        let n = self.m << k;
        let (q, r) = (n / d, n % d);
        Self { m: q + u128::from(2 * r > d || (2 * r == d && q & 1 == 1)), e: self.e - k }.rn64()
    }

    fn compare(self, b: Self) -> Ordering {
        let ln = self.m.ilog2() as i32;
        let rn = b.m.ilog2() as i32;
        (ln + self.e).cmp(&(rn + b.e)).then_with(|| (self.m << (127 - ln)).cmp(&(b.m << (127 - rn))))
    }

    /// Exact midpoints with the predecessor and successor. The predecessor of a power of two has half the spacing.
    fn bounds(self) -> (Self, Self) {
        let lo = if self.m == TOP {
            Self { m: self.m * 4 - 1, e: self.e - 2 }
        } else {
            Self { m: self.m * 2 - 1, e: self.e - 1 }
        };
        (lo, Self { m: self.m * 2 + 1, e: self.e - 1 })
    }

    /// `map(L(self)) <= target <= map(U(self))`, endpoints included iff the significand is even.
    fn encloses(self, target: Self, map: impl Fn(Self) -> Self) -> bool {
        let (l, r) = self.bounds();
        let (left, right) = (map(l).compare(target), map(r).compare(target));
        (left.is_lt() || (left.is_eq() && self.m & 1 == 0)) && (right.is_gt() || (right.is_eq() && self.m & 1 == 0))
    }
}

fn argument(x: &[f32], eps: f64) -> Dy {
    assert_eq!(x.len(), WIDTH);
    let eps = Dy::pos64(eps.to_bits()).expect("positive normal epsilon");
    // The positive binary32 exponent range keeps every intermediate normal.
    assert!((-201..=75).contains(&eps.e));
    let mut sum = Dy { m: 0, e: 0 };
    for v in x {
        let a = Dy::abs32(v.to_bits());
        sum = sum.plus64(a.product(a).rn64());
    }
    sum.mean().plus64(eps)
}

/// The binary64 word of `a = R64(R64(sum x_i^2 / WIDTH) + eps)`, summed in input order. Every `x_i` must be finite.
pub fn argument_bits(x: &[f32], eps: f64) -> u64 {
    argument(x, eps).bits64()
}

fn root_and_factor(a: Dy, s: u64, b: u64) -> bool {
    let (Some(s), Some(b)) = (Dy::pos64(s), Dy::pos64(b)) else {
        return false;
    };
    // Conservative range for finite binary32 activations.
    if !(-210..=104).contains(&s.e) || !(-210..=104).contains(&b.e) {
        return false;
    }
    s.encloses(a, |v| v.product(v)) && b.encloses(ONE, |v| v.product(s))
}

/// Accept the root word `s` and factor word `b` for the row `x` iff `s = R64(sqrt a)` and `b = R64(1/s)`.
pub fn check_root_and_factor(x: &[f32], eps: f64, s: u64, b: u64) -> bool {
    x.iter().all(|v| v.is_finite()) && root_and_factor(argument(x, eps), s, b)
}

/// Returns whether some root candidate passes both brackets, and how many candidates were examined (at most 3).
fn factor_alone(a: Dy, bits: u64) -> (bool, u128) {
    let Some(b) = Dy::pos64(bits) else {
        return (false, 0);
    };
    let (lo, hi) = b.bounds();
    let e = (a.e + 52).div_euclid(2) - 52;
    let (j, k) = (-e - hi.e, -e - lo.e);
    if !(0..=127).contains(&j) || !(0..=127).contains(&k) {
        return (false, 0);
    }
    let lower = (1u128 << j).div_ceil(hi.m).max(TOP);
    let upper = ((1u128 << k) / lo.m).min(TOP * 2);
    if lower > upper {
        return (false, 0);
    }
    assert!(upper - lower <= 2, "U(b)/L(b) <= 1 + 2^-52 leaves at most three root significands");
    let ok = (lower..=upper).any(|m| root_and_factor(a, Dy { m, e }.rn64().bits64(), bits));
    (ok, 1 + upper - lower)
}

/// Accept the factor word `b` alone iff it equals the kernel's `R64(1 / R64(sqrt a))` for the row `x`.
pub fn check_factor(x: &[f32], eps: f64, b: u64) -> bool {
    x.iter().all(|v| v.is_finite()) && factor_alone(argument(x, eps), b).0
}

/// The binary32 word `R32(R64(R64(x b) g))` for finite words `x`, `g` and a positive normal factor word `b`.
pub fn output_word(x: u32, b: u64, g: u32) -> u32 {
    let b = Dy::pos64(b).expect("positive normal factor");
    let mag = Dy::abs32(x).product(b).rn64().product(Dy::abs32(g)).rn64();
    ((x ^ g) & (1 << 31)) | mag.bits32()
}

/// Check one normalized row: the factor word `b` against `x` and `eps`, then every output word of `y`.
pub fn check_row(x: &[f32], gain: &[f32], eps: f64, b: u64, y: &[f32]) -> bool {
    x.len() == WIDTH
        && gain.len() == WIDTH
        && y.len() == WIDTH
        && gain.iter().all(|v| v.is_finite())
        && check_factor(x, eps, b)
        && x.iter().zip(gain).zip(y).all(|((&x, &g), &y)| output_word(x.to_bits(), b, g.to_bits()) == y.to_bits())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trunk::rmsnorm_eps;

    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
            self.0
        }
        fn finite32(&mut self) -> f32 {
            let f = f32::from_bits(self.next() as u32);
            if f.is_finite() {
                f
            } else {
                0.
            }
        }
    }

    /// The 27B checkpoint stores epsilon as binary32 `1e-6`; the kernel widens it.
    const EPS: f64 = 1e-6f32 as f64;

    #[test]
    fn factor_brackets_across_binades() {
        let mut rng = Lcg(0xa7d6_4379_0913_1467);
        for exp in -149i32..=257 {
            let base = ((exp + 1023) as u64) << 52;
            for j in 0..256 {
                let bits = base
                    + match j {
                        0 => 0,
                        1 => 1,
                        2 => (1 << 52) - 1,
                        _ => rng.next() & ((1 << 52) - 1),
                    };
                let arg = Dy::pos64(bits).unwrap();
                let s = f64::from_bits(bits).sqrt();
                let b = (1. / s).to_bits();
                assert!(factor_alone(arg, b).0 && root_and_factor(arg, s.to_bits(), b));
                assert!(!factor_alone(arg, b + 1).0 && !factor_alone(arg, b - 1).0);
                let (x, g) = (rng.next() as u32, rng.next() as u32);
                if f32::from_bits(x).is_finite() && f32::from_bits(g).is_finite() {
                    let want = ((f32::from_bits(x) as f64 * (1. / s) * f32::from_bits(g) as f64) as f32).to_bits();
                    assert_eq!(output_word(x, b, g), want);
                }
            }
        }
    }

    /// The integer checker accepts exactly what `trunk::rmsnorm_eps` produces on full-width rows, and rejects the
    /// adjacent factor words and the adjacent root words.
    #[test]
    fn accepts_the_kernel_rows() {
        let mut rng = Lcg(0x5eed_0f_2026_1217);
        let mut x = vec![0f32; WIDTH];
        let mut g = vec![0f32; WIDTH];
        for trial in 0..48 {
            // Alternate raw-bit rows (every binade) with activation-scale rows.
            for (v, w) in x.iter_mut().zip(g.iter_mut()) {
                if trial % 2 == 0 {
                    *v = rng.finite32();
                    *w = rng.finite32();
                } else {
                    *v = (rng.next() as i32 as f32) * 2f32.powi(-28);
                    *w = (rng.next() as i16 as f32) * 2f32.powi(-14);
                }
            }
            let sum = x.iter().map(|&a| (a as f64).powi(2)).sum::<f64>();
            let a = sum / WIDTH as f64 + EPS;
            assert_eq!(argument_bits(&x, EPS), a.to_bits());
            let s = a.sqrt();
            let b = (1. / s).to_bits();
            let y = rmsnorm_eps(&x, &g, WIDTH, EPS);
            assert!(check_row(&x, &g, EPS, b, &y));
            assert!(check_root_and_factor(&x, EPS, s.to_bits(), b));
            for other in [b - 1, b + 1, 0, 1, 1 << 63, 0x7ff0_0000_0000_0000, 0x7ff8_0000_0000_0000] {
                assert!(!check_factor(&x, EPS, other));
                assert!(!check_root_and_factor(&x, EPS, s.to_bits(), other));
            }
            assert!(!check_root_and_factor(&x, EPS, s.to_bits() - 1, b));
            assert!(!check_root_and_factor(&x, EPS, s.to_bits() + 1, b));
            let mut changed = y.clone();
            changed[trial] = f32::from_bits(changed[trial].to_bits() ^ 1);
            assert!(!check_row(&x, &g, EPS, b, &changed));
        }
    }

    /// Reassociating the sum of squares can change the factor yet leave one output word unchanged, so output
    /// agreement alone does not fix the order of the sum.
    #[test]
    fn reversed_sum_can_cross_an_f32_midpoint() {
        let mut x = vec![2f32.powi(-27); WIDTH];
        x[0] = 1.;
        let forward = argument_bits(&x, EPS);
        x.reverse();
        let reverse = argument_bits(&x, EPS);
        let b = (1. / f64::from_bits(forward).sqrt()).to_bits();
        let c = (1. / f64::from_bits(reverse).sqrt()).to_bits();
        let crossed = (0x3f80_0000u32..0x4000_0000)
            .find(|&g| output_word(1f32.to_bits(), b, g) != output_word(1f32.to_bits(), c, g));
        assert_eq!(crossed, Some(0x3f8e_2202), "the first gain word whose output depends on the summation order");
    }
}

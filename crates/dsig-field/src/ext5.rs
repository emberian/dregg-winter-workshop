//! The challenge field `E = F_p[X] / (X^5 - X - 5)`, `|E| = p^5 ~ 2^304.94`.
//!
//! Irreducibility (Rabin): `X^(p^5) = X (mod f)` and `gcd(X^p - X, f) = 1`; both are checked by
//! `tests::defining_polynomial_is_irreducible`. Five is prime, so `E` has no intermediate
//! subfield between `F_p` and `E`.
//!
//! Multiplication is a 15-product Karatsuba with the `X^5 = X + 5` fold done by shifts
//! (`5z = (z << 2) + z`) on lazy `u128` accumulators, then five `reduce128` calls. The
//! defining polynomial is a trinomial, so Frobenius is a dense `5 x 5` matrix
//! ([`Ext5::frobenius`]); inversion uses it (Itoh-Tsujii): `a^-1 = a^(r-1) / N(a)` with
//! `r - 1 = p + p^2 + p^3 + p^4` and `N(a) = a^r` in `F_p`.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::sync::OnceLock;

use crate::fp::{Fp, P};

/// Bytes of a canonical encoding: five little-endian base limbs.
pub const EXT_BYTES: usize = 40;

/// `log2 |E|` in millibits (`5 log2 p = 304.943`).
pub const EXT_MILLIBITS: u64 = 304_943;

/// An element `c0 + c1 X + ... + c4 X^4`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Ext5(pub [Fp; 5]);

impl fmt::Debug for Ext5 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Ext5{:?}", self.0)
    }
}

impl Ext5 {
    pub const ZERO: Self = Self([Fp::ZERO; 5]);
    pub const ONE: Self = Self([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO]);

    #[inline(always)]
    pub const fn from_base(c: Fp) -> Self {
        Self([c, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    #[inline(always)]
    pub fn from_u64(c: u64) -> Self {
        Self::from_base(Fp::new(c))
    }

    /// The base-field value, if `self` lies in `F_p`.
    pub fn as_base(&self) -> Option<Fp> {
        self.0[1..].iter().all(|c| *c == Fp::ZERO).then_some(self.0[0])
    }

    #[inline(always)]
    pub fn mul_base(self, s: Fp) -> Self {
        Self(self.0.map(|c| c * s))
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        self * self
    }

    pub fn pow(self, mut e: u64) -> Self {
        let (mut base, mut acc) = (self, Self::ONE);
        while e > 0 {
            if e & 1 == 1 {
                acc *= base;
            }
            base = base.square();
            e >>= 1;
        }
        acc
    }

    /// `self^(p^k)`.
    pub fn frobenius(self, k: usize) -> Self {
        let m = &frobenius_matrices()[k % 5];
        let mut out = [0u128; 5];
        for (i, ci) in self.0.iter().enumerate() {
            for (o, mij) in out.iter_mut().zip(&m[i]) {
                *o += ci.value() as u128 * mij.value() as u128;
            }
        }
        Self(out.map(Fp::from_u128))
    }

    /// The norm `N(a) = a * a^p * ... * a^(p^4)`, an element of `F_p`.
    pub fn norm(self) -> Fp {
        let conj = self.conjugate_product();
        (self * conj).0[0]
    }

    /// `a^(p + p^2 + p^3 + p^4)`.
    fn conjugate_product(self) -> Self {
        let a1 = self.frobenius(1);
        let a12 = a1 * a1.frobenius(1);
        a12 * a12.frobenius(2)
    }

    /// `self^-1`, with `0^-1 = 0`.
    pub fn inverse(self) -> Self {
        let conj = self.conjugate_product();
        let n = (self * conj).0[0];
        conj.mul_base(n.inverse())
    }

    pub fn to_bytes(self) -> [u8; EXT_BYTES] {
        let mut out = [0; EXT_BYTES];
        for (chunk, c) in out.chunks_exact_mut(8).zip(self.0) {
            chunk.copy_from_slice(&c.to_bytes());
        }
        out
    }

    /// Strict decoding: every limb must be canonical.
    pub fn from_bytes(bytes: &[u8; EXT_BYTES]) -> Option<Self> {
        let mut out = [Fp::ZERO; 5];
        for (o, chunk) in out.iter_mut().zip(bytes.chunks_exact(8)) {
            *o = Fp::from_bytes(chunk.try_into().ok()?)?;
        }
        Some(Self(out))
    }
}

/// Five `u128` accumulators of `a * b` before reduction, each `< 49 p^2 < 2^128`.
#[inline(always)]
fn mul_unreduced(a: &[Fp; 5], b: &[Fp; 5]) -> [u128; 5] {
    let a = a.map(|x| x.value());
    let b = b.map(|x| x.value());
    let m = |x: u64, y: u64| x as u128 * y as u128;
    let d = [m(a[0], b[0]), m(a[1], b[1]), m(a[2], b[2]), m(a[3], b[3]), m(a[4], b[4])];
    let k = |i: usize, j: usize| m(a[i] + a[j], b[i] + b[j]) - d[i] - d[j];
    let c0 = d[0];
    let c1 = k(0, 1);
    let c2 = k(0, 2) + d[1];
    let c3 = k(0, 3) + k(1, 2);
    let c4 = k(0, 4) + k(1, 3) + d[2];
    let c5 = k(1, 4) + k(2, 3);
    let c6 = k(2, 4) + d[3];
    let c7 = k(3, 4);
    let c8 = d[4];
    let five = |z: u128| (z << 2) + z;
    [c0 + five(c5), c1 + c5 + five(c6), c2 + c6 + five(c7), c3 + c7 + five(c8), c4 + c8]
}

/// `frobenius_matrices()[k][i]` is `X^(i p^k)` in the power basis.
fn frobenius_matrices() -> &'static [[[Fp; 5]; 5]; 5] {
    static TABLE: OnceLock<[[[Fp; 5]; 5]; 5]> = OnceLock::new();
    TABLE.get_or_init(|| {
        let x = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
        let pow_p = |a: Ext5| {
            // a^p by square-and-multiply on the 61-bit exponent.
            let (mut base, mut acc, mut e) = (a, Ext5::ONE, P);
            while e > 0 {
                if e & 1 == 1 {
                    acc *= base;
                }
                base = base.square();
                e >>= 1;
            }
            acc
        };
        let mut table = [[[Fp::ZERO; 5]; 5]; 5];
        let mut xpk = x; // X^(p^k)
        for row in table.iter_mut() {
            let mut power = Ext5::ONE;
            for entry in row.iter_mut() {
                *entry = power.0;
                power *= xpk;
            }
            xpk = pow_p(xpk);
        }
        table
    })
}

impl Add for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }
}

impl Sub for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self([
            self.0[0] - rhs.0[0],
            self.0[1] - rhs.0[1],
            self.0[2] - rhs.0[2],
            self.0[3] - rhs.0[3],
            self.0[4] - rhs.0[4],
        ])
    }
}

impl Mul for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        Self(mul_unreduced(&self.0, &rhs.0).map(Fp::from_u128))
    }
}

impl Mul<Fp> for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Fp) -> Self {
        self.mul_base(rhs)
    }
}

impl Add<Fp> for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn add(mut self, rhs: Fp) -> Self {
        self.0[0] += rhs;
        self
    }
}

impl Sub<Fp> for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn sub(mut self, rhs: Fp) -> Self {
        self.0[0] -= rhs;
        self
    }
}

impl Neg for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self(self.0.map(|c| -c))
    }
}

impl AddAssign for Ext5 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl SubAssign for Ext5 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl MulAssign for Ext5 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl From<Fp> for Ext5 {
    fn from(c: Fp) -> Self {
        Self::from_base(c)
    }
}

impl core::iter::Sum for Ext5 {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl core::iter::Product for Ext5 {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

/// Point `z in E^3` and scale `c in E` with `eq(z, l) = c * X^l` for every `l in 0..8`, where
/// `l` is read little-endian as the 3 column-selector bits of a stack of base-field columns.
///
/// `z = (X/(1+X), X^2/(1+X^2), X^4/(1+X^4))`, so `1 - z_b = 1/(1+X^(2^b))` and
/// `eq(z, l) = X^l / ((1+X)(1+X^2)(1+X^4))`; `c` is that inverse product.
///
/// If `M` stacks the 5 limb columns `L_0..L_4` of an `E`-valued table (columns `5..8` zero),
/// `M~(u, z) = c * sum_l X^l L_l~(u) = c * L~(u)`: one multilinear claim on the stack opens the
/// `E` value `L~(u)` and nothing else.
pub fn limb_kronecker_point() -> &'static ([Ext5; 3], Ext5) {
    static KRON: OnceLock<([Ext5; 3], Ext5)> = OnceLock::new();
    KRON.get_or_init(|| {
        let x1 = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
        let x2 = x1.square();
        let x4 = x2.square();
        let (d0, d1, d2) = (Ext5::ONE + x1, Ext5::ONE + x2, Ext5::ONE + x4);
        let z = [x1 * d0.inverse(), x2 * d1.inverse(), x4 * d2.inverse()];
        (z, (d0 * d1 * d2).inverse())
    })
}

/// `sum a_i b_i` over `E`.
pub fn dot(a: &[Ext5], b: &[Ext5]) -> Ext5 {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(x, y)| *x * *y).sum()
}

/// `sum a_i b_i` with base-field weights: `64` products per limb per reduction.
pub fn dot_base(a: &[Ext5], b: &[Fp]) -> Ext5 {
    assert_eq!(a.len(), b.len());
    let mut total = Ext5::ZERO;
    for (ca, cb) in a.chunks(64).zip(b.chunks(64)) {
        let mut acc = [0u128; 5];
        for (x, y) in ca.iter().zip(cb) {
            for (o, xi) in acc.iter_mut().zip(x.0) {
                *o += xi.value() as u128 * y.value() as u128;
            }
        }
        total += Ext5(acc.map(Fp::from_u128));
    }
    total
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::SplitMix64;

    fn naive_mul(a: Ext5, b: Ext5) -> Ext5 {
        let mut c = [Fp::ZERO; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] += a.0[i] * b.0[j];
            }
        }
        for k in (5..9).rev() {
            let t = c[k];
            c[k] = Fp::ZERO;
            c[k - 4] += t;
            c[k - 5] += t * Fp::new(5);
        }
        Ext5([c[0], c[1], c[2], c[3], c[4]])
    }

    #[test]
    fn limb_kronecker_point_selects_powers_of_x() {
        let (z, c) = limb_kronecker_point();
        let x = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
        for l in 0..8u64 {
            let bits: Vec<Ext5> = (0..3).map(|b| Ext5::from_u64((l >> b) & 1)).collect();
            assert_eq!(crate::poly::eq_eval(z, &bits), *c * x.pow(l), "limb {l}");
        }
    }

    #[test]
    fn karatsuba_matches_schoolbook() {
        let mut rng = SplitMix64::new(10);
        let max = Ext5([Fp::new(P - 1); 5]);
        assert_eq!(max * max, naive_mul(max, max));
        for _ in 0..20_000 {
            let (a, b) = (rng.ext5(), rng.ext5());
            assert_eq!(a * b, naive_mul(a, b));
        }
    }

    #[test]
    fn defining_polynomial_is_irreducible() {
        let x = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
        // X^(p^5) = X.
        assert_eq!(x.frobenius(1).frobenius(1).frobenius(1).frobenius(1).frobenius(1), x);
        // gcd(X^p - X, f) = 1: X^p - X is invertible mod f iff no root of f lies in F_p, and
        // with X^(p^5) = X that excludes every factorisation of a degree-5 polynomial.
        let d = x.frobenius(1) - x;
        assert_ne!(d, Ext5::ZERO);
        assert_eq!(d * d.inverse(), Ext5::ONE);
        // And directly: f has no root in F_p iff X^p - X has nonzero norm.
        assert_ne!(d.norm(), Fp::ZERO);
        // X^p as computed by an independent reference (Python, square-and-multiply mod f).
        assert_eq!(
            x.frobenius(1).0.map(|c| c.value()),
            [358849933776054606, 1957677310554157243, 464174903907991454, 325348485005159850, 695351888132037727]
        );
    }

    #[test]
    fn frobenius_is_a_field_automorphism() {
        let mut rng = SplitMix64::new(11);
        for _ in 0..200 {
            let (a, b) = (rng.ext5(), rng.ext5());
            assert_eq!((a * b).frobenius(1), a.frobenius(1) * b.frobenius(1));
            assert_eq!(a.frobenius(2), a.frobenius(1).frobenius(1));
            assert_eq!(a.frobenius(1), a.pow(P));
        }
    }

    #[test]
    fn inverse_and_encoding() {
        let mut rng = SplitMix64::new(12);
        for _ in 0..500 {
            let a = rng.ext5();
            assert_eq!(a * a.inverse(), Ext5::ONE);
            assert_eq!(Ext5::from_bytes(&a.to_bytes()), Some(a));
        }
        assert_eq!(Ext5::ZERO.inverse(), Ext5::ZERO);
        let mut bad = Ext5::ONE.to_bytes();
        bad[32..].copy_from_slice(&P.to_le_bytes());
        assert_eq!(Ext5::from_bytes(&bad), None);
        let xs: Vec<Ext5> = (0..130).map(|_| rng.ext5()).collect();
        let ys: Vec<Fp> = (0..130).map(|_| rng.fp()).collect();
        let naive = xs.iter().zip(&ys).fold(Ext5::ZERO, |s, (x, y)| s + *x * *y);
        assert_eq!(dot_base(&xs, &ys), naive);
    }
}

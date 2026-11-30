//! `GF(2^128) = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`, the MAC field.
//!
//! An element is a `u128` whose bit `i` is the coefficient of `X^i` (no bit reflection). The
//! modulus is the one of GCM and of FAEST-128 (`ToField` of the FAEST specification); it is
//! irreducible, which the unit test `inverse_is_inverse` exercises on random elements and
//! `modulus_is_irreducible` checks by Rabin's test.

use core::ops::{Add, AddAssign, Mul, MulAssign};

use dsig_binfield::clmul::clmul_u64;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Gf(pub u128);

impl Gf {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    /// The generator `X`.
    pub const X: Self = Self(2);

    pub const fn from_bit(b: bool) -> Self {
        Self(b as u128)
    }

    pub fn from_bytes(b: &[u8; 16]) -> Self {
        Self(u128::from_le_bytes(*b))
    }

    pub fn to_bytes(self) -> [u8; 16] {
        self.0.to_le_bytes()
    }

    pub fn square(self) -> Self {
        self * self
    }

    pub fn pow(self, mut e: u128) -> Self {
        let (mut acc, mut b) = (Self::ONE, self);
        while e != 0 {
            if e & 1 == 1 {
                acc *= b;
            }
            b = b.square();
            e >>= 1;
        }
        acc
    }

    /// `self^(2^128 - 2)`, the inverse of a nonzero element (and `0` at `0`).
    pub fn inverse(self) -> Self {
        self.pow(u128::MAX - 1)
    }

    /// `self * b` for a bit `b`, without a branch on `b`.
    #[inline(always)]
    pub fn and_bit(self, b: bool) -> Self {
        Self(self.0 & 0u128.wrapping_sub(b as u128))
    }
}

/// Reduce the 256-bit product `lo + hi X^128` by `X^128 = X^7 + X^2 + X + 1`.
#[inline(always)]
fn reduce(lo: u128, hi: u128) -> u128 {
    // hi * (X^7 + X^2 + X + 1) has degree at most 134; the 7 bits above 127 fold once more.
    let over = (hi >> 127) ^ (hi >> 126) ^ (hi >> 121);
    let t = hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7);
    lo ^ t ^ over ^ (over << 1) ^ (over << 2) ^ (over << 7)
}

#[inline(always)]
fn mul_raw(a: u128, b: u128) -> (u128, u128) {
    let (a0, a1) = (a as u64, (a >> 64) as u64);
    let (b0, b1) = (b as u64, (b >> 64) as u64);
    let lo = clmul_u64(a0, b0);
    let hi = clmul_u64(a1, b1);
    let mid = clmul_u64(a0 ^ a1, b0 ^ b1) ^ lo ^ hi;
    (lo ^ (mid << 64), hi ^ (mid >> 64))
}

impl Add for Gf {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(self.0 ^ o.0)
    }
}

impl AddAssign for Gf {
    #[inline(always)]
    fn add_assign(&mut self, o: Self) {
        self.0 ^= o.0;
    }
}

impl Mul for Gf {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        let (lo, hi) = mul_raw(self.0, o.0);
        Self(reduce(lo, hi))
    }
}

impl MulAssign for Gf {
    #[inline(always)]
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o;
    }
}

impl core::iter::Sum for Gf {
    fn sum<I: Iterator<Item = Self>>(it: I) -> Self {
        it.fold(Self::ZERO, |a, b| a + b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Schoolbook product and reduction one bit at a time, independent of `reduce`.
    fn mul_slow(a: u128, b: u128) -> u128 {
        let mut acc = 0u128;
        let mut x = a;
        for i in 0..128 {
            if (b >> i) & 1 == 1 {
                acc ^= x;
            }
            let carry = x >> 127;
            x <<= 1;
            if carry == 1 {
                x ^= 0x87;
            }
        }
        acc
    }

    fn rnd(state: &mut u128) -> u128 {
        // xorshift128-style mixer; deterministic test values only.
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        state.wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835)
    }

    #[test]
    fn product_matches_shift_and_add() {
        let mut s = 0x1234_5678_9abc_def0_0fed_cba9_8765_4321u128;
        for _ in 0..2000 {
            let (a, b) = (rnd(&mut s), rnd(&mut s));
            assert_eq!((Gf(a) * Gf(b)).0, mul_slow(a, b));
        }
        assert_eq!((Gf(1 << 127) * Gf::X).0, 0x87);
        assert_eq!((Gf(u128::MAX) * Gf(u128::MAX)).0, mul_slow(u128::MAX, u128::MAX));
    }

    #[test]
    fn inverse_is_inverse() {
        let mut s = 7u128 << 90 | 3;
        for _ in 0..50 {
            let a = Gf(rnd(&mut s) | 1);
            assert_eq!(a * a.inverse(), Gf::ONE);
        }
    }

    /// Rabin: `X^(2^128) = X`, and `gcd(X^(2^64) - X, m) = 1` (128 has the single prime factor 2),
    /// which holds iff `m` has no factor of degree dividing 64. The gcd is replaced by the
    /// equivalent: `X^(2^64) - X` is a unit, i.e. nonzero with an inverse in the quotient ring;
    /// in a field that is `!= 0`, and a reducible `m` with a factor of degree `d | 64` would make
    /// `X^(2^64) - X` a zero divisor, caught by `(X^(2^64) - X) * inverse != 1`.
    #[test]
    fn modulus_is_irreducible() {
        let frob = |k: u32| (0..k).fold(Gf::X, |a, _| a.square());
        assert_eq!(frob(128), Gf::X);
        let t = frob(64) + Gf::X;
        assert_ne!(t, Gf::ZERO);
        assert_eq!(t * t.inverse(), Gf::ONE);
    }
}

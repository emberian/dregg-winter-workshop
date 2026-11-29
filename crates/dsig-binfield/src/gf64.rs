//! `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`.
//!
//! Bit `i` of the underlying `u64` is the coefficient of `X^i`. Addition and subtraction are
//! bitwise XOR; multiplication is one `clmul_u64` followed by a 9-operation shift/XOR reduction.

use core::fmt;
use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use crate::clmul::clmul_u64;

/// Low 64 bits of the irreducible pentanomial `X^64 + X^4 + X^3 + X + 1` (`0x1b`).
pub const MOD_POLY_LOW: u64 = 0x1b;

/// Reduce a 128-bit polynomial in `GF(2)[X]` modulo `X^64 + X^4 + X^3 + X + 1`.
#[inline(always)]
pub const fn reduce128(x: u128) -> u64 {
    let lo = x as u64;
    let hi = (x >> 64) as u64;
    // Fold hi * X^64 = hi * (X^4 + X^3 + X + 1); bits 60..63 of `hi` overflow into bits 64..67.
    let mid_lo = (hi << 4) ^ (hi << 3) ^ (hi << 1) ^ hi;
    let ov = (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    let top_fold = (ov << 4) ^ (ov << 3) ^ (ov << 1) ^ ov;
    lo ^ mid_lo ^ top_fold
}

/// An element of `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GF2_64(pub u64);

impl fmt::Debug for GF2_64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "GF2_64({:#018x})", self.0)
    }
}

impl GF2_64 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    pub const X: Self = Self(2);
    pub const BYTES: usize = 8;

    #[inline(always)]
    pub const fn new(bits: u64) -> Self {
        Self(bits)
    }

    #[inline(always)]
    pub const fn raw(self) -> u64 {
        self.0
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, 1);
        Self(reduce128(clmul_u64(self.0, self.0)))
    }

    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc *= base;
            }
            base = base.square();
            exp >>= 1;
        }
        acc
    }

    /// Multiplicative inverse `a^(2^64 - 2)` (`0^-1 = 0`) via Itoh–Tsujii addition chain.
    pub fn inverse(self) -> Self {
        if self.0 == 0 {
            return Self::ZERO;
        }
        let sq_n = |mut x: Self, k: usize| {
            for _ in 0..k {
                x = x.square();
            }
            x
        };
        // Build a^(2^k - 1) for k = 1, 2, 4, 8, 16, 32, 63, then square once for 2^64 - 2.
        let x1 = self; // 2^1 - 1
        let x2 = sq_n(x1, 1) * x1; // 2^2 - 1
        let x4 = sq_n(x2, 2) * x2; // 2^4 - 1
        let x8 = sq_n(x4, 4) * x4; // 2^8 - 1
        let x16 = sq_n(x8, 8) * x8; // 2^16 - 1
        let x32 = sq_n(x16, 16) * x16; // 2^32 - 1
        let x48 = sq_n(x32, 16) * x16; // 2^48 - 1
        let x56 = sq_n(x48, 8) * x8; // 2^56 - 1
        let x60 = sq_n(x56, 4) * x4; // 2^60 - 1
        let x62 = sq_n(x60, 2) * x2; // 2^62 - 1
        let x63 = sq_n(x62, 1) * x1; // 2^63 - 1
        x63.square()
    }

    /// Absolute field trace `Tr_{GF(2^64)/GF(2)}(self) in {0, 1}`.
    pub fn trace(self) -> u64 {
        let mut acc = self;
        let mut cur = self;
        for _ in 1..64 {
            cur = cur.square();
            acc ^= cur;
        }
        acc.0 & 1
    }

    #[inline(always)]
    pub const fn to_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    #[inline(always)]
    pub const fn from_bytes(bytes: &[u8; 8]) -> Self {
        Self(u64::from_le_bytes(*bytes))
    }
}

impl Add for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}

impl Sub for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}

impl BitXor for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}

impl Neg for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self
    }
}

impl Mul for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::BaseMul, 1);
        Self(reduce128(clmul_u64(self.0, rhs.0)))
    }
}

impl AddAssign for GF2_64 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}

impl SubAssign for GF2_64 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}

impl BitXorAssign for GF2_64 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}

impl MulAssign for GF2_64 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl core::iter::Sum for GF2_64 {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl core::iter::Product for GF2_64 {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

impl dsig_field::Field for GF2_64 {
    const ZERO: Self = GF2_64::ZERO;
    const ONE: Self = GF2_64::ONE;

    #[inline]
    fn inverse(self) -> Self {
        GF2_64::inverse(self)
    }

    #[inline(always)]
    fn square(self) -> Self {
        GF2_64::square(self)
    }

    #[inline(always)]
    fn domain_node(i: u64) -> Self {
        GF2_64(i)
    }

    #[inline(always)]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_bytes());
    }
}

impl dsig_field::FromXof for GF2_64 {
    #[inline]
    fn from_transcript(transcript: &mut dsig_field::Transcript) -> Self {
        GF2_64(transcript.next_u64())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    /// Reference bit-by-bit polynomial modulo `X^64 + X^4 + X^3 + X + 1`.
    fn slow_reduce(mut x: u128) -> u64 {
        for bit in (64..128).rev() {
            if (x >> bit) & 1 == 1 {
                x ^= (1u128 << bit) ^ ((MOD_POLY_LOW as u128) << (bit - 64));
            }
        }
        x as u64
    }

    #[test]
    fn reduce128_matches_long_division_and_poly_is_irreducible() {
        assert_eq!(reduce128(1u128 << 127), slow_reduce(1u128 << 127));
        assert_eq!(reduce128(u128::MAX), slow_reduce(u128::MAX));
        let mut rng = SplitMix64::new(202);
        for _ in 0..100_000 {
            let x = rng.next_u128();
            assert_eq!(reduce128(x), slow_reduce(x));
        }
        // Rabin irreducibility of X^64 + X^4 + X^3 + X + 1 over GF(2):
        // X^(2^64) = X, and X^(2^32) != X (since 64 = 2^6, the only prime divisor of 64 is 2).
        let mut cur = GF2_64::X;
        for step in 1..=64 {
            cur = cur.square();
            if step == 32 {
                assert_ne!(cur, GF2_64::X);
                assert_eq!((cur + GF2_64::X) * (cur + GF2_64::X).inverse(), GF2_64::ONE);
            }
        }
        assert_eq!(cur, GF2_64::X);
    }

    #[test]
    fn field_axioms_and_inverse() {
        let mut rng = SplitMix64::new(203);
        for _ in 0..5_000 {
            let a = GF2_64(rng.next_u64());
            let b = GF2_64(rng.next_u64());
            let c = GF2_64(rng.next_u64());
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * b, b * a);
            if a != GF2_64::ZERO {
                assert_eq!(a * a.inverse(), GF2_64::ONE);
            }
        }
        assert_eq!(GF2_64::ZERO.inverse(), GF2_64::ZERO);
    }
}

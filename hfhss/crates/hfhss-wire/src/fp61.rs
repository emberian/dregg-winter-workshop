// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single authoritative `#![no_std]` arithmetic re-exporting `Fp` (`p61 = 2^61 - 2^54 + 1`) and
//! `Ext5 = F_{p61}[X] / (X^5 - X - 5)` directly from `dsig-field` (`dsig-v2`), plus `M61`, `Q5`,
//! and the 8-bit Ozaki-II prime planes `PRIMES18`.

pub use dsig_field::ext5::{Ext5, EXT_BYTES};
pub use dsig_field::fp::{
    add_raw as add_p61, from_i128_raw as res_i128_p61, from_i64_raw as from_i64_p61,
    mul_raw as mul_p61, neg_raw as neg_p61, reduce122, reduce122 as reduce_p61_lt_2p61sq,
    reduce128, reduce128 as reduce_p61_u128, sub_raw as sub_p61, to_centered_raw as to_centered_p61,
    Fp, HALF_P, P, P as P61, TWO_ADICITY, TWO_P, TWO_P as TWO_P61,
};

use crate::barrett::Barrett;
use crate::keccak::TurboShake256;

/// Mersenne-61 prime `2^61 - 1`.
pub const M61: u64 = (1u64 << 61) - 1;

/// Five-plane Ozaki-II / Bonsai RNS primes and modulus `Q5 = 771,400,770,593`.
pub const PRIMES5: [u32; 5] = [251, 241, 239, 233, 229];
pub const Q5: u64 = 251 * 241 * 239 * 233 * 229;
pub const H5: u64 = (Q5 - 1) / 2;
pub const BQ5: Barrett = Barrett::new(Q5);

/// All 18 largest primes `< 256` (`prod = 2^137.711`).
pub const PRIMES18: [u32; 18] = [
    251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157,
];
pub const NUM_PLANES: usize = PRIMES18.len();
pub const P_MIN: u32 = 157;
pub const PRIMES9_Q28: [u32; 9] = [251, 241, 239, 233, 229, 227, 223, 211, 199];

pub const FP_INV_2: Fp = Fp::INV_2;
pub const FP_INV_6: Fp = Fp::INV_6;

#[inline(always)]
pub const fn fp_from_signed(v: i64) -> Fp {
    Fp::from_i64(v)
}

#[inline(always)]
pub const fn fp_centered(x: Fp) -> i64 {
    x.to_centered_i64()
}

/// Exact reduction modulo `M61 = 2^61 - 1` over `u128`.
#[inline(always)]
pub const fn reduce_m61_u128(x: u128) -> u64 {
    let m = M61 as u128;
    let y = (x & m) + (x >> 61);
    let z = ((y & m) + (y >> 61)) as u64;
    if z >= M61 { z - M61 } else { z }
}

#[inline(always)]
pub const fn add_m61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 { s - M61 } else { s }
}

#[inline(always)]
pub const fn small_res(a: i64, p: u64) -> u64 {
    debug_assert!(a.unsigned_abs() < p);
    (a + ((a >> 63) & p as i64)) as u64
}

#[inline(always)]
pub const fn res_i128_m61(x: i128) -> u64 {
    let r = reduce_m61_u128(x.unsigned_abs());
    if x < 0 && r != 0 { M61 - r } else { r }
}

#[inline(always)]
pub const fn ext5_from_raw_u64s(arr: [u64; 5]) -> Option<Ext5> {
    Ext5::from_raw_u64s(arr)
}

#[inline(always)]
pub const fn ext5_to_raw_u64s(e: Ext5) -> [u64; 5] {
    e.to_raw_u64s()
}

#[inline]
pub fn ext5_from_canonical_bytes(b: &[u8]) -> Option<Ext5> {
    Ext5::from_canonical_bytes(b)
}

#[inline]
pub const fn ext5_from_s3(c: [Fp; 3]) -> Ext5 {
    Ext5::from_s3(c)
}

#[inline]
pub const fn ext5_mul_s3_s3(a: &[Fp; 3], b: &[Fp; 3]) -> Ext5 {
    Ext5::mul_s3_s3(a, b)
}

#[inline]
pub const fn ext5_mul_s3(a: &Ext5, b: &[Fp; 3]) -> Ext5 {
    a.mul_s3(b)
}

#[inline]
pub fn ext5_sample(xof: &mut TurboShake256) -> Ext5 {
    xof.squeeze_ext5()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    InvalidLength,
    UnreducedElement,
}

impl From<core::array::TryFromSliceError> for DecodeError {
    fn from(_: core::array::TryFromSliceError) -> Self {
        Self::InvalidLength
    }
}

#[cfg(feature = "std")]
impl From<DecodeError> for std::io::Error {
    fn from(err: DecodeError) -> Self {
        Self::new(
            std::io::ErrorKind::InvalidData,
            match err {
                DecodeError::InvalidLength => "invalid field encoding length",
                DecodeError::UnreducedElement => "unreduced field element",
            },
        )
    }
}

pub fn decode_fp_u64(bytes: &[u8]) -> Result<u64, DecodeError> {
    let arr: &[u8; 8] = bytes.try_into().map_err(|_| DecodeError::InvalidLength)?;
    Fp::from_bytes(arr)
        .map(Fp::value)
        .ok_or(DecodeError::UnreducedElement)
}

/// 8-bit Ozaki-II residue-plane prime field `GF(p)` with precomputed Barrett constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prime {
    pub p: u32,
    mu: u64,
}

impl Prime {
    pub const fn new(p: u32) -> Self {
        Self {
            p,
            mu: (1u64 << 32) / (p as u64),
        }
    }

    #[inline(always)]
    pub const fn red(&self, x: u32) -> u32 {
        let q = (((x as u64) * self.mu) >> 32) as u32;
        let r = x.wrapping_sub(q.wrapping_mul(self.p));
        if r >= self.p { r - self.p } else { r }
    }

    #[inline(always)]
    pub const fn add(&self, a: u32, b: u32) -> u32 {
        let s = a + b;
        if s >= self.p { s - self.p } else { s }
    }

    #[inline(always)]
    pub const fn sub(&self, a: u32, b: u32) -> u32 {
        if a >= b { a - b } else { a + self.p - b }
    }

    #[inline(always)]
    pub const fn mul(&self, a: u32, b: u32) -> u32 {
        self.red(a * b)
    }

    pub const fn pow(&self, mut b: u32, mut e: u32) -> u32 {
        let mut acc = 1u32;
        b = self.red(b);
        while e > 0 {
            if e & 1 == 1 {
                acc = self.mul(acc, b);
            }
            b = self.mul(b, b);
            e >>= 1;
        }
        acc
    }

    #[inline]
    pub const fn inv(&self, a: u32) -> u32 {
        let rem = self.red(a);
        assert!(rem != 0, "zero is not invertible in GF(p)");
        self.pow(rem, self.p - 2)
    }

    #[inline(always)]
    pub const fn from_i64(&self, x: i64) -> u32 {
        x.rem_euclid(self.p as i64) as u32
    }
}

pub const fn is_prime_u32(p: u32) -> bool {
    if p < 2 {
        return false;
    }
    let mut d = 2u32;
    while d * d <= p {
        if p % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

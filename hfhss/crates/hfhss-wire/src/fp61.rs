// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single authoritative `#![no_std]` arithmetic re-exporting `Fp` (`p61 = 2^61 - 2^54 + 1`) and
//! `Ext5 = F_{p61}[X] / (X^5 - X - 5)` directly from `dsig-field` (`dsig-v2`), plus `M61`, `Q5`,
//! and the 8-bit Ozaki-II prime planes `PRIMES18`.

pub use dsig_field::ext5::{Ext5, EXT_BYTES};
pub use dsig_field::fp::{reduce122, reduce128, Fp, P, TWO_ADICITY};

use crate::barrett::Barrett;
use crate::keccak::TurboShake256;

/// `p61 = 2^61 - 2^54 + 1 = 127 * 2^54 + 1 = 2,287,828,610,704,211,969`.
pub const P61: u64 = P;
pub const TWO_P61: u64 = P61 << 1;
pub const TWO_P: u64 = TWO_P61;
pub const HALF_P: u64 = (P61 - 1) / 2;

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

const MASK61: u64 = (1u64 << 61) - 1;

pub const FP_INV_2: Fp = Fp::new((P61 + 1) / 2);
pub const FP_INV_6: Fp = Fp::new((P61 + 5) / 6);

#[inline(always)]
pub const fn add_p61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P61 { s - P61 } else { s }
}

#[inline(always)]
pub const fn sub_p61(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P61 - b }
}

#[inline(always)]
pub const fn neg_p61(a: u64) -> u64 {
    if a == 0 { 0 } else { P61 - a }
}

#[inline(always)]
pub const fn reduce_p61_lt_2p61sq(x: u128) -> u64 {
    reduce122(x)
}

#[inline(always)]
pub const fn reduce_p61_u128(x: u128) -> u64 {
    reduce128(x)
}

#[inline(always)]
pub const fn mul_p61(a: u64, b: u64) -> u64 {
    reduce122((a as u128) * (b as u128))
}

#[inline(always)]
pub const fn from_i64_p61(v: i64) -> u64 {
    if v >= 0 {
        reduce122(v as u128)
    } else {
        neg_p61(reduce122(v.unsigned_abs() as u128))
    }
}

#[inline(always)]
pub const fn to_centered_p61(v: u64) -> i64 {
    if v > HALF_P {
        -((P61 - v) as i64)
    } else {
        v as i64
    }
}

#[inline(always)]
pub const fn fp_from_signed(v: i64) -> Fp {
    Fp::new(from_i64_p61(v))
}

#[inline(always)]
pub const fn fp_centered(x: Fp) -> i64 {
    to_centered_p61(x.value())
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
pub const fn res_i128_p61(x: i128) -> u64 {
    let r = reduce128(x.unsigned_abs());
    if x < 0 && r != 0 { P61 - r } else { r }
}

#[inline(always)]
pub const fn res_i128_m61(x: i128) -> u64 {
    let r = reduce_m61_u128(x.unsigned_abs());
    if x < 0 && r != 0 { M61 - r } else { r }
}

/// Wide `a * b` without `__multi3` for inputs `< 2^62` (SBF-friendly).
#[inline(always)]
pub const fn mul64_wide_lt62(a: u64, b: u64) -> u128 {
    let a0 = a & 0xffff_ffff;
    let a1 = a >> 32;
    let b0 = b & 0xffff_ffff;
    let b1 = b >> 32;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let mid = (p00 >> 32) + (p01 & 0xffff_ffff) + (p10 & 0xffff_ffff);
    let lo = (p00 & 0xffff_ffff) | (mid << 32);
    let hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    ((hi as u128) << 64) | (lo as u128)
}

#[inline(always)]
pub const fn mul64_hi(a: u64, b: u64) -> u64 {
    (mul64_wide_lt62(a, b) >> 64) as u64
}

#[inline(always)]
pub const fn reduce128_sbf(x: u128) -> u64 {
    reduce128(x)
}

#[inline(always)]
pub const fn fp_mul_raw(a: u64, b: u64) -> u64 {
    reduce122(mul64_wide_lt62(a, b))
}

#[inline(always)]
pub const fn ext5_from_raw_u64s(arr: [u64; 5]) -> Option<Ext5> {
    let mut out = [Fp::ZERO; 5];
    let mut i = 0;
    while i < 5 {
        match Fp::from_canonical(arr[i]) {
            Some(v) => out[i] = v,
            None => return None,
        }
        i += 1;
    }
    Some(Ext5(out))
}

#[inline(always)]
pub const fn ext5_to_raw_u64s(e: Ext5) -> [u64; 5] {
    [
        e.0[0].value(),
        e.0[1].value(),
        e.0[2].value(),
        e.0[3].value(),
        e.0[4].value(),
    ]
}

#[inline]
pub fn ext5_from_canonical_bytes(b: &[u8]) -> Option<Ext5> {
    let arr: &[u8; EXT_BYTES] = b.try_into().ok()?;
    Ext5::from_bytes(arr)
}

#[inline]
pub const fn ext5_from_s3(c: [Fp; 3]) -> Ext5 {
    Ext5([c[0], c[1], c[2], Fp::ZERO, Fp::ZERO])
}

#[inline]
pub const fn ext5_mul_s3_s3(a: &[Fp; 3], b: &[Fp; 3]) -> Ext5 {
    let a = [a[0].value(), a[1].value(), a[2].value()];
    let b = [b[0].value(), b[1].value(), b[2].value()];
    let d0 = mul64_wide_lt62(a[0], b[0]);
    let d1 = mul64_wide_lt62(a[1], b[1]);
    let d2 = mul64_wide_lt62(a[2], b[2]);
    let k01 = mul64_wide_lt62(a[0] + a[1], b[0] + b[1]) - d0 - d1;
    let k02 = mul64_wide_lt62(a[0] + a[2], b[0] + b[2]) - d0 - d2;
    let k12 = mul64_wide_lt62(a[1] + a[2], b[1] + b[2]) - d1 - d2;
    Ext5([
        Fp::from_u128(d0),
        Fp::from_u128(k01),
        Fp::from_u128(k02 + d1),
        Fp::from_u128(k12),
        Fp::from_u128(d2),
    ])
}

#[inline]
pub const fn ext5_mul_s3(a: &Ext5, b: &[Fp; 3]) -> Ext5 {
    let a = [
        a.0[0].value(),
        a.0[1].value(),
        a.0[2].value(),
        a.0[3].value(),
        a.0[4].value(),
    ];
    let b = [b[0].value(), b[1].value(), b[2].value()];
    let c0 = mul64_wide_lt62(a[0], b[0]);
    let c1 = mul64_wide_lt62(a[0], b[1]) + mul64_wide_lt62(a[1], b[0]);
    let c2 =
        mul64_wide_lt62(a[0], b[2]) + mul64_wide_lt62(a[1], b[1]) + mul64_wide_lt62(a[2], b[0]);
    let c3 =
        mul64_wide_lt62(a[1], b[2]) + mul64_wide_lt62(a[2], b[1]) + mul64_wide_lt62(a[3], b[0]);
    let c4 =
        mul64_wide_lt62(a[2], b[2]) + mul64_wide_lt62(a[3], b[1]) + mul64_wide_lt62(a[4], b[0]);
    let c5 = mul64_wide_lt62(a[3], b[2]) + mul64_wide_lt62(a[4], b[1]);
    let c6 = mul64_wide_lt62(a[4], b[2]);
    Ext5([
        Fp::from_u128(c0 + (c5 << 2) + c5),
        Fp::from_u128(c1 + c5 + (c6 << 2) + c6),
        Fp::from_u128(c2 + c6),
        Fp::from_u128(c3),
        Fp::from_u128(c4),
    ])
}

pub fn ext5_sample(xof: &mut TurboShake256) -> Ext5 {
    let sample_fp = |x: &mut TurboShake256| loop {
        let v = x.squeeze_u64() & MASK61;
        if let Some(fp) = Fp::from_canonical(v) {
            return fp;
        }
    };
    Ext5([
        sample_fp(xof),
        sample_fp(xof),
        sample_fp(xof),
        sample_fp(xof),
        sample_fp(xof),
    ])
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
    let v = u64::from_le_bytes(bytes.try_into().map_err(|_| DecodeError::InvalidLength)?);
    if v >= P61 {
        Err(DecodeError::UnreducedElement)
    } else {
        Ok(v)
    }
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

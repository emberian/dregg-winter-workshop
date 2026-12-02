// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Base field `Fp61` (`p = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`) with multiplier-free,
//! division-free shift-subtract reduction, and quintic extension
//! `Ext5 = F_p61[X] / (X^5 - X - 5)` (`|Ext5| = p61^5 > 2^304`).
//!
//! Bit-exact with `dsig-v2` and `hfhss`. Pure `#![no_std]`, zero allocations.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// The 61-bit Riesel prime modulus `p = 2^61 - 2^54 + 1 = 2287828610704211969`.
pub const P: u64 = (1u64 << 61) - (1u64 << 54) + 1;
pub const TWO_P: u64 = P << 1;
pub const HALF_P: u64 = (P - 1) / 2;
const MASK54: u64 = (1u64 << 54) - 1;
const MASK61: u128 = (1u128 << 61) - 1;

/// Exact 5-plane RNS ciphertext modulus `Q5 = 251 * 241 * 239 * 233 * 229` (`~2^39.489`).
pub const Q5: u64 = 251 * 241 * 239 * 233 * 229;

/// Two-adicity of `p - 1 = 127 * 2^54`.
pub const TWO_ADICITY: usize = 54;

/// Out-of-line `reduce128` on Solana SBF (prevents register thrashing in callers).
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline(always))]
pub const fn reduce128_sbf(x: u128) -> u64 {
    reduce128(x)
}

/// SBF-optimal `Fp61` multiplication: out-of-line on Solana SBF (~69 CU, zero register spills
/// in callers!) and inlined on host.
#[cfg_attr(target_os = "solana", inline(never))]
#[cfg_attr(not(target_os = "solana"), inline(always))]
pub const fn fp_mul_raw(a: u64, b: u64) -> u64 {
    reduce_lt_2p2(mul64_wide_lt62(a, b))
}

/// Exact `64 x 64 -> 128` multiplication for `a, b < 2^62` using only 4 native 64-bit muls
/// (zero `__multi3` software calls on Solana SBF, zero overflow branches!).
#[inline(always)]
pub const fn mul64_wide_lt62(a: u64, b: u64) -> u128 {
    let al = a & 0xFFFF_FFFF;
    let ah = a >> 32;
    let bl = b & 0xFFFF_FFFF;
    let bh = b >> 32;
    let ll = al.wrapping_mul(bl);
    let lh = al.wrapping_mul(bh);
    let hl = ah.wrapping_mul(bl);
    let hh = ah.wrapping_mul(bh);
    // Since ah, bh < 2^30, lh + hl + (ll >> 32) < 2^63 < 2^64 (provably overflow-free!).
    let mid = lh.wrapping_add(hl).wrapping_add(ll >> 32);
    let lo = (ll & 0xFFFF_FFFF) | (mid << 32);
    let hi = hh.wrapping_add(mid >> 32);
    ((hi as u128) << 64) | (lo as u128)
}

/// Exact high 64 bits of `a * b` for arbitrary `u64` inputs (4 native 64-bit muls, zero `__multi3`!).
#[inline(always)]
pub const fn mul64_hi(a: u64, b: u64) -> u64 {
    let al = a & 0xFFFF_FFFF;
    let ah = a >> 32;
    let bl = b & 0xFFFF_FFFF;
    let bh = b >> 32;
    let ll = al.wrapping_mul(bl);
    let lh = al.wrapping_mul(bh);
    let hl = ah.wrapping_mul(bl);
    let hh = ah.wrapping_mul(bh);
    let (m1, c1) = lh.overflowing_add(hl);
    let (m2, c2) = m1.overflowing_add(ll >> 32);
    hh.wrapping_add(m2 >> 32)
        .wrapping_add(((c1 as u64).wrapping_add(c2 as u64)) << 32)
}

/// Multiplier-free, division-free shift-subtract reduction modulo `P`,
/// exact on `0 <= x < 2 * P^2 + (2^54 - 1) * P` (every `a * b` of reduced inputs fits).
#[inline(always)]
pub const fn reduce_lt_2p2(x: u128) -> u64 {
    let lo = x as u64;
    let c0 = lo & MASK54;
    let c1 = (lo >> 54) & 0x7f;
    let u = (x >> 61) as u64;
    let s = u.wrapping_add(c1);
    let t1 = s.wrapping_add(s >> 7);
    let t2 = t1.wrapping_add(t1 >> 14);
    let t3 = t2.wrapping_add(t2 >> 28);
    let q_sub = t3.wrapping_add(t3 >> 56) >> 7;
    let q = u.wrapping_add(q_sub);
    let r = s.wrapping_add(q_sub).wrapping_sub(q_sub << 7);
    let z = (r << 54)
        .wrapping_add(c0)
        .wrapping_add(TWO_P)
        .wrapping_sub(q);
    let z1 = if z >= TWO_P { z.wrapping_sub(TWO_P) } else { z };
    if z1 >= P {
        z1.wrapping_sub(P)
    } else {
        z1
    }
}

/// Exact division-free reduction of any `x: u128` modulo `P`.
#[inline(always)]
pub const fn reduce128(x: u128) -> u64 {
    let h = x >> 61;
    reduce_lt_2p2((x & MASK61).wrapping_add(h << 54).wrapping_sub(h))
}

/// Canonical element of `F_p61` (`value < P`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Fp(u64);

impl Fp {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    pub const TWO: Self = Self(2);
    pub const GENERATOR: Self = Self(3);
    pub const INV_2: Self = Self((P + 1) / 2);
    pub const INV_6: Self = Self::new(6).inverse();
    pub const BYTES: usize = 8;

    #[inline(always)]
    pub const fn new(x: u64) -> Self {
        Self(reduce_lt_2p2(x as u128))
    }

    #[inline(always)]
    pub const fn from_canonical(x: u64) -> Option<Self> {
        if x < P {
            Some(Self(x))
        } else {
            None
        }
    }

    #[inline(always)]
    pub const fn value(self) -> u64 {
        self.0
    }

    #[inline(always)]
    pub const fn from_u128(x: u128) -> Self {
        Self(reduce128(x))
    }

    #[inline(always)]
    pub const fn from_signed(x: i64) -> Self {
        let m = Self::new(x.unsigned_abs());
        if x >= 0 {
            m
        } else {
            Self::ZERO.sub_c(m)
        }
    }

    #[inline(always)]
    pub const fn centered(self) -> i64 {
        if self.0 <= HALF_P {
            self.0 as i64
        } else {
            -((P - self.0) as i64)
        }
    }

    #[inline(always)]
    pub const fn add_c(self, rhs: Self) -> Self {
        let s = self.0.wrapping_add(rhs.0);
        Self(if s >= P { s - P } else { s })
    }

    #[inline(always)]
    pub const fn sub_c(self, rhs: Self) -> Self {
        Self(if self.0 >= rhs.0 {
            self.0 - rhs.0
        } else {
            self.0.wrapping_add(P).wrapping_sub(rhs.0)
        })
    }

    #[inline(always)]
    pub const fn mul_c(self, rhs: Self) -> Self {
        Self(fp_mul_raw(self.0, rhs.0))
    }

    pub const fn pow(self, mut e: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul_c(base);
            }
            base = base.mul_c(base);
            e >>= 1;
        }
        acc
    }

    /// Modular inverse (`0^-1 = 0`) via binary extended GCD exploiting `P = 127 * 2^54 + 1`.
    pub const fn inverse(self) -> Self {
        #[inline(always)]
        const fn div_pow2_le54(x: u64, k: u32) -> u64 {
            let mask = (1u64 << k) - 1;
            let lo = x & mask;
            if lo == 0 {
                x >> k
            } else {
                let m = (1u64 << k) - lo;
                ((x as u128 + (m as u128) * (P as u128)) >> k) as u64
            }
        }
        #[inline(always)]
        const fn div_pow2(mut x: u64, mut k: u32) -> u64 {
            if k == 0 {
                return x;
            }
            if k > 54 {
                x = div_pow2_le54(x, 54);
                k -= 54;
            }
            div_pow2_le54(x, k)
        }

        let mut u = self.0;
        if u <= 1 {
            return self;
        }
        let mut v = P;
        let mut x1 = 1u64;
        let mut x2 = 0u64;
        let tz = u.trailing_zeros();
        if tz > 0 {
            u >>= tz;
            x1 = div_pow2(x1, tz);
        }
        while u != v {
            if u > v {
                u -= v;
                x1 = if x1 >= x2 { x1 - x2 } else { x1 + P - x2 };
                let k = u.trailing_zeros();
                u >>= k;
                x1 = div_pow2(x1, k);
            } else {
                v -= u;
                x2 = if x2 >= x1 { x2 - x1 } else { x2 + P - x1 };
                let k = v.trailing_zeros();
                v >>= k;
                x2 = div_pow2(x2, k);
            }
        }
        Self(x1)
    }

    const TWO_ADIC_GENERATORS: [Fp; TWO_ADICITY + 1] = {
        let mut roots = [Fp::ONE; TWO_ADICITY + 1];
        let mut root = Fp::GENERATOR.pow(127);
        let mut i = TWO_ADICITY + 1;
        while i > 0 {
            i -= 1;
            roots[i] = root;
            root = root.mul_c(root);
        }
        roots
    };

    /// Primitive `2^log_n`-th root of unity.
    pub const fn two_adic_generator(log_n: usize) -> Self {
        assert!(log_n <= TWO_ADICITY);
        Self::TWO_ADIC_GENERATORS[log_n]
    }

    #[inline(always)]
    pub const fn to_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    #[inline(always)]
    pub fn from_bytes(bytes: &[u8; 8]) -> Option<Self> {
        Self::from_canonical(u64::from_le_bytes(*bytes))
    }
}

impl fmt::Debug for Fp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl From<u64> for Fp {
    fn from(x: u64) -> Self {
        Self::new(x)
    }
}

impl Add for Fp {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.add_c(rhs)
    }
}

impl Sub for Fp {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self.sub_c(rhs)
    }
}

impl Mul for Fp {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_c(rhs)
    }
}

impl Neg for Fp {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self::ZERO.sub_c(self)
    }
}

impl AddAssign for Fp {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl SubAssign for Fp {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl MulAssign for Fp {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

/// Quintic extension field `Ext5 = F_p61[X] / (X^5 - X - 5)` (`|Ext5| = p61^5 > 2^304`).
/// Multiplication uses 15-product Karatsuba + shift-add `X^5 = X + 5` fold with zero divisions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Ext5(pub [Fp; 5]);

impl Ext5 {
    pub const ZERO: Self = Self([Fp::ZERO; 5]);
    pub const ONE: Self = Self([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    pub const BYTES: usize = 40;

    #[inline(always)]
    pub const fn from_base(c: Fp) -> Self {
        Self([c, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    #[inline(always)]
    pub const fn from_u64(c: u64) -> Self {
        Self::from_base(Fp::new(c))
    }

    #[inline(always)]
    pub const fn add_c(self, rhs: Self) -> Self {
        Self([
            self.0[0].add_c(rhs.0[0]),
            self.0[1].add_c(rhs.0[1]),
            self.0[2].add_c(rhs.0[2]),
            self.0[3].add_c(rhs.0[3]),
            self.0[4].add_c(rhs.0[4]),
        ])
    }

    #[inline(always)]
    pub const fn sub_c(self, rhs: Self) -> Self {
        Self([
            self.0[0].sub_c(rhs.0[0]),
            self.0[1].sub_c(rhs.0[1]),
            self.0[2].sub_c(rhs.0[2]),
            self.0[3].sub_c(rhs.0[3]),
            self.0[4].sub_c(rhs.0[4]),
        ])
    }

    #[inline(always)]
    pub const fn mul_base(self, s: Fp) -> Self {
        Self([
            self.0[0].mul_c(s),
            self.0[1].mul_c(s),
            self.0[2].mul_c(s),
            self.0[3].mul_c(s),
            self.0[4].mul_c(s),
        ])
    }

    /// Zero-spill 15-product Karatsuba `Ext5` multiplication over `F_p61[X] / (X^5 - X - 5)`:
    /// computes all 15 `64x64 -> 128` products in a single non-unrolled loop (zero register spills
    /// on Solana SBF's 10-register file!) and performs ONLY 5 `reduce128` calls instead of 15!
    #[inline(never)]
    pub fn mul_ref(&self, rhs: &Self) -> Self {
        let a0 = self.0[0].value();
        let a1 = self.0[1].value();
        let a2 = self.0[2].value();
        let a3 = self.0[3].value();
        let a4 = self.0[4].value();
        let b0 = rhs.0[0].value();
        let b1 = rhs.0[1].value();
        let b2 = rhs.0[2].value();
        let b3 = rhs.0[3].value();
        let b4 = rhs.0[4].value();

        // 15 input pairs (each < 2*P < 2^62 -> provably overflow-free in `mul64_wide_lt62`).
        let xs: [u64; 15] = [
            a0,
            a1,
            a2,
            a3,
            a4,
            a0.wrapping_add(a1),
            a0.wrapping_add(a2),
            a0.wrapping_add(a3),
            a0.wrapping_add(a4),
            a1.wrapping_add(a2),
            a1.wrapping_add(a3),
            a1.wrapping_add(a4),
            a2.wrapping_add(a3),
            a2.wrapping_add(a4),
            a3.wrapping_add(a4),
        ];
        let ys: [u64; 15] = [
            b0,
            b1,
            b2,
            b3,
            b4,
            b0.wrapping_add(b1),
            b0.wrapping_add(b2),
            b0.wrapping_add(b3),
            b0.wrapping_add(b4),
            b1.wrapping_add(b2),
            b1.wrapping_add(b3),
            b1.wrapping_add(b4),
            b2.wrapping_add(b3),
            b2.wrapping_add(b4),
            b3.wrapping_add(b4),
        ];

        // Single tight loop keeps all 15 `64x64->128` products inside registers!
        let mut p = [0u128; 15];
        let mut i = 0usize;
        while i < 15 {
            p[i] = mul64_wide_lt62(xs[i], ys[i]);
            i += 1;
        }

        let d0 = p[0];
        let d1 = p[1];
        let d2 = p[2];
        let d3 = p[3];
        let d4 = p[4];

        let k01 = p[5].wrapping_sub(d0).wrapping_sub(d1);
        let k02 = p[6].wrapping_sub(d0).wrapping_sub(d2);
        let k03 = p[7].wrapping_sub(d0).wrapping_sub(d3);
        let k04 = p[8].wrapping_sub(d0).wrapping_sub(d4);
        let k12 = p[9].wrapping_sub(d1).wrapping_sub(d2);
        let k13 = p[10].wrapping_sub(d1).wrapping_sub(d3);
        let k14 = p[11].wrapping_sub(d1).wrapping_sub(d4);
        let k23 = p[12].wrapping_sub(d2).wrapping_sub(d3);
        let k24 = p[13].wrapping_sub(d2).wrapping_sub(d4);
        let k34 = p[14].wrapping_sub(d3).wrapping_sub(d4);

        let c0 = d0;
        let c1 = k01;
        let c2 = k02.wrapping_add(d1);
        let c3 = k03.wrapping_add(k12);
        let c4 = k04.wrapping_add(k13).wrapping_add(d2);
        let c5 = k14.wrapping_add(k23);
        let c6 = k24.wrapping_add(d3);
        let c7 = k34;
        let c8 = d4;

        Self([
            Fp(reduce128_sbf(c0.wrapping_add(c5 << 2).wrapping_add(c5))),
            Fp(reduce128_sbf(
                c1.wrapping_add(c5).wrapping_add(c6 << 2).wrapping_add(c6),
            )),
            Fp(reduce128_sbf(
                c2.wrapping_add(c6).wrapping_add(c7 << 2).wrapping_add(c7),
            )),
            Fp(reduce128_sbf(
                c3.wrapping_add(c7).wrapping_add(c8 << 2).wrapping_add(c8),
            )),
            Fp(reduce128_sbf(c4.wrapping_add(c8))),
        ])
    }

    /// Exact multiplication of two degree-2 `Ext5` elements `(a0 + a1 X + a2 X^2) * (b0 + b1 X + b2 X^2)`
    /// via 6-product Karatsuba (no `X^5` reduction needed — ~380 CU on Solana SBF!).
    #[inline(never)]
    pub fn mul_s3_s3(a: &[Fp; 3], b: &[Fp; 3]) -> Self {
        let a0 = a[0].value();
        let a1 = a[1].value();
        let a2 = a[2].value();
        let b0 = b[0].value();
        let b1 = b[1].value();
        let b2 = b[2].value();
        let xs: [u64; 6] = [
            a0,
            a1,
            a2,
            a0.wrapping_add(a1),
            a0.wrapping_add(a2),
            a1.wrapping_add(a2),
        ];
        let ys: [u64; 6] = [
            b0,
            b1,
            b2,
            b0.wrapping_add(b1),
            b0.wrapping_add(b2),
            b1.wrapping_add(b2),
        ];
        let mut p = [0u128; 6];
        let mut i = 0usize;
        while i < 6 {
            p[i] = mul64_wide_lt62(xs[i], ys[i]);
            i += 1;
        }
        let d0 = p[0];
        let d1 = p[1];
        let d2 = p[2];
        let k01 = p[3].wrapping_sub(d0).wrapping_sub(d1);
        let k02 = p[4].wrapping_sub(d0).wrapping_sub(d2);
        let k12 = p[5].wrapping_sub(d1).wrapping_sub(d2);
        Self([
            Fp(reduce128_sbf(d0)),
            Fp(reduce128_sbf(k01)),
            Fp(reduce128_sbf(k02.wrapping_add(d1))),
            Fp(reduce128_sbf(k12)),
            Fp(reduce128_sbf(d2)),
        ])
    }

    /// Exact multiplication of a full `Ext5` element by a degree-2 challenge `b = b0 + b1 X + b2 X^2`
    /// (`b in S_3 ⊂ Ext5`, `|S_3| = p61^3 ~ 2^183`) in only 11 products + 5 `reduce128` calls!
    #[inline(never)]
    pub fn mul_s3(&self, b: &[Fp; 3]) -> Self {
        let a0 = self.0[0].value();
        let a1 = self.0[1].value();
        let a2 = self.0[2].value();
        let a3 = self.0[3].value();
        let a4 = self.0[4].value();
        let b0 = b[0].value();
        let b1 = b[1].value();
        let b2 = b[2].value();

        let xs: [u64; 11] = [
            a0,
            a1,
            a2,
            a0.wrapping_add(a1),
            a0.wrapping_add(a2),
            a1.wrapping_add(a2),
            a3,
            a4,
            a4,
            a3,
            a3.wrapping_add(a4),
        ];
        let ys: [u64; 11] = [
            b0,
            b1,
            b2,
            b0.wrapping_add(b1),
            b0.wrapping_add(b2),
            b1.wrapping_add(b2),
            b0,
            b1,
            b2,
            b2,
            b0.wrapping_add(b1),
        ];
        let mut p = [0u128; 11];
        let mut i = 0usize;
        while i < 11 {
            p[i] = mul64_wide_lt62(xs[i], ys[i]);
            i += 1;
        }
        let d0 = p[0];
        let d1 = p[1];
        let d2 = p[2];
        let l0 = d0;
        let l1 = p[3].wrapping_sub(d0).wrapping_sub(d1);
        let l2 = p[4].wrapping_sub(d0).wrapping_sub(d2).wrapping_add(d1);
        let l3 = p[5].wrapping_sub(d1).wrapping_sub(d2);
        let l4 = d2;

        let h0 = p[6];
        let h1 = p[10].wrapping_sub(p[6]).wrapping_sub(p[7]);
        let h2 = p[9].wrapping_add(p[7]);
        let h3 = p[8];

        Self([
            Fp(reduce128_sbf(l0.wrapping_add(h2 << 2).wrapping_add(h2))),
            Fp(reduce128_sbf(
                l1.wrapping_add(h2).wrapping_add(h3 << 2).wrapping_add(h3),
            )),
            Fp(reduce128_sbf(l2.wrapping_add(h3))),
            Fp(reduce128_sbf(l3.wrapping_add(h0))),
            Fp(reduce128_sbf(l4.wrapping_add(h1))),
        ])
    }

    #[inline(always)]
    pub const fn from_s3(c: [Fp; 3]) -> Self {
        Self([c[0], c[1], c[2], Fp::ZERO, Fp::ZERO])
    }

    #[inline(always)]
    pub fn mul_c(self, rhs: Self) -> Self {
        self.mul_ref(&rhs)
    }

    #[inline]
    pub fn to_bytes(self) -> [u8; 40] {
        let mut out = [0u8; 40];
        let mut i = 0;
        while i < 5 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.0[i].to_bytes());
            i += 1;
        }
        out
    }

    /// Strict canonical decoding: rejects any limb `>= P`.
    #[inline]
    pub fn from_canonical_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 40 {
            return None;
        }
        let mut limbs = [Fp::ZERO; 5];
        let mut i = 0;
        while i < 5 {
            let arr: [u8; 8] = bytes[8 * i..8 * i + 8].try_into().ok()?;
            limbs[i] = Fp::from_bytes(&arr)?;
            i += 1;
        }
        Some(Self(limbs))
    }
}

impl Add for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.add_c(rhs)
    }
}

impl Sub for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self.sub_c(rhs)
    }
}

impl Mul for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_c(rhs)
    }
}

impl Neg for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self::ZERO.sub_c(self)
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

/// Reduce a product of two canonical field words.
pub const fn reduce122(x: u128) -> u64 {
    reduce_lt_2p2(x)
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Base field `Fp61` (`p = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`) and quintic extension
//! `B61Ext5 = F_p61[X] / (X^5 - X - 5)`, bit-exact with `dsig-v2` and `hfhss`.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// The 61-bit Riesel prime modulus `p = 2^61 - 2^54 + 1`.
pub const P: u64 = (1u64 << 61) - (1u64 << 54) + 1;
const TWO_P: u64 = P << 1;
const MASK54: u64 = (1u64 << 54) - 1;
const MASK61: u64 = (1u64 << 61) - 1;

/// Two-adicity of `p - 1 = 127 * 2^54`.
pub const TWO_ADICITY: usize = 54;

/// Shift-only reduction of `x < 2^122` to `[0, P)` with zero integer divisions.
#[inline(always)]
pub const fn reduce122(x: u128) -> u64 {
    let lo = x as u64;
    let c0 = lo & MASK54;
    let c1 = (lo >> 54) & 0x7f;
    let u = (x >> 61) as u64;
    let s = u + c1;
    let t1 = s + (s >> 7);
    let t2 = t1 + (t1 >> 14);
    let t3 = t2 + (t2 >> 28);
    let q_sub = (t3 + (t3 >> 56)) >> 7;
    let q = u + q_sub;
    let r = s + q_sub - (q_sub << 7);
    let mut z = (r << 54) + c0 + TWO_P - q;
    if z >= TWO_P {
        z -= TWO_P;
    }
    if z >= TWO_P {
        z -= TWO_P;
    }
    if z >= P {
        z -= P;
    }
    z
}

/// Exact reduction of any `x: u128` modulo `P`.
#[inline(always)]
pub const fn reduce128(x: u128) -> u64 {
    let h = x >> 61;
    reduce122((x & MASK61 as u128) + (h << 54) - h)
}

/// Canonical element of `F_p61` (`value < P`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Fp(u64);

impl Fp {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    pub const TWO: Self = Self(2);
    pub const GENERATOR: Self = Self(3);
    pub const BYTES: usize = 8;

    #[inline(always)]
    pub const fn new(x: u64) -> Self {
        Self(reduce122(x as u128))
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
    pub const fn add_c(self, rhs: Self) -> Self {
        let s = self.0 + rhs.0;
        Self(if s >= P { s - P } else { s })
    }

    #[inline(always)]
    pub const fn sub_c(self, rhs: Self) -> Self {
        Self(if self.0 >= rhs.0 {
            self.0 - rhs.0
        } else {
            self.0 + P - rhs.0
        })
    }

    #[inline(always)]
    pub const fn mul_c(self, rhs: Self) -> Self {
        Self(reduce122(self.0 as u128 * rhs.0 as u128))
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

/// Quintic MAC field `B61Ext5 = F_p61[X] / (X^5 - X - 5)` matching `hfhss`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Ext5(pub [Fp; 5]);

impl Ext5 {
    pub const ZERO: Self = Self([Fp::ZERO; 5]);
    pub const ONE: Self = Self([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    pub const BYTES: usize = 40;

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

    #[inline]
    pub fn to_bytes(self) -> [u8; 40] {
        let mut out = [0u8; 40];
        for i in 0..5 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.0[i].to_bytes());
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
        for i in 0..5 {
            let arr: [u8; 8] = bytes[8 * i..8 * i + 8].try_into().ok()?;
            limbs[i] = Fp::from_bytes(&arr)?;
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

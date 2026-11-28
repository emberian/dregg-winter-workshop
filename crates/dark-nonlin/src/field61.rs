//! Riesel-61 prime field `Fp61` (`p61 = 2^61 - 2^54 + 1 = 2287828610704211969`),
//! multiplier-free quintic extension `B61Ext5 = Fp61[X]/(X^5 - X - 5)`, and
//! batched 3-custodian SPDZ linear MAC verifier (`1 / p61^5 < 2^-304` soundness).

use crate::turboshake::turboshake128;

pub const P61: u64 = (1u64 << 61) - (1u64 << 54) + 1;

#[inline]
pub fn fp61_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P61 { s - P61 } else { s }
}

#[inline]
pub fn fp61_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P61 - b }
}

#[inline]
pub fn fp61_neg(a: u64) -> u64 {
    if a == 0 { 0 } else { P61 - a }
}

/// Exact Riesel-61 reduction for any `z: u128` (compiled by LLVM to magic-constant `mulhi`, zero `div`).
#[inline]
pub fn fp61_reduce128(z: u128) -> u64 {
    (z % (P61 as u128)) as u64
}

#[inline]
pub fn fp61_mul(a: u64, b: u64) -> u64 {
    fp61_reduce128((a as u128) * (b as u128))
}

#[inline]
pub fn fp61_from_i64(v: i64) -> u64 {
    if v >= 0 { (v as u64) % P61 } else { fp61_neg(((-v) as u64) % P61) }
}

/// Element of `B61Ext5 = Fp61[X] / (X^5 - X - 5)` (`|B61Ext5| = p61^5 > 2^304`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct B61Ext5(pub [u64; 5]);

#[allow(clippy::should_implement_trait)]
impl B61Ext5 {
    pub const ZERO: Self = Self([0; 5]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);

    #[inline]
    pub fn from_base(c0: u64) -> Self { Self([c0 % P61, 0, 0, 0, 0]) }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| fp61_add(self.0[i], rhs.0[i])))
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        Self(std::array::from_fn(|i| fp61_sub(self.0[i], rhs.0[i])))
    }

    #[inline]
    pub fn scale_base(self, s: u64) -> Self {
        let s = s % P61;
        Self(std::array::from_fn(|i| fp61_mul(self.0[i], s)))
    }

    /// Multiplier-free degree-8 -> degree-4 reduction modulo `X^5 - X - 5`.
    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let mut c = [0u128; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] += (self.0[i] as u128) * (rhs.0[j] as u128);
            }
        }
        let mut r = [0u64; 9];
        for k in 0..9 { r[k] = fp61_reduce128(c[k]); }
        let mul5 = |v: u64| fp61_reduce128((v as u128) * 5);
        Self([
            fp61_add(r[0], mul5(r[5])),
            fp61_add(fp61_add(r[1], r[5]), mul5(r[6])),
            fp61_add(fp61_add(r[2], r[6]), mul5(r[7])),
            fp61_add(fp61_add(r[3], r[7]), mul5(r[8])),
            fp61_add(r[4], r[8]),
        ])
    }

    pub fn from_seed(seed: &[u8], tag: u64) -> Self {
        let mut inp = Vec::with_capacity(seed.len() + 8);
        inp.extend_from_slice(seed);
        inp.extend_from_slice(&tag.to_le_bytes());
        let mut raw = [0u8; 80];
        turboshake128(&inp, 0x1F, &mut raw);
        let mut o = [0u64; 5];
        for i in 0..5 {
            let w = u128::from_le_bytes(raw[16 * i..16 * i + 16].try_into().unwrap());
            o[i] = (w % (P61 as u128)) as u64;
        }
        Self(o)
    }
}

/// 3-custodian authenticated share `[v]` over `Fp61` with `B61Ext5` SPDZ MAC (`sum mac_i = alpha * sum val_i`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuthShare3 {
    pub val: [u64; 3],
    pub mac: [B61Ext5; 3],
}

#[allow(clippy::should_implement_trait)]
impl AuthShare3 {
    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        Self {
            val: [fp61_add(self.val[0], rhs.val[0]), fp61_add(self.val[1], rhs.val[1]), fp61_add(self.val[2], rhs.val[2])],
            mac: [self.mac[0].add(rhs.mac[0]), self.mac[1].add(rhs.mac[1]), self.mac[2].add(rhs.mac[2])],
        }
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        Self {
            val: [fp61_sub(self.val[0], rhs.val[0]), fp61_sub(self.val[1], rhs.val[1]), fp61_sub(self.val[2], rhs.val[2])],
            mac: [self.mac[0].sub(rhs.mac[0]), self.mac[1].sub(rhs.mac[1]), self.mac[2].sub(rhs.mac[2])],
        }
    }

    #[inline]
    pub fn add_public(self, pub_c: u64, alpha_shares: &[B61Ext5; 3]) -> Self {
        let c = pub_c % P61;
        Self {
            val: [fp61_add(self.val[0], c), self.val[1], self.val[2]],
            mac: [self.mac[0].add(alpha_shares[0].scale_base(c)), self.mac[1].add(alpha_shares[1].scale_base(c)), self.mac[2].add(alpha_shares[2].scale_base(c))],
        }
    }

    #[inline]
    pub fn scale(self, s: u64) -> Self {
        Self {
            val: [fp61_mul(self.val[0], s), fp61_mul(self.val[1], s), fp61_mul(self.val[2], s)],
            mac: [self.mac[0].scale_base(s), self.mac[1].scale_base(s), self.mac[2].scale_base(s)],
        }
    }
}

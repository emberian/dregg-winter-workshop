// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Constant-time 8-limb radix-2^56 Goldilocks Solinas prime field `F_p`,
//! `p = 2^448 - 2^224 - 1`.
//!
//! Uses streaming-carry pair-by-pair 4+4 Karatsuba multiplication and squaring
//! with explicit wrapping arithmetic so `[profile.release] overflow-checks = true`
//! emits zero overflow branches, register pressure stays minimal on host x86_64/aarch64,
//! and SBPFv3 keeps every stack frame strictly `< 1,024 B` with zero `__multi3` calls.

use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use zeroize::Zeroize;

const MASK56: u64 = (1u64 << 56) - 1;

/// `2 * p` in radix 2^56.
const TWO_P: [u64; 8] = [
    MASK56 << 1,
    MASK56 << 1,
    MASK56 << 1,
    MASK56 << 1,
    (MASK56 - 1) << 1,
    MASK56 << 1,
    MASK56 << 1,
    MASK56 << 1,
];

/// `4 * p` in radix 2^56.
const FOUR_P: [u64; 8] = [
    MASK56 << 2,
    MASK56 << 2,
    MASK56 << 2,
    MASK56 << 2,
    (MASK56 - 1) << 2,
    MASK56 << 2,
    MASK56 << 2,
    MASK56 << 2,
];

/// Exact 64x64 -> 128 unsigned widening multiply.
///
/// On host targets (`x86_64`/`aarch64`), lowers to a single hardware `mul`/`mulx`/`umulh`.
/// On SBPFv3 (`target_os = "solana"`), uses four native 1-cycle `mul64` instructions on
/// 32-bit halves so LLVM never emits software `__multi3` calls.
#[inline(always)]
pub(crate) fn mul_wide(x: u64, y: u64) -> u128 {
    (x as u128).wrapping_mul(y as u128)
}

/// An element of `F_p`, `p = 2^448 - 2^224 - 1`, stored in 8 little-endian radix-2^56 limbs.
///
/// Normalized outputs (`from_*`, `add`, `sub`, `neg`, `mul`, `sqr`, `mul_u64`) satisfy
/// `l[i] <= 2^56 + 16`. `mul` and `sqr` additionally accept unreduced limbs up to `< 2^59`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FieldElement(pub(crate) [u64; 8]);

impl Zeroize for FieldElement {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl FieldElement {
    pub(crate) const ZERO: Self = Self([0; 8]);
    pub(crate) const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0]);
    pub(crate) const MINUS_ONE: Self = Self([
        MASK56 - 1,
        MASK56,
        MASK56,
        MASK56,
        MASK56 - 1,
        MASK56,
        MASK56,
        MASK56,
    ]);

    /// `d = -39081 mod p` (untwisted Ed448 curve parameter).
    pub(crate) const EDWARDS_D: Self = Self([
        0xffffffffff6756,
        0xffffffffffffff,
        0xffffffffffffff,
        0xffffffffffffff,
        0xfffffffffffffe,
        0xffffffffffffff,
        0xffffffffffffff,
        0xffffffffffffff,
    ]);

    /// `1 - 2d = 78163` (used in RFC 9380/9496 Decaf448 map-to-curve).
    pub(crate) const ONE_MINUS_TWO_D: Self = Self([78163, 0, 0, 0, 0, 0, 0, 0]);

    /// `sqrt(-d) = sqrt(39081) mod p` (canonical even root used by Decaf448).
    pub(crate) const DECAF_FACTOR: Self = Self([
        0x42ef0f45572736,
        0x7bf6aa20ce5296,
        0xf4fd6eded26033,
        0x968c14ba839a66,
        0xb8d54b64a2d780,
        0x6aa0a1f1a7b8a5,
        0x683bf68d722fa2,
        0x22d962fbeb24f7,
    ]);

    pub(crate) const fn from_limbs(limbs: [u64; 8]) -> Self {
        Self(limbs)
    }

    pub(crate) const fn from_u64(v: u64) -> Self {
        Self([v & MASK56, v >> 56, 0, 0, 0, 0, 0, 0])
    }

    #[inline(always)]
    fn unpack_56(bytes: &[u8; 56]) -> [u64; 8] {
        let mut l = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            let off = i * 7;
            l[i] = (bytes[off] as u64)
                | ((bytes[off + 1] as u64) << 8)
                | ((bytes[off + 2] as u64) << 16)
                | ((bytes[off + 3] as u64) << 24)
                | ((bytes[off + 4] as u64) << 32)
                | ((bytes[off + 5] as u64) << 40)
                | ((bytes[off + 6] as u64) << 48);
            i += 1;
        }
        l
    }

    /// Decode 56 little-endian bytes, rejecting any value `>= p`.
    #[inline]
    pub(crate) fn from_bytes_canonical(bytes: &[u8; 56]) -> (Self, Choice) {
        let l = Self::unpack_56(bytes);
        let mut c = (l[0].wrapping_add(1)) >> 56;
        c = (l[1].wrapping_add(c)) >> 56;
        c = (l[2].wrapping_add(c)) >> 56;
        c = (l[3].wrapping_add(c)) >> 56;
        c = (l[4].wrapping_add(c).wrapping_add(1)) >> 56;
        c = (l[5].wrapping_add(c)) >> 56;
        c = (l[6].wrapping_add(c)) >> 56;
        c = (l[7].wrapping_add(c)) >> 56;
        let is_canonical = Choice::from((c ^ 1) as u8);
        (Self(l), is_canonical)
    }

    /// Decode 56 little-endian bytes and reduce modulo `p` (for X448 and Decaf448 Elligator).
    #[inline]
    pub(crate) fn from_bytes_mod_p(bytes: &[u8; 56]) -> Self {
        let mut l = Self::unpack_56(bytes);
        Self::weak_reduce(&mut l);
        Self(l)
    }

    /// Canonicalize modulo `p` and serialize as 56 little-endian bytes.
    #[cfg_attr(target_os = "solana", inline(never))]
    #[cfg_attr(not(target_os = "solana"), inline)]
    pub(crate) fn to_bytes(&self) -> [u8; 56] {
        let mut l = self.0;
        Self::weak_reduce(&mut l);

        let mut d = [0u64; 8];
        let s0 = l[0].wrapping_add(1);
        d[0] = s0 & MASK56;
        let s1 = l[1].wrapping_add(s0 >> 56);
        d[1] = s1 & MASK56;
        let s2 = l[2].wrapping_add(s1 >> 56);
        d[2] = s2 & MASK56;
        let s3 = l[3].wrapping_add(s2 >> 56);
        d[3] = s3 & MASK56;
        let s4 = l[4].wrapping_add(s3 >> 56).wrapping_add(1);
        d[4] = s4 & MASK56;
        let s5 = l[5].wrapping_add(s4 >> 56);
        d[5] = s5 & MASK56;
        let s6 = l[6].wrapping_add(s5 >> 56);
        d[6] = s6 & MASK56;
        let s7 = l[7].wrapping_add(s6 >> 56);
        d[7] = s7 & MASK56;
        let carry = s7 >> 56;

        let mask = 0u64.wrapping_sub(carry);
        let mut i = 0;
        while i < 8 {
            l[i] = (l[i] & !mask) | (d[i] & mask);
            i += 1;
        }

        let mut out = [0u8; 56];
        let mut idx = 0;
        while idx < 8 {
            let v = l[idx];
            let off = idx * 7;
            out[off] = v as u8;
            out[off + 1] = (v >> 8) as u8;
            out[off + 2] = (v >> 16) as u8;
            out[off + 3] = (v >> 24) as u8;
            out[off + 4] = (v >> 32) as u8;
            out[off + 5] = (v >> 40) as u8;
            out[off + 6] = (v >> 48) as u8;
            idx += 1;
        }
        out
    }

    #[inline(always)]
    fn weak_reduce(l: &mut [u64; 8]) {
        let c7 = l[7] >> 56;
        l[7] &= MASK56;
        let t0 = l[0].wrapping_add(c7);
        l[0] = t0 & MASK56;
        let t1 = l[1].wrapping_add(t0 >> 56);
        l[1] = t1 & MASK56;
        let t2 = l[2].wrapping_add(t1 >> 56);
        l[2] = t2 & MASK56;
        let t3 = l[3].wrapping_add(t2 >> 56);
        l[3] = t3 & MASK56;
        let t4 = l[4].wrapping_add(t3 >> 56).wrapping_add(c7);
        l[4] = t4 & MASK56;
        let t5 = l[5].wrapping_add(t4 >> 56);
        l[5] = t5 & MASK56;
        let t6 = l[6].wrapping_add(t5 >> 56);
        l[6] = t6 & MASK56;
        l[7] = l[7].wrapping_add(t6 >> 56);
    }

    #[inline(always)]
    pub(crate) fn add_raw(&self, rhs: &Self) -> Self {
        Self([
            self.0[0].wrapping_add(rhs.0[0]),
            self.0[1].wrapping_add(rhs.0[1]),
            self.0[2].wrapping_add(rhs.0[2]),
            self.0[3].wrapping_add(rhs.0[3]),
            self.0[4].wrapping_add(rhs.0[4]),
            self.0[5].wrapping_add(rhs.0[5]),
            self.0[6].wrapping_add(rhs.0[6]),
            self.0[7].wrapping_add(rhs.0[7]),
        ])
    }

    #[inline(always)]
    pub(crate) fn double_raw(&self) -> Self {
        Self([
            self.0[0].wrapping_add(self.0[0]),
            self.0[1].wrapping_add(self.0[1]),
            self.0[2].wrapping_add(self.0[2]),
            self.0[3].wrapping_add(self.0[3]),
            self.0[4].wrapping_add(self.0[4]),
            self.0[5].wrapping_add(self.0[5]),
            self.0[6].wrapping_add(self.0[6]),
            self.0[7].wrapping_add(self.0[7]),
        ])
    }

    #[inline(always)]
    pub(crate) fn sub_raw(&self, rhs: &Self) -> Self {
        Self([
            self.0[0].wrapping_add(FOUR_P[0]).wrapping_sub(rhs.0[0]),
            self.0[1].wrapping_add(FOUR_P[1]).wrapping_sub(rhs.0[1]),
            self.0[2].wrapping_add(FOUR_P[2]).wrapping_sub(rhs.0[2]),
            self.0[3].wrapping_add(FOUR_P[3]).wrapping_sub(rhs.0[3]),
            self.0[4].wrapping_add(FOUR_P[4]).wrapping_sub(rhs.0[4]),
            self.0[5].wrapping_add(FOUR_P[5]).wrapping_sub(rhs.0[5]),
            self.0[6].wrapping_add(FOUR_P[6]).wrapping_sub(rhs.0[6]),
            self.0[7].wrapping_add(FOUR_P[7]).wrapping_sub(rhs.0[7]),
        ])
    }

    #[inline(always)]
    pub(crate) fn add(&self, rhs: &Self) -> Self {
        let mut l = [
            self.0[0].wrapping_add(rhs.0[0]),
            self.0[1].wrapping_add(rhs.0[1]),
            self.0[2].wrapping_add(rhs.0[2]),
            self.0[3].wrapping_add(rhs.0[3]),
            self.0[4].wrapping_add(rhs.0[4]),
            self.0[5].wrapping_add(rhs.0[5]),
            self.0[6].wrapping_add(rhs.0[6]),
            self.0[7].wrapping_add(rhs.0[7]),
        ];
        Self::weak_reduce(&mut l);
        Self(l)
    }

    #[inline(always)]
    pub(crate) fn double(&self) -> Self {
        let mut l = [
            self.0[0].wrapping_add(self.0[0]),
            self.0[1].wrapping_add(self.0[1]),
            self.0[2].wrapping_add(self.0[2]),
            self.0[3].wrapping_add(self.0[3]),
            self.0[4].wrapping_add(self.0[4]),
            self.0[5].wrapping_add(self.0[5]),
            self.0[6].wrapping_add(self.0[6]),
            self.0[7].wrapping_add(self.0[7]),
        ];
        Self::weak_reduce(&mut l);
        Self(l)
    }

    #[inline(always)]
    pub(crate) fn sub(&self, rhs: &Self) -> Self {
        let mut l = [
            self.0[0].wrapping_add(TWO_P[0]).wrapping_sub(rhs.0[0]),
            self.0[1].wrapping_add(TWO_P[1]).wrapping_sub(rhs.0[1]),
            self.0[2].wrapping_add(TWO_P[2]).wrapping_sub(rhs.0[2]),
            self.0[3].wrapping_add(TWO_P[3]).wrapping_sub(rhs.0[3]),
            self.0[4].wrapping_add(TWO_P[4]).wrapping_sub(rhs.0[4]),
            self.0[5].wrapping_add(TWO_P[5]).wrapping_sub(rhs.0[5]),
            self.0[6].wrapping_add(TWO_P[6]).wrapping_sub(rhs.0[6]),
            self.0[7].wrapping_add(TWO_P[7]).wrapping_sub(rhs.0[7]),
        ];
        Self::weak_reduce(&mut l);
        Self(l)
    }

    #[inline(always)]
    pub(crate) fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    /// Multiply by a small unsigned constant `k < 2^32`.
    #[inline]
    pub(crate) fn mul_u64(&self, k: u64) -> Self {
        let mut out = [0u64; 8];
        let mut c: u128 = 0;
        let mut i = 0;
        while i < 8 {
            let t = mul_wide(self.0[i], k).wrapping_add(c);
            out[i] = (t as u64) & MASK56;
            c = t >> 56;
            i += 1;
        }
        let cu = c as u64;
        out[0] = out[0].wrapping_add(cu);
        out[4] = out[4].wrapping_add(cu);
        Self::weak_reduce(&mut out);
        Self(out)
    }

    /// Multiply by `-k` mod `p` for small `k < 2^32`.
    #[inline]
    pub(crate) fn mul_neg_u64(&self, k: u64) -> Self {
        self.mul_u64(k).neg()
    }

    /// Low-spill single-accumulator 4+4 Goldilocks Karatsuba field multiplication.
    ///
    /// Computes the two shared half-products (`L_lo` = 4 terms, `S_hi` = 3 terms) first, then
    /// streams the low half `l0..l3` and high half `l4..l7` each with ONE live `u128` accumulator
    /// (`48` `mul`s total, minimal register pressure on x86-64/aarch64).
    #[inline]
    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        let a = &self.0;
        let b = &rhs.0;

        let sa = [
            a[0].wrapping_add(a[4]),
            a[1].wrapping_add(a[5]),
            a[2].wrapping_add(a[6]),
            a[3].wrapping_add(a[7]),
        ];
        let sb = [
            b[0].wrapping_add(b[4]),
            b[1].wrapping_add(b[5]),
            b[2].wrapping_add(b[6]),
            b[3].wrapping_add(b[7]),
        ];

        // Shared products used by both low and high halves:
        // L_lo[0..4] = low 4 diagonals of a[0..4] * b[0..4]
        let ll0 = mul_wide(a[0], b[0]);
        let ll1 = mul_wide(a[0], b[1]).wrapping_add(mul_wide(a[1], b[0]));
        let ll2 = mul_wide(a[0], b[2])
            .wrapping_add(mul_wide(a[1], b[1]))
            .wrapping_add(mul_wide(a[2], b[0]));
        let ll3 = mul_wide(a[0], b[3])
            .wrapping_add(mul_wide(a[1], b[2]))
            .wrapping_add(mul_wide(a[2], b[1]))
            .wrapping_add(mul_wide(a[3], b[0]));

        // S_hi[0..3] = upper 3 diagonals (deg 4..6) of sa[0..4] * sb[0..4]
        let sh0 = mul_wide(sa[1], sb[3])
            .wrapping_add(mul_wide(sa[2], sb[2]))
            .wrapping_add(mul_wide(sa[3], sb[1]));
        let sh1 = mul_wide(sa[2], sb[3]).wrapping_add(mul_wide(sa[3], sb[2]));
        let sh2 = mul_wide(sa[3], sb[3]);

        // Low half l0..l3 = L_lo + H_lo + S_hi - L_hi (single live u128 accumulator)
        let t0 = ll0
            .wrapping_add(mul_wide(a[4], b[4]))
            .wrapping_add(sh0)
            .wrapping_sub(mul_wide(a[1], b[3]))
            .wrapping_sub(mul_wide(a[2], b[2]))
            .wrapping_sub(mul_wide(a[3], b[1]));
        let mut l0 = (t0 as u64) & MASK56;

        let t1 = (t0 >> 56)
            .wrapping_add(ll1)
            .wrapping_add(mul_wide(a[4], b[5]))
            .wrapping_add(mul_wide(a[5], b[4]))
            .wrapping_add(sh1)
            .wrapping_sub(mul_wide(a[2], b[3]))
            .wrapping_sub(mul_wide(a[3], b[2]));
        let mut l1 = (t1 as u64) & MASK56;

        let t2 = (t1 >> 56)
            .wrapping_add(ll2)
            .wrapping_add(mul_wide(a[4], b[6]))
            .wrapping_add(mul_wide(a[5], b[5]))
            .wrapping_add(mul_wide(a[6], b[4]))
            .wrapping_add(sh2)
            .wrapping_sub(mul_wide(a[3], b[3]));
        let mut l2 = (t2 as u64) & MASK56;

        let t3 = (t2 >> 56)
            .wrapping_add(ll3)
            .wrapping_add(mul_wide(a[4], b[7]))
            .wrapping_add(mul_wide(a[5], b[6]))
            .wrapping_add(mul_wide(a[6], b[5]))
            .wrapping_add(mul_wide(a[7], b[4]));
        let l3 = (t3 as u64) & MASK56;
        let c3 = t3 >> 56;

        // High half l4..l7 = S_lo - L_lo + H_hi + S_hi (single live u128 accumulator)
        let t4 = mul_wide(sa[0], sb[0])
            .wrapping_sub(ll0)
            .wrapping_add(sh0)
            .wrapping_add(mul_wide(a[5], b[7]))
            .wrapping_add(mul_wide(a[6], b[6]))
            .wrapping_add(mul_wide(a[7], b[5]));
        let mut l4 = (t4 as u64) & MASK56;

        let t5 = (t4 >> 56)
            .wrapping_add(mul_wide(sa[0], sb[1]))
            .wrapping_add(mul_wide(sa[1], sb[0]))
            .wrapping_sub(ll1)
            .wrapping_add(sh1)
            .wrapping_add(mul_wide(a[6], b[7]))
            .wrapping_add(mul_wide(a[7], b[6]));
        let mut l5 = (t5 as u64) & MASK56;

        let t6 = (t5 >> 56)
            .wrapping_add(mul_wide(sa[0], sb[2]))
            .wrapping_add(mul_wide(sa[1], sb[1]))
            .wrapping_add(mul_wide(sa[2], sb[0]))
            .wrapping_sub(ll2)
            .wrapping_add(sh2)
            .wrapping_add(mul_wide(a[7], b[7]));
        let mut l6 = (t6 as u64) & MASK56;

        let t7 = (t6 >> 56)
            .wrapping_add(mul_wide(sa[0], sb[3]))
            .wrapping_add(mul_wide(sa[1], sb[2]))
            .wrapping_add(mul_wide(sa[2], sb[1]))
            .wrapping_add(mul_wide(sa[3], sb[0]))
            .wrapping_sub(ll3);
        let l7 = (t7 as u64) & MASK56;
        let c7 = t7 >> 56;

        let u0 = (l0 as u128).wrapping_add(c7);
        l0 = (u0 as u64) & MASK56;
        let u1 = l1.wrapping_add((u0 >> 56) as u64);
        l1 = u1 & MASK56;
        l2 = l2.wrapping_add(u1 >> 56);

        let u4 = (l4 as u128).wrapping_add(c3).wrapping_add(c7);
        l4 = (u4 as u64) & MASK56;
        let u5 = l5.wrapping_add((u4 >> 56) as u64);
        l5 = u5 & MASK56;
        l6 = l6.wrapping_add(u5 >> 56);

        Self([l0, l1, l2, l3, l4, l5, l6, l7])
    }

    /// Low-spill single-accumulator 4+4 Goldilocks Karatsuba field squaring.
    ///
    /// Computes the shared `L_lo` (4 terms) and `S_hi` (3 terms) first, then streams
    /// `l0..l3` and `l4..l7` each with ONE live `u128` accumulator (`30` `mul`s total).
    #[inline]
    pub(crate) fn sqr(&self) -> Self {
        let a = &self.0;
        let s = [
            a[0].wrapping_add(a[4]),
            a[1].wrapping_add(a[5]),
            a[2].wrapping_add(a[6]),
            a[3].wrapping_add(a[7]),
        ];

        let ll0 = mul_wide(a[0], a[0]);
        let ll1 = mul_wide(a[0], a[1]) << 1;
        let ll2 = (mul_wide(a[0], a[2]) << 1).wrapping_add(mul_wide(a[1], a[1]));
        let ll3 = (mul_wide(a[0], a[3]).wrapping_add(mul_wide(a[1], a[2]))) << 1;

        let sh0 = (mul_wide(s[1], s[3]) << 1).wrapping_add(mul_wide(s[2], s[2]));
        let sh1 = mul_wide(s[2], s[3]) << 1;
        let sh2 = mul_wide(s[3], s[3]);

        // Low half l0..l3
        let t0 = ll0
            .wrapping_add(mul_wide(a[4], a[4]))
            .wrapping_add(sh0)
            .wrapping_sub(mul_wide(a[1], a[3]) << 1)
            .wrapping_sub(mul_wide(a[2], a[2]));
        let mut l0 = (t0 as u64) & MASK56;

        let t1 = (t0 >> 56)
            .wrapping_add(ll1)
            .wrapping_add(mul_wide(a[4], a[5]) << 1)
            .wrapping_add(sh1)
            .wrapping_sub(mul_wide(a[2], a[3]) << 1);
        let mut l1 = (t1 as u64) & MASK56;

        let t2 = (t1 >> 56)
            .wrapping_add(ll2)
            .wrapping_add(mul_wide(a[4], a[6]) << 1)
            .wrapping_add(mul_wide(a[5], a[5]))
            .wrapping_add(sh2)
            .wrapping_sub(mul_wide(a[3], a[3]));
        let mut l2 = (t2 as u64) & MASK56;

        let t3 = (t2 >> 56)
            .wrapping_add(ll3)
            .wrapping_add((mul_wide(a[4], a[7]).wrapping_add(mul_wide(a[5], a[6]))) << 1);
        let l3 = (t3 as u64) & MASK56;
        let c3 = t3 >> 56;

        // High half l4..l7
        let t4 = mul_wide(s[0], s[0])
            .wrapping_sub(ll0)
            .wrapping_add(sh0)
            .wrapping_add(mul_wide(a[5], a[7]) << 1)
            .wrapping_add(mul_wide(a[6], a[6]));
        let mut l4 = (t4 as u64) & MASK56;

        let t5 = (t4 >> 56)
            .wrapping_add(mul_wide(s[0], s[1]) << 1)
            .wrapping_sub(ll1)
            .wrapping_add(sh1)
            .wrapping_add(mul_wide(a[6], a[7]) << 1);
        let mut l5 = (t5 as u64) & MASK56;

        let t6 = (t5 >> 56)
            .wrapping_add(mul_wide(s[0], s[2]) << 1)
            .wrapping_add(mul_wide(s[1], s[1]))
            .wrapping_sub(ll2)
            .wrapping_add(sh2)
            .wrapping_add(mul_wide(a[7], a[7]));
        let mut l6 = (t6 as u64) & MASK56;

        let t7 = (t6 >> 56)
            .wrapping_add((mul_wide(s[0], s[3]).wrapping_add(mul_wide(s[1], s[2]))) << 1)
            .wrapping_sub(ll3);
        let l7 = (t7 as u64) & MASK56;
        let c7 = t7 >> 56;

        let u0 = (l0 as u128).wrapping_add(c7);
        l0 = (u0 as u64) & MASK56;
        let u1 = l1.wrapping_add((u0 >> 56) as u64);
        l1 = u1 & MASK56;
        l2 = l2.wrapping_add(u1 >> 56);

        let u4 = (l4 as u128).wrapping_add(c3).wrapping_add(c7);
        l4 = (u4 as u64) & MASK56;
        let u5 = l5.wrapping_add((u4 >> 56) as u64);
        l5 = u5 & MASK56;
        l6 = l6.wrapping_add(u5 >> 56);

        Self([l0, l1, l2, l3, l4, l5, l6, l7])
    }

    #[inline(always)]
    fn sqr_n_inplace(&mut self, n: usize) {
        let mut i = 0;
        while i < n {
            *self = self.sqr();
            i += 1;
        }
    }

    /// Compute `self^((p - 3) / 4)` using an optimal Goldilocks addition chain
    /// (`445` squarings + `13` multiplications, constant-time, minimal live slots).
    #[cfg_attr(target_os = "solana", inline(never))]
    pub(crate) fn pow_p_minus_3_div_4(&self) -> Self {
        let mut t = self.sqr().mul(self); // x2 = 2^2 - 1
        t = t.sqr().mul(self); // x3 = 2^3 - 1
        let mut u = t;
        u.sqr_n_inplace(3);
        let x6 = u.mul(&t); // x6 = 2^6 - 1

        t = x6;
        t.sqr_n_inplace(6);
        t = t.mul(&x6); // x12

        u = t;
        u.sqr_n_inplace(12);
        t = u.mul(&t); // x24

        u = t;
        u.sqr_n_inplace(24);
        t = u.mul(&t); // x48

        t.sqr_n_inplace(6);
        t = t.mul(&x6); // x54
        t = t.sqr().mul(self); // x55

        u = t;
        u.sqr_n_inplace(55);
        t = u.mul(&t); // x110
        t = t.sqr().mul(self); // x111

        u = t;
        u.sqr_n_inplace(111);
        let x222 = u.mul(&t); // x222 = 2^222 - 1

        t = x222.sqr().mul(self); // x223 = 2^223 - 1
        t.sqr_n_inplace(223);
        t.mul(&x222)
    }

    /// Constant-time multiplicative inverse (`0` maps to `0`).
    #[cfg_attr(target_os = "solana", inline(never))]
    pub(crate) fn invert(&self) -> Self {
        let t = self.pow_p_minus_3_div_4();
        t.sqr().sqr().mul(self)
    }

    /// Constant-time inverse square root: returns `(r, is_square)` where
    /// `r = self^((p - 3) / 4)` and `is_square = (r^2 * self == 1)`.
    #[inline]
    pub(crate) fn inv_sqrt(&self) -> (Self, Choice) {
        let r = self.pow_p_minus_3_div_4();
        let check = r.sqr().mul(self);
        (r, check.ct_eq(&Self::ONE))
    }

    /// Compute `sqrt(u / v)` when it exists; returns `(r, was_square)` with `r` canonical
    /// non-negative (even least-significant bit), matching RFC 9496 / `ed448-goldilocks-plus`.
    #[inline]
    pub(crate) fn sqrt_ratio_i(u: &Self, v: &Self) -> (Self, Choice) {
        let uv = u.mul(v);
        let mut r = u.mul(&uv.pow_p_minus_3_div_4());
        let check = v.mul(&r.sqr());
        let was_square = check.ct_eq(u);
        let neg = r.is_negative();
        r.conditional_negate(neg);
        (r, was_square)
    }

    #[inline]
    pub(crate) fn is_negative(&self) -> Choice {
        Choice::from(self.to_bytes()[0] & 1)
    }

    #[inline]
    pub(crate) fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    #[inline]
    pub(crate) fn conditional_negate(&mut self, choice: Choice) {
        let neg = self.neg();
        *self = Self::conditional_select(self, &neg, choice);
    }

    #[inline]
    pub(crate) fn conditional_swap(a: &mut Self, b: &mut Self, choice: Choice) {
        let mask = 0u64.wrapping_sub(choice.unwrap_u8() as u64);
        let mut i = 0;
        while i < 8 {
            let t = mask & (a.0[i] ^ b.0[i]);
            a.0[i] ^= t;
            b.0[i] ^= t;
            i += 1;
        }
    }
}

impl ConstantTimeEq for FieldElement {
    #[inline]
    fn ct_eq(&self, other: &Self) -> Choice {
        self.to_bytes().ct_eq(&other.to_bytes())
    }
}

impl PartialEq for FieldElement {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for FieldElement {}

impl ConditionallySelectable for FieldElement {
    #[inline]
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mask = 0u64.wrapping_sub(choice.unwrap_u8() as u64);
        let mut out = [0u64; 8];
        let mut i = 0;
        while i < 8 {
            out[i] = (a.0[i] & !mask) | (b.0[i] & mask);
            i += 1;
        }
        Self(out)
    }
}

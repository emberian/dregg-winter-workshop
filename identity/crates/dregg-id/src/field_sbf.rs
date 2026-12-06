// SPDX-License-Identifier: Apache-2.0 OR MIT
//! SBPFv3-specialized constant-time 16-limb radix-2^28 Goldilocks Solinas field `F_p`,
//! `p = 2^448 - 2^224 - 1`.
//!
//! Uses zero-copy 8+8 Goldilocks Karatsuba over 1-accumulator direct 8x8 `mul64` kernels
//! (zero `u128`, zero `__multi3`, explicit wrapping arithmetic, `< 1,024 B` stack frames).

use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use zeroize::Zeroize;

const MASK28: u64 = (1u64 << 28) - 1;
const MASK28_32: u32 = (1u32 << 28) - 1;

const FOUR_P: [u64; 16] = [
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    (MASK28 - 1) << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
    MASK28 << 2,
];

/// Exact 64x64 -> 128 unsigned widening multiply using four native 1-cycle `mul64` ops
/// (used only by `scalar.rs`, never by field `mul`/`sqr`).
#[inline(always)]
pub(crate) fn mul_wide(x: u64, y: u64) -> u128 {
    let x0 = (x as u32) as u64;
    let x1 = x >> 32;
    let y0 = (y as u32) as u64;
    let y1 = y >> 32;
    let lo = x0.wrapping_mul(y0);
    let (m, m_carry) = x0.wrapping_mul(y1).overflowing_add(x1.wrapping_mul(y0));
    let hi = x1.wrapping_mul(y1);
    let m_lo = (m & 0xffff_ffff).wrapping_add(lo >> 32);
    let out_lo = (lo & 0xffff_ffff) | (m_lo << 32);
    let out_hi = hi
        .wrapping_add(m >> 32)
        .wrapping_add(m_lo >> 32)
        .wrapping_add((m_carry as u64) << 32);
    (out_lo as u128) | ((out_hi as u128) << 64)
}

/// Zero-copy 1-accumulator 8x8 limb product reading directly from `&[u32; 8]` slices.
///
/// Accepts limbs up to `< 2^30` (`64` native 1-cycle `mul64` ops, minimal stack spills).
#[inline(never)]
fn mul8_u32(a: &[u32; 8], b: &[u32; 8], out: &mut [u64; 15]) {
    let a0 = a[0] as u64;
    out[0] = a0.wrapping_mul(b[0] as u64);
    out[1] = a0.wrapping_mul(b[1] as u64);
    out[2] = a0.wrapping_mul(b[2] as u64);
    out[3] = a0.wrapping_mul(b[3] as u64);
    out[4] = a0.wrapping_mul(b[4] as u64);
    out[5] = a0.wrapping_mul(b[5] as u64);
    out[6] = a0.wrapping_mul(b[6] as u64);
    out[7] = a0.wrapping_mul(b[7] as u64);
    out[8] = 0;
    out[9] = 0;
    out[10] = 0;
    out[11] = 0;
    out[12] = 0;
    out[13] = 0;
    out[14] = 0;

    let mut i = 1usize;
    while i < 8 {
        let ai = a[i] as u64;
        out[i] = out[i].wrapping_add(ai.wrapping_mul(b[0] as u64));
        out[i + 1] = out[i + 1].wrapping_add(ai.wrapping_mul(b[1] as u64));
        out[i + 2] = out[i + 2].wrapping_add(ai.wrapping_mul(b[2] as u64));
        out[i + 3] = out[i + 3].wrapping_add(ai.wrapping_mul(b[3] as u64));
        out[i + 4] = out[i + 4].wrapping_add(ai.wrapping_mul(b[4] as u64));
        out[i + 5] = out[i + 5].wrapping_add(ai.wrapping_mul(b[5] as u64));
        out[i + 6] = out[i + 6].wrapping_add(ai.wrapping_mul(b[6] as u64));
        out[i + 7] = out[i + 7].wrapping_add(ai.wrapping_mul(b[7] as u64));
        i += 1;
    }
}

/// Zero-copy 1-accumulator 8-limb squaring reading directly from `&[u32; 8]` (`36` `mul64` ops).
#[inline(never)]
fn sqr8_u32(a: &[u32; 8], out: &mut [u64; 15]) {
    let a0 = a[0] as u64;
    let a1 = a[1] as u64;
    let a2 = a[2] as u64;
    let a3 = a[3] as u64;
    let a4 = a[4] as u64;
    let a5 = a[5] as u64;
    let a6 = a[6] as u64;
    let a7 = a[7] as u64;

    out[0] = a0.wrapping_mul(a0);
    out[1] = a0.wrapping_mul(a1) << 1;
    out[2] = (a0.wrapping_mul(a2) << 1).wrapping_add(a1.wrapping_mul(a1));
    out[3] = (a0.wrapping_mul(a3).wrapping_add(a1.wrapping_mul(a2))) << 1;
    out[4] = ((a0.wrapping_mul(a4).wrapping_add(a1.wrapping_mul(a3))) << 1)
        .wrapping_add(a2.wrapping_mul(a2));
    out[5] = (a0
        .wrapping_mul(a5)
        .wrapping_add(a1.wrapping_mul(a4))
        .wrapping_add(a2.wrapping_mul(a3)))
        << 1;
    out[6] = ((a0
        .wrapping_mul(a6)
        .wrapping_add(a1.wrapping_mul(a5))
        .wrapping_add(a2.wrapping_mul(a4)))
        << 1)
        .wrapping_add(a3.wrapping_mul(a3));
    out[7] = (a0
        .wrapping_mul(a7)
        .wrapping_add(a1.wrapping_mul(a6))
        .wrapping_add(a2.wrapping_mul(a5))
        .wrapping_add(a3.wrapping_mul(a4)))
        << 1;
    out[8] = ((a1
        .wrapping_mul(a7)
        .wrapping_add(a2.wrapping_mul(a6))
        .wrapping_add(a3.wrapping_mul(a5)))
        << 1)
        .wrapping_add(a4.wrapping_mul(a4));
    out[9] = (a2
        .wrapping_mul(a7)
        .wrapping_add(a3.wrapping_mul(a6))
        .wrapping_add(a4.wrapping_mul(a5)))
        << 1;
    out[10] = ((a3.wrapping_mul(a7).wrapping_add(a4.wrapping_mul(a6))) << 1)
        .wrapping_add(a5.wrapping_mul(a5));
    out[11] = (a4.wrapping_mul(a7).wrapping_add(a5.wrapping_mul(a6))) << 1;
    out[12] = (a5.wrapping_mul(a7) << 1).wrapping_add(a6.wrapping_mul(a6));
    out[13] = a6.wrapping_mul(a7) << 1;
    out[14] = a7.wrapping_mul(a7);
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct FieldElement(pub(crate) [u32; 16]);

impl Zeroize for FieldElement {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl FieldElement {
    pub(crate) const ZERO: Self = Self([0; 16]);
    pub(crate) const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    pub(crate) const MINUS_ONE: Self = Self::from_limbs([
        0xfffffffffffffe,
        0xffffffffffffff,
        0xffffffffffffff,
        0xffffffffffffff,
        0xfffffffffffffe,
        0xffffffffffffff,
        0xffffffffffffff,
        0xffffffffffffff,
    ]);
    pub(crate) const EDWARDS_D: Self = Self::from_limbs([
        0xffffffffff6756,
        0xffffffffffffff,
        0xffffffffffffff,
        0xffffffffffffff,
        0xfffffffffffffe,
        0xffffffffffffff,
        0xffffffffffffff,
        0xffffffffffffff,
    ]);
    pub(crate) const ONE_MINUS_TWO_D: Self = Self::from_u64(78163);
    pub(crate) const DECAF_FACTOR: Self = Self::from_limbs([
        0x42ef0f45572736,
        0x7bf6aa20ce5296,
        0xf4fd6eded26033,
        0x968c14ba839a66,
        0xb8d54b64a2d780,
        0x6aa0a1f1a7b8a5,
        0x683bf68d722fa2,
        0x22d962fbeb24f7,
    ]);

    pub(crate) const fn from_limbs(l8: [u64; 8]) -> Self {
        let mut out = [0u32; 16];
        let mut i = 0;
        while i < 8 {
            out[2 * i] = (l8[i] & MASK28) as u32;
            out[2 * i + 1] = ((l8[i] >> 28) & MASK28) as u32;
            i += 1;
        }
        Self(out)
    }

    pub(crate) const fn from_u64(v: u64) -> Self {
        Self([
            (v & MASK28) as u32,
            ((v >> 28) & MASK28) as u32,
            (v >> 56) as u32,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ])
    }

    #[inline(always)]
    fn unpack_56(bytes: &[u8; 56]) -> [u32; 16] {
        let mut l = [0u32; 16];
        let mut i = 0;
        while i < 8 {
            let off = i * 7;
            let v = (bytes[off] as u64)
                | ((bytes[off + 1] as u64) << 8)
                | ((bytes[off + 2] as u64) << 16)
                | ((bytes[off + 3] as u64) << 24)
                | ((bytes[off + 4] as u64) << 32)
                | ((bytes[off + 5] as u64) << 40)
                | ((bytes[off + 6] as u64) << 48);
            l[2 * i] = (v & MASK28) as u32;
            l[2 * i + 1] = ((v >> 28) & MASK28) as u32;
            i += 1;
        }
        l
    }

    #[inline]
    pub(crate) fn from_bytes_canonical(bytes: &[u8; 56]) -> (Self, Choice) {
        let l = Self::unpack_56(bytes);
        let mut c = ((l[0] as u64).wrapping_add(1)) >> 28;
        let mut i = 1;
        while i < 16 {
            let add1 = if i == 8 { 1u64 } else { 0u64 };
            c = ((l[i] as u64).wrapping_add(c).wrapping_add(add1)) >> 28;
            i += 1;
        }
        let is_canonical = Choice::from((c ^ 1) as u8);
        (Self(l), is_canonical)
    }

    #[inline]
    pub(crate) fn from_bytes_mod_p(bytes: &[u8; 56]) -> Self {
        let mut l = Self::unpack_56(bytes);
        Self::weak_reduce(&mut l);
        Self(l)
    }

    #[inline(always)]
    fn weak_reduce(l: &mut [u32; 16]) {
        let c15 = (l[15] >> 28) as u64;
        l[15] &= MASK28_32;
        let mut c = c15;
        let mut i = 0;
        while i < 8 {
            let t = (l[i] as u64).wrapping_add(c);
            l[i] = (t as u32) & MASK28_32;
            c = t >> 28;
            i += 1;
        }
        let t8 = (l[8] as u64).wrapping_add(c).wrapping_add(c15);
        l[8] = (t8 as u32) & MASK28_32;
        c = t8 >> 28;
        let mut j = 9;
        while j < 15 {
            let t = (l[j] as u64).wrapping_add(c);
            l[j] = (t as u32) & MASK28_32;
            c = t >> 28;
            j += 1;
        }
        l[15] = l[15].wrapping_add(c as u32);
    }

    #[inline(never)]
    pub(crate) fn to_bytes(&self) -> [u8; 56] {
        let mut l = self.0;
        Self::weak_reduce(&mut l);

        let mut d = [0u32; 16];
        let mut c = 1u64;
        let mut i = 0;
        while i < 16 {
            let add8 = if i == 8 { 1u64 } else { 0u64 };
            let s = (l[i] as u64).wrapping_add(c).wrapping_add(add8);
            d[i] = (s as u32) & MASK28_32;
            c = s >> 28;
            i += 1;
        }
        let mask = 0u32.wrapping_sub(c as u32);
        let mut k = 0;
        while k < 16 {
            l[k] = (l[k] & !mask) | (d[k] & mask);
            k += 1;
        }

        let mut out = [0u8; 56];
        let mut idx = 0;
        while idx < 8 {
            let v = (l[2 * idx] as u64) | ((l[2 * idx + 1] as u64) << 28);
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

    /// Fused single-pass `u64` addition with carry wrap (`out[i] < 2^28 + 4`).
    #[inline(never)]
    pub(crate) fn add(&self, rhs: &Self) -> Self {
        let mut l = [0u32; 16];
        let mut c = 0u64;
        let mut i = 0;
        while i < 16 {
            let s = (self.0[i] as u64).wrapping_add(rhs.0[i] as u64).wrapping_add(c);
            l[i] = (s as u32) & MASK28_32;
            c = s >> 28;
            i += 1;
        }
        l[0] = l[0].wrapping_add(c as u32);
        l[8] = l[8].wrapping_add(c as u32);
        Self(l)
    }

    /// Unreduced addition (`l[i] <= 2^29 + 16`, directly consumable by `mul`/`sqr`!).
    #[inline(never)]
    pub(crate) fn add_raw(&self, rhs: &Self) -> Self {
        let mut l = [0u32; 16];
        let mut i = 0;
        while i < 16 {
            l[i] = self.0[i].wrapping_add(rhs.0[i]);
            i += 1;
        }
        Self(l)
    }

    /// Fused single-pass `u64` doubling with carry wrap (`out[i] < 2^28 + 4`).
    #[inline(never)]
    pub(crate) fn double(&self) -> Self {
        let mut l = [0u32; 16];
        let mut c = 0u64;
        let mut i = 0;
        while i < 16 {
            let s = ((self.0[i] as u64) << 1).wrapping_add(c);
            l[i] = (s as u32) & MASK28_32;
            c = s >> 28;
            i += 1;
        }
        l[0] = l[0].wrapping_add(c as u32);
        l[8] = l[8].wrapping_add(c as u32);
        Self(l)
    }

    #[inline(always)]
    pub(crate) fn double_raw(&self) -> Self {
        self.double()
    }

    /// Fused single-pass `u64` subtraction (`self + 4p - rhs`) with carry wrap (`out[i] < 2^28 + 6`).
    #[inline(never)]
    pub(crate) fn sub(&self, rhs: &Self) -> Self {
        let mut l = [0u32; 16];
        let mut c = 0u64;
        let mut i = 0;
        while i < 16 {
            let s = (self.0[i] as u64)
                .wrapping_add(FOUR_P[i])
                .wrapping_sub(rhs.0[i] as u64)
                .wrapping_add(c);
            l[i] = (s as u32) & MASK28_32;
            c = s >> 28;
            i += 1;
        }
        l[0] = l[0].wrapping_add(c as u32);
        l[8] = l[8].wrapping_add(c as u32);
        Self(l)
    }

    #[inline(always)]
    pub(crate) fn sub_raw(&self, rhs: &Self) -> Self {
        self.sub(rhs)
    }

    #[inline]
    pub(crate) fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    #[inline(never)]
    pub(crate) fn mul_u64(&self, k: u64) -> Self {
        let mut out = [0u32; 16];
        let mut c = 0u64;
        let mut i = 0;
        while i < 16 {
            let t = (self.0[i] as u64).wrapping_mul(k).wrapping_add(c);
            out[i] = (t as u32) & MASK28_32;
            c = t >> 28;
            i += 1;
        }
        let u0 = (out[0] as u64).wrapping_add(c);
        out[0] = (u0 as u32) & MASK28_32;
        let u1 = (out[1] as u64).wrapping_add(u0 >> 28);
        out[1] = (u1 as u32) & MASK28_32;
        out[2] = out[2].wrapping_add((u1 >> 28) as u32);

        let u8 = (out[8] as u64).wrapping_add(c);
        out[8] = (u8 as u32) & MASK28_32;
        let u9 = (out[9] as u64).wrapping_add(u8 >> 28);
        out[9] = (u9 as u32) & MASK28_32;
        out[10] = out[10].wrapping_add((u9 >> 28) as u32);

        Self::weak_reduce(&mut out);
        Self(out)
    }

    #[inline]
    pub(crate) fn mul_neg_u64(&self, k: u64) -> Self {
        self.mul_u64(k).neg()
    }

    #[inline(never)]
    fn recombine16(p0: &[u64; 15], p1: &[u64; 15], p2: &[u64; 15]) -> Self {
        let mut l = [0u32; 16];

        let mut c = 0u64;
        let mut k = 0;
        while k < 7 {
            let t = p0[k]
                .wrapping_add(p1[k])
                .wrapping_add(p2[k + 8].wrapping_sub(p0[k + 8]))
                .wrapping_add(c);
            l[k] = (t as u32) & MASK28_32;
            c = t >> 28;
            k += 1;
        }
        let t7 = p0[7].wrapping_add(p1[7]).wrapping_add(c);
        l[7] = (t7 as u32) & MASK28_32;
        let c7 = t7 >> 28;

        c = 0;
        k = 0;
        while k < 7 {
            let t = p2[k]
                .wrapping_sub(p0[k])
                .wrapping_add(p1[k + 8])
                .wrapping_add(p2[k + 8])
                .wrapping_add(c);
            l[k + 8] = (t as u32) & MASK28_32;
            c = t >> 28;
            k += 1;
        }
        let t15 = p2[7].wrapping_sub(p0[7]).wrapping_add(c);
        l[15] = (t15 as u32) & MASK28_32;
        let c15 = t15 >> 28;

        let u0 = (l[0] as u64).wrapping_add(c15);
        l[0] = (u0 as u32) & MASK28_32;
        let u1 = (l[1] as u64).wrapping_add(u0 >> 28);
        l[1] = (u1 as u32) & MASK28_32;
        l[2] = l[2].wrapping_add((u1 >> 28) as u32);

        let u8 = (l[8] as u64).wrapping_add(c7).wrapping_add(c15);
        l[8] = (u8 as u32) & MASK28_32;
        let u9 = (l[9] as u64).wrapping_add(u8 >> 28);
        l[9] = (u9 as u32) & MASK28_32;
        l[10] = l[10].wrapping_add((u9 >> 28) as u32);

        Self(l)
    }

    /// Zero-copy 8+8 Goldilocks Karatsuba multiplication (`192` native `mul64` ops, zero `u128`).
    #[inline(never)]
    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        let a0: &[u32; 8] = (&self.0[0..8]).try_into().unwrap();
        let a1: &[u32; 8] = (&self.0[8..16]).try_into().unwrap();
        let b0: &[u32; 8] = (&rhs.0[0..8]).try_into().unwrap();
        let b1: &[u32; 8] = (&rhs.0[8..16]).try_into().unwrap();
        let mut sa = [0u32; 8];
        let mut sb = [0u32; 8];
        let mut i = 0;
        while i < 8 {
            sa[i] = a0[i].wrapping_add(a1[i]);
            sb[i] = b0[i].wrapping_add(b1[i]);
            i += 1;
        }
        let mut p0 = [0u64; 15];
        let mut p1 = [0u64; 15];
        let mut p2 = [0u64; 15];
        mul8_u32(a0, b0, &mut p0);
        mul8_u32(a1, b1, &mut p1);
        mul8_u32(&sa, &sb, &mut p2);
        Self::recombine16(&p0, &p1, &p2)
    }

    /// Zero-copy 8+8 Goldilocks Karatsuba squaring (`108` native `mul64` ops, zero `u128`).
    #[inline(never)]
    pub(crate) fn sqr(&self) -> Self {
        let a0: &[u32; 8] = (&self.0[0..8]).try_into().unwrap();
        let a1: &[u32; 8] = (&self.0[8..16]).try_into().unwrap();
        let mut sa = [0u32; 8];
        let mut i = 0;
        while i < 8 {
            sa[i] = a0[i].wrapping_add(a1[i]);
            i += 1;
        }
        let mut p0 = [0u64; 15];
        let mut p1 = [0u64; 15];
        let mut p2 = [0u64; 15];
        sqr8_u32(a0, &mut p0);
        sqr8_u32(a1, &mut p1);
        sqr8_u32(&sa, &mut p2);
        Self::recombine16(&p0, &p1, &p2)
    }

    #[inline(always)]
    fn sqr_n_inplace(&mut self, n: usize) {
        let mut i = 0;
        while i < n {
            *self = self.sqr();
            i += 1;
        }
    }

    #[inline(never)]
    pub(crate) fn pow_p_minus_3_div_4(&self) -> Self {
        let mut t = self.sqr().mul(self);
        t = t.sqr().mul(self);
        let mut u = t;
        u.sqr_n_inplace(3);
        let x6 = u.mul(&t);

        t = x6;
        t.sqr_n_inplace(6);
        t = t.mul(&x6);

        u = t;
        u.sqr_n_inplace(12);
        t = u.mul(&t);

        u = t;
        u.sqr_n_inplace(24);
        t = u.mul(&t);

        t.sqr_n_inplace(6);
        t = t.mul(&x6);
        t = t.sqr().mul(self);

        u = t;
        u.sqr_n_inplace(55);
        t = u.mul(&t);
        t = t.sqr().mul(self);

        u = t;
        u.sqr_n_inplace(111);
        let x222 = u.mul(&t);

        t = x222.sqr().mul(self);
        t.sqr_n_inplace(223);
        t.mul(&x222)
    }

    #[inline(never)]
    pub(crate) fn invert(&self) -> Self {
        let t = self.pow_p_minus_3_div_4();
        t.sqr().sqr().mul(self)
    }

    #[inline]
    pub(crate) fn inv_sqrt(&self) -> (Self, Choice) {
        let r = self.pow_p_minus_3_div_4();
        let check = r.sqr().mul(self);
        (r, check.ct_eq(&Self::ONE))
    }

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
        let mask = 0u32.wrapping_sub(choice.unwrap_u8() as u32);
        let mut i = 0;
        while i < 16 {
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
        let mask = 0u32.wrapping_sub(choice.unwrap_u8() as u32);
        let mut out = [0u32; 16];
        let mut i = 0;
        while i < 16 {
            out[i] = (a.0[i] & !mask) | (b.0[i] & mask);
            i += 1;
        }
        Self(out)
    }
}

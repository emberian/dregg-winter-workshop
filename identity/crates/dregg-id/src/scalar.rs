// SPDX-License-Identifier: AGPL-3.0-or-later
//! Constant-time scalar arithmetic modulo the Ed448 / Curve448 prime subgroup order
//! `L = 2^446 - 13818066809895115352007386748515426880336692474882178609894547503885`.

use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use zeroize::Zeroize;

use crate::field::mul_wide;

const MASK62: u64 = (1u64 << 62) - 1;

/// Whether carry propagation goes on. On a host it always does, to the top limb, so its length says
/// nothing of a secret scalar. The Solana build only verifies, on public scalars, and stops at a
/// zero carry.
#[inline(always)]
fn carry_pending(c: u128) -> bool {
    !cfg!(target_os = "solana") || c != 0
}

/// Prime group order `L` in 7 little-endian `u64` limbs.
pub(crate) const L_LIMBS: [u64; 7] = [
    0x2378c292ab5844f3,
    0x216cc2728dc58f55,
    0xc44edb49aed63690,
    0xffffffff7cca23e9,
    0xffffffffffffffff,
    0xffffffffffffffff,
    0x3fffffffffffffff,
];

/// `C = 2^446 - L` (224 bits, 4 limbs). Note `2^446 == C (mod L)`.
const C_LIMBS: [u64; 4] = [
    0xdc873d6d54a7bb0d,
    0xde933d8d723a70aa,
    0x3bb124b65129c96f,
    0x000000008335dc16,
];

/// `4 * C = 4 * (2^446 - L)` (226 bits, 4 limbs). Note `2^448 == 4 * C (mod L)`.
const FOUR_C_LIMBS: [u64; 4] = [
    0x721cf5b5529eec34,
    0x7a4cf635c8e9c2ab,
    0xeec492d944a725bf,
    0x000000020cd77058,
];

/// `4^-1 mod L` (maps Ed448 untwisted scalars through the 4-isogeny `to_untwisted(to_twisted(P)) = 4P`).
pub(crate) const INV4_MOD_L: Scalar = Scalar([
    0x48de30a4aad6113d,
    0x085b309ca37163d5,
    0x7113b6d26bb58da4,
    0xffffffffdf3288fa,
    0xffffffffffffffff,
    0xffffffffffffffff,
    0x0fffffffffffffff,
]);

/// `L - 2` for constant-time scalar inversion via Fermat's little theorem.
const L_MINUS_2: [u64; 7] = [
    0x2378c292ab5844f1,
    0x216cc2728dc58f55,
    0xc44edb49aed63690,
    0xffffffff7cca23e9,
    0xffffffffffffffff,
    0xffffffffffffffff,
    0x3fffffffffffffff,
];

/// Canonical scalar modulo `L`, stored in 7 little-endian `u64` limbs (`0 <= self < L`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Scalar(pub(crate) [u64; 7]);

impl Zeroize for Scalar {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl Scalar {
    pub(crate) const ZERO: Self = Self([0; 7]);
    pub(crate) const ONE: Self = Self([1, 0, 0, 0, 0, 0, 0]);

    /// Constant-time conditional subtraction of `L` for any `a < 2*L`.
    #[inline]
    fn cond_sub_l(a: [u64; 7]) -> Self {
        // a - L == a + C - 2^446.
        let mut d = [0u64; 7];
        let mut c: u128 = 0;

        let mut i = 0;
        while i < 4 {
            let t = (a[i] as u128)
                .wrapping_add(C_LIMBS[i] as u128)
                .wrapping_add(c);
            d[i] = t as u64;
            c = t >> 64;
            i += 1;
        }
        while i < 6 {
            let t = (a[i] as u128).wrapping_add(c);
            d[i] = t as u64;
            c = t >> 64;
            i += 1;
        }
        let t6 = (a[6] as u128).wrapping_add(c);
        d[6] = (t6 as u64) & MASK62;
        let ge_l = (t6 >> 62) as u64; // strictly 0 or 1 since a < 2L => a + C < 2^447
        let mask = 0u64.wrapping_sub(ge_l);

        let mut out = [0u64; 7];
        let mut j = 0;
        while j < 7 {
            out[j] = (a[j] & !mask) | (d[j] & mask);
            j += 1;
        }
        Self(out)
    }

    #[inline]
    fn unpack_56(bytes: &[u8; 56]) -> [u64; 7] {
        let mut l = [0u64; 7];
        let mut i = 0;
        while i < 7 {
            let off = i * 8;
            l[i] = u64::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
                bytes[off + 4],
                bytes[off + 5],
                bytes[off + 6],
                bytes[off + 7],
            ]);
            i += 1;
        }
        l
    }

    /// Decode a canonical 56-byte little-endian scalar, rejecting any value `>= L`.
    #[inline]
    pub(crate) fn from_canonical_bytes(bytes: &[u8; 56]) -> Option<Self> {
        let a = Self::unpack_56(bytes);
        let top_ok = (a[6] >> 62) == 0;
        let mut c: u128 = 0;
        let mut i = 0;
        while i < 4 {
            let t = (a[i] as u128)
                .wrapping_add(C_LIMBS[i] as u128)
                .wrapping_add(c);
            c = t >> 64;
            i += 1;
        }
        while i < 6 {
            let t = (a[i] as u128).wrapping_add(c);
            c = t >> 64;
            i += 1;
        }
        let t6 = (a[6] as u128).wrapping_add(c);
        let lt_l = (t6 >> 62) == 0;
        if top_ok && lt_l {
            Some(Self(a))
        } else {
            None
        }
    }

    /// Decode a canonical 57-byte Ed448 signature scalar `S` (`S < L`, top byte must be `0`).
    #[inline]
    pub(crate) fn from_canonical_57(bytes: &[u8; 57]) -> Option<Self> {
        if bytes[56] != 0 {
            return None;
        }
        let mut lo = [0u8; 56];
        lo.copy_from_slice(&bytes[..56]);
        Self::from_canonical_bytes(&lo)
    }

    /// Reduce an arbitrary 15-limb integer (`< 2^912`) modulo `L`, in constant time where secret scalars are
    /// reduced (see [`carry_pending`]).
    #[cfg_attr(target_os = "solana", inline(never))]
    fn reduce_15(x: &[u64; 15]) -> Self {
        // Step 1: y = x[0..7] + x[7..15] * 4C  (since 2^448 == 4C mod L).
        // x[7..15] < 2^464, 4C < 2^226 => product < 2^690 => fits in 11 limbs (12 with margin).
        let mut y = [0u64; 12];
        let mut i = 0;
        while i < 7 {
            y[i] = x[i];
            i += 1;
        }
        let mut hi_i = 0;
        while hi_i < 8 {
            let mut c: u128 = 0;
            let mut j = 0;
            while j < 4 {
                let idx = hi_i + j;
                let prod = mul_wide(x[7 + hi_i], FOUR_C_LIMBS[j])
                    .wrapping_add(y[idx] as u128)
                    .wrapping_add(c);
                y[idx] = prod as u64;
                c = prod >> 64;
                j += 1;
            }
            let mut k = hi_i + 4;
            while k < 12 && carry_pending(c) {
                let sum = (y[k] as u128).wrapping_add(c);
                y[k] = sum as u64;
                c = sum >> 64;
                k += 1;
            }
            hi_i += 1;
        }

        // Step 2: z = y[0..7] + y[7..12] * 4C.
        // y[7..12] < 2^243 => product < 2^469 => fits in 8 limbs (9 with margin).
        let mut z = [0u64; 9];
        let mut a = 0;
        while a < 7 {
            z[a] = y[a];
            a += 1;
        }
        let mut hi_y = 0;
        while hi_y < 5 {
            let mut c: u128 = 0;
            let mut j = 0;
            while j < 4 {
                let idx = hi_y + j;
                let prod = mul_wide(y[7 + hi_y], FOUR_C_LIMBS[j])
                    .wrapping_add(z[idx] as u128)
                    .wrapping_add(c);
                z[idx] = prod as u64;
                c = prod >> 64;
                j += 1;
            }
            let mut k = hi_y + 4;
            while k < 9 && carry_pending(c) {
                let sum = (z[k] as u128).wrapping_add(c);
                z[k] = sum as u64;
                c = sum >> 64;
                k += 1;
            }
            hi_y += 1;
        }

        // Step 3: Fold bits above bit 446 using 2^446 == C mod L.
        // z < 2^470 => q < 2^24.
        let q = (z[6] >> 62) | (z[7].wrapping_shl(2));
        z[6] &= MASK62;
        let mut c: u128 = 0;
        let mut j = 0;
        while j < 4 {
            let prod = mul_wide(q, C_LIMBS[j])
                .wrapping_add(z[j] as u128)
                .wrapping_add(c);
            z[j] = prod as u64;
            c = prod >> 64;
            j += 1;
        }
        let mut k = 4;
        while k < 7 {
            let sum = (z[k] as u128).wrapping_add(c);
            z[k] = sum as u64;
            c = sum >> 64;
            k += 1;
        }

        // Now z[0..7] < 2^446 + 2^248 < 2*L. One conditional subtraction yields canonical [0, L).
        Self::cond_sub_l([z[0], z[1], z[2], z[3], z[4], z[5], z[6]])
    }

    /// Reduce a 57-byte little-endian integer (e.g., clamped Ed448 secret scalar) modulo `L`.
    pub(crate) fn from_bytes_mod_order_57(bytes: &[u8; 57]) -> Self {
        let mut x = [0u64; 15];
        let mut i = 0;
        while i < 7 {
            let off = i * 8;
            x[i] = u64::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
                bytes[off + 4],
                bytes[off + 5],
                bytes[off + 6],
                bytes[off + 7],
            ]);
            i += 1;
        }
        x[7] = bytes[56] as u64;
        Self::reduce_15(&x)
    }

    /// Reduce a 112-byte little-endian integer modulo `L` (Decaf448 wide reduction).
    pub(crate) fn from_bytes_mod_order_wide(bytes: &[u8; 112]) -> Self {
        let mut x = [0u64; 15];
        let mut i = 0;
        while i < 14 {
            let off = i * 8;
            x[i] = u64::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
                bytes[off + 4],
                bytes[off + 5],
                bytes[off + 6],
                bytes[off + 7],
            ]);
            i += 1;
        }
        Self::reduce_15(&x)
    }

    /// Reduce a 114-byte little-endian SHAKE256 digest modulo `L` (RFC 8032 Ed448).
    pub(crate) fn from_bytes_mod_order_114(bytes: &[u8; 114]) -> Self {
        let mut x = [0u64; 15];
        let mut i = 0;
        while i < 14 {
            let off = i * 8;
            x[i] = u64::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
                bytes[off + 4],
                bytes[off + 5],
                bytes[off + 6],
                bytes[off + 7],
            ]);
            i += 1;
        }
        x[14] = (bytes[112] as u64) | ((bytes[113] as u64) << 8);
        Self::reduce_15(&x)
    }

    /// Serialize canonical scalar as 56 little-endian bytes.
    #[inline]
    pub(crate) fn to_bytes(&self) -> [u8; 56] {
        let mut out = [0u8; 56];
        let mut i = 0;
        while i < 7 {
            let b = self.0[i].to_le_bytes();
            let off = i * 8;
            out[off] = b[0];
            out[off + 1] = b[1];
            out[off + 2] = b[2];
            out[off + 3] = b[3];
            out[off + 4] = b[4];
            out[off + 5] = b[5];
            out[off + 6] = b[6];
            out[off + 7] = b[7];
            i += 1;
        }
        out
    }

    /// Serialize canonical scalar as 57 little-endian bytes (for RFC 8032 Ed448 `S`; top byte is `0`).
    #[inline]
    pub(crate) fn to_bytes_57(&self) -> [u8; 57] {
        let mut out = [0u8; 57];
        out[..56].copy_from_slice(&self.to_bytes());
        out
    }

    #[inline]
    pub(crate) fn add(&self, rhs: &Self) -> Self {
        let mut s = [0u64; 7];
        let mut c: u128 = 0;
        let mut i = 0;
        while i < 7 {
            let t = (self.0[i] as u128)
                .wrapping_add(rhs.0[i] as u128)
                .wrapping_add(c);
            s[i] = t as u64;
            c = t >> 64;
            i += 1;
        }
        Self::cond_sub_l(s)
    }

    #[inline]
    pub(crate) fn sub(&self, rhs: &Self) -> Self {
        let mut d = [0u64; 7];
        let mut borrow: u64 = 0;
        let mut i = 0;
        while i < 7 {
            let (t1, b1) = self.0[i].overflowing_sub(rhs.0[i]);
            let (t2, b2) = t1.overflowing_sub(borrow);
            d[i] = t2;
            borrow = (b1 as u64) | (b2 as u64);
            i += 1;
        }
        // If borrow == 1, add L in constant time.
        let mask = 0u64.wrapping_sub(borrow);
        let mut c: u128 = 0;
        let mut j = 0;
        while j < 7 {
            let t = (d[j] as u128)
                .wrapping_add((L_LIMBS[j] & mask) as u128)
                .wrapping_add(c);
            d[j] = t as u64;
            c = t >> 64;
            j += 1;
        }
        Self(d)
    }

    #[inline]
    pub(crate) fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    #[cfg_attr(target_os = "solana", inline(never))]
    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        let mut prod = [0u64; 15];
        let mut i = 0;
        while i < 7 {
            let mut c: u128 = 0;
            let mut j = 0;
            while j < 7 {
                let t = mul_wide(self.0[i], rhs.0[j])
                    .wrapping_add(prod[i + j] as u128)
                    .wrapping_add(c);
                prod[i + j] = t as u64;
                c = t >> 64;
                j += 1;
            }
            prod[i + 7] = c as u64;
            i += 1;
        }
        Self::reduce_15(&prod)
    }

    #[inline]
    pub(crate) fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    /// Constant-time multiplicative inverse modulo `L` (`None` if zero).
    pub(crate) fn invert(&self) -> Option<Self> {
        if bool::from(self.is_zero()) {
            return None;
        }
        // Square-and-multiply for self^(L - 2) mod L (446 bits, constant-time).
        let mut acc = Self::ONE;
        let mut bit = 446usize;
        while bit > 0 {
            bit -= 1;
            acc = acc.mul(&acc);
            let limb = bit >> 6;
            let shift = bit & 63;
            let set = Choice::from(((L_MINUS_2[limb] >> shift) & 1) as u8);
            let prod = acc.mul(self);
            acc = Self::conditional_select(&acc, &prod, set);
        }
        Some(acc)
    }

    /// Antipa et al. / Thue half-size scalar decomposition for public verification scalars.
    ///
    /// Returns `(u, v, u_neg)` where `0 <= u < 2^223`, `1 <= v < 2^223`, and
    /// `v * self == (-u if u_neg else u) (mod L)`.
    #[cfg_attr(target_os = "solana", inline(never))]
    pub(crate) fn half_gcd(&self) -> ([u64; 4], [u64; 4], bool) {
        let mut r0 = L_LIMBS;
        let mut r1 = self.0;

        // Fast path: self < 2^223 (limbs 4..7 == 0 and bit 31 of limb 3 == 0).
        if r1[4] == 0 && r1[5] == 0 && r1[6] == 0 && (r1[3] >> 31) == 0 {
            return ([r1[0], r1[1], r1[2], r1[3]], [1, 0, 0, 0], false);
        }

        let mut m0 = [0u64; 4];
        let mut m1 = [1u64, 0, 0, 0];
        let mut t1_neg = false;

        #[inline(always)]
        fn bit_len_7(a: &[u64; 7]) -> usize {
            let mut i = 7usize;
            while i > 0 {
                i -= 1;
                if a[i] != 0 {
                    return i * 64 + (64 - a[i].leading_zeros() as usize);
                }
            }
            0
        }

        #[inline(always)]
        fn cmp_7(a: &[u64; 7], b: &[u64; 7]) -> i8 {
            let mut i = 7usize;
            while i > 0 {
                i -= 1;
                if a[i] > b[i] {
                    return 1;
                }
                if a[i] < b[i] {
                    return -1;
                }
            }
            0
        }

        #[inline(always)]
        fn shl_7(a: &[u64; 7], shift: usize) -> [u64; 7] {
            let mut out = [0u64; 7];
            let words = shift >> 6;
            let bits = shift & 63;
            if bits == 0 {
                let mut i = words;
                while i < 7 {
                    out[i] = a[i - words];
                    i += 1;
                }
            } else {
                let rshift = 64 - bits;
                let mut i = words;
                while i < 7 {
                    let lo = a[i - words] << bits;
                    let hi = if i > words {
                        a[i - words - 1] >> rshift
                    } else {
                        0
                    };
                    out[i] = lo | hi;
                    i += 1;
                }
            }
            out
        }

        #[inline(always)]
        fn sub_7_inplace(a: &mut [u64; 7], b: &[u64; 7]) {
            let mut borrow = 0u64;
            let mut i = 0;
            while i < 7 {
                let (t1, b1) = a[i].overflowing_sub(b[i]);
                let (t2, b2) = t1.overflowing_sub(borrow);
                a[i] = t2;
                borrow = (b1 as u64) | (b2 as u64);
                i += 1;
            }
        }

        #[inline(always)]
        fn add_shl_4_inplace(a: &mut [u64; 4], b: &[u64; 4], shift: usize) {
            let words = shift >> 6;
            let bits = shift & 63;
            let mut carry = 0u64;
            let mut i = words;
            while i < 4 {
                let shifted = if bits == 0 {
                    b[i - words]
                } else {
                    let lo = b[i - words] << bits;
                    let hi = if i > words {
                        b[i - words - 1] >> (64 - bits)
                    } else {
                        0
                    };
                    lo | hi
                };
                let (t1, c1) = a[i].overflowing_add(shifted);
                let (t2, c2) = t1.overflowing_add(carry);
                a[i] = t2;
                carry = (c1 as u64) | (c2 as u64);
                i += 1;
            }
        }

        while r1[4] != 0 || r1[5] != 0 || r1[6] != 0 || (r1[3] >> 31) != 0 {
            let bl0 = bit_len_7(&r0);
            let bl1 = bit_len_7(&r1);
            let mut shift = bl0.saturating_sub(bl1);
            let mut r1s = shl_7(&r1, shift);
            if cmp_7(&r1s, &r0) > 0 {
                shift -= 1;
                r1s = shl_7(&r1, shift);
            }
            sub_7_inplace(&mut r0, &r1s);
            add_shl_4_inplace(&mut m0, &m1, shift);
            if cmp_7(&r0, &r1) < 0 {
                core::mem::swap(&mut r0, &mut r1);
                core::mem::swap(&mut m0, &mut m1);
                t1_neg = !t1_neg;
            }
        }

        ([r1[0], r1[1], r1[2], r1[3]], m1, t1_neg)
    }

    /// Multiply `self` by a 223-bit unsigned integer `v` (`[u64; 4]`) modulo `L`.
    #[cfg_attr(target_os = "solana", inline(never))]
    pub(crate) fn mul_u223(&self, v: &[u64; 4]) -> Self {
        let mut prod = [0u64; 15];
        let mut i = 0;
        while i < 4 {
            let vi = v[i];
            let mut c: u128 = 0;
            let mut j = 0;
            while j < 7 {
                let t = mul_wide(vi, self.0[j])
                    .wrapping_add(prod[i + j] as u128)
                    .wrapping_add(c);
                prod[i + j] = t as u64;
                c = t >> 64;
                j += 1;
            }
            prod[i + 7] = c as u64;
            i += 1;
        }
        Self::reduce_15(&prod)
    }

    /// Split canonical `self < L < 2^446` into `(lo, hi)` with `self = lo + hi * 2^223`,
    /// `0 <= lo, hi < 2^223`.
    #[inline]
    pub(crate) fn split_223(&self) -> ([u64; 4], [u64; 4]) {
        const MASK31: u64 = (1u64 << 31) - 1;
        let lo = [self.0[0], self.0[1], self.0[2], self.0[3] & MASK31];
        let hi = [
            (self.0[3] >> 31) | (self.0[4] << 33),
            (self.0[4] >> 31) | (self.0[5] << 33),
            (self.0[5] >> 31) | (self.0[6] << 33),
            self.0[6] >> 31,
        ];
        (lo, hi)
    }

    /// Convert scalar to 112 signed radix-16 digits in `[-8, 8]` for constant-time scalar mul.
    pub(crate) fn to_radix_16(&self) -> [i8; 112] {
        let bytes = self.to_bytes();
        let mut digits = [0i8; 112];
        let mut i = 0;
        while i < 56 {
            digits[2 * i] = (bytes[i] & 0x0f) as i8;
            digits[2 * i + 1] = ((bytes[i] >> 4) & 0x0f) as i8;
            i += 1;
        }
        // Recenter into [-8, 8]. Since self < L < 2^446, digits[111] <= 3 before carry,
        // so digits[111] <= 4 after carry (never overflows).
        let mut j = 0;
        while j < 111 {
            let carry = (digits[j] + 8) >> 4;
            digits[j] -= carry << 4;
            digits[j + 1] += carry;
            j += 1;
        }
        digits
    }

}

impl ConstantTimeEq for Scalar {
    #[inline]
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl PartialEq for Scalar {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for Scalar {}

impl ConditionallySelectable for Scalar {
    #[inline]
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mask = 0u64.wrapping_sub(choice.unwrap_u8() as u64);
        let mut out = [0u64; 7];
        let mut i = 0;
        while i < 7 {
            out[i] = (a.0[i] & !mask) | (b.0[i] & mask);
            i += 1;
        }
        Self(out)
    }
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single authoritative `#![no_std]` + `alloc` RFC 8032 / `ed25519-dalek::verify_strict`
//! Ed25519 verifier, Ed25519 signer/keygen, and RFC 7748 X25519 over `GF(2^255 - 19)`.
//!
//! Heap-boxed (`< 512 B` stack frame) so it runs safely on Solana SBF's `4,096 B` stack limit
//! (using native `sol_curve_*` syscalls on `target_os = "solana"`) as well as on host & `wasm32`.

#![allow(dead_code)]

use alloc::boxed::Box;
use sha2::{Digest, Sha512};

const MASK51: u64 = (1u64 << 51) - 1;

/// Element of `GF(2^255 - 19)` in bounded radix-`2^51` limbs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fe([u64; 5]);

const FE_ZERO: Fe = Fe([0, 0, 0, 0, 0]);
const FE_ONE: Fe = Fe([1, 0, 0, 0, 0]);
const FE_A24: Fe = Fe([121665, 0, 0, 0, 0]);

const fn fe_from_le_unchecked(bytes: &[u8; 32]) -> Fe {
    let w0 = u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ]);
    let w1 = u64::from_le_bytes([
        bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
    ]);
    let w2 = u64::from_le_bytes([
        bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
    ]);
    let w3 = u64::from_le_bytes([
        bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
    ]);
    Fe([
        w0 & MASK51,
        ((w0 >> 51) | (w1 << 13)) & MASK51,
        ((w1 >> 38) | (w2 << 26)) & MASK51,
        ((w2 >> 25) | (w3 << 39)) & MASK51,
        (w3 >> 12) & MASK51,
    ])
}

/// `d = -121665 / 121666 mod (2^255 - 19)`.
const FE_D: Fe = Fe([
    0x0003_4dca_1359_78a3,
    0x0001_a828_3b15_6ebd,
    0x0005_e7a2_6001_c029,
    0x0007_39c6_63a0_3cbb,
    0x0005_2036_cee2_b6ff,
]);

/// `2 * d mod (2^255 - 19)`.
const FE_2D: Fe = Fe([
    0x0006_9b94_26b2_f159,
    0x0003_5050_762a_dd7a,
    0x0003_cf44_c003_8052,
    0x0006_738c_c740_7977,
    0x0002_406d_9dc5_6dff,
]);

/// `sqrt(-1) = 2^((p - 1) / 4) mod (2^255 - 19)`.
const FE_SQRT_M1: Fe = Fe([
    0x0006_1b27_4a0e_a0b0,
    0x0000_d5a5_fc8f_189d,
    0x0007_ef5e_9cbd_0c60,
    0x0007_8595_a680_4c9e,
    0x0002_b832_4804_fc1d,
]);

/// RFC 8032 §5.1 basepoint `B_x` and `B_y` in canonical little-endian bytes.
const BASEPOINT_X_LE: [u8; 32] = [
    0x1a, 0xd5, 0x25, 0x8f, 0x60, 0x2d, 0x56, 0xc9, 0xb2, 0xa7, 0x25, 0x95, 0x60, 0xc7, 0x2c, 0x69,
    0x5c, 0xdc, 0xd6, 0xfd, 0x31, 0xe2, 0xa4, 0xc0, 0xfe, 0x53, 0x6e, 0xcd, 0xd3, 0x36, 0x69, 0x21,
];
const BASEPOINT_Y_LE: [u8; 32] = [
    0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
];
const BASEPOINT_X: Fe = fe_from_le_unchecked(&BASEPOINT_X_LE);
const BASEPOINT_Y: Fe = fe_from_le_unchecked(&BASEPOINT_Y_LE);

/// Group order `L = 2^252 + 27742317777372353535851937790883648493` in little-endian `u64` limbs.
const ORDER_L: [u64; 4] = [
    0x5812_631a_5cf5_d3ed,
    0x14de_f9de_a2f7_9cd6,
    0x0000_0000_0000_0000,
    0x1000_0000_0000_0000,
];

impl Fe {
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        const BIAS0: u64 = 8 * ((1u64 << 51) - 19);
        const BIAS: u64 = 8 * ((1u64 << 51) - 1);
        let mut t0 = (self.0[0] + BIAS0) - rhs.0[0];
        let mut t1 = (self.0[1] + BIAS) - rhs.0[1];
        let mut t2 = (self.0[2] + BIAS) - rhs.0[2];
        let mut t3 = (self.0[3] + BIAS) - rhs.0[3];
        let mut t4 = (self.0[4] + BIAS) - rhs.0[4];
        t1 += t0 >> 51;
        t0 &= MASK51;
        t2 += t1 >> 51;
        t1 &= MASK51;
        t3 += t2 >> 51;
        t2 &= MASK51;
        t4 += t3 >> 51;
        t3 &= MASK51;
        t0 += 19 * (t4 >> 51);
        t4 &= MASK51;
        t1 += t0 >> 51;
        t0 &= MASK51;
        Self([t0, t1, t2, t3, t4])
    }

    #[inline(always)]
    fn neg(self) -> Self {
        FE_ZERO.sub(self)
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;
        let b1_19 = (b[1] as u128) * 19;
        let b2_19 = (b[2] as u128) * 19;
        let b3_19 = (b[3] as u128) * 19;
        let b4_19 = (b[4] as u128) * 19;

        let c0 = (a[0] as u128) * (b[0] as u128)
            + (a[1] as u128) * b4_19
            + (a[2] as u128) * b3_19
            + (a[3] as u128) * b2_19
            + (a[4] as u128) * b1_19;
        let mut c1 = (a[0] as u128) * (b[1] as u128)
            + (a[1] as u128) * (b[0] as u128)
            + (a[2] as u128) * b4_19
            + (a[3] as u128) * b3_19
            + (a[4] as u128) * b2_19;
        let mut c2 = (a[0] as u128) * (b[2] as u128)
            + (a[1] as u128) * (b[1] as u128)
            + (a[2] as u128) * (b[0] as u128)
            + (a[3] as u128) * b4_19
            + (a[4] as u128) * b3_19;
        let mut c3 = (a[0] as u128) * (b[3] as u128)
            + (a[1] as u128) * (b[2] as u128)
            + (a[2] as u128) * (b[1] as u128)
            + (a[3] as u128) * (b[0] as u128)
            + (a[4] as u128) * b4_19;
        let mut c4 = (a[0] as u128) * (b[4] as u128)
            + (a[1] as u128) * (b[3] as u128)
            + (a[2] as u128) * (b[2] as u128)
            + (a[3] as u128) * (b[1] as u128)
            + (a[4] as u128) * (b[0] as u128);

        c1 += c0 >> 51;
        let r0_pre = (c0 as u64) & MASK51;
        c2 += c1 >> 51;
        let mut r1 = (c1 as u64) & MASK51;
        c3 += c2 >> 51;
        let mut r2 = (c2 as u64) & MASK51;
        c4 += c3 >> 51;
        let r3 = (c3 as u64) & MASK51;
        let carry = (c4 >> 51) as u64;
        let r4 = (c4 as u64) & MASK51;

        let r0_wide = r0_pre + carry * 19;
        let r0 = r0_wide & MASK51;
        let r1_wide = r1 + (r0_wide >> 51);
        r1 = r1_wide & MASK51;
        r2 += r1_wide >> 51;

        Self([r0, r1, r2, r3, r4])
    }

    #[inline(never)]
    fn mul_noinline(self, rhs: Self) -> Self {
        self.mul(rhs)
    }

    #[inline(always)]
    fn sq(self) -> Self {
        let a = self.0;
        let a0_2 = (a[0] as u128) << 1;
        let a1_2 = (a[1] as u128) << 1;
        let a1_38 = (a[1] as u128) * 38;
        let a2_38 = (a[2] as u128) * 38;
        let a3_38 = (a[3] as u128) * 38;
        let a3_19 = (a[3] as u128) * 19;
        let a4_19 = (a[4] as u128) * 19;

        let c0 = (a[0] as u128) * (a[0] as u128)
            + a1_38 * (a[4] as u128)
            + a2_38 * (a[3] as u128);
        let mut c1 = a0_2 * (a[1] as u128)
            + a2_38 * (a[4] as u128)
            + a3_19 * (a[3] as u128);
        let mut c2 = a0_2 * (a[2] as u128)
            + (a[1] as u128) * (a[1] as u128)
            + a3_38 * (a[4] as u128);
        let mut c3 = a0_2 * (a[3] as u128)
            + a1_2 * (a[2] as u128)
            + a4_19 * (a[4] as u128);
        let mut c4 = a0_2 * (a[4] as u128)
            + a1_2 * (a[3] as u128)
            + (a[2] as u128) * (a[2] as u128);

        c1 += c0 >> 51;
        let r0_pre = (c0 as u64) & MASK51;
        c2 += c1 >> 51;
        let mut r1 = (c1 as u64) & MASK51;
        c3 += c2 >> 51;
        let mut r2 = (c2 as u64) & MASK51;
        c4 += c3 >> 51;
        let r3 = (c3 as u64) & MASK51;
        let carry = (c4 >> 51) as u64;
        let r4 = (c4 as u64) & MASK51;

        let r0_wide = r0_pre + carry * 19;
        let r0 = r0_wide & MASK51;
        let r1_wide = r1 + (r0_wide >> 51);
        r1 = r1_wide & MASK51;
        r2 += r1_wide >> 51;

        Self([r0, r1, r2, r3, r4])
    }

    #[inline(never)]
    fn sq_n(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.sq();
        }
        self
    }

    /// `self^((p - 5) / 8) = self^(2^252 - 3) mod p`.
    #[inline(never)]
    fn pow_p58(self) -> Self {
        let x2 = self.sq_n(1).mul_noinline(self);
        let x4 = x2.sq_n(2).mul_noinline(x2);
        let x5 = x4.sq_n(1).mul_noinline(self);
        let x10 = x5.sq_n(5).mul_noinline(x5);
        let x20 = x10.sq_n(10).mul_noinline(x10);
        let x25 = x20.sq_n(5).mul_noinline(x5);
        let x50 = x25.sq_n(25).mul_noinline(x25);
        let x100 = x50.sq_n(50).mul_noinline(x50);
        let x200 = x100.sq_n(100).mul_noinline(x100);
        let x250 = x200.sq_n(50).mul_noinline(x50);
        x250.sq_n(2).mul_noinline(self)
    }

    /// `self^(p - 2) = self^(8 * (2^252 - 3) + 3) mod p`.
    #[inline(never)]
    fn inv(self) -> Self {
        let x3 = self.sq().mul(self);
        self.pow_p58().sq_n(3).mul_noinline(x3)
    }

    fn cswap(swap: u64, a: &mut Self, b: &mut Self) {
        let mask = 0u64.wrapping_sub(swap & 1);
        for i in 0..5 {
            let t = mask & (a.0[i] ^ b.0[i]);
            a.0[i] ^= t;
            b.0[i] ^= t;
        }
    }

    fn to_bytes(self) -> [u8; 32] {
        let mut l = self.0;
        for _ in 0..2 {
            l[1] += l[0] >> 51;
            l[0] &= MASK51;
            l[2] += l[1] >> 51;
            l[1] &= MASK51;
            l[3] += l[2] >> 51;
            l[2] &= MASK51;
            l[4] += l[3] >> 51;
            l[3] &= MASK51;
            l[0] += 19 * (l[4] >> 51);
            l[4] &= MASK51;
        }
        let mut q = (l[0] + 19) >> 51;
        q = (l[1] + q) >> 51;
        q = (l[2] + q) >> 51;
        q = (l[3] + q) >> 51;
        q = (l[4] + q) >> 51;

        l[0] += 19 * q;
        l[1] += l[0] >> 51;
        l[0] &= MASK51;
        l[2] += l[1] >> 51;
        l[1] &= MASK51;
        l[3] += l[2] >> 51;
        l[2] &= MASK51;
        l[4] += l[3] >> 51;
        l[3] &= MASK51;
        l[4] &= MASK51;

        let mut out = [0u8; 32];
        let w0 = l[0] | (l[1] << 51);
        let w1 = (l[1] >> 13) | (l[2] << 38);
        let w2 = (l[2] >> 26) | (l[3] << 25);
        let w3 = (l[3] >> 39) | (l[4] << 12);
        out[0..8].copy_from_slice(&w0.to_le_bytes());
        out[8..16].copy_from_slice(&w1.to_le_bytes());
        out[16..24].copy_from_slice(&w2.to_le_bytes());
        out[24..32].copy_from_slice(&w3.to_le_bytes());
        out
    }

    fn from_canonical_bytes(bytes: &[u8; 32]) -> Option<Self> {
        if (bytes[31] >> 7) != 0 {
            return None;
        }
        let fe = fe_from_le_unchecked(bytes);
        if &fe.to_bytes() != bytes {
            return None;
        }
        Some(fe)
    }

    fn is_zero(self) -> bool {
        self.to_bytes() == [0u8; 32]
    }

    fn eq_mod_p(self, rhs: Self) -> bool {
        self.sub(rhs).is_zero()
    }
}

#[derive(Clone, Copy, Debug)]
struct ExtPoint {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

#[derive(Clone, Copy, Debug)]
struct CachedPoint {
    y_plus_x: Fe,
    y_minus_x: Fe,
    z2: Fe,
    t2d: Fe,
}

const IDENTITY: ExtPoint = ExtPoint {
    x: FE_ZERO,
    y: FE_ONE,
    z: FE_ONE,
    t: FE_ZERO,
};

const CACHED_IDENTITY: CachedPoint = CachedPoint {
    y_plus_x: FE_ONE,
    y_minus_x: FE_ONE,
    z2: Fe([2, 0, 0, 0, 0]),
    t2d: FE_ZERO,
};

impl ExtPoint {
    #[inline]
    fn basepoint() -> Self {
        Self {
            x: BASEPOINT_X,
            y: BASEPOINT_Y,
            z: FE_ONE,
            t: BASEPOINT_X.mul(BASEPOINT_Y),
        }
    }

    #[inline]
    fn neg(self) -> Self {
        Self {
            x: self.x.neg(),
            y: self.y,
            z: self.z,
            t: self.t.neg(),
        }
    }

    #[inline(never)]
    fn to_cached(self) -> CachedPoint {
        CachedPoint {
            y_plus_x: self.y.add(self.x),
            y_minus_x: self.y.sub(self.x),
            z2: self.z.add(self.z),
            t2d: self.t.mul(FE_2D),
        }
    }

    #[inline(never)]
    fn add_cached_efgh(self, rhs: &CachedPoint) -> (Fe, Fe, Fe, Fe) {
        let a = self.y.sub(self.x).mul(rhs.y_minus_x);
        let b = self.y.add(self.x).mul(rhs.y_plus_x);
        let c = self.t.mul(rhs.t2d);
        let d = self.z.mul(rhs.z2);
        (b.sub(a), d.sub(c), d.add(c), b.add(a))
    }

    #[inline(never)]
    fn add_cached(self, rhs: &CachedPoint) -> Self {
        let (e, f, g, h) = self.add_cached_efgh(rhs);
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    #[inline(never)]
    fn add(self, rhs: &Self) -> Self {
        self.add_cached(&rhs.to_cached())
    }

    #[inline(never)]
    fn double(self) -> Self {
        let a = self.x.sq();
        let b = self.y.sq();
        let c = self.z.sq();
        let c2 = c.add(c);
        let xpy = self.x.add(self.y).sq();
        let e = xpy.sub(a.add(b));
        let g = b.sub(a);
        let f = g.sub(c2);
        let h = FE_ZERO.sub(a.add(b));
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: e.mul(h),
        }
    }

    #[inline(never)]
    fn double_no_t(self) -> Self {
        let a = self.x.sq();
        let b = self.y.sq();
        let c = self.z.sq();
        let c2 = c.add(c);
        let xpy = self.x.add(self.y).sq();
        let e = xpy.sub(a.add(b));
        let g = b.sub(a);
        let f = g.sub(c2);
        let h = FE_ZERO.sub(a.add(b));
        Self {
            x: e.mul(f),
            y: g.mul(h),
            z: f.mul(g),
            t: FE_ZERO,
        }
    }

    fn is_identity(&self) -> bool {
        self.x.is_zero() && self.y.eq_mod_p(self.z)
    }

    fn is_small_order(&self) -> bool {
        self.double_no_t()
            .double_no_t()
            .double_no_t()
            .is_identity()
    }

    fn eq_point(&self, rhs: &Self) -> bool {
        self.x.mul(rhs.z).eq_mod_p(rhs.x.mul(self.z))
            && self.y.mul(rhs.z).eq_mod_p(rhs.y.mul(self.z))
    }

    fn compress(self) -> [u8; 32] {
        let z_inv = self.z.inv();
        let x = self.x.mul(z_inv).to_bytes();
        let mut y = self.y.mul(z_inv).to_bytes();
        y[31] |= (x[0] & 1) << 7;
        y
    }

    #[inline(never)]
    fn decompress_canonical(bytes: &[u8; 32]) -> Option<Self> {
        let sign = (bytes[31] >> 7) & 1;
        let mut y_bytes = *bytes;
        y_bytes[31] &= 0x7f;
        let y = Fe::from_canonical_bytes(&y_bytes)?;

        let y2 = y.sq_n(1);
        let u = y2.sub(FE_ONE);
        let v = y2.mul_noinline(FE_D).add(FE_ONE);
        let v3 = v.sq_n(1).mul_noinline(v);
        let v7 = v3.sq_n(1).mul_noinline(v);
        let uv7 = u.mul_noinline(v7);
        let mut x = u.mul_noinline(v3).mul_noinline(uv7.pow_p58());

        let vx2 = v.mul_noinline(x.sq_n(1));
        if !vx2.eq_mod_p(u) {
            if vx2.eq_mod_p(u.neg()) {
                x = x.mul_noinline(FE_SQRT_M1);
            } else {
                return None;
            }
        }
        let x_bytes = x.to_bytes();
        if x_bytes == [0u8; 32] && sign == 1 {
            return None;
        }
        if (x_bytes[0] & 1) != sign {
            x = x.neg();
        }
        Some(Self {
            x,
            y,
            z: FE_ONE,
            t: x.mul_noinline(y),
        })
    }
}

pub fn scalar_is_canonical(s: &[u8; 32]) -> bool {
    let w = [
        u64::from_le_bytes(s[0..8].try_into().unwrap()),
        u64::from_le_bytes(s[8..16].try_into().unwrap()),
        u64::from_le_bytes(s[16..24].try_into().unwrap()),
        u64::from_le_bytes(s[24..32].try_into().unwrap()),
    ];
    for i in (0..4).rev() {
        if w[i] < ORDER_L[i] {
            return true;
        }
        if w[i] > ORDER_L[i] {
            return false;
        }
    }
    false
}

#[inline(never)]
fn reduce_512_mod_l(wide: &[u8; 64]) -> [u8; 32] {
    let mut rem = [0u64; 5];
    for byte_idx in (0..64).rev() {
        let mut carry = wide[byte_idx] as u64;
        for limb in &mut rem {
            let next_carry = *limb >> 56;
            *limb = (*limb << 8) | carry;
            carry = next_carry;
        }
        let top = ((rem[4] as u128) << 64) | (rem[3] as u128);
        let q = top / ((1u128 << 60) + 1);
        if q > 0 {
            let p0 = q * (ORDER_L[0] as u128);
            let p1 = q * (ORDER_L[1] as u128) + (p0 >> 64);
            let p2 = p1 >> 64;
            let p3 = q * (ORDER_L[3] as u128) + (p2 >> 64);
            let sub_limbs = [
                p0 as u64,
                p1 as u64,
                p2 as u64,
                p3 as u64,
                (p3 >> 64) as u64,
            ];
            let mut borrow = 0u128;
            for i in 0..5 {
                let s = (sub_limbs[i] as u128) + borrow;
                if (rem[i] as u128) >= s {
                    rem[i] = ((rem[i] as u128) - s) as u64;
                    borrow = 0;
                } else {
                    rem[i] = ((1u128 << 64) + (rem[i] as u128) - s) as u64;
                    borrow = 1;
                }
            }
        }
        if rem[4] > 0
            || (rem[3], rem[2], rem[1], rem[0])
                >= (ORDER_L[3], ORDER_L[2], ORDER_L[1], ORDER_L[0])
        {
            let mut borrow = 0u128;
            for i in 0..4 {
                let s = (ORDER_L[i] as u128) + borrow;
                if (rem[i] as u128) >= s {
                    rem[i] = ((rem[i] as u128) - s) as u64;
                    borrow = 0;
                } else {
                    rem[i] = ((1u128 << 64) + (rem[i] as u128) - s) as u64;
                    borrow = 1;
                }
            }
            rem[4] -= borrow as u64;
        }
    }
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&rem[i].to_le_bytes());
    }
    out
}

#[inline(always)]
fn two_bits_at(scalar: &[u8; 32], win_idx: usize) -> usize {
    let bit_pos = 2 * win_idx;
    let byte = scalar[bit_pos / 8];
    ((byte >> (bit_pos % 8)) & 0x03) as usize
}

#[inline(never)]
fn shamir_mul2(s: &[u8; 32], b_pt: &ExtPoint, k: &[u8; 32], q_pt: &ExtPoint) -> ExtPoint {
    let mut table: Box<[[CachedPoint; 4]; 4]> = Box::new([[CACHED_IDENTITY; 4]; 4]);
    let b2 = b_pt.double();
    let b3 = b2.add(b_pt);
    let bs = [IDENTITY, *b_pt, b2, b3];

    let q2 = q_pt.double();
    let q3 = q2.add(q_pt);
    let qs = [IDENTITY, *q_pt, q2, q3];

    for i in 0..4 {
        for j in 0..4 {
            let pt = if i == 0 {
                qs[j]
            } else if j == 0 {
                bs[i]
            } else {
                bs[i].add(&qs[j])
            };
            table[i][j] = pt.to_cached();
        }
    }

    let mut acc = IDENTITY;
    for win in (0..128).rev() {
        let si = two_bits_at(s, win);
        let ki = two_bits_at(k, win);
        if si != 0 || ki != 0 {
            acc = acc.double_no_t().double().add_cached(&table[si][ki]);
        } else {
            acc = acc.double_no_t().double_no_t();
        }
    }
    acc
}

fn scalar_mul_base(scalar: &[u8; 32]) -> ExtPoint {
    let b = ExtPoint::basepoint();
    let zero = [0u8; 32];
    shamir_mul2(scalar, &b, &zero, &IDENTITY)
}

/// True iff `bytes` is a canonical encoding of a point on the Edwards25519 curve (used by PDA checks).
pub fn ed25519_is_on_curve(bytes: &[u8; 32]) -> bool {
    ExtPoint::decompress_canonical(bytes).is_some()
}

/// Canonical, decompressible Edwards point outside the small-order subgroup.
#[cfg(target_os = "solana")]
#[inline(never)]
pub fn strict_point(bytes: &[u8; 32]) -> bool {
    let mut y = *bytes;
    y[31] &= 0x7f;
    if Fe::from_canonical_bytes(&y).is_none() {
        return false;
    }
    let mut cofactor = [0u8; 32];
    cofactor[0] = 8;
    let mut product = [0u8; 32];
    let mut identity = [0u8; 32];
    identity[0] = 1;
    let rc = unsafe {
        solana_define_syscall::definitions::sol_curve_group_op(
            0,
            2,
            cofactor.as_ptr(),
            bytes.as_ptr(),
            product.as_mut_ptr(),
        )
    };
    rc == 0 && product != identity
}

#[cfg(not(target_os = "solana"))]
pub fn strict_point(bytes: &[u8; 32]) -> bool {
    ExtPoint::decompress_canonical(bytes).is_some_and(|p| !p.is_small_order())
}

/// Verify an Ed25519 signature under strict `ed25519-dalek::VerifyingKey::verify_strict` rules:
/// - Returns `Err(false)` if `pk_bytes` is not a valid non-small-order Ed25519 public key.
/// - Returns `Err(true)` if the signature encoding, torsion check, or group equation fails.
#[cfg(target_os = "solana")]
#[inline(never)]
pub fn verify_ed25519_strict(
    pk_bytes: &[u8; 32],
    msg: &[u8],
    sig_bytes: &[u8; 64],
) -> Result<(), bool> {
    const CURVE25519_EDWARDS: u64 = 0;
    let mut y = *pk_bytes;
    y[31] &= 0x7f;
    if Fe::from_canonical_bytes(&y).is_none() {
        return Err(false);
    }
    let mut cofactor = [0u8; 32];
    cofactor[0] = 8;
    let mut product = [0u8; 32];
    let mut identity = [0u8; 32];
    identity[0] = 1;
    let rc_pk = unsafe {
        solana_define_syscall::definitions::sol_curve_group_op(
            0,
            2,
            cofactor.as_ptr(),
            pk_bytes.as_ptr(),
            product.as_mut_ptr(),
        )
    };
    if rc_pk != 0 {
        return Err(false);
    }
    if product == identity {
        return Err(false);
    }
    let r_bytes: &[u8; 32] = sig_bytes[..32].try_into().unwrap();
    let s_bytes: &[u8; 32] = sig_bytes[32..].try_into().unwrap();
    if !scalar_is_canonical(s_bytes) || !strict_point(r_bytes) {
        return Err(true);
    }

    let mut hasher = Sha512::new();
    hasher.update(r_bytes);
    hasher.update(pk_bytes);
    hasher.update(msg);
    let digest: [u8; 64] = hasher.finalize().into();
    let k_bytes = reduce_512_mod_l(&digest);

    let mut neg_pk = *pk_bytes;
    neg_pk[31] ^= 0x80;
    let scalars: [[u8; 32]; 2] = [*s_bytes, k_bytes];
    let points: [[u8; 32]; 2] = [BASEPOINT_Y_LE, neg_pk];
    let mut check_r = [0u8; 32];
    let rc_msm = unsafe {
        solana_define_syscall::definitions::sol_curve_multiscalar_mul(
            CURVE25519_EDWARDS,
            scalars.as_ptr() as *const u8,
            points.as_ptr() as *const u8,
            2,
            check_r.as_mut_ptr(),
        )
    };
    if rc_msm != 0 || &check_r != r_bytes {
        return Err(true);
    }
    Ok(())
}

#[cfg(not(target_os = "solana"))]
#[inline(never)]
pub fn verify_ed25519_strict(
    pk_bytes: &[u8; 32],
    msg: &[u8],
    sig_bytes: &[u8; 64],
) -> Result<(), bool> {
    let a_pt = ExtPoint::decompress_canonical(pk_bytes).ok_or(false)?;
    if a_pt.is_small_order() {
        return Err(false);
    }

    let r_bytes: &[u8; 32] = sig_bytes[0..32].try_into().unwrap();
    let s_bytes: &[u8; 32] = sig_bytes[32..64].try_into().unwrap();
    if !scalar_is_canonical(s_bytes) {
        return Err(true);
    }
    let r_pt = ExtPoint::decompress_canonical(r_bytes).ok_or(true)?;
    if r_pt.is_small_order() {
        return Err(true);
    }

    let mut hasher = Sha512::new();
    hasher.update(r_bytes);
    hasher.update(pk_bytes);
    hasher.update(msg);
    let digest: [u8; 64] = hasher.finalize().into();
    let k_bytes = reduce_512_mod_l(&digest);

    let b_pt = ExtPoint::basepoint();
    let neg_a = a_pt.neg();
    let check_pt = shamir_mul2(s_bytes, &b_pt, &k_bytes, &neg_a);
    if !check_pt.eq_point(&r_pt) {
        return Err(true);
    }
    Ok(())
}

/// Derive `(ed25519_public_key, x25519_secret_scalar)` from a 32-byte RFC 8032 seed.
pub fn ed25519_keypair_from_seed(seed: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    let h: [u8; 64] = Sha512::digest(seed).into();
    let mut scalar = [0u8; 32];
    scalar.copy_from_slice(&h[..32]);
    scalar[0] &= 248;
    scalar[31] &= 127;
    scalar[31] |= 64;
    let pk = scalar_mul_base(&scalar).compress();
    (pk, scalar)
}

/// RFC 8032 deterministic Ed25519 signature over `msg` using `seed`.
pub fn ed25519_sign(seed: &[u8; 32], msg: &[u8]) -> [u8; 64] {
    let h: [u8; 64] = Sha512::digest(seed).into();
    let mut a = [0u8; 32];
    a.copy_from_slice(&h[..32]);
    a[0] &= 248;
    a[31] &= 127;
    a[31] |= 64;
    let prefix = &h[32..64];
    let pk = scalar_mul_base(&a).compress();

    let mut hr = Sha512::new();
    hr.update(prefix);
    hr.update(msg);
    let r_wide: [u8; 64] = hr.finalize().into();
    let r_scalar = reduce_512_mod_l(&r_wide);
    let r_enc = scalar_mul_base(&r_scalar).compress();

    let mut hk = Sha512::new();
    hk.update(r_enc);
    hk.update(pk);
    hk.update(msg);
    let k_wide: [u8; 64] = hk.finalize().into();
    let k_scalar = reduce_512_mod_l(&k_wide);

    // Compute `r_scalar + k_scalar * a` as a 512-bit integer, then reduce mod L.
    let mut prod = [0u64; 8];
    let kw = [
        u64::from_le_bytes(k_scalar[0..8].try_into().unwrap()),
        u64::from_le_bytes(k_scalar[8..16].try_into().unwrap()),
        u64::from_le_bytes(k_scalar[16..24].try_into().unwrap()),
        u64::from_le_bytes(k_scalar[24..32].try_into().unwrap()),
    ];
    let aw = [
        u64::from_le_bytes(a[0..8].try_into().unwrap()),
        u64::from_le_bytes(a[8..16].try_into().unwrap()),
        u64::from_le_bytes(a[16..24].try_into().unwrap()),
        u64::from_le_bytes(a[24..32].try_into().unwrap()),
    ];
    let rw = [
        u64::from_le_bytes(r_scalar[0..8].try_into().unwrap()),
        u64::from_le_bytes(r_scalar[8..16].try_into().unwrap()),
        u64::from_le_bytes(r_scalar[16..24].try_into().unwrap()),
        u64::from_le_bytes(r_scalar[24..32].try_into().unwrap()),
    ];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let acc = (prod[i + j] as u128) + (kw[i] as u128) * (aw[j] as u128) + carry;
            prod[i + j] = acc as u64;
            carry = acc >> 64;
        }
        prod[i + 4] = prod[i + 4].wrapping_add(carry as u64);
    }
    let mut carry = 0u128;
    for i in 0..4 {
        let acc = (prod[i] as u128) + (rw[i] as u128) + carry;
        prod[i] = acc as u64;
        carry = acc >> 64;
    }
    for limb in &mut prod[4..8] {
        let acc = (*limb as u128) + carry;
        *limb = acc as u64;
        carry = acc >> 64;
    }
    let mut s_wide = [0u8; 64];
    for i in 0..8 {
        s_wide[8 * i..8 * i + 8].copy_from_slice(&prod[i].to_le_bytes());
    }
    let s_scalar = reduce_512_mod_l(&s_wide);

    let mut sig = [0u8; 64];
    sig[..32].copy_from_slice(&r_enc);
    sig[32..].copy_from_slice(&s_scalar);
    sig
}

/// Convert a valid Ed25519 public key to its birationally equivalent X25519 Montgomery `u`-coordinate.
/// Returns `None` if `pk` is not a valid canonical point or if `y == 1` (identity).
pub fn ed25519_pk_to_montgomery(pk: &[u8; 32]) -> Option<[u8; 32]> {
    let pt = ExtPoint::decompress_canonical(pk)?;
    let num = FE_ONE.add(pt.y);
    let den = FE_ONE.sub(pt.y);
    if den.is_zero() {
        return None;
    }
    Some(num.mul(den.inv()).to_bytes())
}

/// RFC 7748 X25519 scalar multiplication. Returns `None` on all-zero low-order shared secret.
pub fn x25519_mul(secret: &[u8; 32], u_bytes: &[u8; 32]) -> Option<[u8; 32]> {
    let mut k = *secret;
    k[0] &= 248;
    k[31] &= 127;
    k[31] |= 64;

    let mut u_clamped = *u_bytes;
    u_clamped[31] &= 127;
    let x_1 = fe_from_le_unchecked(&u_clamped);

    let mut x_2 = FE_ONE;
    let mut z_2 = FE_ZERO;
    let mut x_3 = x_1;
    let mut z_3 = FE_ONE;
    let mut swap = 0u64;

    for t in (0..255).rev() {
        let k_t = ((k[t >> 3] >> (t & 7)) & 1) as u64;
        swap ^= k_t;
        Fe::cswap(swap, &mut x_2, &mut x_3);
        Fe::cswap(swap, &mut z_2, &mut z_3);
        swap = k_t;

        let a = x_2.add(z_2);
        let aa = a.sq();
        let b = x_2.sub(z_2);
        let bb = b.sq();
        let e = aa.sub(bb);
        let c = x_3.add(z_3);
        let d = x_3.sub(z_3);
        let da = d.mul(a);
        let cb = c.mul(b);
        x_3 = da.add(cb).sq();
        z_3 = x_1.mul(da.sub(cb).sq());
        x_2 = aa.mul(bb);
        z_2 = e.mul(aa.add(FE_A24.mul(e)));
    }
    Fe::cswap(swap, &mut x_2, &mut x_3);
    Fe::cswap(swap, &mut z_2, &mut z_3);

    let out = x_2.mul(z_2.inv()).to_bytes();
    if out == [0u8; 32] {
        return None;
    }
    Some(out)
}

/// RFC 7748 X25519 public key `X25519(secret, 9)`.
pub fn x25519_public_key(secret: &[u8; 32]) -> [u8; 32] {
    let mut base = [0u8; 32];
    base[0] = 9;
    x25519_mul(secret, &base).expect("X25519 basepoint output is non-zero")
}

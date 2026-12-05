//! Native NIST P-256 base field `F_{p_256}` and quadratic extension `F_{p_256^2} = F[i]/(i^2 + 1)`.
//!
//! `p_256 = 2^256 - 2^224 + 2^192 + 2^96 - 1`:
//! * `p_256 ≡ 3 (mod 4)`, so `-1` is a quadratic non-residue and `F_{p_256^2} = F[i]/(i^2 + 1)`.
//! * `p_256 ≡ -1 (mod 2^64)`, so `-p_256^{-1} ≡ 1 (mod 2^64)` — CIOS Montgomery reduction needs
//!   zero `m`-multiplication (`m = t_0`) and only two `u128` products per limb (`p_2 = 0`).
//! * `p_256 + 1 = 2^96 * (2^160 - 2^128 + 2^96 + 1)`, so `C(F_{p_256})` has 2-adicity `96`.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use dsig_field::Transcript;

/// `p_256 = 2^256 - 2^224 + 2^192 + 2^96 - 1` (little-endian 64-bit limbs).
pub const P256_MODULUS: [u64; 4] = [
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_ffff,
    0x0000_0000_0000_0000,
    0xffff_ffff_0000_0001,
];

/// Group order `n` of NIST P-256 (little-endian 64-bit limbs).
pub const P256_ORDER_N: [u64; 4] = [
    0xf3b9_cac2_fc63_2551,
    0xbce6_faad_a717_9e84,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_0000_0000,
];

/// `R = 2^256 mod p_256`.
const MONT_R: [u64; 4] = [
    0x0000_0000_0000_0001,
    0xffff_ffff_0000_0000,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_fffe,
];

/// `R^2 = 2^512 mod p_256`.
const MONT_R2: [u64; 4] = [
    0x0000_0000_0000_0003,
    0xffff_fffb_ffff_ffff,
    0xffff_ffff_ffff_fffe,
    0x0000_0004_ffff_fffd,
];

/// NIST P-256 curve constant `b` (canonical limbs).
pub const P256_B_LIMBS: [u64; 4] = [
    0x3bce_3c3e_27d2_604b,
    0x651d_06b0_cc53_b0f6,
    0xb3eb_bd55_7698_86bc,
    0x5ac6_35d8_aa3a_93e7,
];

/// NIST P-256 generator `G.x` (canonical limbs).
pub const P256_GX_LIMBS: [u64; 4] = [
    0xf4a1_3945_d898_c296,
    0x7703_7d81_2deb_33a0,
    0xf8bc_e6e5_63a4_40f2,
    0x6b17_d1f2_e12c_4247,
];

/// NIST P-256 generator `G.y` (canonical limbs).
pub const P256_GY_LIMBS: [u64; 4] = [
    0xcbb6_4068_37bf_51f5,
    0x2bce_3357_6b31_5ece,
    0x8ee7_eb4a_7c0f_9e16,
    0x4fe3_42e2_fe1a_7f9b,
];

#[inline(always)]
const fn adc(a: u64, b: u64, carry: u64) -> (u64, u64) {
    let s = (a as u128) + (b as u128) + (carry as u128);
    (s as u64, (s >> 64) as u64)
}

#[inline(always)]
const fn sbb(a: u64, b: u64, borrow: u64) -> (u64, u64) {
    let d = (a as u128).wrapping_sub((b as u128) + (borrow as u128));
    (d as u64, (d >> 127) as u64)
}

/// Compare two 4-limb little-endian unsigned integers: returns `true` iff `a >= b`.
#[inline(always)]
pub const fn limbs_ge(a: &[u64; 4], b: &[u64; 4]) -> bool {
    if a[3] != b[3] {
        return a[3] > b[3];
    }
    if a[2] != b[2] {
        return a[2] > b[2];
    }
    if a[1] != b[1] {
        return a[1] > b[1];
    }
    a[0] >= b[0]
}

/// Conditional subtract `P256_MODULUS` given a 5-limb value `t < 2 * p_256`.
#[inline(always)]
const fn sub_p_if_needed(t: [u64; 4], t4: u64) -> [u64; 4] {
    let (d0, b0) = sbb(t[0], P256_MODULUS[0], 0);
    let (d1, b1) = sbb(t[1], P256_MODULUS[1], b0);
    let (d2, b2) = sbb(t[2], P256_MODULUS[2], b1);
    let (d3, b3) = sbb(t[3], P256_MODULUS[3], b2);
    let (_, b4) = sbb(t4, 0, b3);
    // If b4 == 0, t >= P so return d; else return t.
    let mask = 0u64.wrapping_sub(b4); // 0 if d, all-1s if t
    [
        (d0 & !mask) | (t[0] & mask),
        (d1 & !mask) | (t[1] & mask),
        (d2 & !mask) | (t[2] & mask),
        (d3 & !mask) | (t[3] & mask),
    ]
}

/// CIOS Montgomery multiplication `a * b * 2^-256 mod p_256` (`a, b < p_256`).
#[inline]
const fn mont_mul(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    let mut t0 = 0u64;
    let mut t1 = 0u64;
    let mut t2 = 0u64;
    let mut t3 = 0u64;
    let mut t4 = 0u64;
    let mut i = 0;
    while i < 4 {
        let bi = b[i] as u128;
        let s0 = (t0 as u128) + (a[0] as u128) * bi;
        t0 = s0 as u64;
        let c = s0 >> 64;
        let s1 = (t1 as u128) + (a[1] as u128) * bi + c;
        t1 = s1 as u64;
        let c = s1 >> 64;
        let s2 = (t2 as u128) + (a[2] as u128) * bi + c;
        t2 = s2 as u64;
        let c = s2 >> 64;
        let s3 = (t3 as u128) + (a[3] as u128) * bi + c;
        t3 = s3 as u64;
        let c = s3 >> 64;
        let s4 = (t4 as u128) + c;
        t4 = s4 as u64;
        let t5 = (s4 >> 64) as u64;

        // m = t0 * (-p^{-1} mod 2^64) = t0.
        // t0 + m * (2^64 - 1) = m * 2^64 => exact carry m into limb 1.
        let m = t0 as u128;
        let r1 = (t1 as u128) + m * 0x0000_0000_ffff_ffffu128 + m;
        t0 = r1 as u64;
        let c = r1 >> 64;
        let r2 = (t2 as u128) + c;
        t1 = r2 as u64;
        let c = r2 >> 64;
        let r3 = (t3 as u128) + m * 0xffff_ffff_0000_0001u128 + c;
        t2 = r3 as u64;
        let c = r3 >> 64;
        let r4 = (t4 as u128) + c;
        t3 = r4 as u64;
        let c = (r4 >> 64) as u64;
        t4 = t5 + c;

        i += 1;
    }
    sub_p_if_needed([t0, t1, t2, t3], t4)
}

/// An element of `F_{p_256}` stored in Montgomery form (`val * 2^256 mod p_256`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Fp256(pub(crate) [u64; 4]);

impl Fp256 {
    pub const ZERO: Self = Self([0; 4]);
    pub const ONE: Self = Self(MONT_R);
    pub const TWO: Self = Self::from_u64(2);
    pub const THREE: Self = Self::from_u64(3);
    pub const INV2: Self = Self::from_limbs([
        0x0000_0000_0000_0000,
        0x0000_0000_8000_0000,
        0x8000_0000_0000_0000,
        0x7fff_ffff_8000_0000,
    ]);
    pub const BYTES: usize = 32;

    pub const CURVE_B: Self = Self::from_limbs(P256_B_LIMBS);
    pub const CURVE_GX: Self = Self::from_limbs(P256_GX_LIMBS);
    pub const CURVE_GY: Self = Self::from_limbs(P256_GY_LIMBS);

    /// Construct from canonical little-endian limbs `< p_256` (reduces mod `p_256` if `>= p_256`).
    #[inline]
    pub const fn from_limbs(limbs: [u64; 4]) -> Self {
        let reduced = sub_p_if_needed(limbs, 0);
        Self(mont_mul(reduced, MONT_R2))
    }

    /// Construct from canonical limbs strictly `< p_256`, returning `None` if `>= p_256`.
    #[inline]
    pub const fn from_canonical_limbs(limbs: [u64; 4]) -> Option<Self> {
        if limbs_ge(&limbs, &P256_MODULUS) {
            return None;
        }
        Some(Self(mont_mul(limbs, MONT_R2)))
    }

    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        Self::from_limbs([v, 0, 0, 0])
    }

    /// Extract canonical little-endian limbs in `[0, p_256)`.
    #[inline]
    pub const fn to_limbs(self) -> [u64; 4] {
        mont_mul(self.0, [1, 0, 0, 0])
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    /// Parse a 32-byte little-endian canonical element (`None` if `>= p_256`).
    #[inline]
    pub fn from_le_bytes(bytes: &[u8; 32]) -> Option<Self> {
        let limbs = [
            u64::from_le_bytes(bytes[0..8].try_into().unwrap()),
            u64::from_le_bytes(bytes[8..16].try_into().unwrap()),
            u64::from_le_bytes(bytes[16..24].try_into().unwrap()),
            u64::from_le_bytes(bytes[24..32].try_into().unwrap()),
        ];
        Self::from_canonical_limbs(limbs)
    }

    #[inline]
    pub fn to_le_bytes(self) -> [u8; 32] {
        let limbs = self.to_limbs();
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[8 * i..8 * (i + 1)].copy_from_slice(&limbs[i].to_le_bytes());
        }
        out
    }

    /// Parse a 32-byte big-endian unsigned integer, reducing modulo `p_256` if `>= p_256`.
    #[inline]
    pub fn from_be_bytes_mod(bytes: &[u8; 32]) -> Self {
        let limbs = [
            u64::from_be_bytes(bytes[24..32].try_into().unwrap()),
            u64::from_be_bytes(bytes[16..24].try_into().unwrap()),
            u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
            u64::from_be_bytes(bytes[0..8].try_into().unwrap()),
        ];
        Self::from_limbs(limbs)
    }

    /// Parse a 32-byte big-endian canonical field element (`None` if `>= p_256`).
    #[inline]
    pub fn from_be_bytes_canonical(bytes: &[u8; 32]) -> Option<Self> {
        let limbs = [
            u64::from_be_bytes(bytes[24..32].try_into().unwrap()),
            u64::from_be_bytes(bytes[16..24].try_into().unwrap()),
            u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
            u64::from_be_bytes(bytes[0..8].try_into().unwrap()),
        ];
        Self::from_canonical_limbs(limbs)
    }

    #[inline]
    pub fn to_be_bytes(self) -> [u8; 32] {
        let limbs = self.to_limbs();
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&limbs[3].to_be_bytes());
        out[8..16].copy_from_slice(&limbs[2].to_be_bytes());
        out[16..24].copy_from_slice(&limbs[1].to_be_bytes());
        out[24..32].copy_from_slice(&limbs[0].to_be_bytes());
        out
    }

    #[inline]
    pub const fn add_const(self, rhs: Self) -> Self {
        let (s0, c0) = adc(self.0[0], rhs.0[0], 0);
        let (s1, c1) = adc(self.0[1], rhs.0[1], c0);
        let (s2, c2) = adc(self.0[2], rhs.0[2], c1);
        let (s3, c3) = adc(self.0[3], rhs.0[3], c2);
        Self(sub_p_if_needed([s0, s1, s2, s3], c3))
    }

    #[inline]
    pub const fn sub_const(self, rhs: Self) -> Self {
        let (d0, b0) = sbb(self.0[0], rhs.0[0], 0);
        let (d1, b1) = sbb(self.0[1], rhs.0[1], b0);
        let (d2, b2) = sbb(self.0[2], rhs.0[2], b1);
        let (d3, b3) = sbb(self.0[3], rhs.0[3], b2);
        let mask = 0u64.wrapping_sub(b3);
        let (r0, c0) = adc(d0, P256_MODULUS[0] & mask, 0);
        let (r1, c1) = adc(d1, P256_MODULUS[1] & mask, c0);
        let (r2, c2) = adc(d2, P256_MODULUS[2] & mask, c1);
        let (r3, _) = adc(d3, P256_MODULUS[3] & mask, c2);
        Self([r0, r1, r2, r3])
    }

    #[inline]
    pub const fn neg_const(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        let (d0, b0) = sbb(P256_MODULUS[0], self.0[0], 0);
        let (d1, b1) = sbb(P256_MODULUS[1], self.0[1], b0);
        let (d2, b2) = sbb(P256_MODULUS[2], self.0[2], b1);
        let (d3, _) = sbb(P256_MODULUS[3], self.0[3], b2);
        Self([d0, d1, d2, d3])
    }

    #[inline]
    pub const fn mul_const(self, rhs: Self) -> Self {
        Self(mont_mul(self.0, rhs.0))
    }

    #[inline]
    pub const fn square(self) -> Self {
        Self(mont_mul(self.0, self.0))
    }

    #[inline]
    pub const fn double(self) -> Self {
        self.add_const(self)
    }

    /// Exponentiation by a 256-bit little-endian integer.
    pub const fn pow_limbs(self, exp: [u64; 4]) -> Self {
        let mut acc = Self::ONE;
        let mut base = self;
        let mut w = 0;
        while w < 4 {
            let mut bits = exp[w];
            let mut b = 0;
            while b < 64 {
                if (bits & 1) == 1 {
                    acc = acc.mul_const(base);
                }
                base = base.square();
                bits >>= 1;
                b += 1;
            }
            w += 1;
        }
        acc
    }

    /// Multiplicative inverse `self^(p_256 - 2)` (`0^-1 = 0`) using a 255-square + 15-mul chain.
    pub const fn inverse(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        // p_256 - 2 = 0xffffffff00000001_0000000000000000_00000000ffffffff_fffffffffffffffd
        //           = (2^32 - 1)*2^224 + 2^192 + (2^96 - 3).
        const fn sq_n(mut x: Fp256, mut n: usize) -> Fp256 {
            while n > 0 {
                x = x.square();
                n -= 1;
            }
            x
        }
        let x1 = self;
        let x2 = x1.square().mul_const(x1); // 2^2 - 1
        let x4 = sq_n(x2, 2).mul_const(x2); // 2^4 - 1
        let x8 = sq_n(x4, 4).mul_const(x4); // 2^8 - 1
        let x16 = sq_n(x8, 8).mul_const(x8); // 2^16 - 1
        let x32 = sq_n(x16, 16).mul_const(x16); // 2^32 - 1

        // Build high part: ((2^32 - 1) << 32) | 1  (64 bits: ffffffff_00000001)
        let t = sq_n(x32, 32).mul_const(x1);
        // Shift left by 96 (all zeros in bits 96..191), then add x32 (bits 64..95)
        let t = sq_n(t, 128).mul_const(x32);
        // Next 32 ones (bits 32..63)
        let t = sq_n(t, 32).mul_const(x32);
        // Next 30 ones (bits 2..31): x30 = (x16 << 14) | ... wait: build x30 = ((x16 << 8) | x8) << 6 | ...
        let x24 = sq_n(x16, 8).mul_const(x8);
        let x28 = sq_n(x24, 4).mul_const(x4);
        let x30 = sq_n(x28, 2).mul_const(x2);
        // Append x30 (30 ones), then 0, then 1 (binary ...111101 = 0xd)
        let t = sq_n(t, 30).mul_const(x30);
        sq_n(t, 2).mul_const(x1)
    }

    /// Square root in `F_{p_256}` via `self^((p_256 + 1) / 4)` (returns `None` for non-residues).
    pub fn sqrt(self) -> Option<Self> {
        // (p_256 + 1) / 4 = 0x3fffffffc0000000_4000000000000000_0000000040000000_0000000000000000
        const EXP: [u64; 4] = [
            0x0000_0000_0000_0000,
            0x0000_0000_4000_0000,
            0x4000_0000_0000_0000,
            0x3fff_ffff_c000_0000,
        ];
        let cand = self.pow_limbs(EXP);
        (cand.square() == self).then_some(cand)
    }

    /// Batch inversion via Montgomery's trick (`0` maps to `0`).
    pub fn batch_inverse(vals: &mut [Self]) {
        if vals.is_empty() {
            return;
        }
        let mut prefix = Vec::with_capacity(vals.len());
        let mut acc = Self::ONE;
        for &v in vals.iter() {
            prefix.push(acc);
            if !v.is_zero() {
                acc *= v;
            }
        }
        let mut inv_acc = acc.inverse();
        for i in (0..vals.len()).rev() {
            let v = vals[i];
            if !v.is_zero() {
                vals[i] = inv_acc * prefix[i];
                inv_acc *= v;
            }
        }
    }

    /// Sample a uniform `Fp256` from a Fiat–Shamir transcript (rejection sampling on 256 bits).
    pub fn sample_transcript(t: &mut Transcript) -> Self {
        loop {
            let limbs = [t.next_u64(), t.next_u64(), t.next_u64(), t.next_u64()];
            if let Some(x) = Self::from_canonical_limbs(limbs) {
                return x;
            }
        }
    }

    /// Sample a uniform `Fp256` from an `XofRng`.
    pub fn sample_rng(rng: &mut dsig_field::rng::XofRng) -> Self {
        loop {
            let limbs = [rng.next_u64(), rng.next_u64(), rng.next_u64(), rng.next_u64()];
            if let Some(x) = Self::from_canonical_limbs(limbs) {
                return x;
            }
        }
    }
}

impl fmt::Debug for Fp256 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let l = self.to_limbs();
        write!(f, "Fp256(0x{:016x}{:016x}{:016x}{:016x})", l[3], l[2], l[1], l[0])
    }
}

impl Add for Fp256 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.add_const(rhs)
    }
}
impl Sub for Fp256 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self.sub_const(rhs)
    }
}
impl Neg for Fp256 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self.neg_const()
    }
}
impl Mul for Fp256 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_const(rhs)
    }
}
impl AddAssign for Fp256 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = self.add_const(rhs);
    }
}
impl SubAssign for Fp256 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = self.sub_const(rhs);
    }
}
impl MulAssign for Fp256 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_const(rhs);
    }
}

/// Quadratic extension `F_{p_256^2} = F_{p_256}[i] / (i^2 + 1)` (`|E| = p_256^2 ≈ 2^512`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug)]
pub struct Fp256Ext2 {
    pub c0: Fp256,
    pub c1: Fp256,
}

impl Fp256Ext2 {
    pub const ZERO: Self = Self { c0: Fp256::ZERO, c1: Fp256::ZERO };
    pub const ONE: Self = Self { c0: Fp256::ONE, c1: Fp256::ZERO };
    pub const BYTES: usize = 64;

    #[inline(always)]
    pub const fn new(c0: Fp256, c1: Fp256) -> Self {
        Self { c0, c1 }
    }

    #[inline(always)]
    pub const fn from_base(c0: Fp256) -> Self {
        Self { c0, c1: Fp256::ZERO }
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        self.c0.is_zero() && self.c1.is_zero()
    }

    #[inline(always)]
    pub const fn mul_base(self, s: Fp256) -> Self {
        Self { c0: self.c0.mul_const(s), c1: self.c1.mul_const(s) }
    }

    /// Karatsuba multiplication in `F[i]/(i^2 + 1)` (3 base multiplications).
    #[inline(always)]
    pub const fn mul_const(self, rhs: Self) -> Self {
        let a0b0 = self.c0.mul_const(rhs.c0);
        let a1b1 = self.c1.mul_const(rhs.c1);
        let s0 = self.c0.add_const(self.c1);
        let s1 = rhs.c0.add_const(rhs.c1);
        let c0 = a0b0.sub_const(a1b1);
        let c1 = s0.mul_const(s1).sub_const(a0b0).sub_const(a1b1);
        Self { c0, c1 }
    }

    /// Squaring in `F[i]/(i^2 + 1)` (2 base multiplications).
    #[inline(always)]
    pub const fn square(self) -> Self {
        let sum = self.c0.add_const(self.c1);
        let diff = self.c0.sub_const(self.c1);
        let ab = self.c0.mul_const(self.c1);
        Self { c0: sum.mul_const(diff), c1: ab.double() }
    }

    /// Multiplicative inverse `(c0 - c1*i) / (c0^2 + c1^2)` (`0^-1 = 0`).
    #[inline]
    pub const fn inverse(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        let norm = self.c0.square().add_const(self.c1.square());
        let inv_norm = norm.inverse();
        Self {
            c0: self.c0.mul_const(inv_norm),
            c1: self.c1.neg_const().mul_const(inv_norm),
        }
    }

    #[inline]
    pub fn to_le_bytes(self) -> [u8; 64] {
        let mut out = [0u8; 64];
        out[0..32].copy_from_slice(&self.c0.to_le_bytes());
        out[32..64].copy_from_slice(&self.c1.to_le_bytes());
        out
    }

    #[inline]
    pub fn from_le_bytes(bytes: &[u8; 64]) -> Option<Self> {
        let c0 = Fp256::from_le_bytes(bytes[0..32].try_into().unwrap())?;
        let c1 = Fp256::from_le_bytes(bytes[32..64].try_into().unwrap())?;
        Some(Self { c0, c1 })
    }
}

impl Add for Fp256Ext2 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self { c0: self.c0 + rhs.c0, c1: self.c1 + rhs.c1 }
    }
}
impl Sub for Fp256Ext2 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self { c0: self.c0 - rhs.c0, c1: self.c1 - rhs.c1 }
    }
}
impl Neg for Fp256Ext2 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self { c0: -self.c0, c1: -self.c1 }
    }
}
impl Mul for Fp256Ext2 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_const(rhs)
    }
}
impl AddAssign for Fp256Ext2 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        self.c0 += rhs.c0;
        self.c1 += rhs.c1;
    }
}
impl SubAssign for Fp256Ext2 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        self.c0 -= rhs.c0;
        self.c1 -= rhs.c1;
    }
}
impl MulAssign for Fp256Ext2 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_const(rhs);
    }
}

/// Scalar field over `F_{p_256}`: `Fp256` (`Everyday80`, 32 B) or `Fp256Ext2` (`Standard128`, 64 B).
pub trait CircleScalar:
    Copy
    + Default
    + PartialEq
    + Eq
    + fmt::Debug
    + Send
    + Sync
    + Add<Output = Self>
    + Sub<Output = Self>
    + Neg<Output = Self>
    + Mul<Output = Self>
    + AddAssign
    + SubAssign
    + MulAssign
    + 'static
{
    const ZERO: Self;
    const ONE: Self;
    const BYTES: usize;
    /// Number of `Fp256` base-field slots required to store one scalar (`1` for `Fp256`, `2` for `Fp256Ext2`).
    const BASE_SLOTS: usize;

    fn from_base(x: Fp256) -> Self;
    fn mul_base(self, x: Fp256) -> Self;
    fn square(self) -> Self;
    fn inverse(self) -> Self;
    fn is_zero(self) -> bool;
    fn write_base_slots(self, dst: &mut [Fp256]);
    fn add_slot_weight(weight: Self, slot: usize, weights: &mut [Self]);
    fn append_bytes(&self, out: &mut Vec<u8>);
    fn read_bytes(input: &mut &[u8]) -> Option<Self>;
    fn sample_transcript(t: &mut Transcript) -> Self;
    fn sample_rng(rng: &mut dsig_field::rng::XofRng) -> Self;
    fn absorb_slice(t: &mut Transcript, label: &[u8], vals: &[Self]);
}

impl CircleScalar for Fp256 {
    const ZERO: Self = Fp256::ZERO;
    const ONE: Self = Fp256::ONE;
    const BYTES: usize = 32;
    const BASE_SLOTS: usize = 1;

    #[inline(always)]
    fn from_base(x: Fp256) -> Self {
        x
    }
    #[inline(always)]
    fn mul_base(self, x: Fp256) -> Self {
        self * x
    }
    #[inline(always)]
    fn square(self) -> Self {
        Fp256::square(self)
    }
    #[inline]
    fn inverse(self) -> Self {
        Fp256::inverse(self)
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        Fp256::is_zero(self)
    }
    #[inline(always)]
    fn write_base_slots(self, dst: &mut [Fp256]) {
        dst[0] = self;
    }
    #[inline(always)]
    fn add_slot_weight(weight: Self, slot: usize, weights: &mut [Self]) {
        weights[slot] += weight;
    }
    #[inline]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }
    #[inline]
    fn read_bytes(input: &mut &[u8]) -> Option<Self> {
        if input.len() < 32 {
            return None;
        }
        let arr: [u8; 32] = input[..32].try_into().ok()?;
        *input = &input[32..];
        Fp256::from_le_bytes(&arr)
    }
    #[inline]
    fn sample_transcript(t: &mut Transcript) -> Self {
        Fp256::sample_transcript(t)
    }
    #[inline]
    fn sample_rng(rng: &mut dsig_field::rng::XofRng) -> Self {
        Fp256::sample_rng(rng)
    }
    fn absorb_slice(t: &mut Transcript, label: &[u8], vals: &[Self]) {
        let mut buf = Vec::with_capacity(vals.len() * 32);
        for v in vals {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        t.absorb(label, &buf);
    }
}

impl CircleScalar for Fp256Ext2 {
    const ZERO: Self = Fp256Ext2::ZERO;
    const ONE: Self = Fp256Ext2::ONE;
    const BYTES: usize = 64;
    const BASE_SLOTS: usize = 2;

    #[inline(always)]
    fn from_base(x: Fp256) -> Self {
        Fp256Ext2::from_base(x)
    }
    #[inline(always)]
    fn mul_base(self, x: Fp256) -> Self {
        Fp256Ext2::mul_base(self, x)
    }
    #[inline(always)]
    fn square(self) -> Self {
        Fp256Ext2::square(self)
    }
    #[inline]
    fn inverse(self) -> Self {
        Fp256Ext2::inverse(self)
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        Fp256Ext2::is_zero(self)
    }
    #[inline(always)]
    fn write_base_slots(self, dst: &mut [Fp256]) {
        dst[0] = self.c0;
        dst[1] = self.c1;
    }
    #[inline(always)]
    fn add_slot_weight(weight: Self, slot: usize, weights: &mut [Self]) {
        weights[slot] += weight;
        weights[slot + 1] += Fp256Ext2 { c0: -weight.c1, c1: weight.c0 };
    }
    #[inline]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }
    #[inline]
    fn read_bytes(input: &mut &[u8]) -> Option<Self> {
        if input.len() < 64 {
            return None;
        }
        let arr: [u8; 64] = input[..64].try_into().ok()?;
        *input = &input[64..];
        Fp256Ext2::from_le_bytes(&arr)
    }
    #[inline]
    fn sample_transcript(t: &mut Transcript) -> Self {
        let c0 = Fp256::sample_transcript(t);
        let c1 = Fp256::sample_transcript(t);
        Self { c0, c1 }
    }
    #[inline]
    fn sample_rng(rng: &mut dsig_field::rng::XofRng) -> Self {
        let c0 = Fp256::sample_rng(rng);
        let c1 = Fp256::sample_rng(rng);
        Self { c0, c1 }
    }
    fn absorb_slice(t: &mut Transcript, label: &[u8], vals: &[Self]) {
        let mut buf = Vec::with_capacity(vals.len() * 64);
        for v in vals {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        t.absorb(label, &buf);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::XofRng;

    #[test]
    fn fp256_field_axioms_and_inverse_and_sqrt() {
        assert_eq!(Fp256::ONE.to_limbs(), [1, 0, 0, 0]);
        assert_eq!(Fp256::TWO * Fp256::INV2, Fp256::ONE);
        assert_eq!(Fp256::ZERO.inverse(), Fp256::ZERO);
        assert_eq!(Fp256::from_canonical_limbs(P256_MODULUS), None);
        assert_eq!(Fp256::from_limbs(P256_MODULUS), Fp256::ZERO);

        // Generator G is on P-256 curve: y^2 = x^3 - 3x + b.
        let gx = Fp256::CURVE_GX;
        let gy = Fp256::CURVE_GY;
        assert_eq!(gy.square(), gx * gx * gx - Fp256::THREE * gx + Fp256::CURVE_B);

        // -1 is a quadratic non-residue in F_{p_256}.
        assert!((-Fp256::ONE).sqrt().is_none());

        let mut rng = XofRng::from_seed([0x42; 32]);
        for _ in 0..2_000 {
            let a = Fp256::sample_rng(&mut rng);
            let b = Fp256::sample_rng(&mut rng);
            let c = Fp256::sample_rng(&mut rng);
            assert_eq!(a + b, b + a);
            assert_eq!((a + b) - b, a);
            assert_eq!(a + (-a), Fp256::ZERO);
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * b, b * a);
            assert_eq!(a.square(), a * a);
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), Fp256::ONE);
                let sq = a.square();
                let r = sq.sqrt().expect("square has sqrt");
                assert!(r == a || r == -a);
            }
            let bytes = a.to_le_bytes();
            assert_eq!(Fp256::from_le_bytes(&bytes), Some(a));
        }
    }

    #[test]
    fn fp256_ext2_axioms_and_inverse() {
        let mut rng = XofRng::from_seed([0x99; 32]);
        for _ in 0..1_000 {
            let a = Fp256Ext2::sample_rng(&mut rng);
            let b = Fp256Ext2::sample_rng(&mut rng);
            let c = Fp256Ext2::sample_rng(&mut rng);
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * b, b * a);
            assert_eq!(a.square(), a * a);
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), Fp256Ext2::ONE);
            }
            let bytes = a.to_le_bytes();
            assert_eq!(Fp256Ext2::from_le_bytes(&bytes), Some(a));
        }
    }
}

//! Zero-alloc `#![no_std]` binary extension tower `GF(2^64) ⊂ GF(2^192)` tuned for Solana `SBPFv3`.
//!
//! * Base field: `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)` (`u64`, `8 B`).
//! * Challenge field: `Ext3 = GF(2^64)[Y] / (Y^3 + Y + 1)` (`[u64; 3]`, `24 B`, `|Ext3| = 2^192`).
//!   Because `Y^3 + Y + 1` is irreducible over `GF(2)` and `gcd(3, 64) = 1`, it remains irreducible
//!   over `GF(2^64)`.
//! * Carryless multiplication on SBF eBPF uses `clmul_imul` (4-bit-spaced 32×32→64 integer-multiply
//!   decomposition + 3-product Karatsuba): pure 64-bit register ALU instructions (no `PCLMULQDQ`,
//!   zero stack tables, zero memory spills!).

use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign};

/// Encoded byte width of an [`Ext3`] element (`3 * 8 = 24` bytes).
pub const EXT3_BYTES: usize = 24;

/// Bit width of [`Ext3`] (`192` bits).
pub const EXT3_BITS: usize = 192;

/// Low 64 bits of `X^64 + X^4 + X^3 + X + 1`.
pub const MOD_POLY_LOW: u64 = 0x1b;

/// Carryless `32 × 32 -> 64`-bit product using native 64-bit integer `mul` (operands split mod 4
/// so each partial sum accumulates at most 8 bits and carries never cross mod-4 boundaries).
#[inline(never)]
const fn clmul32_imul(x: u64, y: u64) -> u64 {
    const I0: u64 = 0x1111_1111;
    const I1: u64 = 0x2222_2222;
    const I2: u64 = 0x4444_4444;
    const I3: u64 = 0x8888_8888;
    const M0: u64 = 0x1111_1111_1111_1111;
    let z0 = ((x & I0).wrapping_mul(y & I0)
        ^ (x & I1).wrapping_mul(y & I3)
        ^ (x & I2).wrapping_mul(y & I2)
        ^ (x & I3).wrapping_mul(y & I1))
        & M0;
    let z1 = ((x & I0).wrapping_mul(y & I1)
        ^ (x & I1).wrapping_mul(y & I0)
        ^ (x & I2).wrapping_mul(y & I3)
        ^ (x & I3).wrapping_mul(y & I2))
        & (M0 << 1);
    let z2 = ((x & I0).wrapping_mul(y & I2)
        ^ (x & I1).wrapping_mul(y & I1)
        ^ (x & I2).wrapping_mul(y & I0)
        ^ (x & I3).wrapping_mul(y & I3))
        & (M0 << 2);
    let z3 = ((x & I0).wrapping_mul(y & I3)
        ^ (x & I1).wrapping_mul(y & I2)
        ^ (x & I2).wrapping_mul(y & I1)
        ^ (x & I3).wrapping_mul(y & I0))
        & (M0 << 3);
    z0 | z1 | z2 | z3
}

/// Carryless `64 × 64 -> (lo: u64, hi: u64)` via 3-product Karatsuba (zero `u128` overhead on SBFv3).
#[inline(always)]
pub const fn clmul64_pair(a: u64, b: u64) -> (u64, u64) {
    const LO: u64 = 0xFFFF_FFFF;
    let (a0, a1, b0, b1) = (a & LO, a >> 32, b & LO, b >> 32);
    let lo = clmul32_imul(a0, b0);
    let hi = clmul32_imul(a1, b1);
    let mid = clmul32_imul(a0 ^ a1, b0 ^ b1) ^ lo ^ hi;
    (lo ^ (mid << 32), hi ^ (mid >> 32))
}

/// Carryless `64 × 64 -> 128`-bit multiplication returning `u128`.
#[inline(always)]
pub const fn clmul64(a: u64, b: u64) -> u128 {
    let (lo, hi) = clmul64_pair(a, b);
    (lo as u128) | ((hi as u128) << 64)
}

/// Reference 4-bit window table carryless multiply (used in cross-check tests against [`clmul64`]).
#[inline]
pub const fn clmul64_window4(a: u64, b: u64) -> u128 {
    let a = a as u128;
    let mut tab = [0u128; 16];
    tab[1] = a;
    tab[2] = a << 1;
    tab[3] = tab[2] ^ a;
    tab[4] = a << 2;
    tab[5] = tab[4] ^ a;
    tab[6] = tab[4] ^ tab[2];
    tab[7] = tab[6] ^ a;
    tab[8] = a << 3;
    let mut u = 9usize;
    while u < 16 {
        tab[u] = tab[8] ^ tab[u - 8];
        u += 1;
    }
    let mut acc = 0u128;
    let mut i = 0u32;
    while i < 16 {
        acc ^= tab[((b >> (4 * i)) & 15) as usize] << (4 * i);
        i += 1;
    }
    acc
}

/// Bit-interleave low 32 bits of `x` into even bit positions of a `u64` (pure 64-bit ops, zero `u128`).
#[inline(always)]
const fn spread32(x: u64) -> u64 {
    let mut x = x & 0xFFFF_FFFF;
    x = (x | (x << 16)) & 0x0000_FFFF_0000_FFFF;
    x = (x | (x << 8)) & 0x00FF_00FF_00FF_00FF;
    x = (x | (x << 4)) & 0x0F0F_0F0F_0F0F_0F0F;
    x = (x | (x << 2)) & 0x3333_3333_3333_3333;
    (x | (x << 1)) & 0x5555_5555_5555_5555
}

/// Carryless squaring of a 64-bit polynomial in `GF(2)[X]` modulo `X^64 + X^4 + X^3 + X + 1`
/// (pure 64-bit bit-interleaving, zero `u128`).
#[inline(always)]
const fn square_gf64_fast(a: u64) -> u64 {
    reduce128_pair(spread32(a), spread32(a >> 32))
}

/// Reduce `(lo, hi)` (representing `lo ^ (hi << 64)`) in `GF(2)[X]` modulo `X^64 + X^4 + X^3 + X + 1`.
#[inline(always)]
pub const fn reduce128_pair(lo: u64, hi: u64) -> u64 {
    let mid_lo = (hi << 4) ^ (hi << 3) ^ (hi << 1) ^ hi;
    let ov = (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    let top_fold = (ov << 4) ^ (ov << 3) ^ (ov << 1) ^ ov;
    lo ^ mid_lo ^ top_fold
}

/// Reduce a 128-bit polynomial in `GF(2)[X]` modulo `X^64 + X^4 + X^3 + X + 1`.
#[inline(always)]
pub const fn reduce128(x: u128) -> u64 {
    reduce128_pair(x as u64, (x >> 64) as u64)
}

/// Element of `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct GF2_64(pub u64);

impl GF2_64 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    pub const X: Self = Self(2);
    pub const BYTES: usize = 8;

    #[inline(always)]
    pub const fn new(bits: u64) -> Self {
        Self(bits)
    }

    #[inline(always)]
    pub const fn mul_c(self, rhs: Self) -> Self {
        Self(reduce128(clmul64(self.0, rhs.0)))
    }

    #[inline(always)]
    pub const fn square(self) -> Self {
        Self(square_gf64_fast(self.0))
    }

    #[inline(always)]
    pub const fn mul_x(self) -> Self {
        let hi_mask = 0u64.wrapping_sub(self.0 >> 63);
        Self((self.0 << 1) ^ (MOD_POLY_LOW & hi_mask))
    }

    /// Multiplicative inverse `a^(2^64 - 2)` (`0^-1 = 0`) via Itoh–Tsujii addition chain.
    pub const fn inverse(self) -> Self {
        if self.0 == 0 {
            return Self::ZERO;
        }
        const fn sq_n(mut x: GF2_64, mut k: usize) -> GF2_64 {
            while k > 0 {
                x = x.square();
                k -= 1;
            }
            x
        }
        let x1 = self;
        let x2 = sq_n(x1, 1).mul_c(x1);
        let x4 = sq_n(x2, 2).mul_c(x2);
        let x8 = sq_n(x4, 4).mul_c(x4);
        let x16 = sq_n(x8, 8).mul_c(x8);
        let x32 = sq_n(x16, 16).mul_c(x16);
        let x48 = sq_n(x32, 16).mul_c(x16);
        let x56 = sq_n(x48, 8).mul_c(x8);
        let x60 = sq_n(x56, 4).mul_c(x4);
        let x62 = sq_n(x60, 2).mul_c(x2);
        let x63 = sq_n(x62, 1).mul_c(x1);
        x63.square()
    }

    #[inline(always)]
    pub const fn to_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    #[inline(always)]
    pub const fn from_bytes(b: &[u8; 8]) -> Self {
        Self(u64::from_le_bytes(*b))
    }
}

impl BitXor for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}
impl BitXorAssign for GF2_64 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}
impl Add for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}
impl AddAssign for GF2_64 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}
impl Mul for GF2_64 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_c(rhs)
    }
}
impl MulAssign for GF2_64 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_c(rhs);
    }
}

/// Element `c0 + c1 Y + c2 Y^2` of `Ext3 = GF(2^64)[Y] / (Y^3 + Y + 1)` (`|Ext3| = 2^192`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Ext3(pub [u64; 3]);

/// Inverse of the degree-3 Lagrange denominator `X^2 + X = 6` in `GF(2^64)`.
pub const INV_DEG3_DENOM: GF2_64 = GF2_64(6).inverse();

impl Ext3 {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0]);
    pub const X: Self = Self([2, 0, 0]);
    pub const X_PLUS_ONE: Self = Self([3, 0, 0]);
    pub const Y: Self = Self([0, 1, 0]);

    #[inline(always)]
    pub const fn from_gf64(x: GF2_64) -> Self {
        Self([x.0, 0, 0])
    }

    #[inline(always)]
    pub const fn from_bit(b: bool) -> Self {
        Self([b as u64, 0, 0])
    }

    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2]) == 0
    }

    #[inline(always)]
    pub const fn xor_c(self, rhs: Self) -> Self {
        Self([self.0[0] ^ rhs.0[0], self.0[1] ^ rhs.0[1], self.0[2] ^ rhs.0[2]])
    }

    /// Karatsuba-3 multiplication over `GF(2^64)[Y] / (Y^3 + Y + 1)` (6 `clmul64_pair` products,
    /// zero `u128` emulation on SBFv3).
    #[inline(never)]
    pub const fn mul_c(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let (d0l, d0h) = clmul64_pair(a0, b0);
        let (d1l, d1h) = clmul64_pair(a1, b1);
        let (d2l, d2h) = clmul64_pair(a2, b2);
        let (k01l, k01h) = clmul64_pair(a0 ^ a1, b0 ^ b1);
        let (k02l, k02h) = clmul64_pair(a0 ^ a2, b0 ^ b2);
        let (k12l, k12h) = clmul64_pair(a1 ^ a2, b1 ^ b2);
        let c1l = k01l ^ d0l ^ d1l;
        let c1h = k01h ^ d0h ^ d1h;
        let c2l = k02l ^ d0l ^ d2l ^ d1l;
        let c2h = k02h ^ d0h ^ d2h ^ d1h;
        let c3l = k12l ^ d1l ^ d2l;
        let c3h = k12h ^ d1h ^ d2h;
        Self([
            reduce128_pair(d0l ^ c3l, d0h ^ c3h),
            reduce128_pair(c1l ^ c3l ^ d2l, c1h ^ c3h ^ d2h),
            reduce128_pair(c2l ^ d2l, c2h ^ d2h),
        ])
    }

    /// Multiply by a base-field scalar `s in GF(2^64)` (3 `clmul64_pair` products, zero `u128`).
    #[inline(never)]
    pub const fn mul_gf64(self, s: GF2_64) -> Self {
        let (l0, h0) = clmul64_pair(self.0[0], s.0);
        let (l1, h1) = clmul64_pair(self.0[1], s.0);
        let (l2, h2) = clmul64_pair(self.0[2], s.0);
        Self([reduce128_pair(l0, h0), reduce128_pair(l1, h1), reduce128_pair(l2, h2)])
    }

    /// Multiply by `X in GF(2^64)` in 9 bit operations (zero `clmul64`).
    #[inline(always)]
    pub const fn mul_x(self) -> Self {
        Self([
            GF2_64(self.0[0]).mul_x().0,
            GF2_64(self.0[1]).mul_x().0,
            GF2_64(self.0[2]).mul_x().0,
        ])
    }

    /// Squaring in `Ext3`: `(a0 + a1 Y + a2 Y^2)^2 = a0^2 + a2^2 Y + (a1^2 + a2^2) Y^2` (3 bit-interleave squares).
    #[inline(never)]
    pub const fn square(self) -> Self {
        let s0 = GF2_64(self.0[0]).square().0;
        let s1 = GF2_64(self.0[1]).square().0;
        let s2 = GF2_64(self.0[2]).square().0;
        Self([s0, s2, s1 ^ s2])
    }

    /// Relative Frobenius `a^(2^64)` over `GF(2^64)`: `Y^(2^64) = Y^2`, `(Y^2)^(2^64) = Y^2 + Y`.
    #[inline(always)]
    pub const fn frob1(self) -> Self {
        Self([self.0[0], self.0[2], self.0[1] ^ self.0[2]])
    }

    /// Relative Frobenius `a^(2^128)` over `GF(2^64)`.
    #[inline(always)]
    pub const fn frob2(self) -> Self {
        Self([self.0[0], self.0[1] ^ self.0[2], self.0[1]])
    }

    /// Multiplicative inverse in `Ext3` (`0^-1 = 0`).
    pub const fn inverse(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        let conj = self.frob1().mul_c(self.frob2());
        let norm = GF2_64(self.mul_c(conj).0[0]);
        conj.mul_gf64(norm.inverse())
    }

    #[inline(always)]
    pub const fn to_bytes(self) -> [u8; EXT3_BYTES] {
        let b0 = self.0[0].to_le_bytes();
        let b1 = self.0[1].to_le_bytes();
        let b2 = self.0[2].to_le_bytes();
        [
            b0[0], b0[1], b0[2], b0[3], b0[4], b0[5], b0[6], b0[7],
            b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7],
            b2[0], b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7],
        ]
    }

    #[inline(always)]
    pub const fn from_bytes(b: &[u8; EXT3_BYTES]) -> Self {
        Self([
            u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]),
            u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]),
            u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]),
        ])
    }

    #[inline(always)]
    pub fn read_slice(bytes: &[u8]) -> Option<Self> {
        let arr: &[u8; EXT3_BYTES] = bytes.try_into().ok()?;
        Some(Self::from_bytes(arr))
    }
}

impl BitXor for Ext3 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self.xor_c(rhs)
    }
}
impl BitXorAssign for Ext3 {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0[0] ^= rhs.0[0];
        self.0[1] ^= rhs.0[1];
        self.0[2] ^= rhs.0[2];
    }
}
impl Add for Ext3 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.xor_c(rhs)
    }
}
impl AddAssign for Ext3 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self ^= rhs;
    }
}
impl Mul for Ext3 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_c(rhs)
    }
}
impl MulAssign for Ext3 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_c(rhs);
    }
}

/// Characteristic-2 quadratic sumcheck update: `g(r)` given `g(0) = c0`, leading coeff `c2`,
/// and `g(0) + g(1) = claim`.
#[inline(never)]
pub const fn quad_next_claim(claim: Ext3, c0: Ext3, c2: Ext3, r: Ext3) -> Ext3 {
    c0.xor_c(r.mul_c(claim.xor_c(c2).xor_c(c2.mul_c(r))))
}

/// Characteristic-2 degree-3 sumcheck update on canonical nodes `{0, 1, X, X + 1}` given
/// `[g(0), g(X), g(X + 1)]` and `g(1) = claim ^ g(0)`.
#[inline(never)]
pub const fn deg3_next_claim(claim: Ext3, g0: Ext3, g2: Ext3, g3: Ext3, r: Ext3) -> Ext3 {
    let g1 = claim.xor_c(g0);
    let r1 = r.xor_c(Ext3::ONE);
    let r2 = r.xor_c(Ext3::X);
    let r3 = r.xor_c(Ext3::X_PLUS_ONE);
    let p01 = r.mul_c(r1);
    let p23 = r2.mul_c(r3);
    let a = g0.mul_c(r1).xor_c(g1.mul_c(r));
    let b = g2.mul_c(r3).xor_c(g3.mul_c(r2));
    a.mul_c(p23).xor_c(b.mul_c(p01)).mul_gf64(INV_DEG3_DENOM)
}

/// Evaluate `eq(a, b) = prod_i (1 + a_i + b_i)` in characteristic 2.
#[inline]
pub fn eq_eval(a: &[Ext3], b: &[Ext3]) -> Ext3 {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = Ext3::ONE;
    for i in 0..a.len() {
        acc *= Ext3::ONE ^ a[i] ^ b[i];
    }
    acc
}

/// Evaluate `eq(r, idx)` at a Boolean index `idx` without allocating a table.
#[inline]
pub fn eq_at_index(r: &[Ext3], idx: usize) -> Ext3 {
    let mut acc = Ext3::ONE;
    for (bit, &ri) in r.iter().enumerate() {
        acc *= if ((idx >> bit) & 1) == 1 { ri } else { Ext3::ONE ^ ri };
    }
    acc
}

/// Fill `out[..1 << r.len()]` with `eq(r, x)` in-place (LSB-first: bit `k` of `x` binds `r[k]`,
/// zero allocation, `2^k - 1` multiplies).
pub fn fill_eq_table(r: &[Ext3], out: &mut [Ext3]) {
    let len = 1usize << r.len();
    debug_assert!(out.len() >= len);
    out[0] = Ext3::ONE;
    for (var, &rv) in r.iter().enumerate() {
        let half = 1usize << var;
        for i in 0..half {
            let cur = out[i];
            let hi = cur * rv;
            out[i + half] = hi;
            out[i] = cur ^ hi;
        }
    }
}

/// Evaluate `sum_{i = 0}^{count - 1} eq(tau, i) * eq(r, i)` in `O(vars)` multiplications using
/// the binary prefix decomposition of `count` (zero `eq_table` allocation!).
#[inline(never)]
pub fn prefix_eq_dot(tau: &[Ext3], r: &[Ext3], count: usize) -> Ext3 {
    debug_assert_eq!(tau.len(), r.len());
    let vars = tau.len();
    if count == 0 {
        return Ext3::ZERO;
    }
    if count >= (1usize << vars) {
        let mut prod = Ext3::ONE;
        for j in 0..vars {
            prod *= Ext3::ONE ^ tau[j] ^ r[j];
        }
        return prod;
    }
    // Precompute `full[b] = prod_{j < b} (1 ^ tau[j] ^ r[j])` (`vars` muls).
    let mut full = [Ext3::ONE; 24];
    for j in 0..vars {
        full[j + 1] = full[j] * (Ext3::ONE ^ tau[j] ^ r[j]);
    }
    let mut acc = Ext3::ZERO;
    let mut hi_prefix = Ext3::ONE;
    for bit in (0..vars).rev() {
        let b = (count >> bit) & 1;
        let t_b = tau[bit];
        let r_b = r[bit];
        let f0 = (Ext3::ONE ^ t_b) * (Ext3::ONE ^ r_b);
        let f1 = t_b * r_b;
        if b == 1 {
            // All indices with bit `bit == 0` and matching higher bits are strictly `< count`.
            acc ^= hi_prefix * f0 * full[bit];
            hi_prefix *= f1;
        } else {
            hi_prefix *= f0;
        }
    }
    acc
}

/// Evaluate `mle_u64(word, eq_j)` where `eq_j` has length 64 (zero multiplications: pure XORs!).
#[inline]
pub fn mle_u64_with_eq(mut word: u64, eq_j: &[Ext3]) -> Ext3 {
    let mut acc = Ext3::ZERO;
    while word != 0 {
        let j = word.trailing_zeros() as usize;
        acc ^= eq_j[j];
        word &= word - 1;
    }
    acc
}

/// Maximum supported codeword domain dimension `d0 = code_word_vars + log_inv_rate` (`<= 16`).
pub const MAX_COSET_D: usize = 16;

/// Zero-alloc Disjoint Affine Coset domain `beta + span(1, X, ..., X^(d - 1))` over `GF(2^64)`.
#[derive(Clone, Copy, Debug)]
pub struct CosetDomain {
    pub d: usize,
    pub steps: usize,
    pub tw: [[u64; MAX_COSET_D]; MAX_COSET_D],
    pub sh: [u64; MAX_COSET_D],
}

impl CosetDomain {
    /// Construct the canonical disjoint affine coset `X^d + U^(0)` for `steps <= d <= MAX_COSET_D`.
    pub fn disjoint(d: usize, steps: usize) -> Self {
        assert!(d <= MAX_COSET_D && steps <= d);
        let mut basis = [GF2_64::ZERO; MAX_COSET_D];
        for i in 0..d {
            basis[i] = GF2_64::new(1u64 << i);
        }
        let mut cur_shift = GF2_64::new(1u64 << d);
        let mut tw = [[0u64; MAX_COSET_D]; MAX_COSET_D];
        let mut sh = [0u64; MAX_COSET_D];
        let mut cur_len = d;
        for step in 0..steps {
            let g0_inv = basis[0].inverse();
            let s = cur_shift * g0_inv;
            sh[step] = s.0;
            let mut next_basis = [GF2_64::ZERO; MAX_COSET_D];
            for i in 0..(cur_len - 1) {
                let w = basis[i + 1] * g0_inv;
                tw[step][i] = w.0;
                next_basis[i] = w.square() ^ w;
            }
            cur_shift = s.square() ^ s;
            basis = next_basis;
            cur_len -= 1;
        }
        Self { d, steps, tw, sh }
    }

    /// Normalized coset twiddle `W_hat_step(point(2 * j))` computed purely by XORs (zero multiplies).
    #[inline(always)]
    pub fn twiddle(&self, step: usize, mut j: usize) -> GF2_64 {
        let mut acc = self.sh[step];
        let row = &self.tw[step];
        while j != 0 {
            let bit = j.trailing_zeros() as usize;
            acc ^= row[bit];
            j &= j - 1;
        }
        GF2_64(acc)
    }
}

/// Bit-reverse the low `bits` bits of `x`.
#[inline(always)]
pub const fn bit_reverse(x: usize, bits: usize) -> usize {
    if bits == 0 { 0 } else { x.reverse_bits() >> (usize::BITS as usize - bits) }
}

/// In-place XOR (Möbius) transform on `a` of power-of-two length over `Ext3`.
pub fn xor_transform_ext3(a: &mut [Ext3]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let mut step = 1usize;
    while step < n {
        let chunk = step << 1;
        let mut base = 0usize;
        while base < n {
            for i in 0..step {
                let hi = a[base + step + i];
                a[base + step + i] = hi ^ a[base + i];
            }
            base += chunk;
        }
        step = chunk;
    }
}

/// Zero-alloc additive FFT of `final_coeffs` (length `1 << final_vars <= 16`) onto `out`
/// (length `1 << d_final <= 128`) starting at `start_step` on `dom`.
pub fn coset_additive_fft_small(
    coeffs: &[Ext3],
    d_final: usize,
    dom: &CosetDomain,
    start_step: usize,
    out: &mut [Ext3],
    tmp: &mut [Ext3],
) {
    let m = coeffs.len().trailing_zeros() as usize;
    let n = 1usize << d_final;
    debug_assert_eq!(coeffs.len(), 1 << m);
    debug_assert!(d_final >= m && out.len() >= n && tmp.len() >= n);
    for k in 0..n {
        out[k] = coeffs[bit_reverse(k >> (d_final - m), m)];
    }
    if m == 0 {
        return;
    }
    let mut in_out = true;
    for s in (0..m).rev() {
        let half_bits = d_final - s - 1;
        let half = 1usize << half_bits;
        let half_mask = half - 1;
        let block = half << 1;
        let (src, dst): (&[Ext3], &mut [Ext3]) = if in_out { (&out[..n], &mut tmp[..n]) } else { (&tmp[..n], &mut out[..n]) };
        for p in 0..(n / 2) {
            let group = p >> half_bits;
            let j = p & half_mask;
            let base = group * block;
            let tw = dom.twiddle(start_step + s, p);
            let o = src[base + half + j];
            let lo = src[base + j] ^ o.mul_gf64(tw);
            dst[2 * p] = lo;
            dst[2 * p + 1] = lo ^ o;
        }
        in_out = !in_out;
    }
    if !in_out {
        out[..n].copy_from_slice(&tmp[..n]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clmul_and_ext3_field_axioms_and_rabin_irreducibility() {
        // Cross-check clmul64 against 4-bit window table across edge & pseudo-random words.
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s
        };
        for (a, b) in [
            (0u64, 0u64),
            (1, u64::MAX),
            (u64::MAX, u64::MAX),
            (0x8000_0000_0000_0001, 0xAAAA_AAAA_5555_5555),
        ] {
            assert_eq!(clmul64(a, b), clmul64_window4(a, b));
        }
        for _ in 0..200 {
            let (a, b) = (next(), next());
            assert_eq!(clmul64(a, b), clmul64_window4(a, b));
            let ga = GF2_64(a);
            assert_eq!(ga * ga, ga.square());
            if a != 0 {
                assert_eq!(ga * ga.inverse(), GF2_64::ONE);
            }
        }

        // Rabin irreducibility of Y^3 + Y + 1 over GF(2^64): Y^(2^192) == Y and Y^(2^64) != Y.
        let mut y_pow = Ext3::Y;
        for _ in 0..64 {
            y_pow = y_pow.square();
        }
        assert_eq!(y_pow, Ext3::Y.frob1());
        assert_ne!(y_pow, Ext3::Y);
        for _ in 0..64 {
            y_pow = y_pow.square();
        }
        assert_eq!(y_pow, Ext3::Y.frob2());
        for _ in 0..64 {
            y_pow = y_pow.square();
        }
        assert_eq!(y_pow, Ext3::Y);

        // Ext3 inverse, square, frob, deg3 interpolation, and prefix_eq_dot checks.
        for _ in 0..50 {
            let a = Ext3([next(), next(), next()]);
            let b = Ext3([next(), next(), next()]);
            let c = Ext3([next(), next(), next()]);
            assert_eq!(a * a, a.square());
            assert_eq!(a * (b ^ c), (a * b) ^ (a * c));
            if !a.is_zero() {
                assert_eq!(a * a.inverse(), Ext3::ONE);
            }
            // Degree-3 interpolation exactness: g(x) = c0 + c1 x + c2 x^2 + c3 x^3.
            let eval_g = |x: Ext3| a ^ (x * (b ^ (x * (c ^ (x * Ext3([0x1234, 0x5678, 0x9abc]))))));
            let g0 = eval_g(Ext3::ZERO);
            let g1 = eval_g(Ext3::ONE);
            let g2 = eval_g(Ext3::X);
            let g3 = eval_g(Ext3::X_PLUS_ONE);
            let r = Ext3([next(), next(), next()]);
            assert_eq!(deg3_next_claim(g0 ^ g1, g0, g2, g3, r), eval_g(r));
        }

        // Verify prefix_eq_dot against dense eq_table for non-power-of-two counts (e.g. 440 < 512).
        let tau: [Ext3; 9] = core::array::from_fn(|_| Ext3([next(), next(), next()]));
        let r: [Ext3; 9] = core::array::from_fn(|_| Ext3([next(), next(), next()]));
        let mut et = [Ext3::ZERO; 512];
        let mut er = [Ext3::ZERO; 512];
        fill_eq_table(&tau, &mut et);
        fill_eq_table(&r, &mut er);
        for cnt in [0usize, 1, 7, 16, 177, 440, 511, 512] {
            let mut dense = Ext3::ZERO;
            for i in 0..cnt {
                dense ^= et[i] * er[i];
            }
            assert_eq!(prefix_eq_dot(&tau, &r, cnt), dense, "cnt={cnt}");
        }
    }
}

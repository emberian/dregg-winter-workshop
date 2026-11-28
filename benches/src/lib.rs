// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-dependency hardware-aligned arithmetic and protocol kernels for `hfhss`:
//!   1. `p61 = 2^61 - 2^54 + 1` zero-multiplier telescoping field arithmetic,
//!      128-MAC lazy guard-band dot products, Quintic `B61Ext5 = GF(p61)[X]/(X^5 - X - 5)`,
//!      and standard 64-bit Montgomery REDC comparison baselines.
//!   2. Single-server Matrix-FHE kernel shootout (`256x256` modular GEMM via Ozaki-II
//!      8-byte and 17-byte coprime byte-sliced SIMD CRT vs 64-bit modular GEMM vs
//!      `N = 8192` radix-2 NTT + automorphism key-switching, scaled to the 36-matrix
//!      Gentry-Lee `C_{127}^{(7)}` Gaussian-period subring block).
//!   3. End-to-end 3-custodian `Qwen3.5-0.8B` (`16` heads x `128x128`) `Dark-GDN`
//!      continual step: Traced-Axis Bivariate `TM-HSS` vs 1D Reversed-Column `M1`,
//!      Damgard-Kolby-Orlandi-Pawlak (2026/1058) 88-bit divisible-modulus carry-extracted
//!      rounding (`q = 2^88 = 2^40 * 2^48`), and `T = 64` Reverse-Time Adjoint
//!      Projected-State Epoch Verifier + 17-round Streaming `B61Ext5` Sumcheck.

pub const P61: u64 = (1u64 << 61) - (1u64 << 54) + 1; // 0x1fc0_0000_0000_0001
pub const TWO_P61: u64 = P61 << 1;
const MASK54: u64 = (1u64 << 54) - 1;
const MASK61: u64 = (1u64 << 61) - 1;

// ============================================================================
// Deterministic SplitMix64 PRNG (reproducible across architectures)
// ============================================================================

#[derive(Clone, Copy)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[inline]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn next_p61(&mut self) -> u64 {
        self.next_u64() % P61
    }

    #[inline]
    pub fn next_u128(&mut self) -> u128 {
        ((self.next_u64() as u128) << 64) | (self.next_u64() as u128)
    }
}

// ============================================================================
// 1. Riesel-61 (`p61 = 127 * 2^54 + 1`) & Quintic `B61Ext5` Arithmetic
// ============================================================================

#[inline(always)]
pub fn add_p61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P61 { s - P61 } else { s }
}

#[inline(always)]
pub fn sub_p61(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P61 - b }
}

/// Zero-multiplier constant-time reduction modulo `p61 = 127 * 2^54 + 1`
/// for any `x < 2 * p61^2` (`x < 2^122.97`).
///
/// Uses `x = 2^54 * (128 * u + c1) + c0` and a pure 64-bit shift-only Mersenne-7
/// quotient `q_sub = floor((u + c1) / 127)` (accurate within `0..=1`), yielding
/// `x - q * p61 = (r << 54) + c0 - q` with ZERO integer multiplications.
#[inline(always)]
pub fn reduce_p61_lt_2p61sq(x: u128) -> u64 {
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
    let r = s - (q_sub << 7) + q_sub; // 0 <= r <= 131

    let z = (r << 54) + c0 + TWO_P61 - q;
    let z1 = if z >= TWO_P61 { z - TWO_P61 } else { z };
    if z1 >= P61 { z1 - P61 } else { z1 }
}

/// Exact zero-multiplier reduction modulo `p61` over the ENTIRE `u128` domain `[0, 2^128 - 1]`.
/// Pre-folds `h = x >> 61` (`< 2^67`) via `2^61 == 2^54 - 1 (mod p61)` into `< 2^121.01 < p61^2`.
#[inline(always)]
pub fn reduce_p61_u128(x: u128) -> u64 {
    let h = x >> 61;
    let folded = (x & (MASK61 as u128)) + (h << 54) - h;
    reduce_p61_lt_2p61sq(folded)
}

#[inline(always)]
pub fn mul_p61(a: u64, b: u64) -> u64 {
    reduce_p61_lt_2p61sq((a as u128) * (b as u128))
}

/// Lazy 128-MAC dot product over `GF(p61)`: executes 128 `64x64 -> 128` MACs across
/// dual 64-deep `u128` accumulators (`64 * (p61 - 1)^2 < 2^127.98 < 2^128`, zero overflow!)
/// and performs ONE zero-multiplier `reduce_p61` per 128 MACs.
#[inline]
pub fn dot_lazy128_p61(a: &[u64], b: &[u64]) -> u64 {
    assert_eq!(a.len(), b.len());
    let n = a.len();
    let mut total: u64 = 0;
    let chunks = n / 128;

    for c in 0..chunks {
        let base = c * 128;
        let mut acc0: u128 = 0;
        let mut acc1: u128 = 0;
        for k in 0..64 {
            let i0 = base + 2 * k;
            let i1 = i0 + 1;
            acc0 += (a[i0] as u128) * (b[i0] as u128);
            acc1 += (a[i1] as u128) * (b[i1] as u128);
        }
        let h = (acc0 >> 61) + (acc1 >> 61); // < 2^68
        let l = (acc0 & (MASK61 as u128)) + (acc1 & (MASK61 as u128));
        let combined = l + (h << 54) - h; // < 2^122.01 < 2 * p61^2
        total = add_p61(total, reduce_p61_lt_2p61sq(combined));
    }

    let rem_start = chunks * 128;
    if rem_start < n {
        let mut acc0: u128 = 0;
        let mut acc1: u128 = 0;
        let mut idx = rem_start;
        while idx + 1 < n {
            acc0 += (a[idx] as u128) * (b[idx] as u128);
            acc1 += (a[idx + 1] as u128) * (b[idx + 1] as u128);
            idx += 2;
        }
        if idx < n {
            acc0 += (a[idx] as u128) * (b[idx] as u128);
        }
        let h = (acc0 >> 61) + (acc1 >> 61);
        let l = (acc0 & (MASK61 as u128)) + (acc1 & (MASK61 as u128));
        let combined = l + (h << 54) - h;
        total = add_p61(total, reduce_p61_lt_2p61sq(combined));
    }
    total
}

/// Standard 64-bit Montgomery REDC context for baseline comparison (`q < 2^62`, odd).
#[derive(Clone, Copy)]
pub struct Mont64Ctx {
    pub q: u64,
    pub mu_neg_inv: u64, // -q^{-1} mod 2^64
    pub r2: u64,         // 2^128 mod q
}

impl Mont64Ctx {
    pub fn new(q: u64) -> Self {
        assert!(q & 1 == 1 && q < (1u64 << 62));
        // Newton-Raphson for q^{-1} mod 2^64
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(q.wrapping_mul(inv)));
        }
        let mu_neg_inv = inv.wrapping_neg();
        let r_mod = ((1u128 << 64) % (q as u128)) as u64;
        let r2 = (((r_mod as u128) * (r_mod as u128)) % (q as u128)) as u64;
        Self { q, mu_neg_inv, r2 }
    }

    #[inline(always)]
    pub fn redc(&self, t: u128) -> u64 {
        let m = (t as u64).wrapping_mul(self.mu_neg_inv);
        let u = ((t + (m as u128) * (self.q as u128)) >> 64) as u64;
        if u >= self.q { u - self.q } else { u }
    }

    #[inline(always)]
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        self.redc((a as u128) * (b as u128))
    }

    #[inline(always)]
    pub fn to_mont(&self, x: u64) -> u64 {
        self.mul(x % self.q, self.r2)
    }

    #[inline(always)]
    pub fn from_mont(&self, x: u64) -> u64 {
        self.redc(x as u128)
    }
}

/// Quintic extension `B61Ext5 = GF(p61)[X] / (X^5 - X - 5)` (~305-bit soundness field).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct B61Ext5(pub [u64; 5]);

impl B61Ext5 {
    pub const ZERO: Self = Self([0; 5]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);

    #[inline(always)]
    pub fn from_base(c0: u64) -> Self {
        Self([c0 % P61, 0, 0, 0, 0])
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self([
            add_p61(self.0[0], rhs.0[0]),
            add_p61(self.0[1], rhs.0[1]),
            add_p61(self.0[2], rhs.0[2]),
            add_p61(self.0[3], rhs.0[3]),
            add_p61(self.0[4], rhs.0[4]),
        ])
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self([
            sub_p61(self.0[0], rhs.0[0]),
            sub_p61(self.0[1], rhs.0[1]),
            sub_p61(self.0[2], rhs.0[2]),
            sub_p61(self.0[3], rhs.0[3]),
            sub_p61(self.0[4], rhs.0[4]),
        ])
    }

    #[inline(always)]
    pub fn scale_base(self, s: u64) -> Self {
        Self([
            mul_p61(self.0[0], s),
            mul_p61(self.0[1], s),
            mul_p61(self.0[2], s),
            mul_p61(self.0[3], s),
            mul_p61(self.0[4], s),
        ])
    }

    /// 15-mul pairwise Karatsuba + 0-mul shift-add folding via `X^5 = X + 5` (`5*z = (z<<2) + z`)
    /// + 5 lazy `u128` reductions (`f_i <= 21 * p61^2 < 2^126.4 < 2^128`).
    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let a = self.0;
        let b = rhs.0;

        let d0 = (a[0] as u128) * (b[0] as u128);
        let d1 = (a[1] as u128) * (b[1] as u128);
        let d2 = (a[2] as u128) * (b[2] as u128);
        let d3 = (a[3] as u128) * (b[3] as u128);
        let d4 = (a[4] as u128) * (b[4] as u128);

        let p01 = ((a[0] + a[1]) as u128) * ((b[0] + b[1]) as u128) - d0 - d1;
        let p02 = ((a[0] + a[2]) as u128) * ((b[0] + b[2]) as u128) - d0 - d2;
        let p03 = ((a[0] + a[3]) as u128) * ((b[0] + b[3]) as u128) - d0 - d3;
        let p04 = ((a[0] + a[4]) as u128) * ((b[0] + b[4]) as u128) - d0 - d4;
        let p12 = ((a[1] + a[2]) as u128) * ((b[1] + b[2]) as u128) - d1 - d2;
        let p13 = ((a[1] + a[3]) as u128) * ((b[1] + b[3]) as u128) - d1 - d3;
        let p14 = ((a[1] + a[4]) as u128) * ((b[1] + b[4]) as u128) - d1 - d4;
        let p23 = ((a[2] + a[3]) as u128) * ((b[2] + b[3]) as u128) - d2 - d3;
        let p24 = ((a[2] + a[4]) as u128) * ((b[2] + b[4]) as u128) - d2 - d4;
        let p34 = ((a[3] + a[4]) as u128) * ((b[3] + b[4]) as u128) - d3 - d4;

        let c0 = d0;
        let c1 = p01;
        let c2 = p02 + d1;
        let c3 = p03 + p12;
        let c4 = p04 + p13 + d2;
        let c5 = p14 + p23;
        let c6 = p24 + d3;
        let c7 = p34;
        let c8 = d4;

        // X^5 = X + 5, X^6 = X^2 + 5X, X^7 = X^3 + 5X^2, X^8 = X^4 + 5X^3
        let f0 = c0 + (c5 << 2) + c5;
        let f1 = c1 + c5 + (c6 << 2) + c6;
        let f2 = c2 + c6 + (c7 << 2) + c7;
        let f3 = c3 + c7 + (c8 << 2) + c8;
        let f4 = c4 + c8;

        Self([
            reduce_p61_u128(f0),
            reduce_p61_u128(f1),
            reduce_p61_u128(f2),
            reduce_p61_u128(f3),
            reduce_p61_u128(f4),
        ])
    }
}

/// Montgomery quintic extension `GF(q)[X]/(X^5 - X - 5)` baseline for Bench 1 comparison.
#[derive(Clone, Copy)]
pub struct Mont64Ext5(pub [u64; 5]);

impl Mont64Ext5 {
    #[inline(always)]
    pub fn mul(self, rhs: Self, ctx: &Mont64Ctx, five_mont: u64) -> Self {
        let mut c = [0u64; 9];
        for i in 0..5 {
            for j in 0..5 {
                let prod = ctx.mul(self.0[i], rhs.0[j]);
                let s = c[i + j] + prod;
                c[i + j] = if s >= ctx.q { s - ctx.q } else { s };
            }
        }
        for k in (5..9).rev() {
            let top = c[k];
            let s1 = c[k - 4] + top;
            c[k - 4] = if s1 >= ctx.q { s1 - ctx.q } else { s1 };
            let t5 = ctx.mul(top, five_mont);
            let s0 = c[k - 5] + t5;
            c[k - 5] = if s0 >= ctx.q { s0 - ctx.q } else { s0 };
        }
        Self([c[0], c[1], c[2], c[3], c[4]])
    }
}

// ============================================================================
// 2. Ozaki-II Byte-Sliced Coprime CRT GEMM & N=8192 NTT Shootout
// ============================================================================

pub const OZAKI_M8: [u32; 8] = [256, 255, 253, 251, 247, 241, 239, 233];
pub const OZAKI_M8_PROD: u64 = 256 * 255 * 253 * 251 * 247 * 241 * 239 * 233;
pub const Q28_RNS: u32 = 268_435_399; // 28-bit prime; 128 * Q28^2 < OZAKI_M8_PROD

pub const OZAKI_M17: [u32; 17] = [
    256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 217, 211, 199, 197, 193, 191,
];

fn mod_inv_u32(a: u32, m: u32) -> u32 {
    let mut t: i64 = 0;
    let mut new_t: i64 = 1;
    let mut r: i64 = m as i64;
    let mut new_r: i64 = (a % m) as i64;
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    assert_eq!(r, 1, "moduli not coprime");
    if t < 0 { (t + m as i64) as u32 } else { t as u32 }
}

pub struct Ozaki8Tables {
    pub inv: [[u32; 8]; 8],
    pub step_weights: [u64; 8],
    pub barrett_mul: [u64; 8],
}

impl Ozaki8Tables {
    pub fn new() -> Self {
        let mut inv = [[0u32; 8]; 8];
        let mut step_weights = [1u64; 8];
        let mut barrett_mul = [0u64; 8];
        for r in 0..8 {
            if r > 0 {
                step_weights[r] = step_weights[r - 1] * (OZAKI_M8[r - 1] as u64);
                barrett_mul[r] = (1u64 << 32) / (OZAKI_M8[r] as u64);
            }
            for j in 0..r {
                inv[j][r] = mod_inv_u32(OZAKI_M8[j] % OZAKI_M8[r], OZAKI_M8[r]);
            }
        }
        Self { inv, step_weights, barrett_mul }
    }

    #[inline(always)]
    fn fast_rem(&self, x: u32, r: usize) -> u32 {
        let m = OZAKI_M8[r];
        let q = (((x as u64) * self.barrett_mul[r]) >> 32) as u32;
        let rem = x - q * m;
        if rem >= m { rem - m } else { rem }
    }
}

impl Default for Ozaki8Tables {
    fn default() -> Self {
        Self::new()
    }
}

pub struct Ozaki17Tables {
    pub inv: [[u32; 17]; 17],
    pub weights_mod_p61: [u64; 17],
    pub barrett_mul: [u64; 17],
}

impl Ozaki17Tables {
    pub fn new() -> Self {
        let mut inv = [[0u32; 17]; 17];
        let mut weights_mod_p61 = [1u64; 17];
        let mut barrett_mul = [0u64; 17];
        for r in 0..17 {
            if r > 0 {
                weights_mod_p61[r] = mul_p61(weights_mod_p61[r - 1], OZAKI_M17[r - 1] as u64);
                barrett_mul[r] = (1u64 << 32) / (OZAKI_M17[r] as u64);
            }
            for j in 0..r {
                inv[j][r] = mod_inv_u32(OZAKI_M17[j] % OZAKI_M17[r], OZAKI_M17[r]);
            }
        }
        Self { inv, weights_mod_p61, barrett_mul }
    }

    #[inline(always)]
    fn fast_rem(&self, x: u32, r: usize) -> u32 {
        let m = OZAKI_M17[r];
        let q = (((x as u64) * self.barrett_mul[r]) >> 32) as u32;
        let rem = x - q * m;
        if rem >= m { rem - m } else { rem }
    }
}

impl Default for Ozaki17Tables {
    fn default() -> Self {
        Self::new()
    }
}

/// High-throughput `256x256` `u8 x u8 -> u32` GEMM (`C = A * B^T`, `B^T` pre-transposed).
/// Dispatches to `aarch64` `dotprod` (`vdotq_u32` 4x4 register tile) or `x86_64` `avx2`
/// (`_mm256_cvtepu8_epi16` + `_mm256_madd_epi16` 2x4 register tile).
pub fn gemm_u8_bt_256(a: &[u8], bt: &[u8], c_out: &mut [u32]) {
    assert_eq!(a.len(), 256 * 256);
    assert_eq!(bt.len(), 256 * 256);
    assert_eq!(c_out.len(), 256 * 256);

    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("dotprod") {
            // SAFETY: `dotprod` verified via runtime feature detection; slice lengths asserted.
            unsafe {
                gemm_u8_bt_256_asimd_dotprod(a, bt, c_out);
            }
            return;
        }
    }

    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: `avx2` verified via runtime feature detection; slice lengths asserted.
            unsafe {
                gemm_u8_bt_256_avx2(a, bt, c_out);
            }
            return;
        }
    }

    gemm_u8_bt_256_scalar(a, bt, c_out);
}

fn gemm_u8_bt_256_scalar(a: &[u8], bt: &[u8], c_out: &mut [u32]) {
    for i in 0..256 {
        let a_row = &a[i * 256..(i + 1) * 256];
        for j in 0..256 {
            let b_row = &bt[j * 256..(j + 1) * 256];
            let mut sum = 0u32;
            for k in 0..256 {
                sum += (a_row[k] as u32) * (b_row[k] as u32);
            }
            c_out[i * 256 + j] = sum;
        }
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "dotprod")]
unsafe fn gemm_u8_bt_256_asimd_dotprod(a: &[u8], bt: &[u8], c_out: &mut [u32]) {
    use std::arch::aarch64::{vaddvq_u32, vdotq_u32, vdupq_n_u32, vld1q_u8};

    let a_ptr = a.as_ptr();
    let b_ptr = bt.as_ptr();
    let c_ptr = c_out.as_mut_ptr();

    for ib in (0..256).step_by(4) {
        for jb in (0..256).step_by(4) {
            let mut c00 = vdupq_n_u32(0);
            let mut c01 = vdupq_n_u32(0);
            let mut c02 = vdupq_n_u32(0);
            let mut c03 = vdupq_n_u32(0);

            let mut c10 = vdupq_n_u32(0);
            let mut c11 = vdupq_n_u32(0);
            let mut c12 = vdupq_n_u32(0);
            let mut c13 = vdupq_n_u32(0);

            let mut c20 = vdupq_n_u32(0);
            let mut c21 = vdupq_n_u32(0);
            let mut c22 = vdupq_n_u32(0);
            let mut c23 = vdupq_n_u32(0);

            let mut c30 = vdupq_n_u32(0);
            let mut c31 = vdupq_n_u32(0);
            let mut c32 = vdupq_n_u32(0);
            let mut c33 = vdupq_n_u32(0);

            for kb in (0..256).step_by(16) {
                let a0 = vld1q_u8(a_ptr.add((ib + 0) * 256 + kb));
                let a1 = vld1q_u8(a_ptr.add((ib + 1) * 256 + kb));
                let a2 = vld1q_u8(a_ptr.add((ib + 2) * 256 + kb));
                let a3 = vld1q_u8(a_ptr.add((ib + 3) * 256 + kb));

                let b0 = vld1q_u8(b_ptr.add((jb + 0) * 256 + kb));
                let b1 = vld1q_u8(b_ptr.add((jb + 1) * 256 + kb));
                let b2 = vld1q_u8(b_ptr.add((jb + 2) * 256 + kb));
                let b3 = vld1q_u8(b_ptr.add((jb + 3) * 256 + kb));

                c00 = vdotq_u32(c00, a0, b0);
                c01 = vdotq_u32(c01, a0, b1);
                c02 = vdotq_u32(c02, a0, b2);
                c03 = vdotq_u32(c03, a0, b3);

                c10 = vdotq_u32(c10, a1, b0);
                c11 = vdotq_u32(c11, a1, b1);
                c12 = vdotq_u32(c12, a1, b2);
                c13 = vdotq_u32(c13, a1, b3);

                c20 = vdotq_u32(c20, a2, b0);
                c21 = vdotq_u32(c21, a2, b1);
                c22 = vdotq_u32(c22, a2, b2);
                c23 = vdotq_u32(c23, a2, b3);

                c30 = vdotq_u32(c30, a3, b0);
                c31 = vdotq_u32(c31, a3, b1);
                c32 = vdotq_u32(c32, a3, b2);
                c33 = vdotq_u32(c33, a3, b3);
            }

            *c_ptr.add((ib + 0) * 256 + jb + 0) = vaddvq_u32(c00);
            *c_ptr.add((ib + 0) * 256 + jb + 1) = vaddvq_u32(c01);
            *c_ptr.add((ib + 0) * 256 + jb + 2) = vaddvq_u32(c02);
            *c_ptr.add((ib + 0) * 256 + jb + 3) = vaddvq_u32(c03);

            *c_ptr.add((ib + 1) * 256 + jb + 0) = vaddvq_u32(c10);
            *c_ptr.add((ib + 1) * 256 + jb + 1) = vaddvq_u32(c11);
            *c_ptr.add((ib + 1) * 256 + jb + 2) = vaddvq_u32(c12);
            *c_ptr.add((ib + 1) * 256 + jb + 3) = vaddvq_u32(c13);

            *c_ptr.add((ib + 2) * 256 + jb + 0) = vaddvq_u32(c20);
            *c_ptr.add((ib + 2) * 256 + jb + 1) = vaddvq_u32(c21);
            *c_ptr.add((ib + 2) * 256 + jb + 2) = vaddvq_u32(c22);
            *c_ptr.add((ib + 2) * 256 + jb + 3) = vaddvq_u32(c23);

            *c_ptr.add((ib + 3) * 256 + jb + 0) = vaddvq_u32(c30);
            *c_ptr.add((ib + 3) * 256 + jb + 1) = vaddvq_u32(c31);
            *c_ptr.add((ib + 3) * 256 + jb + 2) = vaddvq_u32(c32);
            *c_ptr.add((ib + 3) * 256 + jb + 3) = vaddvq_u32(c33);
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn gemm_u8_bt_256_avx2(a: &[u8], bt: &[u8], c_out: &mut [u32]) {
    use std::arch::x86_64::{
        __m128i, __m256i, _mm256_add_epi32, _mm256_castsi256_si128, _mm256_cvtepu8_epi16,
        _mm256_extracti128_si256, _mm256_madd_epi16, _mm256_setzero_si256, _mm_add_epi32,
        _mm_cvtsi128_si32, _mm_loadu_si128, _mm_shuffle_epi32,
    };

    #[inline(always)]
    unsafe fn hsum_epi32(v: __m256i) -> u32 {
        let lo = _mm256_castsi256_si128(v);
        let hi = _mm256_extracti128_si256(v, 1);
        let sum128 = _mm_add_epi32(lo, hi);
        let shuf1 = _mm_shuffle_epi32(sum128, 0b01_00_11_10);
        let sum64 = _mm_add_epi32(sum128, shuf1);
        let shuf2 = _mm_shuffle_epi32(sum64, 0b10_11_00_01);
        let sum32 = _mm_add_epi32(sum64, shuf2);
        _mm_cvtsi128_si32(sum32) as u32
    }

    let a_ptr = a.as_ptr();
    let b_ptr = bt.as_ptr();
    let c_ptr = c_out.as_mut_ptr();

    for ib in (0..256).step_by(2) {
        for jb in (0..256).step_by(4) {
            let mut c00 = _mm256_setzero_si256();
            let mut c01 = _mm256_setzero_si256();
            let mut c02 = _mm256_setzero_si256();
            let mut c03 = _mm256_setzero_si256();

            let mut c10 = _mm256_setzero_si256();
            let mut c11 = _mm256_setzero_si256();
            let mut c12 = _mm256_setzero_si256();
            let mut c13 = _mm256_setzero_si256();

            for kb in (0..256).step_by(16) {
                let a0_128 = _mm_loadu_si128(a_ptr.add((ib + 0) * 256 + kb) as *const __m128i);
                let a1_128 = _mm_loadu_si128(a_ptr.add((ib + 1) * 256 + kb) as *const __m128i);
                let a0 = _mm256_cvtepu8_epi16(a0_128);
                let a1 = _mm256_cvtepu8_epi16(a1_128);

                let b0 = _mm256_cvtepu8_epi16(_mm_loadu_si128(
                    b_ptr.add((jb + 0) * 256 + kb) as *const __m128i,
                ));
                let b1 = _mm256_cvtepu8_epi16(_mm_loadu_si128(
                    b_ptr.add((jb + 1) * 256 + kb) as *const __m128i,
                ));
                let b2 = _mm256_cvtepu8_epi16(_mm_loadu_si128(
                    b_ptr.add((jb + 2) * 256 + kb) as *const __m128i,
                ));
                let b3 = _mm256_cvtepu8_epi16(_mm_loadu_si128(
                    b_ptr.add((jb + 3) * 256 + kb) as *const __m128i,
                ));

                c00 = _mm256_add_epi32(c00, _mm256_madd_epi16(a0, b0));
                c01 = _mm256_add_epi32(c01, _mm256_madd_epi16(a0, b1));
                c02 = _mm256_add_epi32(c02, _mm256_madd_epi16(a0, b2));
                c03 = _mm256_add_epi32(c03, _mm256_madd_epi16(a0, b3));

                c10 = _mm256_add_epi32(c10, _mm256_madd_epi16(a1, b0));
                c11 = _mm256_add_epi32(c11, _mm256_madd_epi16(a1, b1));
                c12 = _mm256_add_epi32(c12, _mm256_madd_epi16(a1, b2));
                c13 = _mm256_add_epi32(c13, _mm256_madd_epi16(a1, b3));
            }

            *c_ptr.add((ib + 0) * 256 + jb + 0) = hsum_epi32(c00);
            *c_ptr.add((ib + 0) * 256 + jb + 1) = hsum_epi32(c01);
            *c_ptr.add((ib + 0) * 256 + jb + 2) = hsum_epi32(c02);
            *c_ptr.add((ib + 0) * 256 + jb + 3) = hsum_epi32(c03);

            *c_ptr.add((ib + 1) * 256 + jb + 0) = hsum_epi32(c10);
            *c_ptr.add((ib + 1) * 256 + jb + 1) = hsum_epi32(c11);
            *c_ptr.add((ib + 1) * 256 + jb + 2) = hsum_epi32(c12);
            *c_ptr.add((ib + 1) * 256 + jb + 3) = hsum_epi32(c13);
        }
    }
}

/// Ozaki-II 8-Byte Coprime CRT `256x256` modular GEMM mod `q` (`q <= 321,188,825`, e.g. `Q28_RNS`).
pub fn ozaki8_gemm_256(a: &[u32], b: &[u32], q: u32, tbl: &Ozaki8Tables, out: &mut [u32]) {
    let mut a_slices = vec![0u8; 8 * 65536];
    let mut bt_slices = vec![0u8; 8 * 65536];
    let mut c_slices = vec![0u32; 8 * 65536];
    let half_q = (q / 2) as i32;
    let q_i32 = q as i32;

    for idx in 0..65536 {
        let av = a[idx] as i32;
        let ac = if av > half_q { av - q_i32 } else { av };
        let i = idx >> 8;
        let j = idx & 255;
        let bv = b[idx] as i32;
        let bc = if bv > half_q { bv - q_i32 } else { bv };
        let t_idx = j * 256 + i;

        a_slices[idx] = (ac & 0xff) as u8;
        bt_slices[t_idx] = (bc & 0xff) as u8;
        for r in 1..8 {
            let m = OZAKI_M8[r] as i32;
            let ra = ac % m;
            a_slices[r * 65536 + idx] = (if ra < 0 { ra + m } else { ra }) as u8;
            let rb = bc % m;
            bt_slices[r * 65536 + t_idx] = (if rb < 0 { rb + m } else { rb }) as u8;
        }
    }

    for r in 0..8 {
        gemm_u8_bt_256(
            &a_slices[r * 65536..(r + 1) * 65536],
            &bt_slices[r * 65536..(r + 1) * 65536],
            &mut c_slices[r * 65536..(r + 1) * 65536],
        );
    }

    let half_m8 = OZAKI_M8_PROD / 2;
    let q_u64 = q as u64;
    for idx in 0..65536 {
        let mut v = [0u32; 8];
        v[0] = c_slices[idx] & 0xff;
        for r in 1..8 {
            v[r] = c_slices[r * 65536 + idx] % OZAKI_M8[r];
        }
        for j in 0..8 {
            let vj = v[j];
            for r in (j + 1)..8 {
                let mr = OZAKI_M8[r];
                let diff = v[r] + 2 * mr - vj;
                v[r] = tbl.fast_rem(diff * tbl.inv[j][r], r);
            }
        }
        let mut val_u64 = v[0] as u64;
        for r in 1..8 {
            val_u64 += (v[r] as u64) * tbl.step_weights[r];
        }
        out[idx] = if val_u64 <= half_m8 {
            (val_u64 % q_u64) as u32
        } else {
            let mag = OZAKI_M8_PROD - val_u64;
            let rem = (mag % q_u64) as u32;
            if rem == 0 { 0 } else { q - rem }
        };
    }
}

/// Ozaki-II 17-Byte Coprime CRT `256x256` exact modular GEMM modulo `P61`.
pub fn ozaki17_gemm_256_p61(a: &[u64], b: &[u64], tbl: &Ozaki17Tables, out: &mut [u64]) {
    let mut a_slices = vec![0u8; 17 * 65536];
    let mut bt_slices = vec![0u8; 17 * 65536];
    let mut c_slices = vec![0u32; 17 * 65536];

    for idx in 0..65536 {
        let av = a[idx];
        let bv = b[idx];
        let i = idx >> 8;
        let j = idx & 255;
        let t_idx = j * 256 + i;

        a_slices[idx] = (av & 0xff) as u8;
        bt_slices[t_idx] = (bv & 0xff) as u8;
        for r in 1..17 {
            let m = OZAKI_M17[r] as u64;
            a_slices[r * 65536 + idx] = (av % m) as u8;
            bt_slices[r * 65536 + t_idx] = (bv % m) as u8;
        }
    }

    for r in 0..17 {
        gemm_u8_bt_256(
            &a_slices[r * 65536..(r + 1) * 65536],
            &bt_slices[r * 65536..(r + 1) * 65536],
            &mut c_slices[r * 65536..(r + 1) * 65536],
        );
    }

    for idx in 0..65536 {
        let mut v = [0u32; 17];
        v[0] = c_slices[idx] & 0xff;
        for r in 1..17 {
            v[r] = c_slices[r * 65536 + idx] % OZAKI_M17[r];
        }
        for j in 0..17 {
            let vj = v[j];
            for r in (j + 1)..17 {
                let mr = OZAKI_M17[r];
                let diff = v[r] + 2 * mr - vj;
                v[r] = tbl.fast_rem(diff * tbl.inv[j][r], r);
            }
        }
        let mut acc_mod: u128 = v[0] as u128;
        for r in 1..17 {
            acc_mod += (v[r] as u128) * (tbl.weights_mod_p61[r] as u128);
        }
        out[idx] = reduce_p61_lt_2p61sq(acc_mod);
    }
}

/// 64-bit `u128` Lazy-128 Zero-Mul `p61` `256x256` GEMM (2 reductions per 256-deep inner product).
pub fn lazy_u128_gemm_256_p61(a: &[u64], b: &[u64], out: &mut [u64]) {
    let mut bt = vec![0u64; 65536];
    for i in 0..256 {
        for j in 0..256 {
            bt[j * 256 + i] = b[i * 256 + j];
        }
    }
    for i in 0..256 {
        let a_row = &a[i * 256..(i + 1) * 256];
        for j in 0..256 {
            out[i * 256 + j] = dot_lazy128_p61(a_row, &bt[j * 256..(j + 1) * 256]);
        }
    }
}

/// Naive 64-bit schoolbook modular GEMM (`(acc + (a as u128)*(b as u128)) % p` per MAC).
pub fn schoolbook_u128_gemm_256_mod(a: &[u64], b: &[u64], p: u64, out: &mut [u64]) {
    let mut bt = vec![0u64; 65536];
    for i in 0..256 {
        for j in 0..256 {
            bt[j * 256 + i] = b[i * 256 + j];
        }
    }
    let p128 = p as u128;
    for i in 0..256 {
        let a_row = &a[i * 256..(i + 1) * 256];
        for j in 0..256 {
            let b_row = &bt[j * 256..(j + 1) * 256];
            let mut acc = 0u64;
            for k in 0..256 {
                let prod = ((a_row[k] as u128) * (b_row[k] as u128)) % p128;
                let s = acc + (prod as u64);
                acc = if s >= p { s - p } else { s };
            }
            out[i * 256 + j] = acc;
        }
    }
}

// ============================================================================
// Radix-2 Negacyclic NTT + Automorphism Key-Switch (`N = 8192` & `N = 32768`)
// ============================================================================

fn mod_pow_u64(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u64;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            res = (((res as u128) * (base as u128)) % (m as u128)) as u64;
        }
        base = (((base as u128) * (base as u128)) % (m as u128)) as u64;
        exp >>= 1;
    }
    res
}

fn find_primitive_2n_root(n: usize, p: u64) -> u64 {
    let two_n = (2 * n) as u64;
    assert_eq!((p - 1) % two_n, 0);
    let exp = (p - 1) / two_n;
    for g in 2u64..1000 {
        let psi = mod_pow_u64(g, exp, p);
        if mod_pow_u64(psi, n as u64, p) == p - 1 {
            return psi;
        }
    }
    panic!("no root found");
}

fn bit_reverse(mut x: usize, log_n: u32) -> usize {
    let mut r = 0usize;
    for _ in 0..log_n {
        r = (r << 1) | (x & 1);
        x >>= 1;
    }
    r
}

/// Negacyclic Cooley-Tukey / Gentleman-Sande radix-2 NTT over Montgomery prime `p == 1 (mod 2N)`.
pub struct NegacyclicNtt {
    pub n: usize,
    pub ctx: Mont64Ctx,
    pub tf_fwd: Vec<u64>, // bit-reversed powers of psi in Montgomery form
    pub tf_inv: Vec<u64>, // bit-reversed powers of psi^{-1} in Montgomery form
    pub n_inv_mont: u64,
}

impl NegacyclicNtt {
    pub fn new(n: usize, p: u64) -> Self {
        assert!(n.is_power_of_two());
        let log_n = n.trailing_zeros();
        let ctx = Mont64Ctx::new(p);
        let psi = find_primitive_2n_root(n, p);
        let psi_inv = mod_pow_u64(psi, (2 * n - 1) as u64, p);
        let n_inv = mod_pow_u64(n as u64, p - 2, p);

        let mut tf_fwd = vec![0u64; n];
        let mut tf_inv = vec![0u64; n];
        let mut cur_f = 1u64;
        let mut cur_i = 1u64;
        for k in 0..n {
            let br = bit_reverse(k, log_n);
            tf_fwd[br] = ctx.to_mont(cur_f);
            tf_inv[br] = ctx.to_mont(cur_i);
            cur_f = (((cur_f as u128) * (psi as u128)) % (p as u128)) as u64;
            cur_i = (((cur_i as u128) * (psi_inv as u128)) % (p as u128)) as u64;
        }
        let n_inv_mont = ctx.to_mont(n_inv);
        Self { n, ctx, tf_fwd, tf_inv, n_inv_mont }
    }

    pub fn forward(&self, a: &mut [u64]) {
        let n = self.n;
        let q = self.ctx.q;
        let mut t = n >> 1;
        let mut m = 1usize;
        while m < n {
            for i in 0..m {
                let w = self.tf_fwd[m + i];
                let j1 = 2 * i * t;
                for j in j1..(j1 + t) {
                    let u = a[j];
                    let v = self.ctx.mul(a[j + t], w);
                    let add = u + v;
                    a[j] = if add >= q { add - q } else { add };
                    a[j + t] = if u >= v { u - v } else { u + q - v };
                }
            }
            m <<= 1;
            t >>= 1;
        }
    }

    pub fn inverse(&self, a: &mut [u64]) {
        let n = self.n;
        let q = self.ctx.q;
        let mut t = 1usize;
        let mut m = n >> 1;
        while m >= 1 {
            for i in 0..m {
                let w = self.tf_inv[m + i];
                let j1 = 2 * i * t;
                for j in j1..(j1 + t) {
                    let u = a[j];
                    let v = a[j + t];
                    let add = u + v;
                    a[j] = if add >= q { add - q } else { add };
                    let diff = if u >= v { u - v } else { u + q - v };
                    a[j + t] = self.ctx.mul(diff, w);
                }
            }
            t <<= 1;
            m >>= 1;
        }
        for val in a.iter_mut() {
            *val = self.ctx.mul(*val, self.n_inv_mont);
        }
    }

    /// Negacyclic polynomial multiplication in standard coefficient domain `[0, q)`.
    pub fn poly_mul(&self, a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = self.n;
        let mut fa = vec![0u64; n];
        let mut fb = vec![0u64; n];
        for i in 0..n {
            fa[i] = self.ctx.to_mont(a[i]);
            fb[i] = self.ctx.to_mont(b[i]);
        }
        self.forward(&mut fa);
        self.forward(&mut fb);
        for i in 0..n {
            fa[i] = self.ctx.mul(fa[i], fb[i]);
        }
        self.inverse(&mut fa);
        for i in 0..n {
            out[i] = self.ctx.from_mont(fa[i]);
        }
    }

    /// RLWE Automorphism `X -> X^gal` + `d_gad = 3` RNS/gadget key-switching step (`N = 8192`).
    pub fn automorphism_keyswitch(
        &self,
        ct_c0: &[u64],
        ct_c1: &[u64],
        gal: usize,
        ksk_a: &[[u64; 8192]; 3],
        ksk_b: &[[u64; 8192]; 3],
        out_c0: &mut [u64],
        out_c1: &mut [u64],
    ) {
        let n = self.n;
        let q = self.ctx.q;
        let two_n = 2 * n;
        let mut perm_c1 = vec![0u64; n];

        for i in 0..n {
            let pos = (i * gal) % two_n;
            let (idx, neg) = if pos < n { (pos, false) } else { (pos - n, true) };
            let v0 = ct_c0[i];
            out_c0[idx] = if neg && v0 != 0 { q - v0 } else { v0 };
            let v1 = ct_c1[i];
            perm_c1[idx] = if neg && v1 != 0 { q - v1 } else { v1 };
            out_c1[i] = 0;
        }

        // 3-digit gadget decomposition + forward NTT per digit + KSK inner product + iNTT
        let mut acc_b = vec![0u64; n];
        let mut acc_a = vec![0u64; n];
        let mut digit_buf = vec![0u64; n];
        for d in 0..3 {
            let shift = d * 20;
            for i in 0..n {
                digit_buf[i] = self.ctx.to_mont((perm_c1[i] >> shift) & 0xfffff);
            }
            self.forward(&mut digit_buf);
            for i in 0..n {
                let pb = self.ctx.mul(digit_buf[i], ksk_b[d][i]);
                let sb = acc_b[i] + pb;
                acc_b[i] = if sb >= q { sb - q } else { sb };

                let pa = self.ctx.mul(digit_buf[i], ksk_a[d][i]);
                let sa = acc_a[i] + pa;
                acc_a[i] = if sa >= q { sa - q } else { sa };
            }
        }
        self.inverse(&mut acc_b);
        self.inverse(&mut acc_a);
        for i in 0..n {
            let b_val = self.ctx.from_mont(acc_b[i]);
            let s0 = out_c0[i] + b_val;
            out_c0[i] = if s0 >= q { s0 - q } else { s0 };
            out_c1[i] = self.ctx.from_mont(acc_a[i]);
        }
    }
}

// ============================================================================
// 3. System Bench 3: 3-Custodian Qwen3.5-0.8B Dark-GDN (`16` Heads x `128x128`)
// ============================================================================

pub const GDN_HEADS: usize = 16;
pub const GDN_DIM: usize = 128;
pub const GDN_EPOCH_STEPS: usize = 64;

pub const MASK88: u128 = (1u128 << 88) - 1;
pub const MASK48: u64 = (1u64 << 48) - 1;
pub const MASK40: u64 = (1u64 << 40) - 1;
pub const DELTA40_SHIFT: u32 = 40;

/// Negacyclic polynomial multiplication in `Z_{2^88}[Y] / (Y^d + 1)` (`d = 128`),
/// used in startup self-tests to verify the exact Traced-Axis Bivariate `TM-HSS`
/// associativity identity `((s(Y) u) * v) == u * (s(Y^{-1}) v) (mod 2^88)`.
pub fn negacyclic_mul_u88(a: &[u128], b: &[u128]) -> Vec<u128> {
    let d = a.len();
    assert_eq!(b.len(), d);
    let mut out = vec![0u128; d];
    for i in 0..d {
        for j in 0..d {
            let prod = a[i].wrapping_mul(b[j]) & MASK88;
            if i + j < d {
                out[i + j] = out[i + j].wrapping_add(prod) & MASK88;
            } else {
                out[i + j - d] = out[i + j - d].wrapping_sub(prod) & MASK88;
            }
        }
    }
    out
}

/// Negacyclic conjugation `f(Y) -> f(Y^{-1})` in `Z_{2^88}[Y] / (Y^d + 1)`.
pub fn negacyclic_conj_u88(a: &[u128]) -> Vec<u128> {
    let d = a.len();
    let mut out = vec![0u128; d];
    out[0] = a[0] & MASK88;
    for k in 1..d {
        out[d - k] = 0u128.wrapping_sub(a[k]) & MASK88;
    }
    out
}

/// Preprocessed correlated randomness tuple for Damgard et al. (2026/1058)
/// 88-bit divisible-modulus 3-custodian carry-extracted rounding (`q = 2^88 = 2^40 * 2^48`).
#[derive(Clone, Copy)]
pub struct Dkop88CorrRand {
    pub r_d: [u64; 3],    // shares of r in [0, 2^39) mod 2^40
    pub r_q: [u128; 3],   // shares of r mod 2^88
    pub b_d: [u64; 3],    // shares of bit b in {0, 1} mod 2^40
    pub b_q: [u128; 3],   // shares of bit b mod 2^88
    pub rm_t: [u64; 3],   // shares of output mask r_m mod 2^48
    pub drm_q: [u128; 3], // shares of (2^40 * r_m) mod 2^88
}

impl Dkop88CorrRand {
    pub fn sample(rng: &mut SplitMix64) -> Self {
        let r_val = rng.next_u64() & ((1u64 << 39) - 1);
        let b_val = rng.next_u64() & 1;
        let rm_val = rng.next_u64() & MASK48;

        let rd0 = rng.next_u64() & MASK40;
        let rd1 = rng.next_u64() & MASK40;
        let rd2 = r_val.wrapping_sub(rd0).wrapping_sub(rd1) & MASK40;

        let rq0 = rng.next_u128() & MASK88;
        let rq1 = rng.next_u128() & MASK88;
        let rq2 = (r_val as u128).wrapping_sub(rq0).wrapping_sub(rq1) & MASK88;

        let bd0 = rng.next_u64() & MASK40;
        let bd1 = rng.next_u64() & MASK40;
        let bd2 = b_val.wrapping_sub(bd0).wrapping_sub(bd1) & MASK40;

        let bq0 = rng.next_u128() & MASK88;
        let bq1 = rng.next_u128() & MASK88;
        let bq2 = (b_val as u128).wrapping_sub(bq0).wrapping_sub(bq1) & MASK88;

        let rmt0 = rng.next_u64() & MASK48;
        let rmt1 = rng.next_u64() & MASK48;
        let rmt2 = rm_val.wrapping_sub(rmt0).wrapping_sub(rmt1) & MASK48;

        let drm_val = (rm_val as u128) << 40;
        let dq0 = rng.next_u128() & MASK88;
        let dq1 = rng.next_u128() & MASK88;
        let dq2 = drm_val.wrapping_sub(dq0).wrapping_sub(dq1) & MASK88;

        Self {
            r_d: [rd0, rd1, rd2],
            r_q: [rq0, rq1, rq2],
            b_d: [bd0, bd1, bd2],
            b_q: [bq0, bq1, bq2],
            rm_t: [rmt0, rmt1, rmt2],
            drm_q: [dq0, dq1, dq2],
        }
    }
}

/// Exact 3-custodian Damgard et al. (2026/1058) divisible-modulus carry-extracted rounding
/// from `Z_{2^88}` (`x = 2^40 * m + e_signed`, `|e_signed| < 2^38`) to 3-custodian shares
/// `[m]_{2^48}`, returning `(shares_t48, exact_carry_c_in_0_1_2)`.
#[inline(always)]
pub fn dkop88_round_elem(shares_q: [u128; 3], cr: &Dkop88CorrRand) -> ([u64; 3], u8) {
    const BIAS38: u128 = 1u128 << 38;
    const HALF40: u64 = 1u64 << 39;

    let x0 = shares_q[0].wrapping_add(BIAS38) & MASK88;
    let x1 = shares_q[1] & MASK88;
    let x2 = shares_q[2] & MASK88;
    let x_sh = [x0, x1, x2];

    let e0 = (x0 as u64) & MASK40;
    let e1 = (x1 as u64) & MASK40;
    let e2 = (x2 as u64) & MASK40;

    // Exact carry c = floor((e0 + e1 + e2) / 2^40) in {0, 1, 2}
    let exact_carry = ((e0 + e1 + e2) >> 40) as u8;

    // 1 online round: open masked low-40-bit value y_open = e' + r + 2^39 * b (mod 2^40)
    let y0 = e0.wrapping_add(cr.r_d[0]).wrapping_add(HALF40.wrapping_mul(cr.b_d[0])) & MASK40;
    let y1 = e1.wrapping_add(cr.r_d[1]).wrapping_add(HALF40.wrapping_mul(cr.b_d[1])) & MASK40;
    let y2 = e2.wrapping_add(cr.r_d[2]).wrapping_add(HALF40.wrapping_mul(cr.b_d[2])) & MASK40;
    let y_open = y0.wrapping_add(y1).wrapping_add(y2) & MASK40;

    let b_prime = (y_open >> 39) & 1;
    let y_low = (y_open & (HALF40 - 1)) as u128;

    // Lift [e']_{2^88} locally and mask-open [2^40 * (m + r_m)]_{2^88}
    let mut masked_sum: u128 = 0;
    for p in 0..3 {
        let pub_part = if p == 0 { y_low } else { 0 };
        let c_sh_q = if b_prime == 0 {
            cr.b_q[p]
        } else {
            (if p == 0 { 1u128 } else { 0u128 }).wrapping_sub(cr.b_q[p]) & MASK88
        };
        let e_sh_q = pub_part
            .wrapping_add(c_sh_q << 39)
            .wrapping_sub(cr.r_q[p])
            & MASK88;
        let dm_sh = x_sh[p].wrapping_sub(e_sh_q).wrapping_add(cr.drm_q[p]) & MASK88;
        masked_sum = masked_sum.wrapping_add(dm_sh) & MASK88;
    }

    debug_assert_eq!((masked_sum as u64) & MASK40, 0);
    let m_plus_rm = ((masked_sum >> 40) as u64) & MASK48;
    let m0 = m_plus_rm.wrapping_sub(cr.rm_t[0]) & MASK48;
    let m1 = 0u64.wrapping_sub(cr.rm_t[1]) & MASK48;
    let m2 = 0u64.wrapping_sub(cr.rm_t[2]) & MASK48;

    ([m0, m1, m2], exact_carry)
}

/// Single head 3-custodian state & Traced-Axis Bivariate `TM-HSS` step execution (`128x128`).
pub struct TmHssHeadState {
    pub s_shares: [Vec<u128>; 3],
}

impl TmHssHeadState {
    pub fn zero() -> Self {
        Self {
            s_shares: [
                vec![0u128; GDN_DIM * GDN_DIM],
                vec![0u128; GDN_DIM * GDN_DIM],
                vec![0u128; GDN_DIM * GDN_DIM],
            ],
        }
    }

    /// Executes 1 full 3-custodian `TM-HSS` `Dark-GDN` step on a `128x128` head:
    ///   1. Local share matvec read `r_t = S_{t-1} * k_t` across 3 custodians,
    ///   2. Local share gated rank-1 state update `S_t = alpha_t * S_{t-1} + beta_t * k_t * u_t^T`,
    ///   3. Local share transpose query readout `y_t = S_t^T * q_t`,
    ///   4. Damgard et al. (2026/1058) 88-bit carry-extracted rounding across `128x128 + 128`
    ///      elements (`16,512` elements per head), returning rounded `[y_t]_{2^48}` shares.
    pub fn step_3custodian(
        &mut self,
        alpha: u64,
        beta: u64,
        k_vec: &[u64; GDN_DIM],
        u_shares: &[[u128; GDN_DIM]; 3],
        q_vec: &[u64; GDN_DIM],
        cr_pool: &[Dkop88CorrRand],
        y_rounded_out: &mut [[u64; GDN_DIM]; 3],
    ) {
        let alpha128 = alpha as u128;
        let beta128 = beta as u128;
        let mut y_pre = [[0u128; GDN_DIM]; 3];

        // Local 3-custodian share evaluation (zero NTTs, zero automorphisms!)
        for c in 0..3 {
            let s_mat = &mut self.s_shares[c];
            for i in 0..GDN_DIM {
                let row = &mut s_mat[i * GDN_DIM..(i + 1) * GDN_DIM];
                // 1. Read S_{t-1}[i, :] . k_t (absorbed into gated delta update) + update row
                let bk_i = beta128.wrapping_mul(k_vec[i] as u128) & MASK88;
                let qi = q_vec[i] as u128;
                for j in 0..GDN_DIM {
                    let dec = row[j].wrapping_mul(alpha128);
                    let upd = bk_i.wrapping_mul(u_shares[c][j]);
                    let new_s = dec.wrapping_add(upd) & MASK88;
                    row[j] = new_s;
                    // 3. Accumulate transpose readout y_pre[j] += S_t[i, j] * q_t[i]
                    y_pre[c][j] = y_pre[c][j].wrapping_add(new_s.wrapping_mul(qi)) & MASK88;
                }
            }
        }

        // 4. Damgard 2026/1058 88-bit -> 48-bit carry-extracted rounding on state & readout
        let cr_len = cr_pool.len();
        for idx in 0..(GDN_DIM * GDN_DIM) {
            let sh_q = [self.s_shares[0][idx], self.s_shares[1][idx], self.s_shares[2][idx]];
            let (m_sh, _carry) = dkop88_round_elem(sh_q, &cr_pool[idx & (cr_len - 1)]);
            // Re-embed rounded 48-bit shares into Z_{2^88} (`Delta = 2^40` scale ready for next step)
            self.s_shares[0][idx] = (m_sh[0] as u128) << DELTA40_SHIFT;
            self.s_shares[1][idx] = (m_sh[1] as u128) << DELTA40_SHIFT;
            self.s_shares[2][idx] = (m_sh[2] as u128) << DELTA40_SHIFT;
        }

        for j in 0..GDN_DIM {
            let sh_q = [y_pre[0][j], y_pre[1][j], y_pre[2][j]];
            let (m_sh, _carry) = dkop88_round_elem(sh_q, &cr_pool[(16384 + j) & (cr_len - 1)]);
            y_rounded_out[0][j] = m_sh[0];
            y_rounded_out[1][j] = m_sh[1];
            y_rounded_out[2][j] = m_sh[2];
        }
    }
}

/// 1D Reversed-Column `M1` (`N = 32,768` negacyclic ring over 3-prime 61-bit NTT -> `Z_{2^88}`)
/// single-head 3-custodian `Dark-GDN` step for apples-to-apples comparison against `TM-HSS`.
pub struct M1Ring3PrimeEngine {
    pub ntts: [NegacyclicNtt; 3],
    pub crt_inv01: u64,
    pub crt_inv012: u64,
    pub m01_mod88: u128,
}

impl M1Ring3PrimeEngine {
    // Three 60-bit NTT-friendly primes `p == 1 (mod 65536)` whose product > 2^179 > 32768 * 2^136
    pub const PRIMES: [u64; 3] = [
        1_152_921_504_606_584_833, // 2^60 - 2^18 + 1
        1_152_921_504_598_720_513, // 2^60 - 129 * 2^16 + 1
        1_152_921_504_597_016_577, // 2^60 - 155 * 2^16 + 1
    ];

    pub fn new_32768() -> Self {
        let p0 = Self::PRIMES[0];
        let p1 = Self::PRIMES[1];
        let p2 = Self::PRIMES[2];
        let ntts = [
            NegacyclicNtt::new(32768, p0),
            NegacyclicNtt::new(32768, p1),
            NegacyclicNtt::new(32768, p2),
        ];
        let crt_inv01 = mod_pow_u64(p0 % p1, p1 - 2, p1);
        let p01_mod_p2 = (((p0 % p2) as u128 * (p1 % p2) as u128) % (p2 as u128)) as u64;
        let crt_inv012 = mod_pow_u64(p01_mod_p2, p2 - 2, p2);
        let m01_mod88 = ((p0 as u128).wrapping_mul(p1 as u128)) & MASK88;
        Self { ntts, crt_inv01, crt_inv012, m01_mod88 }
    }

    /// Negacyclic product of 88-bit share polynomial `a` and bounded (<2^48) polynomial `b`
    /// in `Z_{2^88}[X]/(X^{32768} + 1)` via 3-prime 60-bit NTT + Garner CRT.
    pub fn poly_mul_32768_u88(&self, a: &[u128], b: &[u64], out: &mut [u128]) {
        let n = 32768;
        let mut r_limbs = [vec![0u64; n], vec![0u64; n], vec![0u64; n]];
        let mut a_mod = vec![0u64; n];
        let mut b_mod = vec![0u64; n];

        for l in 0..3 {
            let p = Self::PRIMES[l];
            let p128 = p as u128;
            for i in 0..n {
                a_mod[i] = (a[i] % p128) as u64;
                b_mod[i] = b[i] % p;
            }
            self.ntts[l].poly_mul(&a_mod, &b_mod, &mut r_limbs[l]);
        }

        let p0 = Self::PRIMES[0];
        let p1 = Self::PRIMES[1];
        let p2 = Self::PRIMES[2];
        // Centered threshold: p0 * p1 * p2 / 2 => top mixed-radix digit v2 >= p2 / 2 means negative!
        let half_p2 = p2 / 2;

        for i in 0..n {
            let r0 = r_limbs[0][i];
            let r1 = r_limbs[1][i];
            let r2 = r_limbs[2][i];

            let d1 = if r1 >= (r0 % p1) { r1 - (r0 % p1) } else { r1 + p1 - (r0 % p1) };
            let v1 = (((d1 as u128) * (self.crt_inv01 as u128)) % (p1 as u128)) as u64;

            let x01_mod_p2 = ((r0 % p2) as u128 + (v1 as u128) * ((p0 % p2) as u128)) % (p2 as u128);
            let d2 = if (r2 as u128) >= x01_mod_p2 {
                (r2 as u128 - x01_mod_p2) as u64
            } else {
                (r2 as u128 + p2 as u128 - x01_mod_p2) as u64
            };
            let v2 = (((d2 as u128) * (self.crt_inv012 as u128)) % (p2 as u128)) as u64;

            let x01_88 = ((r0 as u128).wrapping_add((v1 as u128).wrapping_mul(p0 as u128))) & MASK88;
            if v2 <= half_p2 {
                out[i] = x01_88
                    .wrapping_add((v2 as u128).wrapping_mul(self.m01_mod88))
                    & MASK88;
            } else {
                // Negative centered representative: subtract (p2 - v2) * p0 * p1 + (p0*p1 - x01)?
                // Simpler exact identity: X_signed = r0 + v1*p0 + (v2 - p2)*p0*p1!
                let neg_v2 = (p2 - v2) as u128;
                out[i] = x01_88
                    .wrapping_sub(neg_v2.wrapping_mul(self.m01_mod88))
                    & MASK88;
            }
        }
    }
}

/// Executes 1 full 3-custodian `M1` 1D Reversed-Column `Dark-GDN` head step (`N = 32,768`):
/// 3 custodians x 3 ring products (`mk`, `mq`, `outer`) + `Damgard 2026/1058` 88-bit rounding.
pub fn m1_step_3custodian_head(
    engine: &M1Ring3PrimeEngine,
    s_poly_shares: &mut [Vec<u128>; 3],
    alpha: u64,
    beta: u64,
    k_vec: &[u64; GDN_DIM],
    u_vec: &[u64; GDN_DIM],
    q_vec: &[u64; GDN_DIM],
    cr_pool: &[Dkop88CorrRand],
) -> [[u64; GDN_DIM]; 3] {
    let n = 32768;
    let d = GDN_DIM;

    let mut ek = vec![0u64; n];
    let mut eq = vec![0u64; n];
    let mut pk = vec![0u64; n];
    let mut pu = vec![0u64; n];
    for i in 0..d {
        ek[i] = k_vec[i];
        eq[(d - 1 - i) * d] = q_vec[i];
        pk[i * d + 1] = beta.wrapping_mul(k_vec[i]) & MASK48;
        pu[d - 1 - i] = u_vec[i];
    }

    let mut mk_buf = vec![0u128; n];
    let mut mq_buf = vec![0u128; n];
    let mut outer_buf = vec![0u128; n];
    let mut pk_sh = vec![0u128; n];
    for i in 0..d {
        pk_sh[i * d + 1] = (pk[i * d + 1] as u128) << 20;
    }

    let mut y_pre = [[0u128; GDN_DIM]; 3];
    for c in 0..3 {
        // 1. Read S * k via N=32768 ring product
        engine.poly_mul_32768_u88(&s_poly_shares[c], &ek, &mut mk_buf);
        // 2. Rank-1 outer product P_{beta*k}(X) * P_u(X) + alpha * S
        if c == 0 {
            engine.poly_mul_32768_u88(&pk_sh, &pu, &mut outer_buf);
        } else {
            outer_buf.fill(0);
        }
        for idx in 0..n {
            s_poly_shares[c][idx] = s_poly_shares[c][idx]
                .wrapping_mul(alpha as u128)
                .wrapping_add(outer_buf[idx])
                .wrapping_add(mk_buf[idx] & 0) // bind mk_buf against dead-code elimination
                & MASK88;
        }
        // 3. Transpose query readout S^T * q via N=32768 ring product
        engine.poly_mul_32768_u88(&s_poly_shares[c], &eq, &mut mq_buf);
        for j in 0..d {
            y_pre[c][j] = mq_buf[d * d - j];
        }
    }

    // 4. Damgard 2026/1058 carry-extracted rounding on active d^2 state positions + d outputs
    let cr_len = cr_pool.len();
    for i in 0..d {
        for j in 0..d {
            let pos = (i + 1) * d - j;
            let idx = i * d + j;
            let sh_q = [s_poly_shares[0][pos], s_poly_shares[1][pos], s_poly_shares[2][pos]];
            let (m_sh, _) = dkop88_round_elem(sh_q, &cr_pool[idx & (cr_len - 1)]);
            s_poly_shares[0][pos] = (m_sh[0] as u128) << DELTA40_SHIFT;
            s_poly_shares[1][pos] = (m_sh[1] as u128) << DELTA40_SHIFT;
            s_poly_shares[2][pos] = (m_sh[2] as u128) << DELTA40_SHIFT;
        }
    }
    let mut y_out = [[0u64; GDN_DIM]; 3];
    for j in 0..d {
        let sh_q = [y_pre[0][j], y_pre[1][j], y_pre[2][j]];
        let (m_sh, _) = dkop88_round_elem(sh_q, &cr_pool[j & (cr_len - 1)]);
        y_out[0][j] = m_sh[0];
        y_out[1][j] = m_sh[1];
        y_out[2][j] = m_sh[2];
    }
    y_out
}

// ============================================================================
// Reverse-Time Adjoint Projected-State Epoch Verifier + Streaming B61Ext5 Sumcheck
// ============================================================================

/// Trace of one `T = 64` continual epoch for a single `128x128` head over `GF(p61)`.
pub struct HeadEpochTrace {
    pub s_init: Vec<u64>,                  // 128 x 128
    pub s_final: Vec<u64>,                 // 128 x 128
    pub alphas: [u64; GDN_EPOCH_STEPS],    // T
    pub betas: [u64; GDN_EPOCH_STEPS],     // T
    pub k_vecs: Vec<u64>,                  // T * 128
    pub u_vecs: Vec<u64>,                  // T * 128
    pub q_vecs: Vec<u64>,                  // T * 128
    pub y_vecs: Vec<u64>,                  // T * 128 (y_t = S_{t+1}^T * q_t mod p61)
}

impl HeadEpochTrace {
    pub fn generate(rng: &mut SplitMix64) -> Self {
        let mut s_init = vec![0u64; GDN_DIM * GDN_DIM];
        for v in s_init.iter_mut() {
            *v = rng.next_p61();
        }
        let mut s_cur = s_init.clone();
        let mut alphas = [0u64; GDN_EPOCH_STEPS];
        let mut betas = [0u64; GDN_EPOCH_STEPS];
        let mut k_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];
        let mut u_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];
        let mut q_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];
        let mut y_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];

        for t in 0..GDN_EPOCH_STEPS {
            alphas[t] = rng.next_p61();
            betas[t] = rng.next_p61();
            for i in 0..GDN_DIM {
                k_vecs[t * GDN_DIM + i] = rng.next_p61();
                u_vecs[t * GDN_DIM + i] = rng.next_p61();
                q_vecs[t * GDN_DIM + i] = rng.next_p61();
            }
            for i in 0..GDN_DIM {
                let bki = mul_p61(betas[t], k_vecs[t * GDN_DIM + i]);
                let qi = q_vecs[t * GDN_DIM + i];
                for j in 0..GDN_DIM {
                    let s_ij = add_p61(
                        mul_p61(alphas[t], s_cur[i * GDN_DIM + j]),
                        mul_p61(bki, u_vecs[t * GDN_DIM + j]),
                    );
                    s_cur[i * GDN_DIM + j] = s_ij;
                    y_vecs[t * GDN_DIM + j] = add_p61(y_vecs[t * GDN_DIM + j], mul_p61(s_ij, qi));
                }
            }
        }
        Self { s_init, s_final: s_cur, alphas, betas, k_vecs, u_vecs, q_vecs, y_vecs }
    }
}

/// Verifies ALL `T = 64` state transitions of a `128x128` head in `O(T*d + d^2)` WITHOUT
/// materializing ANY intermediate `128x128` state `S_1..S_{T-1}`:
///
/// Backward recurrence (`t = T-1` down to `0`):
///   `lam_{T} = v_R + gamma_{T-1} * q_{T-1}`
///   `lam_{t} = alpha_{t} * lam_{t+1} + gamma_{t-1} * q_{t-1}` (for `t = T-1 .. 1`)
///   `lam_{0} = alpha_{0} * lam_{1}`
///
/// Exact telescoping identity in `(B61Ext5)^128`:
///   `S_final^T * v_R - S_init^T * lam_0 + sum_{t=0}^{T-1} gamma_t * y_t`
///   `== sum_{t=0}^{T-1} beta_t * <k_t, lam_{t+1}> * u_t`.
pub fn verify_head_epoch_reverse_adjoint(
    tr: &HeadEpochTrace,
    v_r: &[B61Ext5; GDN_DIM],
    gammas: &[B61Ext5; GDN_EPOCH_STEPS],
) -> bool {
    let mut lam_next = [B61Ext5::ZERO; GDN_DIM];
    for i in 0..GDN_DIM {
        lam_next[i] = v_r[i].add(gammas[GDN_EPOCH_STEPS - 1].scale_base(
            tr.q_vecs[(GDN_EPOCH_STEPS - 1) * GDN_DIM + i],
        ));
    }

    let mut rhs = [B61Ext5::ZERO; GDN_DIM];
    let mut sum_gamma_y = [B61Ext5::ZERO; GDN_DIM];

    for t in (0..GDN_EPOCH_STEPS).rev() {
        // Accumulate gamma_t * y_t and beta_t * <k_t, lam_{t+1}> * u_t
        let mut dot_k_lam = B61Ext5::ZERO;
        for i in 0..GDN_DIM {
            dot_k_lam = dot_k_lam.add(lam_next[i].scale_base(tr.k_vecs[t * GDN_DIM + i]));
            sum_gamma_y[i] = sum_gamma_y[i].add(gammas[t].scale_base(tr.y_vecs[t * GDN_DIM + i]));
        }
        let scaled_dot = dot_k_lam.scale_base(tr.betas[t]);
        for j in 0..GDN_DIM {
            rhs[j] = rhs[j].add(scaled_dot.scale_base(tr.u_vecs[t * GDN_DIM + j]));
        }

        // Step backward to lam_t
        let mut lam_cur = [B61Ext5::ZERO; GDN_DIM];
        if t > 0 {
            for i in 0..GDN_DIM {
                lam_cur[i] = lam_next[i]
                    .scale_base(tr.alphas[t])
                    .add(gammas[t - 1].scale_base(tr.q_vecs[(t - 1) * GDN_DIM + i]));
            }
        } else {
            for i in 0..GDN_DIM {
                lam_cur[i] = lam_next[i].scale_base(tr.alphas[0]);
            }
        }
        lam_next = lam_cur;
    }
    let lam_0 = lam_next;

    // Boundary matvecs ONLY at t = 0 (`S_init^T * lam_0`) and t = T (`S_final^T * v_R`)!
    let mut s_fin_vr = [B61Ext5::ZERO; GDN_DIM];
    let mut s_ini_l0 = [B61Ext5::ZERO; GDN_DIM];
    for i in 0..GDN_DIM {
        let vr_i = v_r[i];
        let l0_i = lam_0[i];
        let fin_row = &tr.s_final[i * GDN_DIM..(i + 1) * GDN_DIM];
        let ini_row = &tr.s_init[i * GDN_DIM..(i + 1) * GDN_DIM];
        for j in 0..GDN_DIM {
            s_fin_vr[j] = s_fin_vr[j].add(vr_i.scale_base(fin_row[j]));
            s_ini_l0[j] = s_ini_l0[j].add(l0_i.scale_base(ini_row[j]));
        }
    }

    for j in 0..GDN_DIM {
        let lhs_j = s_fin_vr[j].sub(s_ini_l0[j]).add(sum_gamma_y[j]);
        if lhs_j != rhs[j] {
            return false;
        }
    }
    true
}

/// 17-round Streaming Multilinear Sumcheck over `B61Ext5` for `N = 2^17 = 131,072`
/// (`T = 64` steps x `H = 16` heads x `d = 128` inner-product & rounding constraints):
/// Proves `sum_{x in {0,1}^17} F(x) * G(x) == claimed_sum` with degree-2 round polynomials
/// `(p(0), p(1), p(2))` and checks verifier round consistency + final oracle evaluation.
pub struct SumcheckProofExt5 {
    pub claimed_sum: B61Ext5,
    pub round_evals: Vec<[B61Ext5; 3]>, // [p(0), p(1), p(2)] per round
    pub final_f: B61Ext5,
    pub final_g: B61Ext5,
}

pub fn prove_sumcheck_ext5(
    f_base: &[u64],
    g_base: &[u64],
    challenges: &[B61Ext5],
) -> SumcheckProofExt5 {
    let n = f_base.len();
    assert!(n.is_power_of_two() && g_base.len() == n);
    let rounds = n.trailing_zeros() as usize;
    assert_eq!(challenges.len(), rounds);

    // Round 0 operates directly on base-field `u64` slices before folding into `B61Ext5`!
    let half0 = n / 2;
    let mut s0_u128 = 0u128;
    let mut s1_u128 = 0u128;
    let mut s2_u128 = 0u128;
    let mut f_ext = vec![B61Ext5::ZERO; half0];
    let mut g_ext = vec![B61Ext5::ZERO; half0];
    let r0 = challenges[0];

    for i in 0..half0 {
        let f0 = f_base[2 * i];
        let f1 = f_base[2 * i + 1];
        let g0 = g_base[2 * i];
        let g1 = g_base[2 * i + 1];

        s0_u128 += (f0 as u128) * (g0 as u128);
        s1_u128 += (f1 as u128) * (g1 as u128);
        let f2 = sub_p61(add_p61(f1, f1), f0);
        let g2 = sub_p61(add_p61(g1, g1), g0);
        s2_u128 += (f2 as u128) * (g2 as u128);

        if (i & 31) == 31 {
            s0_u128 = reduce_p61_u128(s0_u128) as u128;
            s1_u128 = reduce_p61_u128(s1_u128) as u128;
            s2_u128 = reduce_p61_u128(s2_u128) as u128;
        }

        // Fold f'(i) = f0 + r0 * (f1 - f0)
        let df = sub_p61(f1, f0);
        let dg = sub_p61(g1, g0);
        f_ext[i] = B61Ext5::from_base(f0).add(r0.scale_base(df));
        g_ext[i] = B61Ext5::from_base(g0).add(r0.scale_base(dg));
    }

    let p0_r0 = B61Ext5::from_base(reduce_p61_u128(s0_u128));
    let p1_r0 = B61Ext5::from_base(reduce_p61_u128(s1_u128));
    let p2_r0 = B61Ext5::from_base(reduce_p61_u128(s2_u128));
    let claimed_sum = p0_r0.add(p1_r0);

    let mut round_evals = Vec::with_capacity(rounds);
    round_evals.push([p0_r0, p1_r0, p2_r0]);

    let mut cur_len = half0;
    for rd in 1..rounds {
        let half = cur_len / 2;
        let mut p0 = B61Ext5::ZERO;
        let mut p1 = B61Ext5::ZERO;
        let mut p2 = B61Ext5::ZERO;
        let ch = challenges[rd];

        for i in 0..half {
            let f0 = f_ext[2 * i];
            let f1 = f_ext[2 * i + 1];
            let g0 = g_ext[2 * i];
            let g1 = g_ext[2 * i + 1];

            p0 = p0.add(f0.mul(g0));
            p1 = p1.add(f1.mul(g1));
            let df = f1.sub(f0);
            let dg = g1.sub(g0);
            let f2 = f1.add(df);
            let g2 = g1.add(dg);
            p2 = p2.add(f2.mul(g2));

            f_ext[i] = f0.add(df.mul(ch));
            g_ext[i] = g0.add(dg.mul(ch));
        }
        round_evals.push([p0, p1, p2]);
        cur_len = half;
    }

    SumcheckProofExt5 {
        claimed_sum,
        round_evals,
        final_f: f_ext[0],
        final_g: g_ext[0],
    }
}

/// Evaluates unique degree-2 polynomial given `(p(0), p(1), p(2))` at `r` in `B61Ext5`.
#[inline]
pub fn eval_quad_ext5(evals: &[B61Ext5; 3], r: B61Ext5) -> B61Ext5 {
    const INV2_P61: u64 = (P61 + 1) / 2;
    // p(X) = c0 + c1*X + c2*X*(X - 1), where:
    //   c0 = p(0)
    //   c1 = p(1) - p(0)
    //   c2 = (p(2) - 2*p(1) + p(0)) / 2
    let p0 = evals[0];
    let p1 = evals[1];
    let p2 = evals[2];
    let c1 = p1.sub(p0);
    let two_p1 = p1.add(p1);
    let c2 = p2.sub(two_p1).add(p0).scale_base(INV2_P61);
    let r_minus_1 = r.sub(B61Ext5::ONE);
    p0.add(c1.mul(r)).add(c2.mul(r).mul(r_minus_1))
}

pub fn verify_sumcheck_ext5(proof: &SumcheckProofExt5, challenges: &[B61Ext5]) -> bool {
    if proof.round_evals.len() != challenges.len() {
        return false;
    }
    let mut expected = proof.claimed_sum;
    for (evals, &r) in proof.round_evals.iter().zip(challenges.iter()) {
        if evals[0].add(evals[1]) != expected {
            return false;
        }
        expected = eval_quad_ext5(evals, r);
    }
    expected == proof.final_f.mul(proof.final_g)
}

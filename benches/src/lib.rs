// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Hardware-aligned arithmetic and protocol kernels for `hfhss`:
//!   1. `p61 = 2^61 - 2^54 + 1` zero-multiplier telescoping field arithmetic,
//!      128-MAC lazy guard-band dot products, Quintic `B61Ext5 = GF(p61)[X]/(X^5 - X - 5)`,
//!      and standard 64-bit Montgomery REDC comparison baselines.
//!   2. Single-server Matrix-FHE kernel shootout (`256x256` modular GEMM via Ozaki-II
//!      8-byte and 17-byte coprime byte-sliced SIMD CRT vs 64-bit modular GEMM vs
//!      `N = 8192` radix-2 NTT + automorphism key-switching, scaled to the 36-matrix
//!      Gentry-Lee `C_{127}^{(7)}` Gaussian-period subring block).
//!   3. End-to-end semi-honest 3-custodian `Qwen3.5-0.8B` (`16` heads x `128x128`) `Dark-GDN`
//!      continual step over `q = 2^27 * p61`:
//!      - Odd-conductor index-7 Gaussian-period `C_{127}^{(7)}` (`deg_W = 18`, `n_Y = 256`,
//!        `N_sec = 4,608`, `gcd(512, 127) = 1`) dual-share `TM-HSS` vs 1D Reversed-Column `M1`
//!        (`N = 32,768`), executing BOTH encrypted `⊛` contractions (`p_t = S_{t-1}^T k_t` and
//!        `y_t = S_t^T q_t`),
//!      - Zero-oracle Damgard et al. (2026/1058) 1-round `Po2 -> F_{p61}` carry rounding across
//!        all `4,096` vector coordinates with fresh non-reused correlations,
//!      - Zero-oracle 3-custodian Riesel-61 7-bit top-slice share lift `[u_t]_{p61} -> [u_t]_q`
//!        and zero-leakage rank-1 Beaver dual-share update,
//!      - `T = 64` Reverse-Time Adjoint Projected-State Epoch Verifier checking both `p_t` and `y_t`
//!        + 17-round Streaming `B61Ext5` Sumcheck bound to the epoch inner-product factors.

pub mod qwen35_bridge;
pub mod row_ledger;

pub const P61: u64 = (1u64 << 61) - (1u64 << 54) + 1; // 0x1fc0_0000_0000_0001
pub const TWO_P61: u64 = P61 << 1;
const MASK54: u64 = (1u64 << 54) - 1;
const MASK61: u64 = (1u64 << 61) - 1;

// ============================================================================
// Randomness: SplitMix64 for public and synthetic data, TmRng for secret material
// ============================================================================

/// A source of 64-bit draws, implemented by [`SplitMix64`] and [`TmRng`]. Generic helpers such as
/// [`Q27P61::rand`] take any source; every function that draws a key, a custodian share, a mask, a dealer
/// correlation or encryption randomness takes `&mut TmRng` and nothing else.
pub trait Draw64 {
    fn next_u64(&mut self) -> u64;
    /// An element of `F_{p61}`.
    fn next_p61(&mut self) -> u64;
}

impl Draw64 for SplitMix64 {
    #[inline]
    fn next_u64(&mut self) -> u64 {
        SplitMix64::next_u64(self)
    }
    #[inline]
    fn next_p61(&mut self) -> u64 {
        SplitMix64::next_p61(self)
    }
}

/// ChaCha20 randomness for secret material. Not `Clone`: a copy would replay the same keys and noise.
/// [`TmRng::from_os_entropy`] for real use; [`TmRng::from_secret_seed`] and [`TmRng::child`] for runs that must
/// be reproducible, where the seed is itself a secret (whoever holds it derives every key, share and noise
/// term) and is never printed or logged.
pub struct TmRng(rand_chacha::ChaCha20Rng);

impl TmRng {
    pub fn from_os_entropy() -> Self {
        use rand_core::SeedableRng;
        Self(rand_chacha::ChaCha20Rng::from_entropy())
    }

    pub fn from_secret_seed(seed: [u8; 32]) -> Self {
        use rand_core::SeedableRng;
        Self(rand_chacha::ChaCha20Rng::from_seed(seed))
    }

    /// Independent stream `(tag, head, step)` under `master`: ChaCha20's 64-bit stream id carries
    /// `tag << 56 | head << 32 | step`, injective for `head < 2^24`.
    pub fn child(master: &[u8; 32], tag: u8, head: usize, step: u32) -> Self {
        use rand_core::SeedableRng;
        assert!(head < 1 << 24, "head index {head} does not fit the stream id");
        let mut r = rand_chacha::ChaCha20Rng::from_seed(*master);
        r.set_stream(((tag as u64) << 56) | ((head as u64) << 32) | step as u64);
        Self(r)
    }

    /// 32 bytes for a fresh secret seed (e.g. a run's master seed).
    pub fn fresh_seed() -> [u8; 32] {
        let mut s = [0u8; 32];
        rand_core::RngCore::fill_bytes(&mut rand_core::OsRng, &mut s);
        s
    }

    /// Unbiased uniform draw in `{-1, 0, 1}` by rejection sampling from bytes (`255 = 3 * 85`).
    #[inline]
    pub fn next_ternary(&mut self) -> i64 {
        loop {
            let mut b = [0u8; 1];
            rand_core::RngCore::fill_bytes(&mut self.0, &mut b);
            if b[0] < 255 {
                return (b[0] % 3) as i64 - 1;
            }
        }
    }
}

impl Draw64 for TmRng {
    #[inline]
    fn next_u64(&mut self) -> u64 {
        rand_core::RngCore::next_u64(&mut self.0)
    }
    /// Uniform on `F_{p61}` by rejection from 61-bit draws (acceptance `p61 / 2^61 > 0.99`); `next_u64 % p61`
    /// would favour the residues below `2^64 mod p61 ~ 2^57` by a factor 9/8.
    #[inline]
    fn next_p61(&mut self) -> u64 {
        loop {
            let v = rand_core::RngCore::next_u64(&mut self.0) >> 3;
            if v < P61 {
                return v;
            }
        }
    }
}

// ============================================================================
// Deterministic SplitMix64 PRNG (reproducible across architectures). Every output reveals the whole
// state (the output mix is a bijection and the state a counter), so it is for public and synthetic data only.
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

/// Multiplier-free constant-time reduction modulo `p61 = 127 * 2^54 + 1`
/// for any `x <= 2 * p61^2 - 2 * p61` (covers all products `(p61 - 1)^2` and
/// 128-deep lazy folded sums `< 2^122.01 < 1.02 * p61^2`).
///
/// Uses `x = 2^54 * (128 * u + c1) + c0` and a pure 64-bit shift-only Mersenne-7
/// quotient `q_sub = floor((u + c1) / 127)` (accurate within `0..=1`), yielding
/// `x - q * p61 = (r << 54) + c0 - q` with zero integer multiplications.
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
    let r = (s + q_sub) - (q_sub << 7); // 128 * q_sub <= s + q_sub < 2^64: zero debug underflow!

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

#[allow(clippy::should_implement_trait)]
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
    256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181,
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
                let a0 = vld1q_u8(a_ptr.add(ib * 256 + kb));
                let a1 = vld1q_u8(a_ptr.add((ib + 1) * 256 + kb));
                let a2 = vld1q_u8(a_ptr.add((ib + 2) * 256 + kb));
                let a3 = vld1q_u8(a_ptr.add((ib + 3) * 256 + kb));

                let b0 = vld1q_u8(b_ptr.add(jb * 256 + kb));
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

            *c_ptr.add(ib * 256 + jb) = vaddvq_u32(c00);
            *c_ptr.add(ib * 256 + jb + 1) = vaddvq_u32(c01);
            *c_ptr.add(ib * 256 + jb + 2) = vaddvq_u32(c02);
            *c_ptr.add(ib * 256 + jb + 3) = vaddvq_u32(c03);

            *c_ptr.add((ib + 1) * 256 + jb) = vaddvq_u32(c10);
            *c_ptr.add((ib + 1) * 256 + jb + 1) = vaddvq_u32(c11);
            *c_ptr.add((ib + 1) * 256 + jb + 2) = vaddvq_u32(c12);
            *c_ptr.add((ib + 1) * 256 + jb + 3) = vaddvq_u32(c13);

            *c_ptr.add((ib + 2) * 256 + jb) = vaddvq_u32(c20);
            *c_ptr.add((ib + 2) * 256 + jb + 1) = vaddvq_u32(c21);
            *c_ptr.add((ib + 2) * 256 + jb + 2) = vaddvq_u32(c22);
            *c_ptr.add((ib + 2) * 256 + jb + 3) = vaddvq_u32(c23);

            *c_ptr.add((ib + 3) * 256 + jb) = vaddvq_u32(c30);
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
                let a0_128 = _mm_loadu_si128(a_ptr.add(ib * 256 + kb) as *const __m128i);
                let a1_128 = _mm_loadu_si128(a_ptr.add((ib + 1) * 256 + kb) as *const __m128i);
                let a0 = _mm256_cvtepu8_epi16(a0_128);
                let a1 = _mm256_cvtepu8_epi16(a1_128);

                let b0 = _mm256_cvtepu8_epi16(_mm_loadu_si128(
                    b_ptr.add(jb * 256 + kb) as *const __m128i,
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

            *c_ptr.add(ib * 256 + jb) = hsum_epi32(c00);
            *c_ptr.add(ib * 256 + jb + 1) = hsum_epi32(c01);
            *c_ptr.add(ib * 256 + jb + 2) = hsum_epi32(c02);
            *c_ptr.add(ib * 256 + jb + 3) = hsum_epi32(c03);

            *c_ptr.add((ib + 1) * 256 + jb) = hsum_epi32(c10);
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
        for (&vr, &w) in v[1..].iter().zip(&tbl.step_weights[1..]) {
            val_u64 += (vr as u64) * w;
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
        for (&vr, &w) in v[1..].iter().zip(&tbl.weights_mod_p61[1..]) {
            acc_mod += (vr as u128) * (w as u128);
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
    #[allow(clippy::too_many_arguments)]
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
// 3. System Bench 3: Honest 3-Custodian Qwen3.5-0.8B Dark-GDN (`q = 2^27 * p61`)
// ============================================================================

pub const GDN_HEADS: usize = 16;
pub const GDN_DIM: usize = 128;
pub const GDN_NY: usize = 256;
pub const C127_DEG: usize = 18;
pub const TM_N_SEC: usize = C127_DEG * GDN_NY; // 4,608; gcd(512, 127) == 1 (zero splitting!)
pub const GDN_EPOCH_STEPS: usize = 64;

pub const DELTA27: u64 = 1u64 << 27;
pub const MASK27: u64 = DELTA27 - 1;
pub const HALF27: u64 = DELTA27 >> 1;
pub const QUARTER27: u64 = DELTA27 >> 2;
// 2^{-27} mod p61 (`2^27 * (p61 - 127 * 2^27) = 2^27 * p61 - (p61 - 1) == 1 mod p61`)
// and p61^{-1} mod 2^27 (`p61 == 1 mod 2^54` -> inv == 1).
pub const INV_DELTA27_P61: u64 = P61 - (127u64 << 27);

/// Exact compile-time Hensel/CRT period evaluations `omega_0..omega_17` of the index-7
/// Gaussian-period subring `O_M = C_{127}^{(7)}` (`deg = 18`, conductor `127`) modulo `2^27` and `p61`.
pub const C127_OMEGA_D27: [u64; C127_DEG] = [
    126_316_608, 87_730_902, 71_695_334, 75_902_779, 14_707_263, 110_258_608,
    82_760_731, 129_165_223, 38_263_933, 82_554_089, 117_212_589, 99_009_996,
    102_411_051, 39_576_250, 121_788_260, 85_436_708, 68_351_206, 23_253_477,
];
pub const C127_OMEGA_P61: [u64; C127_DEG] = [
    481_733_779_344_616_470, 903_717_472_011_722_908, 1_759_140_970_985_718_766,
    403_932_469_915_682_070, 1_594_480_613_687_092_913, 872_994_261_770_212_932,
    707_249_492_338_211_582, 2_067_414_908_805_983_290, 2_213_691_417_066_987_663,
    31_469_366_044_722_733, 1_604_706_030_035_271_666, 1_890_765_772_733_421_749,
    1_199_772_856_093_687_105, 1_828_929_575_790_201_800, 156_289_158_610_186_157,
    807_650_598_584_254_674, 578_164_438_530_007_266, 1_488_354_313_989_925_976,
];

/// Slot weights `w_{L_0}[l] = -127^{-1} * (omega_{(l+9)%18} - 7)` implementing the exact
/// `Z`-linear coefficient extractor `L_0(sum_w x_w eta_w) = -x_0` (`L_0(1_{O_M}) == +1`) in slot space.
pub const C127_W0_D27: [u64; C127_DEG] = [
    37_395_938, 57_202_854, 56_289_349, 45_694_244, 123_337_779, 31_802_845,
    114_522_013, 111_486_047, 50_544_862, 107_859_129, 119_788_111, 35_367_775,
    32_164_148, 44_271_160, 122_781_225, 64_871_956, 118_405_024, 68_392_822,
];
pub const C127_W0_P61: [u64; C127_DEG] = [
    864_443_338_171_318_518, 2_185_121_137_605_343_217, 1_083_990_389_608_059_121,
    206_725_751_750_841_390, 1_228_592_476_872_444_284, 70_826_970_741_784_738,
    1_290_677_239_150_543_363, 67_505_118_143_990_871, 204_453_456_806_776_517,
    1_977_790_656_678_100_001, 2_064_539_942_984_036_642, 1_373_257_181_521_563_802,
    176_963_414_465_562_501, 1_698_812_892_938_685_387, 1_848_609_075_911_524_566,
    1_958_000_543_893_077_898, 1_532_959_414_265_797_213, 757_188_494_828_457_693,
];

/// Two-word CRT element of `Z_q = Z_{2^27 * p61}`: `(x mod 2^27, x mod p61)`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Q27P61(pub u64, pub u64);

#[allow(clippy::should_implement_trait)]
impl Q27P61 {
    pub const ZERO: Self = Self(0, 0);

    #[inline(always)]
    pub fn from_signed(x: i64) -> Self {
        let r_d = (x as u64) & MASK27;
        let r_p = x.rem_euclid(P61 as i64) as u64;
        Self(r_d, r_p)
    }

    #[inline(always)]
    pub fn rand<R: Draw64>(rng: &mut R) -> Self {
        Self(rng.next_u64() & MASK27, rng.next_p61())
    }

    #[inline(always)]
    pub fn add(self, b: Self) -> Self {
        Self((self.0 + b.0) & MASK27, add_p61(self.1, b.1))
    }

    #[inline(always)]
    pub fn sub(self, b: Self) -> Self {
        Self(self.0.wrapping_sub(b.0) & MASK27, sub_p61(self.1, b.1))
    }

    #[inline(always)]
    pub fn mul(self, b: Self) -> Self {
        Self(self.0.wrapping_mul(b.0) & MASK27, mul_p61(self.1, b.1))
    }
}

/// Lazy 64-MAC dot product over `Z_{2^27 * p61}` (`64 * (p61 - 1)^2 < 2^127.98 < 2^128`).
#[inline]
pub fn dot_q27p61(a: &[Q27P61], b: &[Q27P61]) -> Q27P61 {
    assert_eq!(a.len(), b.len());
    let mut acc_d: u64 = 0;
    let mut total_p: u64 = 0;
    let mut idx = 0;
    let n = a.len();
    while idx + 64 <= n {
        let mut acc_p: u128 = 0;
        for k in 0..64 {
            let x = a[idx + k];
            let y = b[idx + k];
            acc_d = acc_d.wrapping_add(x.0.wrapping_mul(y.0));
            acc_p += (x.1 as u128) * (y.1 as u128);
        }
        total_p = add_p61(total_p, reduce_p61_u128(acc_p));
        idx += 64;
    }
    if idx < n {
        let mut acc_p: u128 = 0;
        for k in idx..n {
            let x = a[k];
            let y = b[k];
            acc_d = acc_d.wrapping_add(x.0.wrapping_mul(y.0));
            acc_p += (x.1 as u128) * (y.1 as u128);
        }
        total_p = add_p61(total_p, reduce_p61_u128(acc_p));
    }
    Q27P61(acc_d & MASK27, total_p)
}

/// Negacyclic polynomial multiplication in `Z_q[Y]/(Y^n + 1)` (`n = 256` per `C_{127}^{(7)}` slot).
pub fn negacyclic_mul_q27p61(a: &[Q27P61], b: &[Q27P61]) -> Vec<Q27P61> {
    let n = a.len();
    assert_eq!(b.len(), n);
    let mut out = vec![Q27P61::ZERO; n];
    for (i, &x) in a.iter().enumerate() {
        if x == Q27P61::ZERO {
            continue;
        }
        for (j, &y) in b.iter().enumerate() {
            let p = x.mul(y);
            if i + j < n {
                out[i + j] = out[i + j].add(p);
            } else {
                out[i + j - n] = out[i + j - n].sub(p);
            }
        }
    }
    out
}

/// Negacyclic conjugation `f(Y) -> f(Y^{-1})` in `Z_q[Y]/(Y^n + 1)`.
pub fn negacyclic_conj_q27p61(a: &[Q27P61]) -> Vec<Q27P61> {
    let n = a.len();
    let mut out = vec![Q27P61::ZERO; n];
    out[0] = a[0];
    for k in 1..n {
        out[n - k] = Q27P61::ZERO.sub(a[k]);
    }
    out
}

/// Exact multiplication tensor `c18[i][j][k]` of the index-7 Gaussian-period basis
/// `(eta_0, ..., eta_17)` of `O_M = C_{127}^{(7)}` (`deg = 18`, odd conductor `127`):
/// `eta_i * eta_j = sum_{k=0}^{17} c18[i][j][k] * eta_k` over `Z`, with `conj18 = 9` (`-1 in C_9`).
pub struct C127PeriodTable {
    pub c18: [[[i8; C127_DEG]; C127_DEG]; C127_DEG],
}

impl Default for C127PeriodTable {
    fn default() -> Self {
        Self::new()
    }
}

impl C127PeriodTable {
    pub const CONJ_SHIFT: usize = 9;
    /// `127^{-1} mod p61`: since `p61 = 127 * 2^54 + 1`, `127 * (-2^54) == 1 (mod p61)`!
    pub const INV127_P61: u64 = P61 - (1u64 << 54);

    pub fn new() -> Self {
        const G: u64 = 3;
        let mut h7 = [0usize; 7];
        for (u, slot) in h7.iter_mut().enumerate() {
            *slot = mod_pow_u64(G, (18 * u) as u64, 127) as usize;
        }
        let mut cosets = [[0usize; 7]; C127_DEG];
        let mut res_to_per = [0usize; 127];
        for (j, cs) in cosets.iter_mut().enumerate() {
            let gj = mod_pow_u64(G, j as u64, 127) as usize;
            for u in 0..7 {
                let r = (gj * h7[u]) % 127;
                cs[u] = r;
                res_to_per[r] = j;
            }
        }
        assert_eq!(res_to_per[126], Self::CONJ_SHIFT);

        let mut c18 = [[[0i8; C127_DEG]; C127_DEG]; C127_DEG];
        for i in 0..C127_DEG {
            for j in 0..C127_DEG {
                let mut cnts = [0i32; C127_DEG];
                let mut z0 = 0i32;
                for &ur in &cosets[i] {
                    for &vr in &cosets[j] {
                        let sr = (ur + vr) % 127;
                        if sr == 0 {
                            z0 += 1;
                        } else {
                            cnts[res_to_per[sr]] += 1;
                        }
                    }
                }
                for k in 0..C127_DEG {
                    c18[i][j][k] = ((cnts[k] / 7) - z0) as i8;
                }
            }
        }
        Self { c18 }
    }
}

/// Exact coset-table `W`-convolution x negacyclic `Y`-convolution in `O_{M,q}[Y]/(Y^{n_y} + 1)`
/// (`O_M = C_{127}^{(7)}`, `deg_W = 18`, `gcd(2 * n_y, 127) = 1`) directly in the Gaussian-period basis.
pub fn c127_mul_period_y(
    tbl: &C127PeriodTable,
    s_yw: &[[Q27P61; C127_DEG]],
    u_yw: &[[Q27P61; C127_DEG]],
) -> Vec<[Q27P61; C127_DEG]> {
    let ny = s_yw.len();
    assert!(u_yw.len() <= ny);
    let mut acc_d = vec![[0u64; C127_DEG]; ny];
    let mut acc_p = vec![[0u128; C127_DEG]; ny];
    let mut unreduced_steps = 0usize;

    for (yu, uv) in u_yw.iter().enumerate() {
        // Precompute W-multiplication of uv[0..18] against all 18 basis elements eta_{wa}:
        // prod_u[wa][wk] = sum_{wb} c18[wa][wb][wk] * uv[wb] in Q27P61!
        let mut prod_u = [[Q27P61::ZERO; C127_DEG]; C127_DEG];
        let mut any_u = false;
        for v in uv {
            if *v != Q27P61::ZERO {
                any_u = true;
                break;
            }
        }
        if !any_u {
            continue;
        }
        for (wa, row_pu) in prod_u.iter_mut().enumerate() {
            for (wk, dst_pu) in row_pu.iter_mut().enumerate() {
                let mut sd = 0u64;
                let mut sp = 0i128;
                for (wb, &uv_b) in uv.iter().enumerate() {
                    let c = tbl.c18[wa][wb][wk] as i128;
                    if c != 0 {
                        sd = sd.wrapping_add((c as i64 as u64).wrapping_mul(uv_b.0));
                        sp += c * (uv_b.1 as i128);
                    }
                }
                let rem_p = sp.rem_euclid(P61 as i128) as u64;
                *dst_pu = Q27P61(sd & MASK27, rem_p);
            }
        }

        for (ys, sv) in s_yw.iter().enumerate() {
            let (yr, neg) = if ys + yu < ny {
                (ys + yu, false)
            } else {
                (ys + yu - ny, true)
            };
            for (wa, &va) in sv.iter().enumerate() {
                if va == Q27P61::ZERO {
                    continue;
                }
                let va_eff = if neg { Q27P61::ZERO.sub(va) } else { va };
                let row_pu = &prod_u[wa];
                for wk in 0..C127_DEG {
                    let pu = row_pu[wk];
                    acc_d[yr][wk] = acc_d[yr][wk].wrapping_add(va_eff.0.wrapping_mul(pu.0));
                    acc_p[yr][wk] += (va_eff.1 as u128) * (pu.1 as u128);
                }
            }
        }
        // Reduce every 2 active `yu` steps (`<= 37 * P61^2 < 2^128`, never skipped by `!any_u`!):
        unreduced_steps += 1;
        if unreduced_steps == 2 {
            for row_ap in &mut acc_p {
                for ap_w in row_ap.iter_mut() {
                    *ap_w = reduce_p61_u128(*ap_w) as u128;
                }
            }
            unreduced_steps = 0;
        }
    }

    let mut out = vec![[Q27P61::ZERO; C127_DEG]; ny];
    for y in 0..ny {
        for wk in 0..C127_DEG {
            out[y][wk] = Q27P61(acc_d[y][wk] & MASK27, reduce_p61_u128(acc_p[y][wk]));
        }
    }
    out
}

/// Exact `O(18)` Galois-trace pairing `Tr_{M/Q}(a * b)` in `O_{M,q} = C_{127}^{(7)} ⊗ Z_q`:
/// `Tr_{M/Q}(a * b) = 127 * sum_{i=0}^{17} a_i * b_{(i + 9) % 18} - 7 * (sum a_i) * (sum b_i)`.
#[inline]
pub fn tr_c127_pair(aw: &[Q27P61; C127_DEG], bw: &[Q27P61; C127_DEG]) -> Q27P61 {
    let mut pair_d = 0u64;
    let mut pair_p = 0u128;
    let mut sum_ad = 0u64;
    let mut sum_bd = 0u64;
    let mut sum_ap = 0u128;
    let mut sum_bp = 0u128;

    for i in 0..C127_DEG {
        let a = aw[i];
        let b_shift = bw[(i + C127PeriodTable::CONJ_SHIFT) % C127_DEG];
        let b = bw[i];
        pair_d = pair_d.wrapping_add(a.0.wrapping_mul(b_shift.0));
        pair_p += (a.1 as u128) * (b_shift.1 as u128);
        sum_ad = sum_ad.wrapping_add(a.0);
        sum_bd = sum_bd.wrapping_add(b.0);
        sum_ap += a.1 as u128;
        sum_bp += b.1 as u128;
    }

    let out_d = 127u64
        .wrapping_mul(pair_d)
        .wrapping_sub(7u64.wrapping_mul(sum_ad.wrapping_mul(sum_bd)))
        & MASK27;
    let term1_p = mul_p61(127, reduce_p61_u128(pair_p));
    let sa_p = reduce_p61_u128(sum_ap);
    let sb_p = reduce_p61_u128(sum_bp);
    let term2_p = mul_p61(7, mul_p61(sa_p, sb_p));
    Q27P61(out_d, sub_p61(term1_p, term2_p))
}

/// Period-basis `C_{127}^{(7)}` multi-head packed custodian state: packs up to 16 `(128 x 128)` heads
/// into a SINGLE `O_{M,q}[X, Y]/(X^{128}+1, Y^{256}+1)` dual-share state (`N_sec = 4,608`) and contracts
/// via `c18` coset `W`-convolution + `tr_c127_pair` Galois-trace projection (`127 * S^{(h)T} * k^{(h)}`).
/// Holds ONLY custodian secret shares `(t_u, t_su)` (client key `s_conj_yw` returned separately).
pub struct C127PeriodPackedState {
    pub t_u: [Vec<[Q27P61; C127_DEG]>; 3],  // GDN_DIM * GDN_DIM = 16,384
    pub t_su: [Vec<[Q27P61; C127_DEG]>; 3], // GDN_DIM * GDN_NY  = 32,768
}

/// Encrypts head `head_idx in 0..16` query `vec_in` in period basis using dual-period
/// selector `eta_{(head_idx + 9) % 18} - eta_{(17 + 9) % 18}` so `Tr_{M/Q}` extracts `127 * S^{(h)T} * vec_in`.
pub fn c127_encrypt_head_query(
    tbl: &C127PeriodTable,
    s_conj_yw: &[[Q27P61; C127_DEG]],
    head_idx: usize,
    vec_in: &[i64; GDN_DIM],
    rng: &mut TmRng,
) -> (Vec<[Q27P61; C127_DEG]>, Vec<[Q27P61; C127_DEG]>) {
    assert!(head_idx < GDN_HEADS);
    let wp = (head_idx + C127PeriodTable::CONJ_SHIFT) % C127_DEG;
    let wn = (17 + C127PeriodTable::CONJ_SHIFT) % C127_DEG;
    let mut a_yw = vec![[Q27P61::ZERO; C127_DEG]; GDN_NY];
    for row in &mut a_yw {
        for w in row.iter_mut() {
            *w = Q27P61::rand(rng);
        }
    }
    let sa_yw = c127_mul_period_y(tbl, s_conj_yw, &a_yw);
    let mut b_yw = vec![[Q27P61::ZERO; C127_DEG]; GDN_DIM];
    for z in 0..GDN_DIM {
        let scaled = Q27P61::from_signed(
            vec_in[z]
                .checked_mul(DELTA27 as i64)
                .expect("query coordinate exceeds i64 Q27 range"),
        );
        for w in 0..C127_DEG {
            let err = ((rng.next_u64() % 3) as i64) - 1;
            let mut msg = Q27P61::from_signed(err);
            if w == wp {
                msg = msg.add(scaled);
            } else if w == wn {
                msg = msg.sub(scaled);
            }
            b_yw[z][w] = msg.sub(sa_yw[z][w]);
        }
    }
    (b_yw, a_yw)
}

impl C127PeriodPackedState {
    pub fn enroll_16heads(
        tbl: &C127PeriodTable,
        heads_row_major: &[Vec<i64>; GDN_HEADS],
        rng: &mut TmRng,
    ) -> (Vec<[Q27P61; C127_DEG]>, Self) {
        let mut s_yw = vec![[Q27P61::ZERO; C127_DEG]; GDN_NY];
        for row in &mut s_yw {
            for coeff in row.iter_mut() {
                let t = ((rng.next_u64() % 3) as i64) - 1;
                *coeff = Q27P61::from_signed(t);
            }
        }
        let mut s_conj_yw = vec![[Q27P61::ZERO; C127_DEG]; GDN_NY];
        s_conj_yw[0] = s_yw[0];
        for y in 1..GDN_NY {
            for w in 0..C127_DEG {
                s_conj_yw[y][w] = Q27P61::ZERO.sub(s_yw[GDN_NY - y][w]);
            }
        }

        let u_len = GDN_DIM * GDN_DIM;
        let su_len = GDN_DIM * GDN_NY;
        let mut t_u = [
            vec![[Q27P61::ZERO; C127_DEG]; u_len],
            vec![[Q27P61::ZERO; C127_DEG]; u_len],
            vec![[Q27P61::ZERO; C127_DEG]; u_len],
        ];
        let mut t_su = [
            vec![[Q27P61::ZERO; C127_DEG]; su_len],
            vec![[Q27P61::ZERO; C127_DEG]; su_len],
            vec![[Q27P61::ZERO; C127_DEG]; su_len],
        ];

        for j in 0..GDN_DIM {
            let mut u_row = vec![[Q27P61::ZERO; C127_DEG]; GDN_DIM];
            for i in 0..GDN_DIM {
                for h in 0..GDN_HEADS {
                    u_row[i][h] = Q27P61::from_signed(heads_row_major[h][i * GDN_DIM + j]);
                }
                for w in 0..C127_DEG {
                    let s0 = Q27P61::rand(rng);
                    let s1 = Q27P61::rand(rng);
                    t_u[0][j * GDN_DIM + i][w] = s0;
                    t_u[1][j * GDN_DIM + i][w] = s1;
                    t_u[2][j * GDN_DIM + i][w] = u_row[i][w].sub(s0).sub(s1);
                }
            }
            let su_row = c127_mul_period_y(tbl, &s_yw, &u_row);
            for y in 0..GDN_NY {
                for w in 0..C127_DEG {
                    let s0 = Q27P61::rand(rng);
                    let s1 = Q27P61::rand(rng);
                    t_su[0][j * GDN_NY + y][w] = s0;
                    t_su[1][j * GDN_NY + y][w] = s1;
                    t_su[2][j * GDN_NY + y][w] = su_row[y][w].sub(s0).sub(s1);
                }
            }
        }

        (s_conj_yw, Self { t_u, t_su })
    }

    /// Single-custodian local contraction via `tr_c127_pair` in period basis (`0` NTTs, `0` slot transforms).
    pub fn contract_custodian_period(
        &self,
        c: usize,
        b_yw: &[[Q27P61; C127_DEG]],
        a_yw: &[[Q27P61; C127_DEG]],
        out: &mut [Q27P61; GDN_DIM],
    ) {
        let tu = &self.t_u[c];
        let tsu = &self.t_su[c];
        for (j, dst) in out.iter_mut().enumerate() {
            let mut acc = Q27P61::ZERO;
            let u_row = &tu[j * GDN_DIM..(j + 1) * GDN_DIM];
            for z in 0..GDN_DIM {
                acc = acc.add(tr_c127_pair(&u_row[z], &b_yw[z]));
            }
            let su_row = &tsu[j * GDN_NY..(j + 1) * GDN_NY];
            for z in 0..GDN_NY {
                acc = acc.add(tr_c127_pair(&su_row[z], &a_yw[z]));
            }
            *dst = acc;
        }
    }
}

/// Forward `18x18` shift-circulant `W`-CRT transform `O_{M,q} -> (Z_q)^{18}` for `C_{127}^{(7)}`.
pub fn c127_period_to_slots(per: &[Q27P61; C127_DEG]) -> [Q27P61; C127_DEG] {
    let mut slots = [Q27P61::ZERO; C127_DEG];
    for (l, slot) in slots.iter_mut().enumerate() {
        let mut acc_d = 0u64;
        let mut acc_p = 0u128;
        for (w, &pw) in per.iter().enumerate() {
            let idx = (l + w) % C127_DEG;
            acc_d = acc_d.wrapping_add(C127_OMEGA_D27[idx].wrapping_mul(pw.0));
            acc_p += (C127_OMEGA_P61[idx] as u128) * (pw.1 as u128);
        }
        *slot = Q27P61(acc_d & MASK27, reduce_p61_u128(acc_p));
    }
    slots
}

/// Preprocessed zero-oracle 1-round `Po2 -> F_{p61}` correlation (`Damgard et al. 2026/1058`)
/// for `q = 2^27 * p61`: uniform `r in [0, 2^26)`, uniform `b in {0, 1}`.
#[derive(Clone, Copy)]
pub struct Dkop27Corr {
    pub pad_d: [u64; 3], // additive shares of (r + 2^26 * b) mod 2^27
    pub r_p: [u64; 3],   // additive shares of r mod p61
    pub b_p: [u64; 3],   // additive shares of b mod p61
}

impl Dkop27Corr {
    pub fn sample(rng: &mut TmRng) -> Self {
        let r = rng.next_u64() & (HALF27 - 1);
        let b = rng.next_u64() & 1;
        let pad = (r + HALF27 * b) & MASK27;
        let p0 = rng.next_u64() & MASK27;
        let p1 = rng.next_u64() & MASK27;
        let p2 = pad.wrapping_sub(p0).wrapping_sub(p1) & MASK27;

        let r0 = rng.next_p61();
        let r1 = rng.next_p61();
        let r2 = sub_p61(sub_p61(r, r0), r1);

        let b0 = rng.next_p61();
        let b1 = rng.next_p61();
        let b2 = sub_p61(sub_p61(b, b0), b1);

        Self {
            pad_d: [p0, p1, p2],
            r_p: [r0, r1, r2],
            b_p: [b0, b1, b2],
        }
    }
}

/// Custodian `c`'s local Round-1 masking step for `Po2 -> F_{p61}` rounding (`Damgard et al. 2026/1058`).
/// Touches ONLY custodian `c`'s private share `x_c` and private mask `pad_d_c`.
#[inline(always)]
pub fn dkop27_round1_mask_party(c: usize, x_c: Q27P61, pad_d_c: u64) -> (Q27P61, u64) {
    let x_adj = if c == 0 {
        x_c.add(Q27P61(QUARTER27, QUARTER27))
    } else {
        x_c
    };
    let z_c = (x_adj.0 + pad_d_c) & MASK27;
    (x_adj, z_c)
}

/// Custodian `c`'s local post-opening extraction step for `Po2 -> F_{p61}` rounding.
/// Touches ONLY custodian `c`'s private `(x_adj, r_p_c, b_p_c)` and the public masked sum `z_open`.
#[inline(always)]
pub fn dkop27_round1_extract_party(
    c: usize,
    x_adj: Q27P61,
    r_p_c: u64,
    b_p_c: u64,
    z_open: u64,
) -> u64 {
    let u_lo = z_open & (HALF27 - 1);
    let z_top = (z_open >> 26) & 1;
    let pub_flag = u64::from(c == 0);
    let c_top = if z_top == 0 {
        b_p_c
    } else {
        sub_p61(pub_flag, b_p_c)
    };
    let e_sh = sub_p61(add_p61(pub_flag * u_lo, mul_p61(HALF27, c_top)), r_p_c);
    mul_p61(sub_p61(x_adj.1, e_sh), INV_DELTA27_P61)
}

/// Zero-oracle, zero-leakage 1-round `Po2 -> F_{p61}` rounding over `q = 2^27 * p61`
/// for `|e_signed| < 2^25`. Strictly per-custodian: only public masked `z_open` crosses parties.
#[inline(always)]
pub fn dkop27_round_to_p61(shares_q: [Q27P61; 3], cr: &Dkop27Corr) -> [u64; 3] {
    let (x0, z0) = dkop27_round1_mask_party(0, shares_q[0], cr.pad_d[0]);
    let (x1, z1) = dkop27_round1_mask_party(1, shares_q[1], cr.pad_d[1]);
    let (x2, z2) = dkop27_round1_mask_party(2, shares_q[2], cr.pad_d[2]);
    let z_open = (z0 + z1 + z2) & MASK27;
    [
        dkop27_round1_extract_party(0, x0, cr.r_p[0], cr.b_p[0], z_open),
        dkop27_round1_extract_party(1, x1, cr.r_p[1], cr.b_p[1], z_open),
        dkop27_round1_extract_party(2, x2, cr.r_p[2], cr.b_p[2], z_open),
    ]
}

/// Preprocessed correlation for zero-oracle 3-custodian Riesel-61 top-slice share lift
/// `[m]_{p61} -> [m]_q` (`q = 2^27 * p61`, `mod_lift = 2^{16 + 27} = 2^43`).
#[derive(Clone, Copy)]
pub struct RieselLiftCorr {
    pub pad16: [u64; 3], // shares of (r_l + 2^15 * b_l) mod 2^16
    pub rl_43: [u64; 3], // shares of r_l mod 2^43
    pub bl_43: [u64; 3], // shares of b_l mod 2^43
    pub rk_27: [u64; 3], // shares of r_k mod 2^27
    pub drk_43: [u64; 3], // shares of (r_k << 16) mod 2^43
}

impl RieselLiftCorr {
    pub const BIAS51: u64 = 1u64 << 51;
    pub const MASK43: u64 = (1u64 << 43) - 1;

    pub fn sample(rng: &mut TmRng) -> Self {
        let r_l = rng.next_u64() & 0x7fff;
        let b_l = rng.next_u64() & 1;
        let r_k = rng.next_u64() & MASK27;

        let p = (r_l + (b_l << 15)) & 0xffff;
        let p0 = rng.next_u64() & 0xffff;
        let p1 = rng.next_u64() & 0xffff;
        let pad16 = [p0, p1, p.wrapping_sub(p0).wrapping_sub(p1) & 0xffff];

        let rl0 = rng.next_u64() & Self::MASK43;
        let rl1 = rng.next_u64() & Self::MASK43;
        let rl_43 = [rl0, rl1, r_l.wrapping_sub(rl0).wrapping_sub(rl1) & Self::MASK43];

        let bl0 = rng.next_u64() & Self::MASK43;
        let bl1 = rng.next_u64() & Self::MASK43;
        let bl_43 = [bl0, bl1, b_l.wrapping_sub(bl0).wrapping_sub(bl1) & Self::MASK43];

        let rk0 = rng.next_u64() & MASK27;
        let rk1 = rng.next_u64() & MASK27;
        let rk_27 = [rk0, rk1, r_k.wrapping_sub(rk0).wrapping_sub(rk1) & MASK27];

        let drk = (r_k << 16) & Self::MASK43;
        let dk0 = rng.next_u64() & Self::MASK43;
        let dk1 = rng.next_u64() & Self::MASK43;
        let drk_43 = [dk0, dk1, drk.wrapping_sub(dk0).wrapping_sub(dk1) & Self::MASK43];

        Self { pad16, rl_43, bl_43, rk_27, drk_43 }
    }
}

/// Custodian `c`'s local Round-1 Riesel-slice step (`y_c >> 54` scaled by `516`, masked mod `2^16`).
#[inline(always)]
pub fn riesel_lift_round1_party(c: usize, y_sh_p61_c: u64, pad16_c: u64) -> (u64, u64, u64) {
    let y_c = if c == 0 {
        add_p61(y_sh_p61_c, RieselLiftCorr::BIAS51)
    } else {
        y_sh_p61_c
    };
    let bias14 = if c == 0 { 1u64 << 14 } else { 0 };
    let x_lift_c = (516 * (y_c >> 54) + bias14) & RieselLiftCorr::MASK43;
    let z_l_c = (x_lift_c + pad16_c) & 0xffff;
    (y_c, x_lift_c, z_l_c)
}

/// Custodian `c`'s local Round-2 Riesel-slice step producing masked `(k_wrap + r_k) << 16` share.
#[inline(always)]
pub fn riesel_lift_round2_party(
    c: usize,
    x_lift_c: u64,
    rl_43_c: u64,
    bl_43_c: u64,
    drk_43_c: u64,
    z_l: u64,
) -> u64 {
    let u_lo = z_l & 0x7fff;
    let z_top = (z_l >> 15) & 1;
    let pub_f = u64::from(c == 0);
    let c_sh = if z_top == 0 {
        bl_43_c
    } else {
        pub_f.wrapping_sub(bl_43_c) & RieselLiftCorr::MASK43
    };
    let e_sh = pub_f
        .wrapping_mul(u_lo)
        .wrapping_add(c_sh << 15)
        .wrapping_sub(rl_43_c)
        & RieselLiftCorr::MASK43;
    x_lift_c.wrapping_sub(e_sh).wrapping_add(drk_43_c) & RieselLiftCorr::MASK43
}

/// Custodian `c`'s local post-opening finish step producing wrap-free `[m]_{q, c}` in `Z_{2^27 * p61}`.
/// Since `P61 == 1 (mod 2^27)` and `BIAS51 == 0 (mod 2^27)`, subtracting `k_wrap * P61` mod `2^27` is `-k_sh_d`!
#[inline(always)]
pub fn riesel_lift_finish_party(c: usize, y_c: u64, rk_27_c: u64, k_plus_rk: u64) -> Q27P61 {
    let base = if c == 0 { k_plus_rk } else { 0 };
    let k_sh_d = base.wrapping_sub(rk_27_c) & MASK27;
    let p_coord = if c == 0 {
        sub_p61(y_c, RieselLiftCorr::BIAS51)
    } else {
        y_c
    };
    Q27P61((y_c & MASK27).wrapping_sub(k_sh_d) & MASK27, p_coord)
}

/// Zero-oracle, zero-leakage 3-custodian share lift `[m]_{p61} -> [m]_q` (`q = 2^27 * p61`)
/// for any signed integer `|m| < 2^51`. Strictly per-custodian: only public masked `z_l` and
/// `k_plus_rk = (k_wrap + r_k) mod 2^27` cross party boundaries.
#[inline(always)]
pub fn riesel_lift_fp61_to_zq_3party(y_sh_p61: [u64; 3], lc: &RieselLiftCorr) -> [Q27P61; 3] {
    let (y0, x0, zl0) = riesel_lift_round1_party(0, y_sh_p61[0], lc.pad16[0]);
    let (y1, x1, zl1) = riesel_lift_round1_party(1, y_sh_p61[1], lc.pad16[1]);
    let (y2, x2, zl2) = riesel_lift_round1_party(2, y_sh_p61[2], lc.pad16[2]);
    let z_l = (zl0 + zl1 + zl2) & 0xffff;

    let dm0 = riesel_lift_round2_party(0, x0, lc.rl_43[0], lc.bl_43[0], lc.drk_43[0], z_l);
    let dm1 = riesel_lift_round2_party(1, x1, lc.rl_43[1], lc.bl_43[1], lc.drk_43[1], z_l);
    let dm2 = riesel_lift_round2_party(2, x2, lc.rl_43[2], lc.bl_43[2], lc.drk_43[2], z_l);
    let masked_sum = dm0.wrapping_add(dm1).wrapping_add(dm2) & RieselLiftCorr::MASK43;
    debug_assert_eq!(masked_sum & 0xffff, 0, "Riesel-slice lift remainder nonzero");
    let k_plus_rk = (masked_sum >> 16) & MASK27;

    [
        riesel_lift_finish_party(0, y0, lc.rk_27[0], k_plus_rk),
        riesel_lift_finish_party(1, y1, lc.rk_27[1], k_plus_rk),
        riesel_lift_finish_party(2, y2, lc.rk_27[2], k_plus_rk),
    ]
}

/// RLWE connector ciphertext `(b_l0, a_weighted)` over the odd-conductor subring
/// `O_M[Y]/(Y^{256} + 1)` (`O_M = C_{127}^{(7)}`, `N_sec = 4,608`, `gcd(512, 127) = 1`).
pub struct TmSubringCt {
    pub b_l0: [Q27P61; GDN_DIM],
    pub a_weighted: Vec<Q27P61>, // C127_DEG * GDN_NY = 4,608 elements
}

/// Rows (`b_l0` entries, [`GDN_DIM`] per encryption) one client secret may encrypt. Each row is an LWE sample in
/// [`TM_N_SEC`] unknowns with noise in `{-1, 0, 1}`, and a custodian knows the plaintext of a public prompt
/// prefix, so Arora-Ge linearisation needs `C(4611, 3) = 2^33.9` rows; at `2^24` XL needs degree 20 and
/// `2^182` monomials. The same cap as `TM_SECRET_ROW_CAP` in `validation/src/custody.rs`, the validation
/// connector's (`validation/concrete_lattice_estimator.py` charges it).
pub const TM_SECRET_ROW_CAP: u64 = 1 << 24;

/// An encryption that would take a secret past [`TM_SECRET_ROW_CAP`]; refused before any draw.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TmRowCapExceeded {
    pub requested_rows: u64,
    pub rows_used: u64,
    pub cap: u64,
}

fn tm_secret_id(slots: &[[Q27P61; GDN_NY]; C127_DEG]) -> [u8; 32] {
    use sha3::Digest;
    let mut h = sha3::Sha3_256::new();
    h.update(b"hfhss tm-hss client secret row ledger");
    for row in slots {
        for v in row {
            h.update(v.0.to_le_bytes());
            h.update(v.1.to_le_bytes());
        }
    }
    h.finalize().into()
}

/// Row counter of one client secret, shared by every [`TmClientKey`] holding it: keyed by a SHA3-256 digest of
/// the secret and persisted on disk in [`row_ledger::state_dir`] or `$XDG_STATE_HOME/hfhss/rows` across restarts.
fn tm_row_ledger(slots: &[[Q27P61; GDN_NY]; C127_DEG]) -> std::sync::Arc<row_ledger::RowLedger> {
    row_ledger::RowLedger::shared_default_durable("tmhss", &tm_secret_id(slots))
}

/// The client's TM-HSS secret `s_conj` (`18 x 256` slots), from [`TmHssHeadState::enroll`]. Not `Clone`; the slots
/// are private; [`TmClientKey::encrypt`] is the only way to encrypt under it and charges every row.
pub struct TmClientKey {
    s_conj_slots: Box<[[Q27P61; GDN_NY]; C127_DEG]>,
    rows_used: std::sync::Arc<row_ledger::RowLedger>,
}

impl TmClientKey {
    fn new(s_conj_slots: Box<[[Q27P61; GDN_NY]; C127_DEG]>) -> Self {
        let rows_used = tm_row_ledger(&s_conj_slots);
        Self { s_conj_slots, rows_used }
    }

    fn new_durable(s_conj_slots: Box<[[Q27P61; GDN_NY]; C127_DEG]>, dir: &std::path::Path) -> std::io::Result<Self> {
        std::fs::create_dir_all(dir)?;
        let rows_used = row_ledger::RowLedger::shared_at(dir, "tmhss", &tm_secret_id(&s_conj_slots));
        Ok(Self { s_conj_slots, rows_used })
    }

    /// Whether this key's sample counter is backed by a locked file on disk.
    pub fn is_durable(&self) -> bool {
        self.rows_used.is_durable()
    }

    /// Rows this secret has encrypted (in this process, or under the state directory).
    pub fn rows_used(&self) -> u64 {
        self.rows_used.used()
    }

    /// Encrypts `vec_in` with `a` and noise from `rng` (ChaCha20 `TmRng` only), charging [`GDN_DIM`] rows; the
    /// call that would cross [`TM_SECRET_ROW_CAP`] is refused before `rng` is touched.
    pub fn encrypt(&self, vec_in: &[i64; GDN_DIM], rng: &mut TmRng) -> Result<TmSubringCt, TmRowCapExceeded> {
        let req = GDN_DIM as u64;
        self.rows_used
            .charge(req, TM_SECRET_ROW_CAP)
            .map_err(|rows_used| TmRowCapExceeded { requested_rows: req, rows_used, cap: TM_SECRET_ROW_CAP })?;
        Ok(TmSubringCt::encrypt_tm(&self.s_conj_slots, vec_in, rng))
    }
}

impl TmSubringCt {
    /// Production encryption using cryptographic [`TmRng`] (ChaCha20) and unbiased ternary noise.
    /// Private: protocol code reaches it only through [`TmClientKey::encrypt`].
    fn encrypt_tm(
        s_conj_slots: &[[Q27P61; GDN_NY]; C127_DEG],
        vec_in: &[i64; GDN_DIM],
        rng: &mut TmRng,
    ) -> Self {
        let mut a_slots = [[Q27P61::ZERO; GDN_NY]; C127_DEG];
        let mut e_slots = [[Q27P61::ZERO; GDN_NY]; C127_DEG];
        for y in 0..GDN_NY {
            let mut a_per = [Q27P61::ZERO; C127_DEG];
            let mut e_per = [Q27P61::ZERO; C127_DEG];
            for w in 0..C127_DEG {
                a_per[w] = Q27P61::rand(rng);
                e_per[w] = Q27P61::from_signed(rng.next_ternary());
            }
            let asl = c127_period_to_slots(&a_per);
            let esl = c127_period_to_slots(&e_per);
            for l in 0..C127_DEG {
                a_slots[l][y] = asl[l];
                e_slots[l][y] = esl[l];
            }
        }
        Self::assemble(s_conj_slots, vec_in, &a_slots, &e_slots)
    }

    #[cfg(test)]
    fn encrypt_with_for_attack_test<R: Draw64>(
        s_conj_slots: &[[Q27P61; GDN_NY]; C127_DEG],
        vec_in: &[i64; GDN_DIM],
        rng: &mut R,
    ) -> Self {
        let mut a_slots = [[Q27P61::ZERO; GDN_NY]; C127_DEG];
        let mut e_slots = [[Q27P61::ZERO; GDN_NY]; C127_DEG];
        for y in 0..GDN_NY {
            let mut a_per = [Q27P61::ZERO; C127_DEG];
            let mut e_per = [Q27P61::ZERO; C127_DEG];
            for w in 0..C127_DEG {
                a_per[w] = Q27P61::rand(rng);
                let err = ((rng.next_u64() % 3) as i64) - 1;
                e_per[w] = Q27P61::from_signed(err);
            }
            let asl = c127_period_to_slots(&a_per);
            let esl = c127_period_to_slots(&e_per);
            for l in 0..C127_DEG {
                a_slots[l][y] = asl[l];
                e_slots[l][y] = esl[l];
            }
        }
        Self::assemble(s_conj_slots, vec_in, &a_slots, &e_slots)
    }

    fn assemble(
        s_conj_slots: &[[Q27P61; GDN_NY]; C127_DEG],
        vec_in: &[i64; GDN_DIM],
        a_slots: &[[Q27P61; GDN_NY]; C127_DEG],
        e_slots: &[[Q27P61; GDN_NY]; C127_DEG],
    ) -> Self {
        let mut b_slots = [[Q27P61::ZERO; GDN_NY]; C127_DEG];
        for l in 0..C127_DEG {
            let sa = negacyclic_mul_q27p61(&s_conj_slots[l], &a_slots[l]);
            for y in 0..GDN_NY {
                let msg = if y < GDN_DIM {
                    Q27P61::from_signed(
                        vec_in[y]
                            .checked_mul(DELTA27 as i64)
                            .expect("query coordinate exceeds i64 Q27 range"),
                    )
                } else {
                    Q27P61::ZERO
                };
                b_slots[l][y] = msg.add(e_slots[l][y]).sub(sa[y]);
            }
        }

        let mut b_l0 = [Q27P61::ZERO; GDN_DIM];
        for (z, dst) in b_l0.iter_mut().enumerate() {
            let mut acc = Q27P61::ZERO;
            for l in 0..C127_DEG {
                let w0 = Q27P61(C127_W0_D27[l], C127_W0_P61[l]);
                acc = acc.add(w0.mul(b_slots[l][z]));
            }
            *dst = acc;
        }

        let mut a_weighted = Vec::with_capacity(TM_N_SEC);
        for l in 0..C127_DEG {
            let w0 = Q27P61(C127_W0_D27[l], C127_W0_P61[l]);
            for &a_ly in &a_slots[l] {
                a_weighted.push(w0.mul(a_ly));
            }
        }
        Self { b_l0, a_weighted }
    }
}

/// 3-custodian `F_{p61}` share triple `(p_sh, u_sh, y_sh)` returned by one continual step.
pub type Step3PartyOut = ([[u64; GDN_DIM]; 3], [[u64; GDN_DIM]; 3], [[u64; GDN_DIM]; 3]);

/// Preprocessed rank-1 vector Beaver outer-product correlation `[C]_q = [a_u (x) b_sk]_q`
/// for zero-leakage 3-custodian update of `<s(Y, eta) * S_t>_q` (`128 x 4,608` per head).
pub struct BeaverRank1Corr {
    pub a_u: [[Q27P61; GDN_DIM]; 3],
    pub b_sk: [Vec<Q27P61>; 3],
    pub c_outer: [Vec<Q27P61>; 3], // GDN_DIM * TM_N_SEC
}

impl BeaverRank1Corr {
    pub fn sample(rng: &mut TmRng) -> Self {
        let mut au_clear = [Q27P61::ZERO; GDN_DIM];
        let mut a_u = [[Q27P61::ZERO; GDN_DIM]; 3];
        for (j, au_dst) in au_clear.iter_mut().enumerate() {
            *au_dst = Q27P61::rand(rng);
            a_u[0][j] = Q27P61::rand(rng);
            a_u[1][j] = Q27P61::rand(rng);
            a_u[2][j] = au_dst.sub(a_u[0][j]).sub(a_u[1][j]);
        }

        let mut bsk_clear = vec![Q27P61::ZERO; TM_N_SEC];
        let mut b_sk = [
            vec![Q27P61::ZERO; TM_N_SEC],
            vec![Q27P61::ZERO; TM_N_SEC],
            vec![Q27P61::ZERO; TM_N_SEC],
        ];
        for (m, bsk_dst) in bsk_clear.iter_mut().enumerate() {
            *bsk_dst = Q27P61::rand(rng);
            b_sk[0][m] = Q27P61::rand(rng);
            b_sk[1][m] = Q27P61::rand(rng);
            b_sk[2][m] = bsk_dst.sub(b_sk[0][m]).sub(b_sk[1][m]);
        }

        let len = GDN_DIM * TM_N_SEC;
        let mut c0 = vec![Q27P61::ZERO; len];
        let mut c1 = vec![Q27P61::ZERO; len];
        let mut c2 = vec![Q27P61::ZERO; len];
        for (j, &au_j) in au_clear.iter().enumerate() {
            let row = j * TM_N_SEC;
            for (m, &bsk_m) in bsk_clear.iter().enumerate() {
                let prod = au_j.mul(bsk_m);
                let s0 = Q27P61::rand(rng);
                let s1 = Q27P61::rand(rng);
                c0[row + m] = s0;
                c1[row + m] = s1;
                c2[row + m] = prod.sub(s0).sub(s1);
            }
        }
        Self { a_u, b_sk, c_outer: [c0, c1, c2] }
    }
}

/// Single-head 3-custodian `Type-Y` dual-share state `(⟨S^T⟩_q, ⟨s(Y, eta) * S^T⟩_q)` over
/// `O_M[X, Y]/(X^{128}+1, Y^{256}+1)` (`O_M = C_{127}^{(7)}`, `N_sec = 4,608`, `q = 2^27 * p61`).
/// Holds ONLY per-custodian secret shares (`s_slots_sh`, `t_u`, `t_su`); client key `s_conj_slots` is separate.
pub struct TmHssHeadState {
    pub s_slots_sh: [[[Q27P61; GDN_NY]; C127_DEG]; 3], // secret shares of s(Y, eta) across 3 custodians
    pub t_u: [Vec<Q27P61>; 3],                         // GDN_DIM * GDN_DIM (stores S^T[j, i])
    pub t_su: [Vec<Q27P61>; 3],                        // GDN_DIM * TM_N_SEC
}

impl TmHssHeadState {
    /// Draws the client secret and the custodians' shares of it, of `S_0^T` and of `s S_0^T` from `rng`.
    pub fn enroll(s_init_row_major: &[i64], rng: &mut TmRng) -> (TmClientKey, Self) {
        let (s_conj, st) = Self::enroll_tm(s_init_row_major, rng);
        (TmClientKey::new(Box::new(s_conj)), st)
    }

    /// Durable enrollment whose client-secret row cap persists across restarts under `dir`.
    pub fn enroll_durable(
        s_init_row_major: &[i64],
        dir: &std::path::Path,
        rng: &mut TmRng,
    ) -> std::io::Result<(TmClientKey, Self)> {
        let (s_conj, st) = Self::enroll_tm(s_init_row_major, rng);
        Ok((TmClientKey::new_durable(Box::new(s_conj), dir)?, st))
    }

    fn enroll_tm(
        s_init_row_major: &[i64],
        rng: &mut TmRng,
    ) -> ([[Q27P61; GDN_NY]; C127_DEG], Self) {
        assert_eq!(s_init_row_major.len(), GDN_DIM * GDN_DIM);
        let mut s_slots = [[Q27P61::ZERO; GDN_NY]; C127_DEG];
        for y in 0..GDN_NY {
            let mut per = [Q27P61::ZERO; C127_DEG];
            for w in &mut per {
                *w = Q27P61::from_signed(rng.next_ternary());
            }
            let sl = c127_period_to_slots(&per);
            for (slot_row, &sl_l) in s_slots.iter_mut().zip(&sl) {
                slot_row[y] = sl_l;
            }
        }
        Self::finish_enroll(s_init_row_major, &s_slots, rng)
    }

    #[cfg(test)]
    fn enroll_with_for_attack_test<R: Draw64>(
        s_init_row_major: &[i64],
        rng: &mut R,
    ) -> ([[Q27P61; GDN_NY]; C127_DEG], Self) {
        assert_eq!(s_init_row_major.len(), GDN_DIM * GDN_DIM);
        let mut s_slots = [[Q27P61::ZERO; GDN_NY]; C127_DEG];
        for y in 0..GDN_NY {
            let mut per = [Q27P61::ZERO; C127_DEG];
            for w in &mut per {
                let t = ((rng.next_u64() % 3) as i64) - 1;
                *w = Q27P61::from_signed(t);
            }
            let sl = c127_period_to_slots(&per);
            for (slot_row, &sl_l) in s_slots.iter_mut().zip(&sl) {
                slot_row[y] = sl_l;
            }
        }
        Self::finish_enroll(s_init_row_major, &s_slots, rng)
    }

    fn finish_enroll<R: Draw64>(
        s_init_row_major: &[i64],
        s_slots: &[[Q27P61; GDN_NY]; C127_DEG],
        rng: &mut R,
    ) -> ([[Q27P61; GDN_NY]; C127_DEG], Self) {
        let mut s_conj_slots = [[Q27P61::ZERO; GDN_NY]; C127_DEG];
        for (conj_row, slot_row) in s_conj_slots.iter_mut().zip(s_slots) {
            let conj = negacyclic_conj_q27p61(slot_row);
            conj_row.copy_from_slice(&conj);
        }

        let mut s_slots_sh = [[[Q27P61::ZERO; GDN_NY]; C127_DEG]; 3];
        for l in 0..C127_DEG {
            for y in 0..GDN_NY {
                let s0 = Q27P61::rand(rng);
                let s1 = Q27P61::rand(rng);
                s_slots_sh[0][l][y] = s0;
                s_slots_sh[1][l][y] = s1;
                s_slots_sh[2][l][y] = s_slots[l][y].sub(s0).sub(s1);
            }
        }

        let mut t_u = [
            vec![Q27P61::ZERO; GDN_DIM * GDN_DIM],
            vec![Q27P61::ZERO; GDN_DIM * GDN_DIM],
            vec![Q27P61::ZERO; GDN_DIM * GDN_DIM],
        ];
        let mut t_su = [
            vec![Q27P61::ZERO; GDN_DIM * TM_N_SEC],
            vec![Q27P61::ZERO; GDN_DIM * TM_N_SEC],
            vec![Q27P61::ZERO; GDN_DIM * TM_N_SEC],
        ];

        // Store S^T[j, i] = s_init_row_major[i * d + j] so row j contracts against k_t / q_t!
        for j in 0..GDN_DIM {
            let mut row_pad = vec![Q27P61::ZERO; GDN_NY];
            for i in 0..GDN_DIM {
                let val = Q27P61::from_signed(s_init_row_major[i * GDN_DIM + j]);
                row_pad[i] = val;
                let u0 = Q27P61::rand(rng);
                let u1 = Q27P61::rand(rng);
                t_u[0][j * GDN_DIM + i] = u0;
                t_u[1][j * GDN_DIM + i] = u1;
                t_u[2][j * GDN_DIM + i] = val.sub(u0).sub(u1);
            }
            for (l, slot_row) in s_slots.iter().enumerate() {
                let su_l = negacyclic_mul_q27p61(slot_row, &row_pad);
                let base = j * TM_N_SEC + l * GDN_NY;
                for (y, &su_ly) in su_l.iter().enumerate() {
                    let s0 = Q27P61::rand(rng);
                    let s1 = Q27P61::rand(rng);
                    t_su[0][base + y] = s0;
                    t_su[1][base + y] = s1;
                    t_su[2][base + y] = su_ly.sub(s0).sub(s1);
                }
            }
        }
        (s_conj_slots, Self { s_slots_sh, t_u, t_su })
    }

    /// Pure local custodian matrix-share contraction kernel (`t_u ⊛ b_l0 + t_su ⊛ a_weighted`).
    pub fn contract_custodian(&self, c: usize, ct: &TmSubringCt, out: &mut [Q27P61; GDN_DIM]) {
        let tu = &self.t_u[c];
        let tsu = &self.t_su[c];
        for (j, dst) in out.iter_mut().enumerate() {
            let c0 = dot_q27p61(&tu[j * GDN_DIM..(j + 1) * GDN_DIM], &ct.b_l0);
            let c1 = dot_q27p61(&tsu[j * TM_N_SEC..(j + 1) * TM_N_SEC], &ct.a_weighted);
            *dst = c0.add(c1);
        }
    }

    /// Executes 1 complete honest 3-custodian `TM-HSS` `Dark-GDN` step (`N_sec = 4,608` `C_{127}^{(7)}`):
    ///   1. Encrypted `⊛` contraction against `ct_k` + `dkop` `Po2 -> F_{p61}` rounding -> `[p_t]_{p61}`,
    ///   2. Secret-shared residual `[u_t]_{p61} = [v_t]_{p61} - [p_t]_{p61}` + zero-oracle Riesel-slice
    ///      lift `[u_t]_{p61} -> [u_t]_q`,
    ///   3. Zero-leakage rank-1 Beaver update of BOTH `⟨S_t^T⟩_q` and `⟨s(Y, eta) * S_t^T⟩_q`,
    ///   4. Encrypted `⊛` contraction against `ct_q` + `dkop` `Po2 -> F_{p61}` rounding -> `[y_t]_{p61}`.
    #[allow(clippy::too_many_arguments)]
    pub fn step_3custodian_full(
        &mut self,
        alpha: i64,
        beta: i64,
        k_plain: &[i64; GDN_DIM],
        ct_k: &TmSubringCt,
        v_sh_p61: &[[u64; GDN_DIM]; 3],
        ct_q: &TmSubringCt,
        cr_p: &[Dkop27Corr; GDN_DIM],
        cr_y: &[Dkop27Corr; GDN_DIM],
        lift_cr: &[RieselLiftCorr; GDN_DIM],
        beaver: &BeaverRank1Corr,
    ) -> Step3PartyOut {
        // 1. Contraction 1: p_t = S_{t-1}^T * k_t
        let mut w_p = [[Q27P61::ZERO; GDN_DIM]; 3];
        for (c, wp_c) in w_p.iter_mut().enumerate() {
            self.contract_custodian(c, ct_k, wp_c);
        }
        let mut p_sh = [[0u64; GDN_DIM]; 3];
        for j in 0..GDN_DIM {
            let sh = dkop27_round_to_p61([w_p[0][j], w_p[1][j], w_p[2][j]], &cr_p[j]);
            p_sh[0][j] = sh[0];
            p_sh[1][j] = sh[1];
            p_sh[2][j] = sh[2];
        }

        // 2. Residual u_t = v_t - p_t in F_{p61} + zero-oracle Riesel-slice lift to Z_q
        let mut u_sh_p61 = [[0u64; GDN_DIM]; 3];
        let mut u_sh_q = [[Q27P61::ZERO; GDN_DIM]; 3];
        for j in 0..GDN_DIM {
            for c in 0..3 {
                u_sh_p61[c][j] = sub_p61(v_sh_p61[c][j], p_sh[c][j]);
            }
            let lifted = riesel_lift_fp61_to_zq_3party(
                [u_sh_p61[0][j], u_sh_p61[1][j], u_sh_p61[2][j]],
                &lift_cr[j],
            );
            u_sh_q[0][j] = lifted[0];
            u_sh_q[1][j] = lifted[1];
            u_sh_q[2][j] = lifted[2];
        }

        // 3. Dual-share rank-1 update: S_t^T = alpha * S_{t-1}^T + u_t * (beta * k_t)^T
        let alpha_q = Q27P61::from_signed(alpha);
        let mut bk_pad = vec![Q27P61::ZERO; GDN_NY];
        for (dst_bk, &kp) in bk_pad.iter_mut().zip(k_plain) {
            *dst_bk = Q27P61::from_signed(beta * kp);
        }
        for (tu, u_c) in self.t_u.iter_mut().zip(&u_sh_q) {
            for (j, &u_j) in u_c.iter().enumerate() {
                let row = &mut tu[j * GDN_DIM..(j + 1) * GDN_DIM];
                for (r_i, &bk_i) in row.iter_mut().zip(&bk_pad[..GDN_DIM]) {
                    *r_i = r_i.mul(alpha_q).add(u_j.mul(bk_i));
                }
            }
        }

        // Each custodian c locally computes [sk]_{q,c} and its masked Beaver deltas (du_sh[c], dsk_sh[c]);
        // ONLY the masked Beaver deltas (du, dsk) are aggregated publicly across custodians!
        let mut du_sh = [[Q27P61::ZERO; GDN_DIM]; 3];
        let mut dsk_sh = [
            vec![Q27P61::ZERO; TM_N_SEC],
            vec![Q27P61::ZERO; TM_N_SEC],
            vec![Q27P61::ZERO; TM_N_SEC],
        ];
        for c in 0..3 {
            for j in 0..GDN_DIM {
                du_sh[c][j] = u_sh_q[c][j].sub(beaver.a_u[c][j]);
            }
            for (l, s_slot_cl) in self.s_slots_sh[c].iter().enumerate() {
                let prod = negacyclic_mul_q27p61(s_slot_cl, &bk_pad);
                let base = l * GDN_NY;
                for y in 0..GDN_NY {
                    dsk_sh[c][base + y] = prod[y].sub(beaver.b_sk[c][base + y]);
                }
            }
        }

        let mut du = [Q27P61::ZERO; GDN_DIM];
        for (j, du_j) in du.iter_mut().enumerate() {
            *du_j = du_sh[0][j].add(du_sh[1][j]).add(du_sh[2][j]);
        }
        let mut dsk = vec![Q27P61::ZERO; TM_N_SEC];
        for (m, dsk_m) in dsk.iter_mut().enumerate() {
            *dsk_m = dsk_sh[0][m].add(dsk_sh[1][m]).add(dsk_sh[2][m]);
        }

        for c in 0..3 {
            let tsu = &mut self.t_su[c];
            let b_sk_c = &beaver.b_sk[c];
            let c_out_c = &beaver.c_outer[c];
            for j in 0..GDN_DIM {
                let du_j = du[j];
                let au_j = beaver.a_u[c][j];
                let row = &mut tsu[j * TM_N_SEC..(j + 1) * TM_N_SEC];
                let c_row = &c_out_c[j * TM_N_SEC..(j + 1) * TM_N_SEC];
                for m in 0..TM_N_SEC {
                    let term_pub = if c == 0 { du_j.mul(dsk[m]) } else { Q27P61::ZERO };
                    let delta_su = term_pub
                        .add(du_j.mul(b_sk_c[m]))
                        .add(au_j.mul(dsk[m]))
                        .add(c_row[m]);
                    row[m] = row[m].mul(alpha_q).add(delta_su);
                }
            }
        }

        // 4. Contraction 2: y_t = S_t^T * q_t
        let mut w_y = [[Q27P61::ZERO; GDN_DIM]; 3];
        for (c, wy_c) in w_y.iter_mut().enumerate() {
            self.contract_custodian(c, ct_q, wy_c);
        }
        let mut y_sh = [[0u64; GDN_DIM]; 3];
        for j in 0..GDN_DIM {
            let sh = dkop27_round_to_p61([w_y[0][j], w_y[1][j], w_y[2][j]], &cr_y[j]);
            y_sh[0][j] = sh[0];
            y_sh[1][j] = sh[1];
            y_sh[2][j] = sh[2];
        }

        (p_sh, u_sh_p61, y_sh)
    }
}

/// 1D Reversed-Column `M1` (`N = 32,768` negacyclic ring over `q = 2^27 * p61`:
/// 2 NTT primes for `mod 2^27` + 1 native `p61` NTT) executing the EXACT same dual-share
/// `Dark-GDN` step as `TmHssHeadState` for apples-to-apples comparison.
pub struct M1Ring3PrimeEngine {
    pub ntt_p0: NegacyclicNtt,
    pub ntt_p1: NegacyclicNtt,
    pub ntt_p61: NegacyclicNtt,
    pub crt_inv01: u64,
}

impl M1Ring3PrimeEngine {
    pub const PRIMES: [u64; 2] = [
        1_152_921_504_606_584_833, // 2^60 - 2^18 + 1 (== 1 mod 65536)
        1_152_921_504_598_720_513, // 2^60 - 129 * 2^16 + 1 (== 1 mod 65536)
    ];

    pub fn new_32768() -> Self {
        let p0 = Self::PRIMES[0];
        let p1 = Self::PRIMES[1];
        let crt_inv01 = mod_pow_u64(p0 % p1, p1 - 2, p1);
        Self {
            ntt_p0: NegacyclicNtt::new(32768, p0),
            ntt_p1: NegacyclicNtt::new(32768, p1),
            ntt_p61: NegacyclicNtt::new(32768, P61),
            crt_inv01,
        }
    }

    /// Exact negacyclic product in `Z_{2^27 * p61}[X] / (X^{32768} + 1)`.
    /// Centered `mod 2^27` lifts inputs to `(-2^26, 2^26]`, so max convolution magnitude
    /// `<= 32768 * 2^52 = 2^67 << p0 * p1 ~ 2^120`!
    pub fn poly_mul_32768_q27p61(&self, a: &[Q27P61], b: &[Q27P61], out: &mut [Q27P61]) {
        let n = 32768;
        let p0 = Self::PRIMES[0];
        let p1 = Self::PRIMES[1];
        let mut a0 = vec![0u64; n];
        let mut b0 = vec![0u64; n];
        let mut a1 = vec![0u64; n];
        let mut b1 = vec![0u64; n];
        let mut ap = vec![0u64; n];
        let mut bp = vec![0u64; n];

        for i in 0..n {
            let sa = if a[i].0 >= HALF27 { (a[i].0 as i64) - (DELTA27 as i64) } else { a[i].0 as i64 };
            let sb = if b[i].0 >= HALF27 { (b[i].0 as i64) - (DELTA27 as i64) } else { b[i].0 as i64 };
            a0[i] = sa.rem_euclid(p0 as i64) as u64;
            b0[i] = sb.rem_euclid(p0 as i64) as u64;
            a1[i] = sa.rem_euclid(p1 as i64) as u64;
            b1[i] = sb.rem_euclid(p1 as i64) as u64;
            ap[i] = a[i].1;
            bp[i] = b[i].1;
        }

        let mut r0 = vec![0u64; n];
        let mut r1 = vec![0u64; n];
        let mut rp = vec![0u64; n];
        self.ntt_p0.poly_mul(&a0, &b0, &mut r0);
        self.ntt_p1.poly_mul(&a1, &b1, &mut r1);
        self.ntt_p61.poly_mul(&ap, &bp, &mut rp);

        let half_p1 = p1 / 2;
        let p0_mod27 = p0 & MASK27;
        for i in 0..n {
            let u0 = r0[i];
            let u1 = r1[i];
            let u0_p1 = u0 % p1;
            let diff = if u1 >= u0_p1 { u1 - u0_p1 } else { u1 + p1 - u0_p1 };
            let v1 = (((diff as u128) * (self.crt_inv01 as u128)) % (p1 as u128)) as u64;
            let d27 = if v1 <= half_p1 {
                (u0 & MASK27).wrapping_add((v1 & MASK27).wrapping_mul(p0_mod27)) & MASK27
            } else {
                let neg_v1 = (p1 - v1) & MASK27;
                (u0 & MASK27).wrapping_sub(neg_v1.wrapping_mul(p0_mod27)) & MASK27
            };
            out[i] = Q27P61(d27, rp[i]);
        }
    }
}

/// Preprocessed negacyclic ring Beaver correlation `[C]_q = [A * B]_q` in `Z_q[X]/(X^{32768}+1)`
/// for zero-leakage 3-custodian `M1` dual-share rank-1 state updates.
pub struct M1BeaverRingCorr {
    pub a_sh: [Vec<Q27P61>; 3],
    pub b_sh: [Vec<Q27P61>; 3],
    pub c_sh: [Vec<Q27P61>; 3],
}

impl M1BeaverRingCorr {
    pub fn sample(engine: &M1Ring3PrimeEngine, rng: &mut TmRng) -> Self {
        let n = 32768;
        let a_clear: Vec<Q27P61> = (0..n).map(|_| Q27P61::rand(rng)).collect();
        let b_clear: Vec<Q27P61> = (0..n).map(|_| Q27P61::rand(rng)).collect();
        let mut c_clear = vec![Q27P61::ZERO; n];
        engine.poly_mul_32768_q27p61(&a_clear, &b_clear, &mut c_clear);

        let share_poly = |poly: &[Q27P61], rng: &mut TmRng| -> [Vec<Q27P61>; 3] {
            let mut s0 = Vec::with_capacity(n);
            let mut s1 = Vec::with_capacity(n);
            let mut s2 = Vec::with_capacity(n);
            for &v in poly {
                let r0 = Q27P61::rand(rng);
                let r1 = Q27P61::rand(rng);
                s0.push(r0);
                s1.push(r1);
                s2.push(v.sub(r0).sub(r1));
            }
            [s0, s1, s2]
        };
        let a_sh = share_poly(&a_clear, rng);
        let b_sh = share_poly(&b_clear, rng);
        let c_sh = share_poly(&c_clear, rng);
        Self { a_sh, b_sh, c_sh }
    }
}

pub fn m1_encrypt_query_poly(
    engine: &M1Ring3PrimeEngine,
    s_poly: &[Q27P61],
    vec_in: &[i64; GDN_DIM],
    rng: &mut TmRng,
) -> (Vec<Q27P61>, Vec<Q27P61>) {
    let n = 32768;
    let d = GDN_DIM;
    // Encode Q_row(X) = sum_i vec[i] * X^{(d - 1 - i) * d} so coeff at (d^2 - j) == (S^T * vec)[j]!
    let mut a = vec![Q27P61::ZERO; n];
    let mut msg = vec![Q27P61::ZERO; n];
    for c in &mut a {
        *c = Q27P61::rand(rng);
    }
    for i in 0..d {
        msg[(d - 1 - i) * d] = Q27P61::from_signed(
            vec_in[i]
                .checked_mul(DELTA27 as i64)
                .expect("query coordinate exceeds i64 Q27 range"),
        );
    }
    let mut sa = vec![Q27P61::ZERO; n];
    engine.poly_mul_32768_q27p61(s_poly, &a, &mut sa);
    let mut b = vec![Q27P61::ZERO; n];
    for idx in 0..n {
        let err = ((rng.next_u64() % 3) as i64) - 1;
        b[idx] = msg[idx].add(Q27P61::from_signed(err)).sub(sa[idx]);
    }
    (b, a)
}

/// 3-custodian `M1` (`N = 32,768`) state holding ONLY per-custodian secret shares (`s_poly_sh`, `t_u`, `t_su`).
pub struct M1DualShareHead {
    pub s_poly_sh: [Vec<Q27P61>; 3],
    pub t_u: [Vec<Q27P61>; 3],
    pub t_su: [Vec<Q27P61>; 3],
}

impl M1DualShareHead {
    pub fn enroll(
        engine: &M1Ring3PrimeEngine,
        s_init_row_major: &[i64],
        rng: &mut TmRng,
    ) -> (Vec<Q27P61>, Self) {
        let n = 32768;
        let d = GDN_DIM;
        let mut s_poly = vec![Q27P61::ZERO; n];
        let mut s_poly_sh = [vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n]];
        for (idx, coeff) in s_poly.iter_mut().enumerate() {
            let t = ((rng.next_u64() % 3) as i64) - 1;
            *coeff = Q27P61::from_signed(t);
            let s0 = Q27P61::rand(rng);
            let s1 = Q27P61::rand(rng);
            s_poly_sh[0][idx] = s0;
            s_poly_sh[1][idx] = s1;
            s_poly_sh[2][idx] = coeff.sub(s0).sub(s1);
        }
        // Reversed-column encoding of S: coeff at (i + 1) * d - j holds S[i, j]
        let mut u_clear = vec![Q27P61::ZERO; n];
        for i in 0..d {
            for j in 0..d {
                u_clear[(i + 1) * d - j] = Q27P61::from_signed(s_init_row_major[i * d + j]);
            }
        }
        let mut su_clear = vec![Q27P61::ZERO; n];
        engine.poly_mul_32768_q27p61(&s_poly, &u_clear, &mut su_clear);

        let mut t_u = [vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n]];
        let mut t_su = [vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n]];
        for idx in 0..n {
            let u0 = Q27P61::rand(rng);
            let u1 = Q27P61::rand(rng);
            t_u[0][idx] = u0;
            t_u[1][idx] = u1;
            t_u[2][idx] = u_clear[idx].sub(u0).sub(u1);

            let s0 = Q27P61::rand(rng);
            let s1 = Q27P61::rand(rng);
            t_su[0][idx] = s0;
            t_su[1][idx] = s1;
            t_su[2][idx] = su_clear[idx].sub(s0).sub(s1);
        }
        (s_poly, Self { s_poly_sh, t_u, t_su })
    }

    /// Executes the exact apples-to-apples zero-oracle dual-share 3-custodian `Dark-GDN` step in `M1` (`N = 32,768`).
    #[allow(clippy::too_many_arguments)]
    pub fn step_3custodian_full(
        &mut self,
        engine: &M1Ring3PrimeEngine,
        alpha: i64,
        beta: i64,
        k_plain: &[i64; GDN_DIM],
        ct_k: &(Vec<Q27P61>, Vec<Q27P61>),
        v_sh_p61: &[[u64; GDN_DIM]; 3],
        ct_q: &(Vec<Q27P61>, Vec<Q27P61>),
        cr_p: &[Dkop27Corr; GDN_DIM],
        cr_y: &[Dkop27Corr; GDN_DIM],
        lift_cr: &[RieselLiftCorr; GDN_DIM],
        beaver: &M1BeaverRingCorr,
    ) -> Step3PartyOut {
        let n = 32768;
        let d = GDN_DIM;
        let mut buf0 = vec![Q27P61::ZERO; n];
        let mut buf1 = vec![Q27P61::ZERO; n];

        // 1. Contraction 1: p_t = S_{t-1}^T * k_t from coeff (d^2 - j)
        let mut w_p = [[Q27P61::ZERO; GDN_DIM]; 3];
        for (c, wp_c) in w_p.iter_mut().enumerate() {
            engine.poly_mul_32768_q27p61(&self.t_u[c], &ct_k.0, &mut buf0);
            engine.poly_mul_32768_q27p61(&self.t_su[c], &ct_k.1, &mut buf1);
            for (j, wp_cj) in wp_c.iter_mut().enumerate() {
                let pos = d * d - j;
                *wp_cj = buf0[pos].add(buf1[pos]);
            }
        }
        let mut p_sh = [[0u64; GDN_DIM]; 3];
        for j in 0..d {
            let sh = dkop27_round_to_p61([w_p[0][j], w_p[1][j], w_p[2][j]], &cr_p[j]);
            p_sh[0][j] = sh[0];
            p_sh[1][j] = sh[1];
            p_sh[2][j] = sh[2];
        }

        // 2. Residual u_t = v_t - p_t + zero-oracle Riesel-slice lift to Z_q
        let mut u_sh_p61 = [[0u64; GDN_DIM]; 3];
        let mut u_sh_q = [[Q27P61::ZERO; GDN_DIM]; 3];
        for j in 0..d {
            for c in 0..3 {
                u_sh_p61[c][j] = sub_p61(v_sh_p61[c][j], p_sh[c][j]);
            }
            let lifted = riesel_lift_fp61_to_zq_3party(
                [u_sh_p61[0][j], u_sh_p61[1][j], u_sh_p61[2][j]],
                &lift_cr[j],
            );
            u_sh_q[0][j] = lifted[0];
            u_sh_q[1][j] = lifted[1];
            u_sh_q[2][j] = lifted[2];
        }

        // 3. Zero-oracle Beaver dual-share rank-1 update:
        //    P_{beta * k}(X) = sum_i (beta * k_i) X^{i * d + 1}, P_u(X) = sum_j u_j X^{d - 1 - j}
        //    Each custodian c computes [s * P_{beta*k}]_{q,c} locally and opens ONLY Beaver-masked deltas!
        let alpha_q = Q27P61::from_signed(alpha);
        let mut pk_poly = vec![Q27P61::ZERO; n];
        for (i, &kp) in k_plain.iter().enumerate() {
            pk_poly[i * d + 1] = Q27P61::from_signed(beta * kp);
        }

        let mut pu_sh = [vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n]];
        let mut d_sk_sh = [vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n]];
        let mut d_pu_sh = [vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n], vec![Q27P61::ZERO; n]];
        for c in 0..3 {
            let pu_c = &mut pu_sh[c];
            for (j, &u_cj) in u_sh_q[c].iter().enumerate() {
                pu_c[d - 1 - j] = u_cj;
            }
            engine.poly_mul_32768_q27p61(&self.s_poly_sh[c], &pk_poly, &mut buf0);
            for idx in 0..n {
                d_sk_sh[c][idx] = buf0[idx].sub(beaver.a_sh[c][idx]);
                d_pu_sh[c][idx] = pu_c[idx].sub(beaver.b_sh[c][idx]);
            }
        }
        let mut d_sk = vec![Q27P61::ZERO; n];
        let mut d_pu = vec![Q27P61::ZERO; n];
        for idx in 0..n {
            d_sk[idx] = d_sk_sh[0][idx].add(d_sk_sh[1][idx]).add(d_sk_sh[2][idx]);
            d_pu[idx] = d_pu_sh[0][idx].add(d_pu_sh[1][idx]).add(d_pu_sh[2][idx]);
        }

        let mut lhs_a = vec![Q27P61::ZERO; n];
        let mut t2 = vec![Q27P61::ZERO; n];
        for (c, pu_c) in pu_sh.iter().enumerate() {
            engine.poly_mul_32768_q27p61(&pk_poly, pu_c, &mut buf0);
            if c == 0 {
                for idx in 0..n {
                    lhs_a[idx] = beaver.a_sh[0][idx].add(d_sk[idx]);
                }
                engine.poly_mul_32768_q27p61(&lhs_a, &d_pu, &mut buf1);
            } else {
                engine.poly_mul_32768_q27p61(&beaver.a_sh[c], &d_pu, &mut buf1);
            }
            engine.poly_mul_32768_q27p61(&d_sk, &beaver.b_sh[c], &mut t2);
            for idx in 0..n {
                self.t_u[c][idx] = self.t_u[c][idx].mul(alpha_q).add(buf0[idx]);
                let delta_su = buf1[idx].add(t2[idx]).add(beaver.c_sh[c][idx]);
                self.t_su[c][idx] = self.t_su[c][idx].mul(alpha_q).add(delta_su);
            }
        }

        // 4. Contraction 2: y_t = S_t^T * q_t
        let mut w_y = [[Q27P61::ZERO; GDN_DIM]; 3];
        for (c, wy_c) in w_y.iter_mut().enumerate() {
            engine.poly_mul_32768_q27p61(&self.t_u[c], &ct_q.0, &mut buf0);
            engine.poly_mul_32768_q27p61(&self.t_su[c], &ct_q.1, &mut buf1);
            for (j, wy_cj) in wy_c.iter_mut().enumerate() {
                let pos = d * d - j;
                *wy_cj = buf0[pos].add(buf1[pos]);
            }
        }
        let mut y_sh = [[0u64; GDN_DIM]; 3];
        for j in 0..d {
            let sh = dkop27_round_to_p61([w_y[0][j], w_y[1][j], w_y[2][j]], &cr_y[j]);
            y_sh[0][j] = sh[0];
            y_sh[1][j] = sh[1];
            y_sh[2][j] = sh[2];
        }

        (p_sh, u_sh_p61, y_sh)
    }
}

// ============================================================================
// Reverse-Time Adjoint Projected-State Epoch Verifier + Bound B61Ext5 Sumcheck
// ============================================================================

/// Full trace of one `T = 64` continual epoch for a single `128x128` head over `GF(p61)`,
/// including BOTH `p_t = S_{t-1}^T k_t`, `u_t = v_t - p_t`, and `y_t = S_t^T q_t`.
#[derive(Clone)]
pub struct HeadEpochTrace {
    pub s_init: Vec<u64>,               // 128 x 128
    pub s_final: Vec<u64>,              // 128 x 128
    pub alphas: [u64; GDN_EPOCH_STEPS], // T
    pub betas: [u64; GDN_EPOCH_STEPS],  // T
    pub k_vecs: Vec<u64>,               // T * 128
    pub v_vecs: Vec<u64>,               // T * 128
    pub p_vecs: Vec<u64>,               // T * 128 (p_t = S_{t-1}^T * k_t mod p61)
    pub u_vecs: Vec<u64>,               // T * 128 (u_t = v_t - p_t mod p61)
    pub q_vecs: Vec<u64>,               // T * 128
    pub y_vecs: Vec<u64>,               // T * 128 (y_t = S_t^T * q_t mod p61)
}

impl HeadEpochTrace {
    pub fn generate(rng: &mut SplitMix64) -> Self {
        let mut s_init = vec![0u64; GDN_DIM * GDN_DIM];
        for v in &mut s_init {
            *v = rng.next_p61();
        }
        let mut s_cur = s_init.clone();
        let mut alphas = [0u64; GDN_EPOCH_STEPS];
        let mut betas = [0u64; GDN_EPOCH_STEPS];
        let mut k_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];
        let mut v_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];
        let mut p_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];
        let mut u_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];
        let mut q_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];
        let mut y_vecs = vec![0u64; GDN_EPOCH_STEPS * GDN_DIM];

        for t in 0..GDN_EPOCH_STEPS {
            alphas[t] = rng.next_p61();
            betas[t] = rng.next_p61();
            let base = t * GDN_DIM;
            for i in 0..GDN_DIM {
                k_vecs[base + i] = rng.next_p61();
                v_vecs[base + i] = rng.next_p61();
                q_vecs[base + i] = rng.next_p61();
            }
            for i in 0..GDN_DIM {
                let ki = k_vecs[base + i];
                let row = &s_cur[i * GDN_DIM..(i + 1) * GDN_DIM];
                for j in 0..GDN_DIM {
                    p_vecs[base + j] = add_p61(p_vecs[base + j], mul_p61(row[j], ki));
                }
            }
            for j in 0..GDN_DIM {
                u_vecs[base + j] = sub_p61(v_vecs[base + j], p_vecs[base + j]);
            }
            for i in 0..GDN_DIM {
                let bki = mul_p61(betas[t], k_vecs[base + i]);
                let qi = q_vecs[base + i];
                for j in 0..GDN_DIM {
                    let s_ij = add_p61(
                        mul_p61(alphas[t], s_cur[i * GDN_DIM + j]),
                        mul_p61(bki, u_vecs[base + j]),
                    );
                    s_cur[i * GDN_DIM + j] = s_ij;
                    y_vecs[base + j] = add_p61(y_vecs[base + j], mul_p61(s_ij, qi));
                }
            }
        }
        Self {
            s_init,
            s_final: s_cur,
            alphas,
            betas,
            k_vecs,
            v_vecs,
            p_vecs,
            u_vecs,
            q_vecs,
            y_vecs,
        }
    }
}

/// Computes the per-step rank-1 adjoint inner-product pairs `(f_t, g_t) in (B61Ext5)^2`
/// (`f_t = beta_t * <k_t, a_t>`, `g_t = <u_t, w>`) and checks:
///   1. Step residual `u_t == v_t - p_t (mod p61)`,
///   2. Forward terminal scan `z_T == S_final^T * v_R`,
///   3. Reverse-time rank-1 adjoint identity checking BOTH `p_t = S_{t-1}^T k_t` (weighted by `mus[t]`)
///      AND `y_t = S_t^T q_t` (weighted by `gammas[t]`):
///      `sum_t (gammas[t] * <y_t, w> + mus[t] * <p_t, w>) == a_0^T (S_init * w) + sum_t f_t * g_t`.
pub fn verify_head_epoch_reverse_adjoint(
    tr: &HeadEpochTrace,
    v_r: &[B61Ext5; GDN_DIM],
    w: &[B61Ext5; GDN_DIM],
    gammas: &[B61Ext5; GDN_EPOCH_STEPS],
    mus: &[B61Ext5; GDN_EPOCH_STEPS],
) -> Option<(Vec<B61Ext5>, Vec<B61Ext5>, B61Ext5)> {
    // 0. Check u_t == v_t - p_t
    for idx in 0..(GDN_EPOCH_STEPS * GDN_DIM) {
        if tr.u_vecs[idx] != sub_p61(tr.v_vecs[idx], tr.p_vecs[idx]) {
            return None;
        }
    }

    // 1. Forward O(T*d) terminal boundary projection z_T == S_final^T * v_R
    let mut z = [B61Ext5::ZERO; GDN_DIM];
    for (i, &vr_i) in v_r.iter().enumerate() {
        let row = &tr.s_init[i * GDN_DIM..(i + 1) * GDN_DIM];
        for (zj, &s_ij) in z.iter_mut().zip(row) {
            *zj = zj.add(vr_i.scale_base(s_ij));
        }
    }
    for t in 0..GDN_EPOCH_STEPS {
        let base = t * GDN_DIM;
        let mut kr = B61Ext5::ZERO;
        for (i, &vr_i) in v_r.iter().enumerate() {
            kr = kr.add(vr_i.scale_base(tr.k_vecs[base + i]));
        }
        let b_kr = kr.scale_base(tr.betas[t]);
        for (j, zj) in z.iter_mut().enumerate() {
            *zj = zj.scale_base(tr.alphas[t]).add(b_kr.scale_base(tr.u_vecs[base + j]));
        }
    }
    let mut s_fin_vr = [B61Ext5::ZERO; GDN_DIM];
    for (i, &vr_i) in v_r.iter().enumerate() {
        let row = &tr.s_final[i * GDN_DIM..(i + 1) * GDN_DIM];
        for (dst, &s_ij) in s_fin_vr.iter_mut().zip(row) {
            *dst = dst.add(vr_i.scale_base(s_ij));
        }
    }
    if z != s_fin_vr {
        return None;
    }

    // 2. Reverse-time O(T*d) rank-1 adjoint scan for BOTH p_t and y_t
    let mut lhs = B61Ext5::ZERO;
    for t in 0..GDN_EPOCH_STEPS {
        let base = t * GDN_DIM;
        let mut yw = B61Ext5::ZERO;
        let mut pw = B61Ext5::ZERO;
        for (j, &w_j) in w.iter().enumerate() {
            yw = yw.add(w_j.scale_base(tr.y_vecs[base + j]));
            pw = pw.add(w_j.scale_base(tr.p_vecs[base + j]));
        }
        lhs = lhs.add(gammas[t].mul(yw)).add(mus[t].mul(pw));
    }

    let mut a_vec = [B61Ext5::ZERO; GDN_DIM];
    let last_base = (GDN_EPOCH_STEPS - 1) * GDN_DIM;
    for (i, dst_a) in a_vec.iter_mut().enumerate() {
        *dst_a = gammas[GDN_EPOCH_STEPS - 1].scale_base(tr.q_vecs[last_base + i]);
    }

    let mut f_factors = vec![B61Ext5::ZERO; GDN_EPOCH_STEPS];
    let mut g_factors = vec![B61Ext5::ZERO; GDN_EPOCH_STEPS];
    let mut rhs_rank1 = B61Ext5::ZERO;

    for t in (0..GDN_EPOCH_STEPS).rev() {
        let base = t * GDN_DIM;
        let mut ka = B61Ext5::ZERO;
        let mut uw = B61Ext5::ZERO;
        for i in 0..GDN_DIM {
            ka = ka.add(a_vec[i].scale_base(tr.k_vecs[base + i]));
            uw = uw.add(w[i].scale_base(tr.u_vecs[base + i]));
        }
        let ft = ka.scale_base(tr.betas[t]);
        f_factors[t] = ft;
        g_factors[t] = uw;
        rhs_rank1 = rhs_rank1.add(ft.mul(uw));

        let mut a_prev = [B61Ext5::ZERO; GDN_DIM];
        for (i, dst_prev) in a_prev.iter_mut().enumerate() {
            let mut m_prev = mus[t].scale_base(tr.k_vecs[base + i]);
            if t > 0 {
                m_prev = m_prev.add(gammas[t - 1].scale_base(tr.q_vecs[(t - 1) * GDN_DIM + i]));
            }
            *dst_prev = m_prev.add(a_vec[i].scale_base(tr.alphas[t]));
        }
        a_vec = a_prev;
    }

    let mut s0_term = B61Ext5::ZERO;
    for (i, &a_i) in a_vec.iter().enumerate() {
        let mut s0_w_i = B61Ext5::ZERO;
        let row = &tr.s_init[i * GDN_DIM..(i + 1) * GDN_DIM];
        for (&w_j, &r_j) in w.iter().zip(row) {
            s0_w_i = s0_w_i.add(w_j.scale_base(r_j));
        }
        s0_term = s0_term.add(a_i.mul(s0_w_i));
    }

    let expected_rank1 = lhs.sub(s0_term);
    if expected_rank1 != rhs_rank1 {
        return None;
    }
    Some((f_factors, g_factors, expected_rank1))
}

/// Streaming Multilinear Sumcheck over `B61Ext5`.
#[derive(Clone)]
pub struct SumcheckProofExt5 {
    pub claimed_sum: B61Ext5,
    pub round_evals: Vec<[B61Ext5; 3]>,
    pub final_f: B61Ext5,
    pub final_g: B61Ext5,
}

pub fn prove_sumcheck_ext5(
    f_in: &[B61Ext5],
    g_in: &[B61Ext5],
    challenges: &[B61Ext5],
) -> SumcheckProofExt5 {
    let n = f_in.len();
    assert!(n.is_power_of_two() && g_in.len() == n);
    let rounds = n.trailing_zeros() as usize;
    assert_eq!(challenges.len(), rounds);

    let mut f_ext = f_in.to_vec();
    let mut g_ext = g_in.to_vec();
    let mut round_evals = Vec::with_capacity(rounds);
    let mut cur_len = n;

    for &ch in challenges {
        let half = cur_len / 2;
        let mut p0 = B61Ext5::ZERO;
        let mut p1 = B61Ext5::ZERO;
        let mut p2 = B61Ext5::ZERO;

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

    let claimed_sum = round_evals[0][0].add(round_evals[0][1]);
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
    const INV2_P61: u64 = P61.div_ceil(2);
    let p0 = evals[0];
    let p1 = evals[1];
    let p2 = evals[2];
    let c1 = p1.sub(p0);
    let two_p1 = p1.add(p1);
    let c2 = p2.sub(two_p1).add(p0).scale_base(INV2_P61);
    let r_minus_1 = r.sub(B61Ext5::ONE);
    p0.add(c1.mul(r)).add(c2.mul(r).mul(r_minus_1))
}

/// Verifies round consistency AND checks terminal `final_f, final_g` against multilinear evaluation
/// of committed witness tables `(f_table, g_table)` at `challenges`.
pub fn verify_sumcheck_ext5(
    proof: &SumcheckProofExt5,
    expected_sum: B61Ext5,
    challenges: &[B61Ext5],
    oracle_final: Option<(B61Ext5, B61Ext5)>,
) -> bool {
    if proof.claimed_sum != expected_sum || proof.round_evals.len() != challenges.len() {
        return false;
    }
    let mut expected = proof.claimed_sum;
    for (evals, &r) in proof.round_evals.iter().zip(challenges.iter()) {
        if evals[0].add(evals[1]) != expected {
            return false;
        }
        expected = eval_quad_ext5(evals, r);
    }
    if let Some((want_f, want_g)) = oracle_final {
        if proof.final_f != want_f || proof.final_g != want_g {
            return false;
        }
    }
    expected == proof.final_f.mul(proof.final_g)
}

/// Multilinear extension evaluation at `challenges` for PCS/oracle opening check.
pub fn eval_mle_ext5(table: &[B61Ext5], challenges: &[B61Ext5]) -> B61Ext5 {
    let mut cur = table.to_vec();
    for &ch in challenges {
        let half = cur.len() / 2;
        for i in 0..half {
            let diff = cur[2 * i + 1].sub(cur[2 * i]);
            cur[i] = cur[2 * i].add(diff.mul(ch));
        }
        cur.truncate(half);
    }
    cur[0]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn riesel_series_reducer_exact_domain_and_debug_no_underflow() {
        let p = P61 as u128;
        let exact_max = 2 * p * p + ((1u128 << 54) - 1) * p - 1;
        let cases = [
            0u128,
            1,
            p - 1,
            p,
            p + 1,
            p * p - 1,
            2 * p * p - p - 2,
            exact_max - 1,
        ];
        for &x in &cases {
            let got = reduce_p61_lt_2p61sq(x);
            assert!(got < P61);
            assert_eq!(got as u128, x % p, "mismatch at x = {x}");
        }

        // Specifically hit large `s = u + c1` where the 5-term series rounds `q_sub` UP
        // (`127 * q_sub == s`, so `s < 128 * q_sub` while `128 * q_sub == s + q_sub`),
        // verifying zero debug-mode subtraction underflow in `(s + q_sub) - (q_sub << 7)`.
        let u_hi = (1u128 << 62) + (1u128 << 61);
        for delta in 0..256u128 {
            let u = u_hi - delta;
            for c1 in [0u128, 1, 63, 126, 127] {
                for c0 in [0u128, 1, (1u128 << 54) - 1] {
                    let x = (u << 61) | (c1 << 54) | c0;
                    if x < exact_max {
                        let got = reduce_p61_lt_2p61sq(x);
                        assert_eq!(got as u128, x % p);
                    }
                    assert_eq!(reduce_p61_u128(x) as u128, x % p);
                }
            }
        }
        assert_eq!(reduce_p61_u128(u128::MAX) as u128, u128::MAX % p);
    }

    #[test]
    fn c127_mul_period_y_sparse_skip_never_overflows_acc_p() {
        let tbl = C127PeriodTable::new();
        let ny = 8usize;
        let max_elem = Q27P61(MASK27, P61 - 1);
        let s_yw = vec![[max_elem; C127_DEG]; ny];
        // Alternate nonzero and all-zero `yu` rows so odd `yu` hits `!any_u`!
        let mut u_yw = vec![[Q27P61::ZERO; C127_DEG]; ny];
        for yu in (0..ny).step_by(2) {
            u_yw[yu] = [max_elem; C127_DEG];
        }
        let got = c127_mul_period_y(&tbl, &s_yw, &u_yw);
        // Compare against linearity over single-active-row calls:
        let mut want = vec![[Q27P61::ZERO; C127_DEG]; ny];
        for yu in (0..ny).step_by(2) {
            let mut single = vec![[Q27P61::ZERO; C127_DEG]; ny];
            single[yu] = u_yw[yu];
            let part = c127_mul_period_y(&tbl, &s_yw, &single);
            for y in 0..ny {
                for w in 0..C127_DEG {
                    want[y][w] = want[y][w].add(part[y][w]);
                }
            }
        }
        assert_eq!(got, want);
    }

    // ---- TM-HSS client randomness: SplitMix64 key recovery and the per-secret row cap ----

    const SM_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

    fn sm_mix(mut z: u64) -> u64 {
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn inv_odd_u64(a: u64) -> u64 {
        let mut x = a; // a * a = 1 mod 8 for odd a; each Newton step doubles the correct bits
        for _ in 0..6 {
            x = x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x)));
        }
        x
    }

    fn unxorshift(y: u64, k: u32) -> u64 {
        let mut x = y;
        for _ in 0..64 / k + 1 {
            x = y ^ (x >> k);
        }
        x
    }

    /// The SplitMix64 state whose output is `out` (the output mix is a bijection).
    fn sm_unmix(out: u64) -> u64 {
        let mut z = unxorshift(out, 31);
        z = unxorshift(z.wrapping_mul(inv_odd_u64(0x94d0_49bb_1331_11eb)), 27);
        unxorshift(z.wrapping_mul(inv_odd_u64(0xbf58_476d_1ce4_e5b9)), 30)
    }

    fn pow_p61(mut b: u64, mut e: u64) -> u64 {
        let mut r = 1u64;
        while e > 0 {
            if e & 1 == 1 {
                r = mul_p61(r, b);
            }
            b = mul_p61(b, b);
            e >>= 1;
        }
        r
    }

    /// `x` with `M x = rhs` over `F_{p61}`, `M[l][w] = omega_{(l + w) mod 18}` (the `p61` side of `c127_period_to_slots`).
    fn period_from_slots_p61(rhs: &[u64; C127_DEG]) -> [u64; C127_DEG] {
        let mut m: Vec<Vec<u64>> = (0..C127_DEG)
            .map(|l| {
                let mut row: Vec<u64> = (0..C127_DEG).map(|w| C127_OMEGA_P61[(l + w) % C127_DEG] % P61).collect();
                row.push(rhs[l]);
                row
            })
            .collect();
        for c in 0..C127_DEG {
            let piv = (c..C127_DEG).find(|&r| m[r][c] != 0).expect("period map is invertible mod p61");
            m.swap(c, piv);
            let inv = pow_p61(m[c][c], P61 - 2);
            for v in m[c].iter_mut() {
                *v = mul_p61(*v, inv);
            }
            for r in 0..C127_DEG {
                if r != c && m[r][c] != 0 {
                    let f = m[r][c];
                    for k in 0..=C127_DEG {
                        let t = mul_p61(f, m[c][k]);
                        m[r][k] = sub_p61(m[r][k], t);
                    }
                }
            }
        }
        std::array::from_fn(|l| m[l][C127_DEG])
    }

    /// Key recovery from one TM-HSS ciphertext's public `a_weighted`, assuming the client drew enrollment and then
    /// this encryption from one SplitMix64 stream (the code before `TmRng`). Undo the public weighting and the
    /// period-to-slot map on the `p61` side to read raw `Q27P61::rand` outputs `next_u64 mod p61`; each leaves at
    /// most 9 candidates for the 64-bit output, hence for the generator state; the next two `a` draws confirm one.
    /// The state is a counter, so stepping it back over the enrollment's draws (a count fixed by the public
    /// layout) replays the secret's ternary draws. `None` when no candidate is confirmed.
    fn recover_client_key_from_splitmix_ciphertext(ct: &TmSubringCt) -> Option<[[Q27P61; GDN_NY]; C127_DEG]> {
        let a_per_col = |y: usize| -> [u64; C127_DEG] {
            let slots: [u64; C127_DEG] = std::array::from_fn(|l| {
                mul_p61(ct.a_weighted[l * GDN_NY + y].1, pow_p61(C127_W0_P61[l] % P61, P61 - 2))
            });
            period_from_slots_p61(&slots)
        };
        let a0 = a_per_col(0);
        // Encryption draws, per (y, w): `a.0`, `a.1`, noise. Output 2 is `a_per[y = 0][w = 0].1`.
        let mut found = None;
        for k in 0..=8u64 {
            let Some(out) = (a0[0] as u128 + k as u128 * P61 as u128).try_into().ok() else { continue };
            let st2 = sm_unmix(out);
            let ok = (1..3u64).all(|w| sm_mix(st2.wrapping_add(3 * w * SM_GAMMA)) % P61 == a0[w as usize]);
            if ok {
                found = Some(st2);
                break;
            }
        }
        let st2 = found?;
        let n_enroll = (GDN_NY * C127_DEG + C127_DEG * GDN_NY * 4 + GDN_DIM * GDN_DIM * 4 + GDN_DIM * TM_N_SEC * 4) as u64;
        // The enrollment's first draw (the secret's first coefficient) is at state `st2 - (n_enroll + 1) gamma`.
        let mut st = st2.wrapping_sub((n_enroll + 1).wrapping_mul(SM_GAMMA));
        let mut s_slots = [[Q27P61::ZERO; GDN_NY]; C127_DEG];
        for y in 0..GDN_NY {
            let per: [Q27P61; C127_DEG] = std::array::from_fn(|_| {
                let t = (sm_mix(st) % 3) as i64 - 1;
                st = st.wrapping_add(SM_GAMMA);
                Q27P61::from_signed(t)
            });
            let sl = c127_period_to_slots(&per);
            for l in 0..C127_DEG {
                s_slots[l][y] = sl[l];
            }
        }
        Some(std::array::from_fn(|l| negacyclic_conj_q27p61(&s_slots[l]).try_into().expect("GDN_NY slots")))
    }

    /// Against the earlier client path (enrollment and encryption from one SplitMix64 stream) one ciphertext gives
    /// the whole client secret; against `TmRng` the same attack confirms no state and recovers nothing.
    #[test]
    fn one_ciphertext_gives_the_client_key_under_splitmix_and_nothing_under_tmrng() {
        let s0 = vec![0i64; GDN_DIM * GDN_DIM];
        let q: [i64; GDN_DIM] = std::array::from_fn(|i| (i as i64 % 9) - 4);

        let mut rng = SplitMix64::new(0x0dd5_eed5);
        let (s_conj, _st) = TmHssHeadState::enroll_with_for_attack_test(&s0, &mut rng);
        let ct = TmSubringCt::encrypt_with_for_attack_test(&s_conj, &q, &mut rng);
        let got = recover_client_key_from_splitmix_ciphertext(&ct).expect("state confirmed from the public a");
        assert!(got == s_conj, "recovered secret differs from the client's");

        let mut trng = TmRng::from_os_entropy();
        let (key, _st) = TmHssHeadState::enroll(&s0, &mut trng);
        let ct = key.encrypt(&q, &mut trng).unwrap();
        assert!(recover_client_key_from_splitmix_ciphertext(&ct).is_none());
    }

    /// A secret one encryption below `TM_SECRET_ROW_CAP` is served and charged; the next is refused and charges
    /// nothing; a key re-derived from the same seed holds the same secret and is refused too; another secret is not.
    #[test]
    fn tm_client_key_stops_at_the_row_cap_and_rederived_keys_share_the_count() {
        let s0 = vec![0i64; GDN_DIM * GDN_DIM];
        let q = [1i64; GDN_DIM];
        let mut os_rng = TmRng::from_os_entropy();
        let mut seed = [0u8; 32];
        let mut other_seed = [0u8; 32];
        for (a, b) in seed.chunks_exact_mut(8).zip(other_seed.chunks_exact_mut(8)) {
            a.copy_from_slice(&os_rng.next_u64().to_le_bytes());
            b.copy_from_slice(&os_rng.next_u64().to_le_bytes());
        }
        let (key, _st) = TmHssHeadState::enroll(&s0, &mut TmRng::from_secret_seed(seed));
        assert!(key.is_durable(), "TmClientKey must be backed by a durable on-disk RowLedger");
        let req = GDN_DIM as u64;
        key.rows_used.charge(TM_SECRET_ROW_CAP - req - key.rows_used(), TM_SECRET_ROW_CAP).unwrap();
        let mut r = TmRng::from_os_entropy();
        assert!(key.encrypt(&q, &mut r).is_ok());
        assert_eq!(key.rows_used(), TM_SECRET_ROW_CAP);
        assert_eq!(
            key.encrypt(&q, &mut r).err(),
            Some(TmRowCapExceeded { requested_rows: req, rows_used: TM_SECRET_ROW_CAP, cap: TM_SECRET_ROW_CAP })
        );
        assert_eq!(key.rows_used(), TM_SECRET_ROW_CAP);

        let (again, _st) = TmHssHeadState::enroll(&s0, &mut TmRng::from_secret_seed(seed));
        assert!(again.s_conj_slots == key.s_conj_slots);
        assert_eq!(again.rows_used(), TM_SECRET_ROW_CAP);
        assert!(again.encrypt(&q, &mut r).is_err());

        let (other, _st) = TmHssHeadState::enroll(&s0, &mut TmRng::from_secret_seed(other_seed));
        assert_eq!(other.rows_used(), 0);
        assert!(other.encrypt(&q, &mut r).is_ok());
        for k in [&key, &other] {
            if let Some(p) = k.rows_used.path() {
                let _ = std::fs::remove_file(p);
            }
        }
    }

    #[test]
    #[should_panic(expected = "query coordinate exceeds i64 Q27 range")]
    fn c127_encrypt_head_query_rejects_i64_overflow() {
        let tbl = C127PeriodTable::new();
        let s_conj = vec![[Q27P61::ZERO; C127_DEG]; GDN_NY];
        let mut bad_q = [0i64; GDN_DIM];
        bad_q[0] = i64::MAX;
        let mut rng = TmRng::from_secret_seed([42; 32]);
        let _ = c127_encrypt_head_query(&tbl, &s_conj, 0, &bad_q, &mut rng);
    }
}

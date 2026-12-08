// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Runtime-dispatched AVX-512F (8-wide) / AVX2 (4-wide) / AArch64 ASIMD (2-wide) / scalar kernels
//! for `Q_STREAM = 2^58 - 9 * 2^28 + 1` negacyclic NTT butterflies, pointwise ring arithmetic,
//! 29-bit limb inner products / adjoint MACs, zero-mul Proth-58 reductions, and decryption rounding.
//!
//! ## Arithmetic invariants
//! - `Q_STREAM = 288_230_373_735_792_641 < 2^58`, so `64 * Q_STREAM < 2^64` (6 bits of zero-reduction headroom).
//! - 62-bit Shoup multiplication `mul_shoup62_lazy(a, w, ws62)` with `ws62 = floor(w * 2^62 / Q_STREAM)`
//!   returns an exact residue `a * w mod Q_STREAM` in `[0, 2 * Q_STREAM)` for EVERY `a < 16 * Q_STREAM < 2^62`.
//!   This allows radix-4 Cooley-Tukey and Gentleman-Sande butterflies to skip intermediate `red_2q` reductions
//!   and fuse final inverse scaling with zero intermediate reductions.
//! - Zero-mul Proth-58 fold `fold64_q(v)` reduces ANY `v: u64` (`0..=u64::MAX`) to canonical `[0, Q_STREAM)`
//!   using `2^58 == 9 * 2^28 - 1 (mod Q_STREAM)` with zero multiplications and zero divisions.
//! - 29-bit limb MACs split canonical `< 2^58` residues into `(a0, a1) < 2^29`, accumulating `(lo, mid, hi)`
//!   in plain `u64` lanes for up to 32 steps (`64 * (2^29 - 1)^2 < 2^64`) with zero carries or divisions,
//!   followed by the exact zero-mul Proth-58 reduction `fold_limb29_q(lo, mid, hi)`.

use super::{
    addq, center_q, mulq, powq, red_2q, red_q, reduce_i128_q, reduce_u128_q, Q_STREAM, STREAM_Q_FOLD,
    STREAM_RING_N_MAX,
};
use std::sync::{Arc, Mutex, OnceLock};

const _: () = assert!(Q_STREAM == (1u64 << 58) - 9 * (1u64 << 28) + 1);
const TWO_Q: u64 = 2 * Q_STREAM;
#[allow(dead_code)]
const FOUR_Q: u64 = 4 * Q_STREAM;
#[allow(dead_code)]
const Q_HALF: u64 = Q_STREAM / 2;
const M29: u64 = (1u64 << 29) - 1;
const M30: u64 = (1u64 << 30) - 1;
const M58: u64 = (1u64 << 58) - 1;

/// Precompute `(w, floor(w * 2^62 / Q_STREAM))` for 62-bit Shoup modular multiplication.
#[inline(always)]
pub const fn shoup62_q(w: u64) -> (u64, u64) {
    (w, (((w as u128) << 62) / Q_STREAM as u128) as u64)
}

/// Exact lazy 62-bit Shoup product `a * w mod Q_STREAM` in `[0, 2 * Q_STREAM)` for any `a < 16 * Q_STREAM`.
#[inline(always)]
pub fn mul_shoup62_lazy(a: u64, w: u64, ws62: u64) -> u64 {
    let hi = ((a as u128).wrapping_mul(ws62 as u128) >> 62) as u64;
    a.wrapping_mul(w).wrapping_sub(hi.wrapping_mul(Q_STREAM))
}

/// Canonical 62-bit Shoup product `a * w mod Q_STREAM` in `[0, Q_STREAM)` for any `a < 16 * Q_STREAM`.
#[inline(always)]
pub fn mul_shoup62_q(a: u64, w: u64, ws62: u64) -> u64 {
    red_q(mul_shoup62_lazy(a, w, ws62))
}

/// Exact branchless zero-mul Proth-58 reduction `v mod Q_STREAM` for ANY `v: u64`.
#[inline(always)]
pub fn fold64_q(v: u64) -> u64 {
    let hi = v >> 58;
    let hi9 = (hi << 3).wrapping_add(hi);
    let r = (v & M58).wrapping_add(hi9 << 28).wrapping_sub(hi);
    red_q(r)
}

/// Exact branchless zero-mul Proth-58 reduction `(a0 + a1 * 2^29 + a2 * 2^58) mod Q_STREAM`
/// for ANY `(a0, a1, a2): (u64, u64, u64)`.
#[inline(always)]
pub fn fold_limb29_q(a0: u64, a1: u64, a2: u64) -> u64 {
    let t0 = (a0 & M58).wrapping_add((a1 & M29) << 29);
    let x0 = t0 & M58;
    let r2 = fold64_q(a2);
    let x1 = r2
        .wrapping_add(a1 >> 29)
        .wrapping_add(a0 >> 58)
        .wrapping_add(t0 >> 58);

    let lo = x1 & M30;
    let hi = x1 >> 30;
    let lo9 = (lo << 3).wrapping_add(lo);
    let hi9 = (hi << 3).wrapping_add(hi);
    let hi81 = (hi9 << 3).wrapping_add(hi9);
    let s = lo9.wrapping_add(hi81);
    let s_lo = s & M30;
    let s_hi = s >> 30;
    let s_hi9 = (s_hi << 3).wrapping_add(s_hi);

    let pos = x0
        .wrapping_add(TWO_Q)
        .wrapping_add(s_lo.wrapping_add(s_hi9) << 28);
    let neg = x1.wrapping_add(hi9).wrapping_add(s_hi);
    let t = pos.wrapping_sub(neg);
    fold64_q(t)
}

#[allow(dead_code)]
#[inline(always)]
fn fold_total_limb29_u128(total0: u128, total1: u128, total2: u128) -> u64 {
    let r0 = reduce_u128_q(total0);
    let r1 = reduce_u128_q((reduce_u128_q(total1) as u128) << 29);
    let r2 = reduce_u128_q((reduce_u128_q(total2) as u128).wrapping_mul(STREAM_Q_FOLD as u128));
    addq(addq(r0, r1), r2)
}

/// Prepacked 64-bit `(w_lo, w_hi, ws_lo, ws_hi)` twiddle arrays for vectorized small-stride stages.
#[derive(Clone, Debug)]
pub struct PackedStageTwiddles {
    pub w_lo: Vec<u64>,
    pub w_hi: Vec<u64>,
    pub ws_lo: Vec<u64>,
    pub ws_hi: Vec<u64>,
}

/// Prepacked 32-bit `(w_lo, w_hi, ws_lo, ws_hi)` twiddle arrays for `aarch64` ASIMD `half == 1` stages.
#[derive(Clone, Debug)]
pub struct PackedStageTwiddles32 {
    pub w_lo: Vec<u32>,
    pub w_hi: Vec<u32>,
    pub ws_lo: Vec<u32>,
    pub ws_hi: Vec<u32>,
}

impl PackedStageTwiddles {
    fn from_iter(len: usize, it: impl Iterator<Item = (u64, u64)>) -> Self {
        let mut w_lo = Vec::with_capacity(len);
        let mut w_hi = Vec::with_capacity(len);
        let mut ws_lo = Vec::with_capacity(len);
        let mut ws_hi = Vec::with_capacity(len);
        for (w, ws) in it {
            w_lo.push(w & 0xffff_ffff);
            w_hi.push(w >> 32);
            ws_lo.push(ws & 0xffff_ffff);
            ws_hi.push(ws >> 32);
        }
        Self { w_lo, w_hi, ws_lo, ws_hi }
    }

    fn pack_natural(tw: &[(u64, u64)]) -> Self {
        Self::from_iter(tw.len(), tw.iter().copied())
    }

    fn pack_repeat(tw: &[(u64, u64)], rep: usize) -> Self {
        Self::from_iter(
            tw.len() * rep,
            tw.iter().flat_map(move |&pair| std::iter::repeat_n(pair, rep)),
        )
    }

    fn pack_t1_avx2(tw: &[(u64, u64)]) -> Self {
        // In-subvector unpacklo/unpackhi deinterleaves [x0,y0,x1,y1] + [x2,y2,x3,y3] into
        // x=[x0,x2,x1,x3], y=[y0,y2,y1,y3], so pack twiddles in [0, 2, 1, 3] order per group of 4.
        let mut w_lo = Vec::with_capacity(tw.len());
        let mut w_hi = Vec::with_capacity(tw.len());
        let mut ws_lo = Vec::with_capacity(tw.len());
        let mut ws_hi = Vec::with_capacity(tw.len());
        for chunk in tw.chunks_exact(4) {
            for &idx in &[0usize, 2, 1, 3] {
                let (w, ws) = chunk[idx];
                w_lo.push(w & 0xffff_ffff);
                w_hi.push(w >> 32);
                ws_lo.push(ws & 0xffff_ffff);
                ws_hi.push(ws >> 32);
            }
        }
        Self { w_lo, w_hi, ws_lo, ws_hi }
    }

    fn pack_fwd_t2_avx512(tw: &[(u64, u64)]) -> Self {
        // Fused radix-8 forward tail `t4 -> t2`: lanes hold pairs for blocks [0, 0, 2, 2, 1, 1, 3, 3].
        let mut w_lo = Vec::with_capacity(tw.len() * 2);
        let mut w_hi = Vec::with_capacity(tw.len() * 2);
        let mut ws_lo = Vec::with_capacity(tw.len() * 2);
        let mut ws_hi = Vec::with_capacity(tw.len() * 2);
        for chunk in tw.chunks_exact(4) {
            for &idx in &[0usize, 0, 2, 2, 1, 1, 3, 3] {
                let (w, ws) = chunk[idx];
                w_lo.push(w & 0xffff_ffff);
                w_hi.push(w >> 32);
                ws_lo.push(ws & 0xffff_ffff);
                ws_hi.push(ws >> 32);
            }
        }
        Self { w_lo, w_hi, ws_lo, ws_hi }
    }

    fn pack_fwd_t1_avx512(tw: &[(u64, u64)]) -> Self {
        // Fused radix-8 forward tail `t2 -> t1`: lanes hold pairs for blocks [0, 1, 4, 5, 2, 3, 6, 7].
        let mut w_lo = Vec::with_capacity(tw.len());
        let mut w_hi = Vec::with_capacity(tw.len());
        let mut ws_lo = Vec::with_capacity(tw.len());
        let mut ws_hi = Vec::with_capacity(tw.len());
        for chunk in tw.chunks_exact(8) {
            for &idx in &[0usize, 1, 4, 5, 2, 3, 6, 7] {
                let (w, ws) = chunk[idx];
                w_lo.push(w & 0xffff_ffff);
                w_hi.push(w >> 32);
                ws_lo.push(ws & 0xffff_ffff);
                ws_hi.push(ws >> 32);
            }
        }
        Self { w_lo, w_hi, ws_lo, ws_hi }
    }
}

impl PackedStageTwiddles32 {
    fn pack_natural(tw: &[(u64, u64)]) -> Self {
        let mut w_lo = Vec::with_capacity(tw.len());
        let mut w_hi = Vec::with_capacity(tw.len());
        let mut ws_lo = Vec::with_capacity(tw.len());
        let mut ws_hi = Vec::with_capacity(tw.len());
        for &(w, ws) in tw {
            w_lo.push(w as u32);
            w_hi.push((w >> 32) as u32);
            ws_lo.push(ws as u32);
            ws_hi.push((ws >> 32) as u32);
        }
        Self { w_lo, w_hi, ws_lo, ws_hi }
    }
}

/// Cached power-of-two negacyclic NTT tables over `Z_{Q_STREAM}[X] / (X^n + 1)`.
#[derive(Clone, Debug)]
pub struct NttQTables {
    pub n: usize,
    /// `psi^brv(i)` as 62-bit Shoup pairs `(w, ws62)`.
    pub fwd_tw: Vec<(u64, u64)>,
    /// `psi^-brv(i)` as 62-bit Shoup pairs `(w, ws62)`.
    pub inv_tw: Vec<(u64, u64)>,
    /// `n^{-1} mod Q_STREAM` as `(w, ws62)`.
    pub n_inv: (u64, u64),
    /// `(inv_tw[1] * n^{-1}) mod Q_STREAM` as `(w, ws62)` for single-mul fused final inverse stage.
    pub w1_n_inv: (u64, u64),
    pub fwd_t2: PackedStageTwiddles,
    pub fwd_t1: PackedStageTwiddles,
    pub inv_t2: PackedStageTwiddles,
    pub inv_t1: PackedStageTwiddles,
    #[allow(dead_code)]
    pub(crate) fwd_t1_nat: PackedStageTwiddles,
    #[allow(dead_code)]
    pub(crate) inv_t1_nat: PackedStageTwiddles,
    #[allow(dead_code)]
    pub(crate) fwd_t4_512: PackedStageTwiddles,
    #[allow(dead_code)]
    pub(crate) fwd_t2_512: PackedStageTwiddles,
    #[allow(dead_code)]
    pub(crate) fwd_t1_512: PackedStageTwiddles,
    #[allow(dead_code)]
    pub(crate) inv_t4_512: PackedStageTwiddles,
    #[allow(dead_code)]
    pub(crate) fwd_t1_u32: PackedStageTwiddles32,
    #[allow(dead_code)]
    pub(crate) inv_t1_u32: PackedStageTwiddles32,
}

impl NttQTables {
    pub fn new(n: usize) -> Self {
        assert!(
            n.is_power_of_two() && (4..=STREAM_RING_N_MAX).contains(&n),
            "ring degree {n} outside 4..={STREAM_RING_N_MAX}"
        );
        let two_n = 2 * n;
        let exp = (Q_STREAM - 1) / two_n as u64;
        let psi = (2u64..)
            .map(|g| powq(g, exp))
            .find(|&p| powq(p, n as u64) == Q_STREAM - 1)
            .expect("primitive 2n-th root in Z_{Q_STREAM}");
        let mut raw = vec![1u64; two_n];
        for i in 1..two_n {
            raw[i] = mulq(raw[i - 1], psi);
        }
        let bits = n.trailing_zeros();
        let brv = |i: usize| i.reverse_bits() >> (usize::BITS - bits);
        let fwd_tw: Vec<(u64, u64)> = (0..n).map(|i| shoup62_q(raw[brv(i)])).collect();
        let inv_tw: Vec<(u64, u64)> = (0..n)
            .map(|i| shoup62_q(raw[(two_n - brv(i)) % two_n]))
            .collect();
        let n_inv_raw = powq(n as u64, Q_STREAM - 2);
        let n_inv = shoup62_q(n_inv_raw);
        let w1_n_inv = shoup62_q(mulq(inv_tw[1].0, n_inv_raw));
        let half_n = n >> 1;
        let qtr_n = n >> 2;
        let eighth_n = n >> 3;
        let fwd_t2 = PackedStageTwiddles::pack_repeat(&fwd_tw[qtr_n..half_n], 2);
        let fwd_t1 = PackedStageTwiddles::pack_t1_avx2(&fwd_tw[half_n..n]);
        let inv_t2 = PackedStageTwiddles::pack_repeat(&inv_tw[qtr_n..half_n], 2);
        let inv_t1 = PackedStageTwiddles::pack_t1_avx2(&inv_tw[half_n..n]);
        let fwd_t1_nat = PackedStageTwiddles::pack_natural(&fwd_tw[half_n..n]);
        let inv_t1_nat = PackedStageTwiddles::pack_natural(&inv_tw[half_n..n]);
        let (fwd_t4_512, fwd_t2_512, fwd_t1_512, inv_t4_512) = if n >= 16 {
            (
                PackedStageTwiddles::pack_repeat(&fwd_tw[eighth_n..qtr_n], 4),
                PackedStageTwiddles::pack_fwd_t2_avx512(&fwd_tw[qtr_n..half_n]),
                PackedStageTwiddles::pack_fwd_t1_avx512(&fwd_tw[half_n..n]),
                PackedStageTwiddles::pack_repeat(&inv_tw[eighth_n..qtr_n], 4),
            )
        } else {
            let empty = PackedStageTwiddles {
                w_lo: Vec::new(),
                w_hi: Vec::new(),
                ws_lo: Vec::new(),
                ws_hi: Vec::new(),
            };
            (empty.clone(), empty.clone(), empty.clone(), empty)
        };
        let fwd_t1_u32 = PackedStageTwiddles32::pack_natural(&fwd_tw[half_n..n]);
        let inv_t1_u32 = PackedStageTwiddles32::pack_natural(&inv_tw[half_n..n]);
        Self {
            n,
            fwd_tw,
            inv_tw,
            n_inv,
            w1_n_inv,
            fwd_t2,
            fwd_t1,
            inv_t2,
            inv_t1,
            fwd_t1_nat,
            inv_t1_nat,
            fwd_t4_512,
            fwd_t2_512,
            fwd_t1_512,
            inv_t4_512,
            fwd_t1_u32,
            inv_t1_u32,
        }
    }

    pub fn for_degree(n: usize) -> Arc<Self> {
        static CACHE: OnceLock<Mutex<Vec<Arc<NttQTables>>>> = OnceLock::new();
        let mut tables = CACHE
            .get_or_init(|| Mutex::new(Vec::new()))
            .lock()
            .expect("ntt_q_simd table lock");
        if let Some(t) = tables.iter().find(|t| t.n == n) {
            return t.clone();
        }
        let t = Arc::new(Self::new(n));
        tables.push(t.clone());
        t
    }
}

/// SoA 62-bit Shoup polynomial representation for contiguous SIMD pointwise multiply-accumulate.
#[derive(Clone, Debug)]
pub struct ShoupPoly {
    pub w: Vec<u64>,
    pub ws62: Vec<u64>,
}

impl ShoupPoly {
    pub fn from_canonical(vals: &[u64]) -> Self {
        let mut w = Vec::with_capacity(vals.len());
        let mut ws62 = Vec::with_capacity(vals.len());
        for &v in vals {
            let (wv, ws) = shoup62_q(v);
            w.push(wv);
            ws62.push(ws);
        }
        Self { w, ws62 }
    }

    pub fn reversed(&self) -> Self {
        Self {
            w: self.w.iter().rev().copied().collect(),
            ws62: self.ws62.iter().rev().copied().collect(),
        }
    }

    pub(crate) fn zeroize(&mut self) {
        crate::c127_ctct_lora::zeroize_slice(&mut self.w, 0u64);
        crate::c127_ctct_lora::zeroize_slice(&mut self.ws62, 0u64);
    }
}

// ---------------------------------------------------------------------------------------------------------
// Portable scalar fallbacks & reference implementations
// ---------------------------------------------------------------------------------------------------------

#[inline]
fn ct_block_scalar(lo: &mut [u64], hi: &mut [u64], w: u64, ws62: u64) {
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let u = red_2q(*x);
        let v = mul_shoup62_lazy(*y, w, ws62);
        *x = u.wrapping_add(v);
        *y = u.wrapping_add(TWO_Q).wrapping_sub(v);
    }
}

#[inline]
fn gs_block_scalar(lo: &mut [u64], hi: &mut [u64], w: u64, ws62: u64) {
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let (u, v) = (*x, *y);
        *x = red_2q(u.wrapping_add(v));
        *y = mul_shoup62_lazy(u.wrapping_add(TWO_Q).wrapping_sub(v), w, ws62);
    }
}

#[inline]
fn gs_last_scaled_block_scalar(
    lo: &mut [u64],
    hi: &mut [u64],
    n_inv: (u64, u64),
    w1_n_inv: (u64, u64),
) {
    let (ni, nis) = n_inv;
    let (wn, wns) = w1_n_inv;
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let (u, v) = (*x, *y);
        *x = mul_shoup62_q(u.wrapping_add(v), ni, nis);
        *y = mul_shoup62_q(u.wrapping_add(TWO_Q).wrapping_sub(v), wn, wns);
    }
}

pub fn forward_bitrev_scalar(a: &mut [u64], t: &NttQTables) {
    let n = t.n;
    assert_eq!(a.len(), n);
    let (mut half, mut m) = (n >> 1, 1usize);
    while half > 1 {
        for (blk, &(w, ws)) in a.chunks_exact_mut(2 * half).zip(&t.fwd_tw[m..2 * m]) {
            let (lo, hi) = blk.split_at_mut(half);
            ct_block_scalar(lo, hi, w, ws);
        }
        m <<= 1;
        half >>= 1;
    }
    for (blk, &(w, ws)) in a.chunks_exact_mut(2).zip(&t.fwd_tw[m..2 * m]) {
        let u = red_2q(blk[0]);
        let v = mul_shoup62_lazy(blk[1], w, ws);
        blk[0] = red_q(red_2q(u.wrapping_add(v)));
        blk[1] = red_q(red_2q(u.wrapping_add(TWO_Q).wrapping_sub(v)));
    }
}

pub fn inverse_bitrev_unscaled_lazy_scalar(a: &mut [u64], t: &NttQTables) {
    let n = t.n;
    assert_eq!(a.len(), n);
    let (mut half, mut m) = (1usize, n);
    while m > 1 {
        let h = m >> 1;
        for (blk, &(w, ws)) in a.chunks_exact_mut(2 * half).zip(&t.inv_tw[h..m]) {
            let (lo, hi) = blk.split_at_mut(half);
            gs_block_scalar(lo, hi, w, ws);
        }
        half <<= 1;
        m = h;
    }
}

pub fn inverse_bitrev_scaled_scalar(a: &mut [u64], t: &NttQTables) {
    let n = t.n;
    assert_eq!(a.len(), n);
    let (mut half, mut m) = (1usize, n);
    while m > 2 {
        let h = m >> 1;
        for (blk, &(w, ws)) in a.chunks_exact_mut(2 * half).zip(&t.inv_tw[h..m]) {
            let (lo, hi) = blk.split_at_mut(half);
            gs_block_scalar(lo, hi, w, ws);
        }
        half <<= 1;
        m = h;
    }
    let (lo, hi) = a.split_at_mut(half);
    gs_last_scaled_block_scalar(lo, hi, t.n_inv, t.w1_n_inv);
}

/// Scalar `u128`-accumulating inner product `sum a[i] * b[i] mod Q_STREAM` (reduces every 2048 terms).
pub fn dot_q_scalar(a: &[u64], b: &[u64]) -> u64 {
    let mut acc = 0u64;
    for (ca, cb) in a.chunks(1 << 11).zip(b.chunks(1 << 11)) {
        let mut s = 0u128;
        for (&x, &y) in ca.iter().zip(cb) {
            s = s.wrapping_add((x as u128).wrapping_mul(y as u128));
        }
        acc = addq(acc, reduce_u128_q(s));
    }
    acc
}

/// Scalar `i128`-accumulating signed inner product `sum u[i] * b[i] mod Q_STREAM` (reduces every 2048 terms).
pub fn dot_q_signed_scalar(u: &[u64], b: &[i64]) -> u64 {
    let mut acc = 0u64;
    for (cu, cb) in u.chunks(1 << 11).zip(b.chunks(1 << 11)) {
        let mut s = 0i128;
        for (&x, &y) in cu.iter().zip(cb) {
            s = s.wrapping_add((x as i128).wrapping_mul(y as i128));
        }
        acc = addq(acc, reduce_i128_q(s));
    }
    acc
}

/// Scalar `i128`-accumulating `i8` weight inner product `sum w_row[i] * rho[i] mod Q_STREAM`.
pub fn dot_q_i8_scalar(w_row: &[i8], rho: &[u64]) -> u64 {
    let mut s = 0i128;
    for (&wv, &rv) in w_row.iter().zip(rho) {
        s = s.wrapping_add((wv as i128).wrapping_mul(rv as i128));
    }
    reduce_i128_q(s)
}

/// Scalar 29-bit limb MAC: `acc += x * dv` for `x, dv[i] < Q_STREAM` (exact up to 32 steps before fold).
#[inline]
pub fn adjoint_mac_slice_limb29_scalar(
    acc_lo: &mut [u64],
    acc_mid: &mut [u64],
    acc_hi: &mut [u64],
    x: u64,
    dv: &[u64],
) {
    let x0 = x & M29;
    let x1 = x >> 29;
    for i in 0..dv.len() {
        let d = dv[i];
        let d0 = d & M29;
        let d1 = d >> 29;
        acc_lo[i] = acc_lo[i].wrapping_add(x0.wrapping_mul(d0));
        acc_mid[i] = acc_mid[i]
            .wrapping_add(x0.wrapping_mul(d1))
            .wrapping_add(x1.wrapping_mul(d0));
        acc_hi[i] = acc_hi[i].wrapping_add(x1.wrapping_mul(d1));
    }
}

/// Scalar fold of 29-bit limb accumulators into `chat` mod `Q_STREAM` and zeroing of `(lo, mid, hi)`.
pub fn fold_limb29_acc_add_q_zero_scalar(
    chat: &mut [u64],
    acc_lo: &mut [u64],
    acc_mid: &mut [u64],
    acc_hi: &mut [u64],
) {
    for i in 0..chat.len() {
        let r = fold_limb29_q(acc_lo[i], acc_mid[i], acc_hi[i]);
        chat[i] = addq(chat[i], r);
        acc_lo[i] = 0;
        acc_mid[i] = 0;
        acc_hi[i] = 0;
    }
}

/// Scalar fused Horner Phase 3 (`ell == 8`): contiguous `c1` Shoup accumulation + 8x8 transpose + adjoint MAC.
#[allow(clippy::too_many_arguments)]
unsafe fn chain_phase3_ell8_fused_scalar(
    wk: &[u64],
    digp: *const u64,
    a_w: [&[u64]; 8],
    a_ws: [&[u64]; 8],
    c1p: *mut u64,
    n: usize,
    i_lo: usize,
    i_hi: usize,
    ch: usize,
    h: usize,
    rho_p: &[Vec<u64>],
    acc_lo_p: *mut u64,
    acc_mid_p: *mut u64,
    acc_hi_p: *mut u64,
) {
    let mask2n = 2 * n - 1;
    let probes = rho_p.len();
    for s0 in (i_lo..i_hi).step_by(8) {
        let mut acc_c1 = [0u64; 8];
        acc_c1.copy_from_slice(&wk[s0..s0 + 8]);
        let mut blk = [[0u64; 8]; 8];
        for l in 0..8 {
            let dl = std::slice::from_raw_parts(digp.add(l * n + s0), 8);
            let aw = &a_w[l][s0..s0 + 8];
            let aws = &a_ws[l][s0..s0 + 8];
            for i in 0..8 {
                acc_c1[i] = red_2q(acc_c1[i].wrapping_add(mul_shoup62_lazy(dl[i], aw[i], aws[i])));
            }
            if probes > 0 {
                for i in 0..8 {
                    blk[i][l] = dl[i];
                }
            }
        }
        for i in 0..8 {
            *c1p.add(s0 + i) = red_q(acc_c1[i]);
        }
        if probes > 0 {
            for i in 0..8 {
                let s = s0 + i;
                let r = (((2 * s + 1).wrapping_mul(h)) & mask2n) >> 1;
                let so = if ch == 0 { s } else { n - 1 - s };
                let dv = &blk[i];
                for (p_idx, rp) in rho_p.iter().enumerate() {
                    let off = (p_idx * n + so) * 8;
                    let lo = std::slice::from_raw_parts_mut(acc_lo_p.add(off), 8);
                    let mid = std::slice::from_raw_parts_mut(acc_mid_p.add(off), 8);
                    let hi = std::slice::from_raw_parts_mut(acc_hi_p.add(off), 8);
                    adjoint_mac_slice_limb29_scalar(lo, mid, hi, rp[r], dv);
                }
            }
        }
    }
}

/// Scalar decryption finalization: `out[i] = round(center_q(addq(phase[i], b_star[i])) / 2^delta_bits)`.
pub fn decrypt_round_shift_scalar(phase: &[u64], b_star: &[u64], delta_bits: u32, out: &mut [i64]) {
    if delta_bits == 0 {
        for i in 0..out.len() {
            out[i] = center_q(addq(phase[i], b_star[i]));
        }
    } else {
        let half = 1i64 << (delta_bits - 1);
        for i in 0..out.len() {
            let cv = center_q(addq(phase[i], b_star[i]));
            out[i] = cv.wrapping_add(half) >> delta_bits;
        }
    }
}

/// Scalar zero-mul Proth-58 in-place fold `a[i] = a[i] mod Q_STREAM` for arbitrary `u64` entries.
pub fn fold64_q_inplace_scalar(a: &mut [u64]) {
    for v in a.iter_mut() {
        *v = fold64_q(*v);
    }
}

/// Scalar branchless encryption slot centering:
/// `out[i] = center_q((-mask[i] + noise[i] + (x[i] << delta_bits)) mod Q_STREAM)`.
pub fn encrypt_slot_center_i16_scalar(
    mask: &[u64],
    noise: &[i64],
    x: &[i16],
    delta_bits: u32,
    out: &mut [i64],
) {
    debug_assert!(delta_bits <= 28);
    for i in 0..out.len() {
        let term = noise[i].wrapping_add((x[i] as i64) << delta_bits);
        let u = TWO_Q.wrapping_sub(mask[i]).wrapping_add(term as u64);
        let r = red_q(red_2q(u));
        out[i] = center_q(r);
    }
}

/// Scalar branchless encryption slot centering for `i8` activations.
pub fn encrypt_slot_center_i8_scalar(
    mask: &[u64],
    noise: &[i64],
    x: &[i8],
    delta_bits: u32,
    out: &mut [i64],
) {
    debug_assert!(delta_bits <= 28);
    for i in 0..out.len() {
        let term = noise[i].wrapping_add((x[i] as i64) << delta_bits);
        let u = TWO_Q.wrapping_sub(mask[i]).wrapping_add(term as u64);
        let r = red_q(red_2q(u));
        out[i] = center_q(r);
    }
}

/// Scalar branchless encryption slot centering for zero-message padding rows (`-mask[i] + noise[i]`).
pub fn encrypt_slot_center_zero_scalar(mask: &[u64], noise: &[i64], out: &mut [i64]) {
    for i in 0..out.len() {
        let u = TWO_Q.wrapping_sub(mask[i]).wrapping_add(noise[i] as u64);
        let r = red_q(red_2q(u));
        out[i] = center_q(r);
    }
}

// ---------------------------------------------------------------------------------------------------------
// AVX-512F x86_64 kernels (8-wide u64, radix-4 + fused radix-8 tail/head, native vpminuq)
// ---------------------------------------------------------------------------------------------------------

#[cfg(target_arch = "x86_64")]
mod avx512 {
    use super::{
        NttQTables, PackedStageTwiddles, FOUR_Q, M29, M30, M58, Q_HALF, Q_STREAM, TWO_Q,
    };
    use core::arch::x86_64::*;

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn red_q_x8(x: __m512i, q_vec: __m512i) -> __m512i {
        _mm512_min_epu64(x, _mm512_sub_epi64(x, q_vec))
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn add_q_x8(a: __m512i, b: __m512i, q_vec: __m512i) -> __m512i {
        red_q_x8(_mm512_add_epi64(a, b), q_vec)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn sub_q_x8(a: __m512i, b: __m512i, q_vec: __m512i) -> __m512i {
        let d = _mm512_sub_epi64(a, b);
        _mm512_min_epu64(d, _mm512_add_epi64(d, q_vec))
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn fold64_q_x8(v: __m512i, m58: __m512i, q_vec: __m512i) -> __m512i {
        let hi = _mm512_srli_epi64::<58>(v);
        let hi9 = _mm512_add_epi64(_mm512_slli_epi64::<3>(hi), hi);
        let r = _mm512_sub_epi64(
            _mm512_add_epi64(_mm512_and_si512(v, m58), _mm512_slli_epi64::<28>(hi9)),
            hi,
        );
        red_q_x8(r, q_vec)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn fold_limb29_q_x8(
        a0: __m512i,
        a1: __m512i,
        a2: __m512i,
        m29: __m512i,
        m30: __m512i,
        m58: __m512i,
        q_vec: __m512i,
        two_q: __m512i,
    ) -> __m512i {
        let t0 = _mm512_add_epi64(
            _mm512_and_si512(a0, m58),
            _mm512_slli_epi64::<29>(_mm512_and_si512(a1, m29)),
        );
        let x0 = _mm512_and_si512(t0, m58);
        let r2 = fold64_q_x8(a2, m58, q_vec);
        let x1 = _mm512_add_epi64(
            _mm512_add_epi64(r2, _mm512_srli_epi64::<29>(a1)),
            _mm512_add_epi64(_mm512_srli_epi64::<58>(a0), _mm512_srli_epi64::<58>(t0)),
        );

        let lo = _mm512_and_si512(x1, m30);
        let hi = _mm512_srli_epi64::<30>(x1);
        let lo9 = _mm512_add_epi64(_mm512_slli_epi64::<3>(lo), lo);
        let hi9 = _mm512_add_epi64(_mm512_slli_epi64::<3>(hi), hi);
        let hi81 = _mm512_add_epi64(_mm512_slli_epi64::<3>(hi9), hi9);
        let s = _mm512_add_epi64(lo9, hi81);
        let s_lo = _mm512_and_si512(s, m30);
        let s_hi = _mm512_srli_epi64::<30>(s);
        let s_hi9 = _mm512_add_epi64(_mm512_slli_epi64::<3>(s_hi), s_hi);

        let pos = _mm512_add_epi64(
            _mm512_add_epi64(x0, two_q),
            _mm512_slli_epi64::<28>(_mm512_add_epi64(s_lo, s_hi9)),
        );
        let neg = _mm512_add_epi64(_mm512_add_epi64(x1, hi9), s_hi);
        let t = _mm512_sub_epi64(pos, neg);
        fold64_q_x8(t, m58, q_vec)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn mul_shoup62_lazy_x8(
        a: __m512i,
        w_lo: __m512i,
        w_hi: __m512i,
        ws_lo: __m512i,
        ws_hi: __m512i,
    ) -> __m512i {
        let a_hi = _mm512_srli_epi64::<32>(a);
        let p00 = _mm512_mul_epu32(a, ws_lo);
        let p01 = _mm512_mul_epu32(a, ws_hi);
        let p10 = _mm512_mul_epu32(a_hi, ws_lo);
        let p11 = _mm512_mul_epu32(a_hi, ws_hi);
        let mid = _mm512_add_epi64(
            _mm512_add_epi64(p01, p10),
            _mm512_srli_epi64::<32>(p00),
        );
        let q_hat = _mm512_add_epi64(
            _mm512_slli_epi64::<2>(p11),
            _mm512_srli_epi64::<30>(mid),
        );

        let aw_lo = _mm512_mul_epu32(a, w_lo);
        let aw_mid = _mm512_add_epi64(
            _mm512_mul_epu32(a, w_hi),
            _mm512_mul_epu32(a_hi, w_lo),
        );
        let aw = _mm512_add_epi64(aw_lo, _mm512_slli_epi64::<32>(aw_mid));

        // q_hat * Q_STREAM = q_hat * (2^58 - 9 * 2^28 + 1) mod 2^64
        let q9 = _mm512_add_epi64(_mm512_slli_epi64::<3>(q_hat), q_hat);
        let qq = _mm512_sub_epi64(
            _mm512_add_epi64(_mm512_slli_epi64::<58>(q_hat), q_hat),
            _mm512_slli_epi64::<28>(q9),
        );
        _mm512_sub_epi64(aw, qq)
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn mul_q_x8(
        a: __m512i,
        b: __m512i,
        m29: __m512i,
        m30: __m512i,
        m58: __m512i,
        q_vec: __m512i,
        two_q: __m512i,
    ) -> __m512i {
        let a0 = _mm512_and_si512(a, m29);
        let a1 = _mm512_srli_epi64::<29>(a);
        let b0 = _mm512_and_si512(b, m29);
        let b1 = _mm512_srli_epi64::<29>(b);

        let p00 = _mm512_mul_epu32(a0, b0);
        let p01 = _mm512_mul_epu32(a0, b1);
        let p10 = _mm512_mul_epu32(a1, b0);
        let p11 = _mm512_mul_epu32(a1, b1);

        let pmid = _mm512_add_epi64(p01, p10);
        let t0 = _mm512_add_epi64(p00, _mm512_slli_epi64::<29>(_mm512_and_si512(pmid, m29)));
        let x0 = _mm512_and_si512(t0, m58);
        let x1 = _mm512_add_epi64(
            _mm512_add_epi64(p11, _mm512_srli_epi64::<29>(pmid)),
            _mm512_srli_epi64::<58>(t0),
        );

        let lo = _mm512_and_si512(x1, m30);
        let hi = _mm512_srli_epi64::<30>(x1);
        let lo9 = _mm512_add_epi64(_mm512_slli_epi64::<3>(lo), lo);
        let hi9 = _mm512_add_epi64(_mm512_slli_epi64::<3>(hi), hi);
        let hi81 = _mm512_add_epi64(_mm512_slli_epi64::<3>(hi9), hi9);
        let s = _mm512_add_epi64(lo9, hi81);
        let s_lo = _mm512_and_si512(s, m30);
        let s_hi = _mm512_srli_epi64::<30>(s);
        let s_hi9 = _mm512_add_epi64(_mm512_slli_epi64::<3>(s_hi), s_hi);

        let pos = _mm512_add_epi64(
            _mm512_add_epi64(x0, two_q),
            _mm512_slli_epi64::<28>(_mm512_add_epi64(s_lo, s_hi9)),
        );
        let neg = _mm512_add_epi64(_mm512_add_epi64(x1, hi9), s_hi);
        let t = _mm512_sub_epi64(pos, neg);
        fold64_q_x8(t, m58, q_vec)
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn ct_block_avx512(lo: &mut [u64], hi: &mut [u64], w: u64, ws62: u64) {
        let len = lo.len();
        debug_assert_eq!(len, hi.len());
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let w_lo = _mm512_set1_epi64((w & 0xffff_ffff) as i64);
        let w_hi = _mm512_set1_epi64((w >> 32) as i64);
        let ws_lo = _mm512_set1_epi64((ws62 & 0xffff_ffff) as i64);
        let ws_hi = _mm512_set1_epi64((ws62 >> 32) as i64);
        let lp = lo.as_mut_ptr();
        let hp = hi.as_mut_ptr();
        let mut j = 0usize;
        while j + 8 <= len {
            let x = _mm512_loadu_epi64(lp.add(j) as *const i64);
            let y = _mm512_loadu_epi64(hp.add(j) as *const i64);
            let u = red_q_x8(x, two_q);
            let v = mul_shoup62_lazy_x8(y, w_lo, w_hi, ws_lo, ws_hi);
            _mm512_storeu_epi64(lp.add(j) as *mut i64, _mm512_add_epi64(u, v));
            _mm512_storeu_epi64(
                hp.add(j) as *mut i64,
                _mm512_sub_epi64(_mm512_add_epi64(u, two_q), v),
            );
            j += 8;
        }
        if j < len {
            super::ct_block_scalar(&mut lo[j..], &mut hi[j..], w, ws62);
        }
    }

    /// Radix-4 Cooley-Tukey block merging two stages on 4 contiguous quarters `q` (`q % 8 == 0`).
    /// Inputs and outputs stay in `[0, 4*Q)`; `x1` skips stage-1 `red_2q` because `mul_shoup62_lazy`
    /// accepts inputs up to `16*Q`.
    #[target_feature(enable = "avx512f")]
    unsafe fn ct_radix4_block_avx512(
        blk: &mut [u64],
        q: usize,
        w0: (u64, u64),
        w1: (u64, u64),
        w2: (u64, u64),
    ) {
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let w0_lo = _mm512_set1_epi64((w0.0 & 0xffff_ffff) as i64);
        let w0_hi = _mm512_set1_epi64((w0.0 >> 32) as i64);
        let s0_lo = _mm512_set1_epi64((w0.1 & 0xffff_ffff) as i64);
        let s0_hi = _mm512_set1_epi64((w0.1 >> 32) as i64);

        let w1_lo = _mm512_set1_epi64((w1.0 & 0xffff_ffff) as i64);
        let w1_hi = _mm512_set1_epi64((w1.0 >> 32) as i64);
        let s1_lo = _mm512_set1_epi64((w1.1 & 0xffff_ffff) as i64);
        let s1_hi = _mm512_set1_epi64((w1.1 >> 32) as i64);

        let w2_lo = _mm512_set1_epi64((w2.0 & 0xffff_ffff) as i64);
        let w2_hi = _mm512_set1_epi64((w2.0 >> 32) as i64);
        let s2_lo = _mm512_set1_epi64((w2.1 & 0xffff_ffff) as i64);
        let s2_hi = _mm512_set1_epi64((w2.1 >> 32) as i64);

        let p0 = blk.as_mut_ptr();
        let p1 = p0.add(q);
        let p2 = p0.add(2 * q);
        let p3 = p0.add(3 * q);
        let mut j = 0usize;
        while j + 8 <= q {
            let x0 = _mm512_loadu_epi64(p0.add(j) as *const i64);
            let x1 = _mm512_loadu_epi64(p1.add(j) as *const i64);
            let x2 = _mm512_loadu_epi64(p2.add(j) as *const i64);
            let x3 = _mm512_loadu_epi64(p3.add(j) as *const i64);

            let t0 = red_q_x8(x0, two_q);
            let v2 = mul_shoup62_lazy_x8(x2, w0_lo, w0_hi, s0_lo, s0_hi);
            let v3 = mul_shoup62_lazy_x8(x3, w0_lo, w0_hi, s0_lo, s0_hi);

            let u0 = red_q_x8(_mm512_add_epi64(t0, v2), two_q);
            let u2 = red_q_x8(_mm512_sub_epi64(_mm512_add_epi64(t0, two_q), v2), two_q);
            // u1, u3 in [0, 6*Q) < 16*Q: feed straight to Shoup without red_2q!
            let u1 = _mm512_add_epi64(x1, v3);
            let u3 = _mm512_sub_epi64(_mm512_add_epi64(x1, two_q), v3);

            let z1 = mul_shoup62_lazy_x8(u1, w1_lo, w1_hi, s1_lo, s1_hi);
            let z3 = mul_shoup62_lazy_x8(u3, w2_lo, w2_hi, s2_lo, s2_hi);

            _mm512_storeu_epi64(p0.add(j) as *mut i64, _mm512_add_epi64(u0, z1));
            _mm512_storeu_epi64(
                p1.add(j) as *mut i64,
                _mm512_sub_epi64(_mm512_add_epi64(u0, two_q), z1),
            );
            _mm512_storeu_epi64(p2.add(j) as *mut i64, _mm512_add_epi64(u2, z3));
            _mm512_storeu_epi64(
                p3.add(j) as *mut i64,
                _mm512_sub_epi64(_mm512_add_epi64(u2, two_q), z3),
            );
            j += 8;
        }
    }

    /// Fused 3-stage radix-8 forward tail (`half == 4, 2, 1`) in registers: 1 load + 1 store per 16 elements.
    #[target_feature(enable = "avx512f")]
    unsafe fn ct_stage_t4_t2_t1_final_avx512(a: &mut [u64], t: &NttQTables) {
        let n = a.len();
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let idx_out0 = _mm512_set_epi64(13, 12, 5, 4, 9, 8, 1, 0);
        let idx_out1 = _mm512_set_epi64(15, 14, 7, 6, 11, 10, 3, 2);

        let ptr = a.as_mut_ptr();
        let w4_lo_p = t.fwd_t4_512.w_lo.as_ptr();
        let w4_hi_p = t.fwd_t4_512.w_hi.as_ptr();
        let s4_lo_p = t.fwd_t4_512.ws_lo.as_ptr();
        let s4_hi_p = t.fwd_t4_512.ws_hi.as_ptr();

        let w2_lo_p = t.fwd_t2_512.w_lo.as_ptr();
        let w2_hi_p = t.fwd_t2_512.w_hi.as_ptr();
        let s2_lo_p = t.fwd_t2_512.ws_lo.as_ptr();
        let s2_hi_p = t.fwd_t2_512.ws_hi.as_ptr();

        let w1_lo_p = t.fwd_t1_512.w_lo.as_ptr();
        let w1_hi_p = t.fwd_t1_512.w_hi.as_ptr();
        let s1_lo_p = t.fwd_t1_512.ws_lo.as_ptr();
        let s1_hi_p = t.fwd_t1_512.ws_hi.as_ptr();

        let mut i = 0usize;
        let mut t_off = 0usize;
        while i + 16 <= n {
            let v0 = _mm512_loadu_epi64(ptr.add(i) as *const i64);
            let v1 = _mm512_loadu_epi64(ptr.add(i + 8) as *const i64);

            // Stage half == 4
            let x4 = _mm512_shuffle_i64x2::<0x44>(v0, v1);
            let y4 = _mm512_shuffle_i64x2::<0xEE>(v0, v1);
            let u4 = red_q_x8(x4, two_q);
            let p4 = mul_shoup62_lazy_x8(
                y4,
                _mm512_loadu_epi64(w4_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(w4_hi_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s4_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s4_hi_p.add(t_off) as *const i64),
            );
            let x4p = _mm512_add_epi64(u4, p4);
            let y4p = _mm512_sub_epi64(_mm512_add_epi64(u4, two_q), p4);

            // Stage half == 2
            let x2 = _mm512_shuffle_i64x2::<0x88>(x4p, y4p);
            let y2 = _mm512_shuffle_i64x2::<0xDD>(x4p, y4p);
            let u2 = red_q_x8(x2, two_q);
            let p2 = mul_shoup62_lazy_x8(
                y2,
                _mm512_loadu_epi64(w2_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(w2_hi_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s2_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s2_hi_p.add(t_off) as *const i64),
            );
            let x2p = _mm512_add_epi64(u2, p2);
            let y2p = _mm512_sub_epi64(_mm512_add_epi64(u2, two_q), p2);

            // Stage half == 1 (canonical [0, Q_STREAM) output)
            let x1 = _mm512_unpacklo_epi64(x2p, y2p);
            let y1 = _mm512_unpackhi_epi64(x2p, y2p);
            let u1 = red_q_x8(x1, two_q);
            let p1 = mul_shoup62_lazy_x8(
                y1,
                _mm512_loadu_epi64(w1_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(w1_hi_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s1_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s1_hi_p.add(t_off) as *const i64),
            );
            let x1p = red_q_x8(red_q_x8(_mm512_add_epi64(u1, p1), two_q), q_vec);
            let y1p = red_q_x8(
                red_q_x8(_mm512_sub_epi64(_mm512_add_epi64(u1, two_q), p1), two_q),
                q_vec,
            );

            // Unshuffle back to natural block order [0..8] and [8..16]
            let z0 = _mm512_unpacklo_epi64(x1p, y1p);
            let z1 = _mm512_unpackhi_epi64(x1p, y1p);
            let o0 = _mm512_permutex2var_epi64(z0, idx_out0, z1);
            let o1 = _mm512_permutex2var_epi64(z0, idx_out1, z1);
            _mm512_storeu_epi64(ptr.add(i) as *mut i64, o0);
            _mm512_storeu_epi64(ptr.add(i + 8) as *mut i64, o1);

            i += 16;
            t_off += 8;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn forward_bitrev_avx512(a: &mut [u64], t: &NttQTables) {
        let n = t.n;
        assert_eq!(a.len(), n);
        if n < 16 {
            super::avx2::forward_bitrev_avx2(a, t);
            return;
        }
        let (mut half, mut m) = (n >> 1, 1usize);
        // Stages down to half == 8; if count is odd, do 1 radix-2 stage first.
        if (half.trailing_zeros() & 1) == 1 {
            for (blk, &(w, ws)) in a.chunks_exact_mut(2 * half).zip(&t.fwd_tw[m..2 * m]) {
                let (lo, hi) = blk.split_at_mut(half);
                ct_block_avx512(lo, hi, w, ws);
            }
            m <<= 1;
            half >>= 1;
        }
        while half >= 16 {
            let q = half >> 1;
            let m2 = m << 1;
            for (bi, blk) in a.chunks_exact_mut(4 * q).enumerate() {
                ct_radix4_block_avx512(
                    blk,
                    q,
                    t.fwd_tw[m + bi],
                    t.fwd_tw[m2 + 2 * bi],
                    t.fwd_tw[m2 + 2 * bi + 1],
                );
            }
            m <<= 2;
            half >>= 2;
        }
        ct_stage_t4_t2_t1_final_avx512(a, t);
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn gs_block_avx512(lo: &mut [u64], hi: &mut [u64], w: u64, ws62: u64) {
        let len = lo.len();
        debug_assert_eq!(len, hi.len());
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let w_lo = _mm512_set1_epi64((w & 0xffff_ffff) as i64);
        let w_hi = _mm512_set1_epi64((w >> 32) as i64);
        let ws_lo = _mm512_set1_epi64((ws62 & 0xffff_ffff) as i64);
        let ws_hi = _mm512_set1_epi64((ws62 >> 32) as i64);
        let lp = lo.as_mut_ptr();
        let hp = hi.as_mut_ptr();
        let mut j = 0usize;
        while j + 8 <= len {
            let u = _mm512_loadu_epi64(lp.add(j) as *const i64);
            let v = _mm512_loadu_epi64(hp.add(j) as *const i64);
            let xp = red_q_x8(_mm512_add_epi64(u, v), two_q);
            let diff = _mm512_sub_epi64(_mm512_add_epi64(u, two_q), v);
            let yp = mul_shoup62_lazy_x8(diff, w_lo, w_hi, ws_lo, ws_hi);
            _mm512_storeu_epi64(lp.add(j) as *mut i64, xp);
            _mm512_storeu_epi64(hp.add(j) as *mut i64, yp);
            j += 8;
        }
        if j < len {
            super::gs_block_scalar(&mut lo[j..], &mut hi[j..], w, ws62);
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn gs_last_scaled_block_avx512(
        lo: &mut [u64],
        hi: &mut [u64],
        n_inv: (u64, u64),
        w1_n_inv: (u64, u64),
    ) {
        let len = lo.len();
        debug_assert_eq!(len, hi.len());
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let ni_lo = _mm512_set1_epi64((n_inv.0 & 0xffff_ffff) as i64);
        let ni_hi = _mm512_set1_epi64((n_inv.0 >> 32) as i64);
        let nis_lo = _mm512_set1_epi64((n_inv.1 & 0xffff_ffff) as i64);
        let nis_hi = _mm512_set1_epi64((n_inv.1 >> 32) as i64);
        let wn_lo = _mm512_set1_epi64((w1_n_inv.0 & 0xffff_ffff) as i64);
        let wn_hi = _mm512_set1_epi64((w1_n_inv.0 >> 32) as i64);
        let wns_lo = _mm512_set1_epi64((w1_n_inv.1 & 0xffff_ffff) as i64);
        let wns_hi = _mm512_set1_epi64((w1_n_inv.1 >> 32) as i64);
        let lp = lo.as_mut_ptr();
        let hp = hi.as_mut_ptr();
        let mut j = 0usize;
        while j + 8 <= len {
            let u = _mm512_loadu_epi64(lp.add(j) as *const i64);
            let v = _mm512_loadu_epi64(hp.add(j) as *const i64);
            let sum = _mm512_add_epi64(u, v);
            let diff = _mm512_sub_epi64(_mm512_add_epi64(u, two_q), v);
            let xp = red_q_x8(mul_shoup62_lazy_x8(sum, ni_lo, ni_hi, nis_lo, nis_hi), q_vec);
            let yp = red_q_x8(mul_shoup62_lazy_x8(diff, wn_lo, wn_hi, wns_lo, wns_hi), q_vec);
            _mm512_storeu_epi64(lp.add(j) as *mut i64, xp);
            _mm512_storeu_epi64(hp.add(j) as *mut i64, yp);
            j += 8;
        }
        if j < len {
            super::gs_last_scaled_block_scalar(&mut lo[j..], &mut hi[j..], n_inv, w1_n_inv);
        }
    }

    /// Radix-4 Gentleman-Sande block merging 2 inverse stages on 4 quarters `q` (`q % 8 == 0`).
    #[target_feature(enable = "avx512f")]
    unsafe fn gs_radix4_block_avx512(
        blk: &mut [u64],
        q: usize,
        w0: (u64, u64),
        w1: (u64, u64),
        w2: (u64, u64),
    ) {
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let four_q = _mm512_set1_epi64(FOUR_Q as i64);

        let w0_lo = _mm512_set1_epi64((w0.0 & 0xffff_ffff) as i64);
        let w0_hi = _mm512_set1_epi64((w0.0 >> 32) as i64);
        let s0_lo = _mm512_set1_epi64((w0.1 & 0xffff_ffff) as i64);
        let s0_hi = _mm512_set1_epi64((w0.1 >> 32) as i64);

        let w1_lo = _mm512_set1_epi64((w1.0 & 0xffff_ffff) as i64);
        let w1_hi = _mm512_set1_epi64((w1.0 >> 32) as i64);
        let s1_lo = _mm512_set1_epi64((w1.1 & 0xffff_ffff) as i64);
        let s1_hi = _mm512_set1_epi64((w1.1 >> 32) as i64);

        let w2_lo = _mm512_set1_epi64((w2.0 & 0xffff_ffff) as i64);
        let w2_hi = _mm512_set1_epi64((w2.0 >> 32) as i64);
        let s2_lo = _mm512_set1_epi64((w2.1 & 0xffff_ffff) as i64);
        let s2_hi = _mm512_set1_epi64((w2.1 >> 32) as i64);

        let p0 = blk.as_mut_ptr();
        let p1 = p0.add(q);
        let p2 = p0.add(2 * q);
        let p3 = p0.add(3 * q);
        let mut j = 0usize;
        while j + 8 <= q {
            let x0 = _mm512_loadu_epi64(p0.add(j) as *const i64);
            let x1 = _mm512_loadu_epi64(p1.add(j) as *const i64);
            let x2 = _mm512_loadu_epi64(p2.add(j) as *const i64);
            let x3 = _mm512_loadu_epi64(p3.add(j) as *const i64);

            // Stage 1: u0, u2 stay lazy in [0, 4*Q); u1, u3 in [0, 2*Q).
            let u0 = _mm512_add_epi64(x0, x1);
            let u1 = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(x0, two_q), x1),
                w0_lo, w0_hi, s0_lo, s0_hi,
            );
            let u2 = _mm512_add_epi64(x2, x3);
            let u3 = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(x2, two_q), x3),
                w1_lo, w1_hi, s1_lo, s1_hi,
            );

            // Stage 2: u0 + u2 in [0, 8*Q) -> red_2q(red_4q(..)); u0 + 4*Q - u2 in [0, 8*Q) < 16*Q.
            let o0 = red_q_x8(red_q_x8(_mm512_add_epi64(u0, u2), four_q), two_q);
            let o2 = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(u0, four_q), u2),
                w2_lo, w2_hi, s2_lo, s2_hi,
            );
            let o1 = red_q_x8(_mm512_add_epi64(u1, u3), two_q);
            let o3 = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(u1, two_q), u3),
                w2_lo, w2_hi, s2_lo, s2_hi,
            );

            _mm512_storeu_epi64(p0.add(j) as *mut i64, o0);
            _mm512_storeu_epi64(p1.add(j) as *mut i64, o1);
            _mm512_storeu_epi64(p2.add(j) as *mut i64, o2);
            _mm512_storeu_epi64(p3.add(j) as *mut i64, o3);
            j += 8;
        }
    }

    /// Fused final scaled radix-4 inverse stage (`m == 4` + `m == 2` + `n^{-1}`): ZERO intermediate reductions!
    #[target_feature(enable = "avx512f")]
    unsafe fn gs_last_radix4_scaled_block_avx512(
        a: &mut [u64],
        w0: (u64, u64),
        w1: (u64, u64),
        n_inv: (u64, u64),
        w1_n_inv: (u64, u64),
    ) {
        let q = a.len() >> 2;
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let four_q = _mm512_set1_epi64(FOUR_Q as i64);

        let w0_lo = _mm512_set1_epi64((w0.0 & 0xffff_ffff) as i64);
        let w0_hi = _mm512_set1_epi64((w0.0 >> 32) as i64);
        let s0_lo = _mm512_set1_epi64((w0.1 & 0xffff_ffff) as i64);
        let s0_hi = _mm512_set1_epi64((w0.1 >> 32) as i64);

        let w1_lo = _mm512_set1_epi64((w1.0 & 0xffff_ffff) as i64);
        let w1_hi = _mm512_set1_epi64((w1.0 >> 32) as i64);
        let s1_lo = _mm512_set1_epi64((w1.1 & 0xffff_ffff) as i64);
        let s1_hi = _mm512_set1_epi64((w1.1 >> 32) as i64);

        let ni_lo = _mm512_set1_epi64((n_inv.0 & 0xffff_ffff) as i64);
        let ni_hi = _mm512_set1_epi64((n_inv.0 >> 32) as i64);
        let nis_lo = _mm512_set1_epi64((n_inv.1 & 0xffff_ffff) as i64);
        let nis_hi = _mm512_set1_epi64((n_inv.1 >> 32) as i64);

        let wn_lo = _mm512_set1_epi64((w1_n_inv.0 & 0xffff_ffff) as i64);
        let wn_hi = _mm512_set1_epi64((w1_n_inv.0 >> 32) as i64);
        let wns_lo = _mm512_set1_epi64((w1_n_inv.1 & 0xffff_ffff) as i64);
        let wns_hi = _mm512_set1_epi64((w1_n_inv.1 >> 32) as i64);

        let p0 = a.as_mut_ptr();
        let p1 = p0.add(q);
        let p2 = p0.add(2 * q);
        let p3 = p0.add(3 * q);
        let mut j = 0usize;
        while j + 8 <= q {
            let x0 = _mm512_loadu_epi64(p0.add(j) as *const i64);
            let x1 = _mm512_loadu_epi64(p1.add(j) as *const i64);
            let x2 = _mm512_loadu_epi64(p2.add(j) as *const i64);
            let x3 = _mm512_loadu_epi64(p3.add(j) as *const i64);

            let u0 = _mm512_add_epi64(x0, x1);
            let u1 = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(x0, two_q), x1),
                w0_lo, w0_hi, s0_lo, s0_hi,
            );
            let u2 = _mm512_add_epi64(x2, x3);
            let u3 = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(x2, two_q), x3),
                w1_lo, w1_hi, s1_lo, s1_hi,
            );

            // All inputs < 8*Q < 16*Q: feed straight to Shoup62 + final canonical red_q!
            let o0 = red_q_x8(
                mul_shoup62_lazy_x8(_mm512_add_epi64(u0, u2), ni_lo, ni_hi, nis_lo, nis_hi),
                q_vec,
            );
            let o2 = red_q_x8(
                mul_shoup62_lazy_x8(
                    _mm512_sub_epi64(_mm512_add_epi64(u0, four_q), u2),
                    wn_lo, wn_hi, wns_lo, wns_hi,
                ),
                q_vec,
            );
            let o1 = red_q_x8(
                mul_shoup62_lazy_x8(_mm512_add_epi64(u1, u3), ni_lo, ni_hi, nis_lo, nis_hi),
                q_vec,
            );
            let o3 = red_q_x8(
                mul_shoup62_lazy_x8(
                    _mm512_sub_epi64(_mm512_add_epi64(u1, two_q), u3),
                    wn_lo, wn_hi, wns_lo, wns_hi,
                ),
                q_vec,
            );

            _mm512_storeu_epi64(p0.add(j) as *mut i64, o0);
            _mm512_storeu_epi64(p1.add(j) as *mut i64, o1);
            _mm512_storeu_epi64(p2.add(j) as *mut i64, o2);
            _mm512_storeu_epi64(p3.add(j) as *mut i64, o3);
            j += 8;
        }
    }

    /// Fused 3-stage radix-8 inverse head (`half == 1, 2, 4`) in registers: 1 load + 1 store per 16 elements.
    #[target_feature(enable = "avx512f")]
    unsafe fn gs_stage_t1_t2_t4_avx512(a: &mut [u64], t: &NttQTables) {
        let n = a.len();
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let idx_even = _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0);
        let idx_odd = _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1);
        let idx_u4 = _mm512_set_epi64(13, 12, 5, 4, 9, 8, 1, 0);
        let idx_v4 = _mm512_set_epi64(15, 14, 7, 6, 11, 10, 3, 2);

        let ptr = a.as_mut_ptr();
        let w1_lo_p = t.inv_t1_nat.w_lo.as_ptr();
        let w1_hi_p = t.inv_t1_nat.w_hi.as_ptr();
        let s1_lo_p = t.inv_t1_nat.ws_lo.as_ptr();
        let s1_hi_p = t.inv_t1_nat.ws_hi.as_ptr();

        let w2_lo_p = t.inv_t2.w_lo.as_ptr();
        let w2_hi_p = t.inv_t2.w_hi.as_ptr();
        let s2_lo_p = t.inv_t2.ws_lo.as_ptr();
        let s2_hi_p = t.inv_t2.ws_hi.as_ptr();

        let w4_lo_p = t.inv_t4_512.w_lo.as_ptr();
        let w4_hi_p = t.inv_t4_512.w_hi.as_ptr();
        let s4_lo_p = t.inv_t4_512.ws_lo.as_ptr();
        let s4_hi_p = t.inv_t4_512.ws_hi.as_ptr();

        let mut i = 0usize;
        let mut t_off = 0usize;
        while i + 16 <= n {
            let v0 = _mm512_loadu_epi64(ptr.add(i) as *const i64);
            let v1 = _mm512_loadu_epi64(ptr.add(i + 8) as *const i64);

            // Stage half == 1
            let u1 = _mm512_permutex2var_epi64(v0, idx_even, v1);
            let y1 = _mm512_permutex2var_epi64(v0, idx_odd, v1);
            let u1p = red_q_x8(_mm512_add_epi64(u1, y1), two_q);
            let y1p = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(u1, two_q), y1),
                _mm512_loadu_epi64(w1_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(w1_hi_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s1_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s1_hi_p.add(t_off) as *const i64),
            );

            // Stage half == 2
            let u2 = _mm512_unpacklo_epi64(u1p, y1p);
            let y2 = _mm512_unpackhi_epi64(u1p, y1p);
            let u2p = red_q_x8(_mm512_add_epi64(u2, y2), two_q);
            let y2p = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(u2, two_q), y2),
                _mm512_loadu_epi64(w2_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(w2_hi_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s2_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s2_hi_p.add(t_off) as *const i64),
            );

            // Stage half == 4
            let u4 = _mm512_permutex2var_epi64(u2p, idx_u4, y2p);
            let y4 = _mm512_permutex2var_epi64(u2p, idx_v4, y2p);
            let u4p = red_q_x8(_mm512_add_epi64(u4, y4), two_q);
            let y4p = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(u4, two_q), y4),
                _mm512_loadu_epi64(w4_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(w4_hi_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s4_lo_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(s4_hi_p.add(t_off) as *const i64),
            );

            // Unshuffle back to natural block order [0..8] and [8..16]
            let o0 = _mm512_shuffle_i64x2::<0x44>(u4p, y4p);
            let o1 = _mm512_shuffle_i64x2::<0xEE>(u4p, y4p);
            _mm512_storeu_epi64(ptr.add(i) as *mut i64, o0);
            _mm512_storeu_epi64(ptr.add(i + 8) as *mut i64, o1);

            i += 16;
            t_off += 8;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn gs_stage_t1_slice_avx512(a: &mut [u64], tw: &PackedStageTwiddles, tw_start: usize) {
        let n = a.len();
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let idx_even = _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0);
        let idx_odd = _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1);
        let idx_o0 = _mm512_set_epi64(11, 3, 10, 2, 9, 1, 8, 0);
        let idx_o1 = _mm512_set_epi64(15, 7, 14, 6, 13, 5, 12, 4);
        let ptr = a.as_mut_ptr();
        let wl_p = tw.w_lo.as_ptr().add(tw_start);
        let wh_p = tw.w_hi.as_ptr().add(tw_start);
        let sl_p = tw.ws_lo.as_ptr().add(tw_start);
        let sh_p = tw.ws_hi.as_ptr().add(tw_start);
        let mut i = 0usize;
        let mut t_off = 0usize;
        while i + 16 <= n {
            let v0 = _mm512_loadu_epi64(ptr.add(i) as *const i64);
            let v1 = _mm512_loadu_epi64(ptr.add(i + 8) as *const i64);
            let u = _mm512_permutex2var_epi64(v0, idx_even, v1);
            let v = _mm512_permutex2var_epi64(v0, idx_odd, v1);
            let xp = red_q_x8(_mm512_add_epi64(u, v), two_q);
            let yp = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(u, two_q), v),
                _mm512_loadu_epi64(wl_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(wh_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(sl_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(sh_p.add(t_off) as *const i64),
            );
            _mm512_storeu_epi64(ptr.add(i) as *mut i64, _mm512_permutex2var_epi64(xp, idx_o0, yp));
            _mm512_storeu_epi64(ptr.add(i + 8) as *mut i64, _mm512_permutex2var_epi64(xp, idx_o1, yp));
            i += 16;
            t_off += 8;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn gs_stage_t2_slice_avx512(a: &mut [u64], tw: &PackedStageTwiddles, tw_start: usize) {
        let n = a.len();
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let idx_u = _mm512_set_epi64(13, 12, 9, 8, 5, 4, 1, 0);
        let idx_v = _mm512_set_epi64(15, 14, 11, 10, 7, 6, 3, 2);
        let idx_o0 = _mm512_set_epi64(11, 10, 3, 2, 9, 8, 1, 0);
        let idx_o1 = _mm512_set_epi64(15, 14, 7, 6, 13, 12, 5, 4);
        let ptr = a.as_mut_ptr();
        let wl_p = tw.w_lo.as_ptr().add(tw_start);
        let wh_p = tw.w_hi.as_ptr().add(tw_start);
        let sl_p = tw.ws_lo.as_ptr().add(tw_start);
        let sh_p = tw.ws_hi.as_ptr().add(tw_start);
        let mut i = 0usize;
        let mut t_off = 0usize;
        while i + 16 <= n {
            let v0 = _mm512_loadu_epi64(ptr.add(i) as *const i64);
            let v1 = _mm512_loadu_epi64(ptr.add(i + 8) as *const i64);
            let u = _mm512_permutex2var_epi64(v0, idx_u, v1);
            let v = _mm512_permutex2var_epi64(v0, idx_v, v1);
            let xp = red_q_x8(_mm512_add_epi64(u, v), two_q);
            let yp = mul_shoup62_lazy_x8(
                _mm512_sub_epi64(_mm512_add_epi64(u, two_q), v),
                _mm512_loadu_epi64(wl_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(wh_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(sl_p.add(t_off) as *const i64),
                _mm512_loadu_epi64(sh_p.add(t_off) as *const i64),
            );
            _mm512_storeu_epi64(ptr.add(i) as *mut i64, _mm512_permutex2var_epi64(xp, idx_o0, yp));
            _mm512_storeu_epi64(ptr.add(i + 8) as *mut i64, _mm512_permutex2var_epi64(xp, idx_o1, yp));
            i += 16;
            t_off += 8;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn inverse_bitrev_unscaled_lazy_avx512(a: &mut [u64], t: &NttQTables) {
        let n = t.n;
        assert_eq!(a.len(), n);
        if n < 16 {
            super::avx2::inverse_bitrev_unscaled_lazy_avx2(a, t);
            return;
        }
        gs_stage_t1_t2_t4_avx512(a, t);
        let mut half = 8usize;
        let mut m = n >> 3;
        while m >= 4 {
            let h1 = m >> 1;
            let h2 = m >> 2;
            for (bi, blk) in a.chunks_exact_mut(4 * half).enumerate() {
                gs_radix4_block_avx512(
                    blk,
                    half,
                    t.inv_tw[h1 + 2 * bi],
                    t.inv_tw[h1 + 2 * bi + 1],
                    t.inv_tw[h2 + bi],
                );
            }
            half <<= 2;
            m = h2;
        }
        if m == 2 {
            let (lo, hi) = a.split_at_mut(half);
            let (w, ws) = t.inv_tw[1];
            gs_block_avx512(lo, hi, w, ws);
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn inverse_bitrev_scaled_avx512(a: &mut [u64], t: &NttQTables) {
        let n = t.n;
        assert_eq!(a.len(), n);
        if n < 16 {
            super::avx2::inverse_bitrev_scaled_avx2(a, t);
            return;
        }
        gs_stage_t1_t2_t4_avx512(a, t);
        let mut half = 8usize;
        let mut m = n >> 3;
        // Remaining stages have count = log2(m). If odd and m >= 8, run 1 radix-2 stage so we land on m == 4.
        if m >= 8 && (m.trailing_zeros() & 1) == 1 {
            let h = m >> 1;
            for (blk, &(w, ws)) in a.chunks_exact_mut(2 * half).zip(&t.inv_tw[h..m]) {
                let (lo, hi) = blk.split_at_mut(half);
                gs_block_avx512(lo, hi, w, ws);
            }
            half <<= 1;
            m = h;
        }
        while m > 4 {
            let h1 = m >> 1;
            let h2 = m >> 2;
            for (bi, blk) in a.chunks_exact_mut(4 * half).enumerate() {
                gs_radix4_block_avx512(
                    blk,
                    half,
                    t.inv_tw[h1 + 2 * bi],
                    t.inv_tw[h1 + 2 * bi + 1],
                    t.inv_tw[h2 + bi],
                );
            }
            half <<= 2;
            m = h2;
        }
        if m == 4 {
            gs_last_radix4_scaled_block_avx512(a, t.inv_tw[2], t.inv_tw[3], t.n_inv, t.w1_n_inv);
        } else {
            let (lo, hi) = a.split_at_mut(half);
            gs_last_scaled_block_avx512(lo, hi, t.n_inv, t.w1_n_inv);
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn pointwise_mul_q_avx512(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let m30 = _mm512_set1_epi64(M30 as i64);
        let m58 = _mm512_set1_epi64(M58 as i64);
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let mut i = 0usize;
        while i + 8 <= n {
            let va = _mm512_loadu_epi64(a.as_ptr().add(i) as *const i64);
            let vb = _mm512_loadu_epi64(b.as_ptr().add(i) as *const i64);
            let prod = mul_q_x8(va, vb, m29, m30, m58, q_vec, two_q);
            _mm512_storeu_epi64(out.as_mut_ptr().add(i) as *mut i64, prod);
            i += 8;
        }
        while i < n {
            out[i] = super::mulq(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn pointwise_mul_shoup_lazy_inplace_avx512(a: &mut [u64], w: &[u64], ws62: &[u64]) {
        let n = a.len();
        let mut i = 0usize;
        while i + 8 <= n {
            let va = _mm512_loadu_epi64(a.as_ptr().add(i) as *const i64);
            let vw = _mm512_loadu_epi64(w.as_ptr().add(i) as *const i64);
            let vws = _mm512_loadu_epi64(ws62.as_ptr().add(i) as *const i64);
            let prod = mul_shoup62_lazy_x8(
                va,
                vw,
                _mm512_srli_epi64::<32>(vw),
                vws,
                _mm512_srli_epi64::<32>(vws),
            );
            _mm512_storeu_epi64(a.as_mut_ptr().add(i) as *mut i64, prod);
            i += 8;
        }
        while i < n {
            a[i] = super::mul_shoup62_lazy(a[i], w[i], ws62[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn pointwise_mul_shoup_q_avx512(a: &[u64], w: &[u64], ws62: &[u64], out: &mut [u64]) {
        let n = out.len();
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let mut i = 0usize;
        while i + 8 <= n {
            let va = _mm512_loadu_epi64(a.as_ptr().add(i) as *const i64);
            let vw = _mm512_loadu_epi64(w.as_ptr().add(i) as *const i64);
            let vws = _mm512_loadu_epi64(ws62.as_ptr().add(i) as *const i64);
            let prod = red_q_x8(
                mul_shoup62_lazy_x8(
                    va,
                    vw,
                    _mm512_srli_epi64::<32>(vw),
                    vws,
                    _mm512_srli_epi64::<32>(vws),
                ),
                q_vec,
            );
            _mm512_storeu_epi64(out.as_mut_ptr().add(i) as *mut i64, prod);
            i += 8;
        }
        while i < n {
            out[i] = super::mul_shoup62_q(a[i], w[i], ws62[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn pointwise_dot2_q_avx512(a1: &[u64], s1: &[u64], a2: &[u64], s2: &[u64], out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let m30 = _mm512_set1_epi64(M30 as i64);
        let m58 = _mm512_set1_epi64(M58 as i64);
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let mut i = 0usize;
        while i + 8 <= n {
            let p1 = mul_q_x8(
                _mm512_loadu_epi64(a1.as_ptr().add(i) as *const i64),
                _mm512_loadu_epi64(s1.as_ptr().add(i) as *const i64),
                m29, m30, m58, q_vec, two_q,
            );
            let p2 = mul_q_x8(
                _mm512_loadu_epi64(a2.as_ptr().add(i) as *const i64),
                _mm512_loadu_epi64(s2.as_ptr().add(i) as *const i64),
                m29, m30, m58, q_vec, two_q,
            );
            _mm512_storeu_epi64(out.as_mut_ptr().add(i) as *mut i64, add_q_x8(p1, p2, q_vec));
            i += 8;
        }
        while i < n {
            out[i] = super::addq(super::mulq(a1[i], s1[i]), super::mulq(a2[i], s2[i]));
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn pointwise_dot2_shoup_lazy_avx512(
        a1: &[u64],
        w1: &[u64],
        ws1: &[u64],
        a2: &[u64],
        w2: &[u64],
        ws2: &[u64],
        out: &mut [u64],
    ) {
        let n = out.len();
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let mut i = 0usize;
        while i + 8 <= n {
            let vw1 = _mm512_loadu_epi64(w1.as_ptr().add(i) as *const i64);
            let vws1 = _mm512_loadu_epi64(ws1.as_ptr().add(i) as *const i64);
            let p1 = mul_shoup62_lazy_x8(
                _mm512_loadu_epi64(a1.as_ptr().add(i) as *const i64),
                vw1,
                _mm512_srli_epi64::<32>(vw1),
                vws1,
                _mm512_srli_epi64::<32>(vws1),
            );
            let vw2 = _mm512_loadu_epi64(w2.as_ptr().add(i) as *const i64);
            let vws2 = _mm512_loadu_epi64(ws2.as_ptr().add(i) as *const i64);
            let p2 = mul_shoup62_lazy_x8(
                _mm512_loadu_epi64(a2.as_ptr().add(i) as *const i64),
                vw2,
                _mm512_srli_epi64::<32>(vw2),
                vws2,
                _mm512_srli_epi64::<32>(vws2),
            );
            _mm512_storeu_epi64(
                out.as_mut_ptr().add(i) as *mut i64,
                red_q_x8(_mm512_add_epi64(p1, p2), two_q),
            );
            i += 8;
        }
        while i < n {
            let p1 = super::mul_shoup62_lazy(a1[i], w1[i], ws1[i]);
            let p2 = super::mul_shoup62_lazy(a2[i], w2[i], ws2[i]);
            out[i] = super::red_2q(p1.wrapping_add(p2));
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn pointwise_decrypt_phase_q_avx512(a1: &[u64], a2: &[u64], u_hat: &[u64], out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let m30 = _mm512_set1_epi64(M30 as i64);
        let m58 = _mm512_set1_epi64(M58 as i64);
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let rev_idx = _mm512_set_epi64(0, 1, 2, 3, 4, 5, 6, 7);
        let mut i = 0usize;
        while i + 8 <= n {
            let va1 = _mm512_loadu_epi64(a1.as_ptr().add(i) as *const i64);
            let va2 = _mm512_loadu_epi64(a2.as_ptr().add(i) as *const i64);
            let vu = _mm512_loadu_epi64(u_hat.as_ptr().add(i) as *const i64);
            let vu_rev_raw = _mm512_loadu_epi64(u_hat.as_ptr().add(n - i - 8) as *const i64);
            let vu_rev = _mm512_permutexvar_epi64(rev_idx, vu_rev_raw);
            let p1 = mul_q_x8(va1, vu, m29, m30, m58, q_vec, two_q);
            let p2 = mul_q_x8(va2, vu_rev, m29, m30, m58, q_vec, two_q);
            _mm512_storeu_epi64(out.as_mut_ptr().add(i) as *mut i64, add_q_x8(p1, p2, q_vec));
            i += 8;
        }
        while i < n {
            out[i] = super::addq(
                super::mulq(a1[i], u_hat[i]),
                super::mulq(a2[i], u_hat[n - 1 - i]),
            );
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn pointwise_mul_shoup_acc_lazy_avx512(acc: &mut [u64], x: &[u64], w: &[u64], ws62: &[u64]) {
        let n = acc.len();
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let mut i = 0usize;
        while i + 8 <= n {
            let va = _mm512_loadu_epi64(acc.as_ptr().add(i) as *const i64);
            let vx = _mm512_loadu_epi64(x.as_ptr().add(i) as *const i64);
            let vw = _mm512_loadu_epi64(w.as_ptr().add(i) as *const i64);
            let vws = _mm512_loadu_epi64(ws62.as_ptr().add(i) as *const i64);
            let prod = mul_shoup62_lazy_x8(
                vx,
                vw,
                _mm512_srli_epi64::<32>(vw),
                vws,
                _mm512_srli_epi64::<32>(vws),
            );
            let sum = red_q_x8(_mm512_add_epi64(va, prod), two_q);
            _mm512_storeu_epi64(acc.as_mut_ptr().add(i) as *mut i64, sum);
            i += 8;
        }
        while i < n {
            acc[i] = super::red_2q(acc[i].wrapping_add(super::mul_shoup62_lazy(x[i], w[i], ws62[i])));
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn mul_scalar_shoup_q_inplace_avx512(a: &mut [u64], w: u64, ws62: u64) {
        let n = a.len();
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let w_lo = _mm512_set1_epi64((w & 0xffff_ffff) as i64);
        let w_hi = _mm512_set1_epi64((w >> 32) as i64);
        let ws_lo = _mm512_set1_epi64((ws62 & 0xffff_ffff) as i64);
        let ws_hi = _mm512_set1_epi64((ws62 >> 32) as i64);
        let mut i = 0usize;
        while i + 8 <= n {
            let va = _mm512_loadu_epi64(a.as_ptr().add(i) as *const i64);
            let prod = red_q_x8(mul_shoup62_lazy_x8(va, w_lo, w_hi, ws_lo, ws_hi), q_vec);
            _mm512_storeu_epi64(a.as_mut_ptr().add(i) as *mut i64, prod);
            i += 8;
        }
        while i < n {
            a[i] = super::mul_shoup62_q(a[i], w, ws62);
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn fwht_block_q_avx512(chunk: &mut [u64]) {
        let block = chunk.len();
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let mut h = 1usize;
        while h < block && h < 8 {
            let mut base = 0usize;
            while base < block {
                for i in base..base + h {
                    let (a, b) = (chunk[i], chunk[i + h]);
                    chunk[i] = super::addq(a, b);
                    chunk[i + h] = if a >= b {
                        a.wrapping_sub(b)
                    } else {
                        a.wrapping_add(Q_STREAM).wrapping_sub(b)
                    };
                }
                base += 2 * h;
            }
            h <<= 1;
        }
        let ptr = chunk.as_mut_ptr();
        while h < block {
            let mut base = 0usize;
            while base < block {
                let mut i = 0usize;
                while i + 8 <= h {
                    let va = _mm512_loadu_epi64(ptr.add(base + i) as *const i64);
                    let vb = _mm512_loadu_epi64(ptr.add(base + i + h) as *const i64);
                    _mm512_storeu_epi64(ptr.add(base + i) as *mut i64, add_q_x8(va, vb, q_vec));
                    _mm512_storeu_epi64(ptr.add(base + i + h) as *mut i64, sub_q_x8(va, vb, q_vec));
                    i += 8;
                }
                base += 2 * h;
            }
            h <<= 1;
        }
    }

    #[target_feature(enable = "avx512f")]
    #[inline]
    unsafe fn hsum_u64_x8(v: __m512i) -> u128 {
        let mut tmp = [0u64; 8];
        _mm512_storeu_epi64(tmp.as_mut_ptr() as *mut i64, v);
        (tmp[0] as u128)
            + (tmp[1] as u128)
            + (tmp[2] as u128)
            + (tmp[3] as u128)
            + (tmp[4] as u128)
            + (tmp[5] as u128)
            + (tmp[6] as u128)
            + (tmp[7] as u128)
    }

    /// 8-wide 29-bit limb inner product `sum a[i] * b[i] mod Q_STREAM`, flushing every 32 vector steps.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn dot_q_avx512(a: &[u64], b: &[u64]) -> u64 {
        let n = a.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let ap = a.as_ptr();
        let bp = b.as_ptr();
        let (mut total0, mut total1, mut total2) = (0u128, 0u128, 0u128);
        let mut i = 0usize;
        while i + 8 <= n {
            let mut acc0 = _mm512_setzero_si512();
            let mut acc1 = _mm512_setzero_si512();
            let mut acc2 = _mm512_setzero_si512();
            let block_end = (i + 32 * 8).min(n & !7);
            while i < block_end {
                let va = _mm512_loadu_epi64(ap.add(i) as *const i64);
                let vb = _mm512_loadu_epi64(bp.add(i) as *const i64);
                let a0 = _mm512_and_si512(va, m29);
                let a1 = _mm512_srli_epi64::<29>(va);
                let b0 = _mm512_and_si512(vb, m29);
                let b1 = _mm512_srli_epi64::<29>(vb);
                acc0 = _mm512_add_epi64(acc0, _mm512_mul_epu32(a0, b0));
                acc1 = _mm512_add_epi64(
                    acc1,
                    _mm512_add_epi64(_mm512_mul_epu32(a0, b1), _mm512_mul_epu32(a1, b0)),
                );
                acc2 = _mm512_add_epi64(acc2, _mm512_mul_epu32(a1, b1));
                i += 8;
            }
            total0 = total0.wrapping_add(hsum_u64_x8(acc0));
            total1 = total1.wrapping_add(hsum_u64_x8(acc1));
            total2 = total2.wrapping_add(hsum_u64_x8(acc2));
        }
        let mut res = super::fold_total_limb29_u128(total0, total1, total2);
        if i < n {
            let mut tail = 0u128;
            while i < n {
                tail = tail.wrapping_add((a[i] as u128).wrapping_mul(b[i] as u128));
                i += 1;
            }
            res = super::addq(res, super::reduce_u128_q(tail));
        }
        res
    }

    /// Fused `tau = 2` probe inner product reading `b` once.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn dot_q_pair_avx512(a0s: &[u64], a1s: &[u64], b: &[u64]) -> (u64, u64) {
        let n = b.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let p0 = a0s.as_ptr();
        let p1 = a1s.as_ptr();
        let bp = b.as_ptr();
        let (mut t00, mut t01, mut t02) = (0u128, 0u128, 0u128);
        let (mut t10, mut t11, mut t12) = (0u128, 0u128, 0u128);
        let mut i = 0usize;
        while i + 8 <= n {
            let (mut x0, mut x1, mut x2) =
                (_mm512_setzero_si512(), _mm512_setzero_si512(), _mm512_setzero_si512());
            let (mut y0, mut y1, mut y2) =
                (_mm512_setzero_si512(), _mm512_setzero_si512(), _mm512_setzero_si512());
            let block_end = (i + 32 * 8).min(n & !7);
            while i < block_end {
                let vb = _mm512_loadu_epi64(bp.add(i) as *const i64);
                let b0 = _mm512_and_si512(vb, m29);
                let b1 = _mm512_srli_epi64::<29>(vb);

                let va = _mm512_loadu_epi64(p0.add(i) as *const i64);
                let a0 = _mm512_and_si512(va, m29);
                let a1 = _mm512_srli_epi64::<29>(va);
                x0 = _mm512_add_epi64(x0, _mm512_mul_epu32(a0, b0));
                x1 = _mm512_add_epi64(
                    x1,
                    _mm512_add_epi64(_mm512_mul_epu32(a0, b1), _mm512_mul_epu32(a1, b0)),
                );
                x2 = _mm512_add_epi64(x2, _mm512_mul_epu32(a1, b1));

                let vc = _mm512_loadu_epi64(p1.add(i) as *const i64);
                let c0 = _mm512_and_si512(vc, m29);
                let c1 = _mm512_srli_epi64::<29>(vc);
                y0 = _mm512_add_epi64(y0, _mm512_mul_epu32(c0, b0));
                y1 = _mm512_add_epi64(
                    y1,
                    _mm512_add_epi64(_mm512_mul_epu32(c0, b1), _mm512_mul_epu32(c1, b0)),
                );
                y2 = _mm512_add_epi64(y2, _mm512_mul_epu32(c1, b1));
                i += 8;
            }
            t00 = t00.wrapping_add(hsum_u64_x8(x0));
            t01 = t01.wrapping_add(hsum_u64_x8(x1));
            t02 = t02.wrapping_add(hsum_u64_x8(x2));
            t10 = t10.wrapping_add(hsum_u64_x8(y0));
            t11 = t11.wrapping_add(hsum_u64_x8(y1));
            t12 = t12.wrapping_add(hsum_u64_x8(y2));
        }
        let mut r0 = super::fold_total_limb29_u128(t00, t01, t02);
        let mut r1 = super::fold_total_limb29_u128(t10, t11, t12);
        if i < n {
            let (mut s0, mut s1) = (0u128, 0u128);
            while i < n {
                let bv = b[i] as u128;
                s0 = s0.wrapping_add((a0s[i] as u128).wrapping_mul(bv));
                s1 = s1.wrapping_add((a1s[i] as u128).wrapping_mul(bv));
                i += 1;
            }
            r0 = super::addq(r0, super::reduce_u128_q(s0));
            r1 = super::addq(r1, super::reduce_u128_q(s1));
        }
        (r0, r1)
    }

    /// 8-wide signed inner product `sum u[i] * b[i] mod Q_STREAM` (branchless range check, exact for all `i64`).
    #[target_feature(enable = "avx512f")]
    pub unsafe fn dot_q_signed_avx512(u: &[u64], b: &[i64]) -> u64 {
        let n = u.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let up = u.as_ptr();
        let bp = b.as_ptr();
        let (mut total0, mut total1, mut total2) = (0u128, 0u128, 0u128);
        let mut bad_mask: u8 = 0;
        let mut i = 0usize;
        while i + 8 <= n {
            let mut acc0 = _mm512_setzero_si512();
            let mut acc1 = _mm512_setzero_si512();
            let mut acc2 = _mm512_setzero_si512();
            let block_end = (i + 32 * 8).min(n & !7);
            while i < block_end {
                let va = _mm512_loadu_epi64(up.add(i) as *const i64);
                let vy = _mm512_loadu_epi64(bp.add(i));
                let mask = _mm512_srai_epi64::<63>(vy);
                let vb = _mm512_add_epi64(vy, _mm512_and_si512(mask, q_vec));
                bad_mask |= _mm512_cmpge_epu64_mask(vb, q_vec);

                let a0 = _mm512_and_si512(va, m29);
                let a1 = _mm512_srli_epi64::<29>(va);
                let b0 = _mm512_and_si512(vb, m29);
                let b1 = _mm512_srli_epi64::<29>(vb);
                acc0 = _mm512_add_epi64(acc0, _mm512_mul_epu32(a0, b0));
                acc1 = _mm512_add_epi64(
                    acc1,
                    _mm512_add_epi64(_mm512_mul_epu32(a0, b1), _mm512_mul_epu32(a1, b0)),
                );
                acc2 = _mm512_add_epi64(acc2, _mm512_mul_epu32(a1, b1));
                i += 8;
            }
            total0 = total0.wrapping_add(hsum_u64_x8(acc0));
            total1 = total1.wrapping_add(hsum_u64_x8(acc1));
            total2 = total2.wrapping_add(hsum_u64_x8(acc2));
        }
        if bad_mask != 0 {
            return super::dot_q_signed_scalar(u, b);
        }
        let mut res = super::fold_total_limb29_u128(total0, total1, total2);
        if i < n {
            let mut tail = 0i128;
            while i < n {
                tail = tail.wrapping_add((u[i] as i128).wrapping_mul(b[i] as i128));
                i += 1;
            }
            res = super::addq(res, super::reduce_i128_q(tail));
        }
        res
    }

    /// Fused `tau = 2` signed probe inner product reading & converting `b` once.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn dot_q_signed_pair_avx512(u0: &[u64], u1: &[u64], b: &[i64]) -> (u64, u64) {
        let n = b.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let p0 = u0.as_ptr();
        let p1 = u1.as_ptr();
        let bp = b.as_ptr();
        let (mut t00, mut t01, mut t02) = (0u128, 0u128, 0u128);
        let (mut t10, mut t11, mut t12) = (0u128, 0u128, 0u128);
        let mut bad_mask: u8 = 0;
        let mut i = 0usize;
        while i + 8 <= n {
            let (mut x0, mut x1, mut x2) =
                (_mm512_setzero_si512(), _mm512_setzero_si512(), _mm512_setzero_si512());
            let (mut y0, mut y1, mut y2) =
                (_mm512_setzero_si512(), _mm512_setzero_si512(), _mm512_setzero_si512());
            let block_end = (i + 32 * 8).min(n & !7);
            while i < block_end {
                let vy = _mm512_loadu_epi64(bp.add(i));
                let mask = _mm512_srai_epi64::<63>(vy);
                let vb = _mm512_add_epi64(vy, _mm512_and_si512(mask, q_vec));
                bad_mask |= _mm512_cmpge_epu64_mask(vb, q_vec);
                let b0 = _mm512_and_si512(vb, m29);
                let b1 = _mm512_srli_epi64::<29>(vb);

                let va = _mm512_loadu_epi64(p0.add(i) as *const i64);
                let a0 = _mm512_and_si512(va, m29);
                let a1 = _mm512_srli_epi64::<29>(va);
                x0 = _mm512_add_epi64(x0, _mm512_mul_epu32(a0, b0));
                x1 = _mm512_add_epi64(
                    x1,
                    _mm512_add_epi64(_mm512_mul_epu32(a0, b1), _mm512_mul_epu32(a1, b0)),
                );
                x2 = _mm512_add_epi64(x2, _mm512_mul_epu32(a1, b1));

                let vc = _mm512_loadu_epi64(p1.add(i) as *const i64);
                let c0 = _mm512_and_si512(vc, m29);
                let c1 = _mm512_srli_epi64::<29>(vc);
                y0 = _mm512_add_epi64(y0, _mm512_mul_epu32(c0, b0));
                y1 = _mm512_add_epi64(
                    y1,
                    _mm512_add_epi64(_mm512_mul_epu32(c0, b1), _mm512_mul_epu32(c1, b0)),
                );
                y2 = _mm512_add_epi64(y2, _mm512_mul_epu32(c1, b1));
                i += 8;
            }
            t00 = t00.wrapping_add(hsum_u64_x8(x0));
            t01 = t01.wrapping_add(hsum_u64_x8(x1));
            t02 = t02.wrapping_add(hsum_u64_x8(x2));
            t10 = t10.wrapping_add(hsum_u64_x8(y0));
            t11 = t11.wrapping_add(hsum_u64_x8(y1));
            t12 = t12.wrapping_add(hsum_u64_x8(y2));
        }
        if bad_mask != 0 {
            return (super::dot_q_signed_scalar(u0, b), super::dot_q_signed_scalar(u1, b));
        }
        let mut r0 = super::fold_total_limb29_u128(t00, t01, t02);
        let mut r1 = super::fold_total_limb29_u128(t10, t11, t12);
        if i < n {
            let (mut s0, mut s1) = (0i128, 0i128);
            while i < n {
                let bv = b[i] as i128;
                s0 = s0.wrapping_add((u0[i] as i128).wrapping_mul(bv));
                s1 = s1.wrapping_add((u1[i] as i128).wrapping_mul(bv));
                i += 1;
            }
            r0 = super::addq(r0, super::reduce_i128_q(s0));
            r1 = super::addq(r1, super::reduce_i128_q(s1));
        }
        (r0, r1)
    }

    /// 8-wide signed `i8 * u64` inner product (`2` `vpmuldq` per 8 elements) for `scan_image`.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn dot_q_i8_avx512(w_row: &[i8], rho: &[u64]) -> u64 {
        let n = w_row.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let wp = w_row.as_ptr();
        let rp = rho.as_ptr();
        let (mut total0, mut total1) = (0i128, 0i128);
        let mut i = 0usize;
        while i + 8 <= n {
            let mut acc0 = _mm512_setzero_si512();
            let mut acc1 = _mm512_setzero_si512();
            let block_end = (i + 65536 * 8).min(n & !7);
            while i < block_end {
                let w_bytes = (wp.add(i) as *const [u8; 8]).read_unaligned();
                let vw = _mm512_cvtepi8_epi64(_mm_cvtsi64_si128(i64::from_le_bytes(w_bytes)));
                let vr = _mm512_loadu_epi64(rp.add(i) as *const i64);
                let r0 = _mm512_and_si512(vr, m29);
                let r1 = _mm512_srli_epi64::<29>(vr);
                acc0 = _mm512_add_epi64(acc0, _mm512_mul_epi32(vw, r0));
                acc1 = _mm512_add_epi64(acc1, _mm512_mul_epi32(vw, r1));
                i += 8;
            }
            let mut t0 = [0i64; 8];
            let mut t1 = [0i64; 8];
            _mm512_storeu_epi64(t0.as_mut_ptr(), acc0);
            _mm512_storeu_epi64(t1.as_mut_ptr(), acc1);
            for k in 0..8 {
                total0 = total0.wrapping_add(t0[k] as i128);
                total1 = total1.wrapping_add(t1[k] as i128);
            }
        }
        while i < n {
            let rv = rho[i];
            let wv = w_row[i] as i128;
            total0 = total0.wrapping_add(wv.wrapping_mul((rv & M29) as i128));
            total1 = total1.wrapping_add(wv.wrapping_mul((rv >> 29) as i128));
            i += 1;
        }
        let r0 = super::reduce_i128_q(total0);
        let r1_mod = super::reduce_i128_q(total1);
        let r1 = super::reduce_u128_q((r1_mod as u128) << 29);
        super::addq(r0, r1)
    }

    /// 8-wide zero-mul Proth-58 fold of 29-bit limb accumulators into `chat` + zeroing.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn fold_limb29_acc_add_q_zero_avx512(
        chat: &mut [u64],
        acc_lo: &mut [u64],
        acc_mid: &mut [u64],
        acc_hi: &mut [u64],
    ) {
        let n = chat.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let m30 = _mm512_set1_epi64(M30 as i64);
        let m58 = _mm512_set1_epi64(M58 as i64);
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let zero = _mm512_setzero_si512();
        let cp = chat.as_mut_ptr();
        let lp = acc_lo.as_mut_ptr();
        let mp = acc_mid.as_mut_ptr();
        let hp = acc_hi.as_mut_ptr();
        let mut i = 0usize;
        while i + 8 <= n {
            let a0 = _mm512_loadu_epi64(lp.add(i) as *const i64);
            let a1 = _mm512_loadu_epi64(mp.add(i) as *const i64);
            let a2 = _mm512_loadu_epi64(hp.add(i) as *const i64);
            let r = fold_limb29_q_x8(a0, a1, a2, m29, m30, m58, q_vec, two_q);
            let cur = _mm512_loadu_epi64(cp.add(i) as *const i64);
            _mm512_storeu_epi64(cp.add(i) as *mut i64, add_q_x8(cur, r, q_vec));
            _mm512_storeu_epi64(lp.add(i) as *mut i64, zero);
            _mm512_storeu_epi64(mp.add(i) as *mut i64, zero);
            _mm512_storeu_epi64(hp.add(i) as *mut i64, zero);
            i += 8;
        }
        if i < n {
            super::fold_limb29_acc_add_q_zero_scalar(
                &mut chat[i..],
                &mut acc_lo[i..],
                &mut acc_mid[i..],
                &mut acc_hi[i..],
            );
        }
    }

    /// Fused 8-wide Horner Phase 3 (`ell == 8`): single-ZMM `c1` Shoup accum + 8-digit ZMM adjoint MAC!
    #[target_feature(enable = "avx512f")]
    #[allow(clippy::too_many_arguments)]
    pub unsafe fn chain_phase3_ell8_fused_avx512(
        wk: &[u64],
        digp: *const u64,
        a_w: [&[u64]; 8],
        a_ws: [&[u64]; 8],
        c1p: *mut u64,
        n: usize,
        i_lo: usize,
        i_hi: usize,
        ch: usize,
        h: usize,
        rho_p: &[Vec<u64>],
        acc_lo_p: *mut u64,
        acc_mid_p: *mut u64,
        acc_hi_p: *mut u64,
    ) {
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let m29 = _mm512_set1_epi64(M29 as i64);
        let mask2n = 2 * n - 1;
        let probes = rho_p.len();
        let wkp = wk.as_ptr();

        for s0 in (i_lo..i_hi).step_by(8) {
            let mut acc_c1 = _mm512_loadu_epi64(wkp.add(s0) as *const i64);
            let mut blk = [[0u64; 8]; 8];
            for l in 0..8 {
                let dlp = digp.add(l * n + s0);
                let vdl = _mm512_loadu_epi64(dlp as *const i64);
                let vw = _mm512_loadu_epi64(a_w[l].as_ptr().add(s0) as *const i64);
                let vws = _mm512_loadu_epi64(a_ws[l].as_ptr().add(s0) as *const i64);
                let prod = mul_shoup62_lazy_x8(
                    vdl,
                    vw,
                    _mm512_srli_epi64::<32>(vw),
                    vws,
                    _mm512_srli_epi64::<32>(vws),
                );
                acc_c1 = red_q_x8(_mm512_add_epi64(acc_c1, prod), two_q);
                if probes > 0 {
                    let dl = std::slice::from_raw_parts(dlp, 8);
                    for i in 0..8 {
                        blk[i][l] = dl[i];
                    }
                }
            }
            _mm512_storeu_epi64(c1p.add(s0) as *mut i64, red_q_x8(acc_c1, q_vec));

            if probes > 0 {
                for i in 0..8 {
                    let s = s0 + i;
                    let r = (((2 * s + 1).wrapping_mul(h)) & mask2n) >> 1;
                    let so = if ch == 0 { s } else { n - 1 - s };
                    let dv = _mm512_loadu_epi64(blk[i].as_ptr() as *const i64);
                    let d0 = _mm512_and_si512(dv, m29);
                    let d1 = _mm512_srli_epi64::<29>(dv);
                    for (p_idx, rp) in rho_p.iter().enumerate() {
                        let x = *rp.get_unchecked(r);
                        let x0 = _mm512_set1_epi64((x & M29) as i64);
                        let x1 = _mm512_set1_epi64((x >> 29) as i64);
                        let off = (p_idx * n + so) * 8;
                        let lo_p = acc_lo_p.add(off);
                        let mid_p = acc_mid_p.add(off);
                        let hi_p = acc_hi_p.add(off);
                        let lo = _mm512_add_epi64(
                            _mm512_loadu_epi64(lo_p as *const i64),
                            _mm512_mul_epu32(x0, d0),
                        );
                        let mid = _mm512_add_epi64(
                            _mm512_loadu_epi64(mid_p as *const i64),
                            _mm512_add_epi64(_mm512_mul_epu32(x0, d1), _mm512_mul_epu32(x1, d0)),
                        );
                        let hi = _mm512_add_epi64(
                            _mm512_loadu_epi64(hi_p as *const i64),
                            _mm512_mul_epu32(x1, d1),
                        );
                        _mm512_storeu_epi64(lo_p as *mut i64, lo);
                        _mm512_storeu_epi64(mid_p as *mut i64, mid);
                        _mm512_storeu_epi64(hi_p as *mut i64, hi);
                    }
                }
            }
        }
    }

    /// 8-wide decryption finalize: `addq` + `center_q` + arithmetic shift `>> delta_bits`.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn decrypt_round_shift_avx512(
        phase: &[u64],
        b_star: &[u64],
        delta_bits: u32,
        out: &mut [i64],
    ) {
        let n = out.len();
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let q_half = _mm512_set1_epi64(Q_HALF as i64);
        let half = if delta_bits == 0 {
            _mm512_setzero_si512()
        } else {
            _mm512_set1_epi64(1i64 << (delta_bits - 1))
        };
        let shift_v = _mm512_set1_epi64(delta_bits as i64);
        let pp = phase.as_ptr();
        let bp = b_star.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 8 <= n {
            let v = add_q_x8(
                _mm512_loadu_epi64(pp.add(i) as *const i64),
                _mm512_loadu_epi64(bp.add(i) as *const i64),
                q_vec,
            );
            let gt = _mm512_cmpgt_epi64_mask(v, q_half);
            let cv = _mm512_mask_sub_epi64(v, gt, v, q_vec);
            let rounded = _mm512_srav_epi64(_mm512_add_epi64(cv, half), shift_v);
            _mm512_storeu_epi64(op.add(i), rounded);
            i += 8;
        }
        if i < n {
            super::decrypt_round_shift_scalar(&phase[i..], &b_star[i..], delta_bits, &mut out[i..]);
        }
    }

    /// 8-wide zero-mul Proth-58 in-place fold `a[i] = a[i] mod Q_STREAM` for arbitrary `u64`s.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn fold64_q_inplace_avx512(a: &mut [u64]) {
        let n = a.len();
        let m58 = _mm512_set1_epi64(M58 as i64);
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 8 <= n {
            let v = _mm512_loadu_epi64(ptr.add(i) as *const i64);
            _mm512_storeu_epi64(ptr.add(i) as *mut i64, fold64_q_x8(v, m58, q_vec));
            i += 8;
        }
        while i < n {
            a[i] = super::fold64_q(a[i]);
            i += 1;
        }
    }

    /// 8-wide 29-bit limb MAC `acc += x * dv` for arbitrary slice lengths (exact for up to 32 steps).
    #[target_feature(enable = "avx512f")]
    pub unsafe fn adjoint_mac_slice_limb29_avx512(
        acc_lo: &mut [u64],
        acc_mid: &mut [u64],
        acc_hi: &mut [u64],
        x: u64,
        dv: &[u64],
    ) {
        let n = dv.len();
        let m29 = _mm512_set1_epi64(M29 as i64);
        let x0 = _mm512_set1_epi64((x & M29) as i64);
        let x1 = _mm512_set1_epi64((x >> 29) as i64);
        let lp = acc_lo.as_mut_ptr();
        let mp = acc_mid.as_mut_ptr();
        let hp = acc_hi.as_mut_ptr();
        let dp = dv.as_ptr();
        let mut i = 0usize;
        while i + 8 <= n {
            let vdv = _mm512_loadu_epi64(dp.add(i) as *const i64);
            let d0 = _mm512_and_si512(vdv, m29);
            let d1 = _mm512_srli_epi64::<29>(vdv);
            let lo = _mm512_add_epi64(
                _mm512_loadu_epi64(lp.add(i) as *const i64),
                _mm512_mul_epu32(x0, d0),
            );
            let mid = _mm512_add_epi64(
                _mm512_loadu_epi64(mp.add(i) as *const i64),
                _mm512_add_epi64(_mm512_mul_epu32(x0, d1), _mm512_mul_epu32(x1, d0)),
            );
            let hi = _mm512_add_epi64(
                _mm512_loadu_epi64(hp.add(i) as *const i64),
                _mm512_mul_epu32(x1, d1),
            );
            _mm512_storeu_epi64(lp.add(i) as *mut i64, lo);
            _mm512_storeu_epi64(mp.add(i) as *mut i64, mid);
            _mm512_storeu_epi64(hp.add(i) as *mut i64, hi);
            i += 8;
        }
        if i < n {
            super::adjoint_mac_slice_limb29_scalar(
                &mut acc_lo[i..],
                &mut acc_mid[i..],
                &mut acc_hi[i..],
                x,
                &dv[i..],
            );
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn encrypt_slot_center_i16_avx512(
        mask: &[u64],
        noise: &[i64],
        x: &[i16],
        delta_bits: u32,
        out: &mut [i64],
    ) {
        let n = out.len();
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let q_half = _mm512_set1_epi64(Q_HALF as i64);
        let shift_cnt = _mm_cvtsi64_si128(delta_bits as i64);
        let mp = mask.as_ptr();
        let np = noise.as_ptr();
        let xp = x.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 8 <= n {
            let vm = _mm512_loadu_epi64(mp.add(i) as *const i64);
            let vn = _mm512_loadu_epi64(np.add(i));
            let vx = _mm512_cvtepi16_epi64(_mm_loadu_si128(xp.add(i) as *const __m128i));
            let term = _mm512_add_epi64(vn, _mm512_sll_epi64(vx, shift_cnt));
            let u = _mm512_add_epi64(_mm512_sub_epi64(two_q, vm), term);
            let r = red_q_x8(red_q_x8(u, two_q), q_vec);
            let gt = _mm512_cmpgt_epi64_mask(r, q_half);
            let cv = _mm512_mask_sub_epi64(r, gt, r, q_vec);
            _mm512_storeu_epi64(op.add(i), cv);
            i += 8;
        }
        if i < n {
            super::encrypt_slot_center_i16_scalar(&mask[i..], &noise[i..], &x[i..], delta_bits, &mut out[i..]);
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn encrypt_slot_center_i8_avx512(
        mask: &[u64],
        noise: &[i64],
        x: &[i8],
        delta_bits: u32,
        out: &mut [i64],
    ) {
        let n = out.len();
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let q_half = _mm512_set1_epi64(Q_HALF as i64);
        let shift_cnt = _mm_cvtsi64_si128(delta_bits as i64);
        let mp = mask.as_ptr();
        let np = noise.as_ptr();
        let xp = x.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 8 <= n {
            let vm = _mm512_loadu_epi64(mp.add(i) as *const i64);
            let vn = _mm512_loadu_epi64(np.add(i));
            let xb = (xp.add(i) as *const [u8; 8]).read_unaligned();
            let vx = _mm512_cvtepi8_epi64(_mm_cvtsi64_si128(i64::from_le_bytes(xb)));
            let term = _mm512_add_epi64(vn, _mm512_sll_epi64(vx, shift_cnt));
            let u = _mm512_add_epi64(_mm512_sub_epi64(two_q, vm), term);
            let r = red_q_x8(red_q_x8(u, two_q), q_vec);
            let gt = _mm512_cmpgt_epi64_mask(r, q_half);
            let cv = _mm512_mask_sub_epi64(r, gt, r, q_vec);
            _mm512_storeu_epi64(op.add(i), cv);
            i += 8;
        }
        if i < n {
            super::encrypt_slot_center_i8_scalar(&mask[i..], &noise[i..], &x[i..], delta_bits, &mut out[i..]);
        }
    }

    #[target_feature(enable = "avx512f")]
    pub unsafe fn encrypt_slot_center_zero_avx512(mask: &[u64], noise: &[i64], out: &mut [i64]) {
        let n = out.len();
        let q_vec = _mm512_set1_epi64(Q_STREAM as i64);
        let two_q = _mm512_set1_epi64(TWO_Q as i64);
        let q_half = _mm512_set1_epi64(Q_HALF as i64);
        let mp = mask.as_ptr();
        let np = noise.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 8 <= n {
            let vm = _mm512_loadu_epi64(mp.add(i) as *const i64);
            let vn = _mm512_loadu_epi64(np.add(i));
            let u = _mm512_add_epi64(_mm512_sub_epi64(two_q, vm), vn);
            let r = red_q_x8(red_q_x8(u, two_q), q_vec);
            let gt = _mm512_cmpgt_epi64_mask(r, q_half);
            let cv = _mm512_mask_sub_epi64(r, gt, r, q_vec);
            _mm512_storeu_epi64(op.add(i), cv);
            i += 8;
        }
        if i < n {
            super::encrypt_slot_center_zero_scalar(&mask[i..], &noise[i..], &mut out[i..]);
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// AVX2 x86_64 kernels (4-wide u64, radix-4 + fused t2/t1)
// ---------------------------------------------------------------------------------------------------------

#[cfg(target_arch = "x86_64")]
mod avx2 {
    use super::{
        NttQTables, PackedStageTwiddles, FOUR_Q, M29, M30, M58, Q_HALF, Q_STREAM, TWO_Q,
    };
    use core::arch::x86_64::*;

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn red_q_x4(x: __m256i, q_vec: __m256i, zero: __m256i) -> __m256i {
        let d = _mm256_sub_epi64(x, q_vec);
        let neg = _mm256_cmpgt_epi64(zero, d);
        _mm256_add_epi64(d, _mm256_and_si256(neg, q_vec))
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn add_q_x4(a: __m256i, b: __m256i, q_vec: __m256i, zero: __m256i) -> __m256i {
        red_q_x4(_mm256_add_epi64(a, b), q_vec, zero)
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn sub_q_x4(a: __m256i, b: __m256i, q_vec: __m256i, zero: __m256i) -> __m256i {
        let d = _mm256_sub_epi64(a, b);
        let neg = _mm256_cmpgt_epi64(zero, d);
        _mm256_add_epi64(d, _mm256_and_si256(neg, q_vec))
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn fold64_q_x4(v: __m256i, m58: __m256i, q_vec: __m256i, zero: __m256i) -> __m256i {
        let hi = _mm256_srli_epi64::<58>(v);
        let hi9 = _mm256_add_epi64(_mm256_slli_epi64::<3>(hi), hi);
        let r = _mm256_sub_epi64(
            _mm256_add_epi64(_mm256_and_si256(v, m58), _mm256_slli_epi64::<28>(hi9)),
            hi,
        );
        red_q_x4(r, q_vec, zero)
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn fold_limb29_q_x4(
        a0: __m256i,
        a1: __m256i,
        a2: __m256i,
        m29: __m256i,
        m30: __m256i,
        m58: __m256i,
        q_vec: __m256i,
        two_q: __m256i,
        zero: __m256i,
    ) -> __m256i {
        let t0 = _mm256_add_epi64(
            _mm256_and_si256(a0, m58),
            _mm256_slli_epi64::<29>(_mm256_and_si256(a1, m29)),
        );
        let x0 = _mm256_and_si256(t0, m58);
        let r2 = fold64_q_x4(a2, m58, q_vec, zero);
        let x1 = _mm256_add_epi64(
            _mm256_add_epi64(r2, _mm256_srli_epi64::<29>(a1)),
            _mm256_add_epi64(_mm256_srli_epi64::<58>(a0), _mm256_srli_epi64::<58>(t0)),
        );

        let lo = _mm256_and_si256(x1, m30);
        let hi = _mm256_srli_epi64::<30>(x1);
        let lo9 = _mm256_add_epi64(_mm256_slli_epi64::<3>(lo), lo);
        let hi9 = _mm256_add_epi64(_mm256_slli_epi64::<3>(hi), hi);
        let hi81 = _mm256_add_epi64(_mm256_slli_epi64::<3>(hi9), hi9);
        let s = _mm256_add_epi64(lo9, hi81);
        let s_lo = _mm256_and_si256(s, m30);
        let s_hi = _mm256_srli_epi64::<30>(s);
        let s_hi9 = _mm256_add_epi64(_mm256_slli_epi64::<3>(s_hi), s_hi);

        let pos = _mm256_add_epi64(
            _mm256_add_epi64(x0, two_q),
            _mm256_slli_epi64::<28>(_mm256_add_epi64(s_lo, s_hi9)),
        );
        let neg = _mm256_add_epi64(_mm256_add_epi64(x1, hi9), s_hi);
        let t = _mm256_sub_epi64(pos, neg);
        fold64_q_x4(t, m58, q_vec, zero)
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn mul_shoup62_lazy_x4(
        a: __m256i,
        w_lo: __m256i,
        w_hi: __m256i,
        ws_lo: __m256i,
        ws_hi: __m256i,
    ) -> __m256i {
        let a_hi = _mm256_srli_epi64::<32>(a);
        let p00 = _mm256_mul_epu32(a, ws_lo);
        let p01 = _mm256_mul_epu32(a, ws_hi);
        let p10 = _mm256_mul_epu32(a_hi, ws_lo);
        let p11 = _mm256_mul_epu32(a_hi, ws_hi);
        let mid = _mm256_add_epi64(
            _mm256_add_epi64(p01, p10),
            _mm256_srli_epi64::<32>(p00),
        );
        let q_hat = _mm256_add_epi64(
            _mm256_slli_epi64::<2>(p11),
            _mm256_srli_epi64::<30>(mid),
        );

        let aw_lo = _mm256_mul_epu32(a, w_lo);
        let aw_mid = _mm256_add_epi64(
            _mm256_mul_epu32(a, w_hi),
            _mm256_mul_epu32(a_hi, w_lo),
        );
        let aw = _mm256_add_epi64(aw_lo, _mm256_slli_epi64::<32>(aw_mid));

        // q_hat * Q_STREAM = q_hat * (2^58 - 9 * 2^28 + 1) mod 2^64
        let q9 = _mm256_add_epi64(_mm256_slli_epi64::<3>(q_hat), q_hat);
        let qq = _mm256_sub_epi64(
            _mm256_add_epi64(_mm256_slli_epi64::<58>(q_hat), q_hat),
            _mm256_slli_epi64::<28>(q9),
        );
        _mm256_sub_epi64(aw, qq)
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn mul_q_x4(
        a: __m256i,
        b: __m256i,
        m29: __m256i,
        m30: __m256i,
        m58: __m256i,
        q_vec: __m256i,
        two_q: __m256i,
        zero: __m256i,
    ) -> __m256i {
        let a0 = _mm256_and_si256(a, m29);
        let a1 = _mm256_srli_epi64::<29>(a);
        let b0 = _mm256_and_si256(b, m29);
        let b1 = _mm256_srli_epi64::<29>(b);

        let p00 = _mm256_mul_epu32(a0, b0);
        let p01 = _mm256_mul_epu32(a0, b1);
        let p10 = _mm256_mul_epu32(a1, b0);
        let p11 = _mm256_mul_epu32(a1, b1);

        let pmid = _mm256_add_epi64(p01, p10);
        let t0 = _mm256_add_epi64(p00, _mm256_slli_epi64::<29>(_mm256_and_si256(pmid, m29)));
        let x0 = _mm256_and_si256(t0, m58);
        let x1 = _mm256_add_epi64(
            _mm256_add_epi64(p11, _mm256_srli_epi64::<29>(pmid)),
            _mm256_srli_epi64::<58>(t0),
        );

        let lo = _mm256_and_si256(x1, m30);
        let hi = _mm256_srli_epi64::<30>(x1);
        let lo9 = _mm256_add_epi64(_mm256_slli_epi64::<3>(lo), lo);
        let hi9 = _mm256_add_epi64(_mm256_slli_epi64::<3>(hi), hi);
        let hi81 = _mm256_add_epi64(_mm256_slli_epi64::<3>(hi9), hi9);
        let s = _mm256_add_epi64(lo9, hi81);
        let s_lo = _mm256_and_si256(s, m30);
        let s_hi = _mm256_srli_epi64::<30>(s);
        let s_hi9 = _mm256_add_epi64(_mm256_slli_epi64::<3>(s_hi), s_hi);

        let pos = _mm256_add_epi64(
            _mm256_add_epi64(x0, two_q),
            _mm256_slli_epi64::<28>(_mm256_add_epi64(s_lo, s_hi9)),
        );
        let neg = _mm256_add_epi64(_mm256_add_epi64(x1, hi9), s_hi);
        let t = _mm256_sub_epi64(pos, neg);
        fold64_q_x4(t, m58, q_vec, zero)
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn ct_block_avx2(lo: &mut [u64], hi: &mut [u64], w: u64, ws62: u64) {
        let len = lo.len();
        debug_assert_eq!(len, hi.len());
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let w_lo = _mm256_set1_epi64x((w & 0xffff_ffff) as i64);
        let w_hi = _mm256_set1_epi64x((w >> 32) as i64);
        let ws_lo = _mm256_set1_epi64x((ws62 & 0xffff_ffff) as i64);
        let ws_hi = _mm256_set1_epi64x((ws62 >> 32) as i64);
        let lp = lo.as_mut_ptr();
        let hp = hi.as_mut_ptr();
        let mut j = 0usize;
        while j + 4 <= len {
            let x = _mm256_loadu_si256(lp.add(j) as *const __m256i);
            let y = _mm256_loadu_si256(hp.add(j) as *const __m256i);
            let u = red_q_x4(x, two_q, zero);
            let v = mul_shoup62_lazy_x4(y, w_lo, w_hi, ws_lo, ws_hi);
            _mm256_storeu_si256(lp.add(j) as *mut __m256i, _mm256_add_epi64(u, v));
            _mm256_storeu_si256(
                hp.add(j) as *mut __m256i,
                _mm256_sub_epi64(_mm256_add_epi64(u, two_q), v),
            );
            j += 4;
        }
        if j < len {
            super::ct_block_scalar(&mut lo[j..], &mut hi[j..], w, ws62);
        }
    }

    #[target_feature(enable = "avx2")]
    unsafe fn ct_radix4_block_avx2(
        blk: &mut [u64],
        q: usize,
        w0: (u64, u64),
        w1: (u64, u64),
        w2: (u64, u64),
    ) {
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let w0_lo = _mm256_set1_epi64x((w0.0 & 0xffff_ffff) as i64);
        let w0_hi = _mm256_set1_epi64x((w0.0 >> 32) as i64);
        let s0_lo = _mm256_set1_epi64x((w0.1 & 0xffff_ffff) as i64);
        let s0_hi = _mm256_set1_epi64x((w0.1 >> 32) as i64);
        let w1_lo = _mm256_set1_epi64x((w1.0 & 0xffff_ffff) as i64);
        let w1_hi = _mm256_set1_epi64x((w1.0 >> 32) as i64);
        let s1_lo = _mm256_set1_epi64x((w1.1 & 0xffff_ffff) as i64);
        let s1_hi = _mm256_set1_epi64x((w1.1 >> 32) as i64);
        let w2_lo = _mm256_set1_epi64x((w2.0 & 0xffff_ffff) as i64);
        let w2_hi = _mm256_set1_epi64x((w2.0 >> 32) as i64);
        let s2_lo = _mm256_set1_epi64x((w2.1 & 0xffff_ffff) as i64);
        let s2_hi = _mm256_set1_epi64x((w2.1 >> 32) as i64);

        let p0 = blk.as_mut_ptr();
        let p1 = p0.add(q);
        let p2 = p0.add(2 * q);
        let p3 = p0.add(3 * q);
        let mut j = 0usize;
        while j + 4 <= q {
            let x0 = _mm256_loadu_si256(p0.add(j) as *const __m256i);
            let x1 = _mm256_loadu_si256(p1.add(j) as *const __m256i);
            let x2 = _mm256_loadu_si256(p2.add(j) as *const __m256i);
            let x3 = _mm256_loadu_si256(p3.add(j) as *const __m256i);

            let t0 = red_q_x4(x0, two_q, zero);
            let v2 = mul_shoup62_lazy_x4(x2, w0_lo, w0_hi, s0_lo, s0_hi);
            let v3 = mul_shoup62_lazy_x4(x3, w0_lo, w0_hi, s0_lo, s0_hi);

            let u0 = red_q_x4(_mm256_add_epi64(t0, v2), two_q, zero);
            let u2 = red_q_x4(_mm256_sub_epi64(_mm256_add_epi64(t0, two_q), v2), two_q, zero);
            let u1 = _mm256_add_epi64(x1, v3);
            let u3 = _mm256_sub_epi64(_mm256_add_epi64(x1, two_q), v3);

            let z1 = mul_shoup62_lazy_x4(u1, w1_lo, w1_hi, s1_lo, s1_hi);
            let z3 = mul_shoup62_lazy_x4(u3, w2_lo, w2_hi, s2_lo, s2_hi);

            _mm256_storeu_si256(p0.add(j) as *mut __m256i, _mm256_add_epi64(u0, z1));
            _mm256_storeu_si256(
                p1.add(j) as *mut __m256i,
                _mm256_sub_epi64(_mm256_add_epi64(u0, two_q), z1),
            );
            _mm256_storeu_si256(p2.add(j) as *mut __m256i, _mm256_add_epi64(u2, z3));
            _mm256_storeu_si256(
                p3.add(j) as *mut __m256i,
                _mm256_sub_epi64(_mm256_add_epi64(u2, two_q), z3),
            );
            j += 4;
        }
    }

    /// Fused `half == 2` + `half == 1` forward tail in registers (1 load + 1 store per 8 elements).
    #[target_feature(enable = "avx2")]
    unsafe fn ct_stage_t2_t1_final_avx2(a: &mut [u64], t: &NttQTables) {
        let n = a.len();
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let ptr = a.as_mut_ptr();
        let w2_lo_p = t.fwd_t2.w_lo.as_ptr();
        let w2_hi_p = t.fwd_t2.w_hi.as_ptr();
        let s2_lo_p = t.fwd_t2.ws_lo.as_ptr();
        let s2_hi_p = t.fwd_t2.ws_hi.as_ptr();
        let w1_lo_p = t.fwd_t1_nat.w_lo.as_ptr();
        let w1_hi_p = t.fwd_t1_nat.w_hi.as_ptr();
        let s1_lo_p = t.fwd_t1_nat.ws_lo.as_ptr();
        let s1_hi_p = t.fwd_t1_nat.ws_hi.as_ptr();
        let mut i = 0usize;
        let mut t_off = 0usize;
        while i + 8 <= n {
            let v0 = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            let v1 = _mm256_loadu_si256(ptr.add(i + 4) as *const __m256i);
            let x2 = _mm256_permute2x128_si256::<0x20>(v0, v1);
            let y2 = _mm256_permute2x128_si256::<0x31>(v0, v1);
            let u2 = red_q_x4(x2, two_q, zero);
            let p2 = mul_shoup62_lazy_x4(
                y2,
                _mm256_loadu_si256(w2_lo_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(w2_hi_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(s2_lo_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(s2_hi_p.add(t_off) as *const __m256i),
            );
            let x2p = _mm256_add_epi64(u2, p2);
            let y2p = _mm256_sub_epi64(_mm256_add_epi64(u2, two_q), p2);

            let x1 = _mm256_unpacklo_epi64(x2p, y2p);
            let y1 = _mm256_unpackhi_epi64(x2p, y2p);
            let u1 = red_q_x4(x1, two_q, zero);
            let p1 = mul_shoup62_lazy_x4(
                y1,
                _mm256_loadu_si256(w1_lo_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(w1_hi_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(s1_lo_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(s1_hi_p.add(t_off) as *const __m256i),
            );
            let x1p = red_q_x4(red_q_x4(_mm256_add_epi64(u1, p1), two_q, zero), q_vec, zero);
            let y1p = red_q_x4(
                red_q_x4(_mm256_sub_epi64(_mm256_add_epi64(u1, two_q), p1), two_q, zero),
                q_vec,
                zero,
            );

            let z0 = _mm256_unpacklo_epi64(x1p, y1p);
            let z1 = _mm256_unpackhi_epi64(x1p, y1p);
            let o0 = _mm256_permute2x128_si256::<0x20>(z0, z1);
            let o1 = _mm256_permute2x128_si256::<0x31>(z0, z1);
            _mm256_storeu_si256(ptr.add(i) as *mut __m256i, o0);
            _mm256_storeu_si256(ptr.add(i + 4) as *mut __m256i, o1);
            i += 8;
            t_off += 4;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn forward_bitrev_avx2(a: &mut [u64], t: &NttQTables) {
        let n = t.n;
        assert_eq!(a.len(), n);
        if n < 8 {
            super::forward_bitrev_scalar(a, t);
            return;
        }
        let (mut half, mut m) = (n >> 1, 1usize);
        // Stages down to half == 4; if count is odd, do 1 radix-2 stage first.
        if (half.trailing_zeros() & 1) == 0 {
            for (blk, &(w, ws)) in a.chunks_exact_mut(2 * half).zip(&t.fwd_tw[m..2 * m]) {
                let (lo, hi) = blk.split_at_mut(half);
                ct_block_avx2(lo, hi, w, ws);
            }
            m <<= 1;
            half >>= 1;
        }
        while half >= 8 {
            let q = half >> 1;
            let m2 = m << 1;
            for (bi, blk) in a.chunks_exact_mut(4 * q).enumerate() {
                ct_radix4_block_avx2(
                    blk,
                    q,
                    t.fwd_tw[m + bi],
                    t.fwd_tw[m2 + 2 * bi],
                    t.fwd_tw[m2 + 2 * bi + 1],
                );
            }
            m <<= 2;
            half >>= 2;
        }
        ct_stage_t2_t1_final_avx2(a, t);
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn gs_block_avx2(lo: &mut [u64], hi: &mut [u64], w: u64, ws62: u64) {
        let len = lo.len();
        debug_assert_eq!(len, hi.len());
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let w_lo = _mm256_set1_epi64x((w & 0xffff_ffff) as i64);
        let w_hi = _mm256_set1_epi64x((w >> 32) as i64);
        let ws_lo = _mm256_set1_epi64x((ws62 & 0xffff_ffff) as i64);
        let ws_hi = _mm256_set1_epi64x((ws62 >> 32) as i64);
        let lp = lo.as_mut_ptr();
        let hp = hi.as_mut_ptr();
        let mut j = 0usize;
        while j + 4 <= len {
            let u = _mm256_loadu_si256(lp.add(j) as *const __m256i);
            let v = _mm256_loadu_si256(hp.add(j) as *const __m256i);
            let xp = red_q_x4(_mm256_add_epi64(u, v), two_q, zero);
            let diff = _mm256_sub_epi64(_mm256_add_epi64(u, two_q), v);
            let yp = mul_shoup62_lazy_x4(diff, w_lo, w_hi, ws_lo, ws_hi);
            _mm256_storeu_si256(lp.add(j) as *mut __m256i, xp);
            _mm256_storeu_si256(hp.add(j) as *mut __m256i, yp);
            j += 4;
        }
        if j < len {
            super::gs_block_scalar(&mut lo[j..], &mut hi[j..], w, ws62);
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn gs_last_scaled_block_avx2(
        lo: &mut [u64],
        hi: &mut [u64],
        n_inv: (u64, u64),
        w1_n_inv: (u64, u64),
    ) {
        let len = lo.len();
        debug_assert_eq!(len, hi.len());
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let ni_lo = _mm256_set1_epi64x((n_inv.0 & 0xffff_ffff) as i64);
        let ni_hi = _mm256_set1_epi64x((n_inv.0 >> 32) as i64);
        let nis_lo = _mm256_set1_epi64x((n_inv.1 & 0xffff_ffff) as i64);
        let nis_hi = _mm256_set1_epi64x((n_inv.1 >> 32) as i64);
        let wn_lo = _mm256_set1_epi64x((w1_n_inv.0 & 0xffff_ffff) as i64);
        let wn_hi = _mm256_set1_epi64x((w1_n_inv.0 >> 32) as i64);
        let wns_lo = _mm256_set1_epi64x((w1_n_inv.1 & 0xffff_ffff) as i64);
        let wns_hi = _mm256_set1_epi64x((w1_n_inv.1 >> 32) as i64);
        let lp = lo.as_mut_ptr();
        let hp = hi.as_mut_ptr();
        let mut j = 0usize;
        while j + 4 <= len {
            let u = _mm256_loadu_si256(lp.add(j) as *const __m256i);
            let v = _mm256_loadu_si256(hp.add(j) as *const __m256i);
            let sum = _mm256_add_epi64(u, v);
            let diff = _mm256_sub_epi64(_mm256_add_epi64(u, two_q), v);
            let xp = red_q_x4(mul_shoup62_lazy_x4(sum, ni_lo, ni_hi, nis_lo, nis_hi), q_vec, zero);
            let yp = red_q_x4(mul_shoup62_lazy_x4(diff, wn_lo, wn_hi, wns_lo, wns_hi), q_vec, zero);
            _mm256_storeu_si256(lp.add(j) as *mut __m256i, xp);
            _mm256_storeu_si256(hp.add(j) as *mut __m256i, yp);
            j += 4;
        }
        if j < len {
            super::gs_last_scaled_block_scalar(&mut lo[j..], &mut hi[j..], n_inv, w1_n_inv);
        }
    }

    #[target_feature(enable = "avx2")]
    unsafe fn gs_radix4_block_avx2(
        blk: &mut [u64],
        q: usize,
        w0: (u64, u64),
        w1: (u64, u64),
        w2: (u64, u64),
    ) {
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let four_q = _mm256_set1_epi64x(FOUR_Q as i64);
        let zero = _mm256_setzero_si256();
        let w0_lo = _mm256_set1_epi64x((w0.0 & 0xffff_ffff) as i64);
        let w0_hi = _mm256_set1_epi64x((w0.0 >> 32) as i64);
        let s0_lo = _mm256_set1_epi64x((w0.1 & 0xffff_ffff) as i64);
        let s0_hi = _mm256_set1_epi64x((w0.1 >> 32) as i64);
        let w1_lo = _mm256_set1_epi64x((w1.0 & 0xffff_ffff) as i64);
        let w1_hi = _mm256_set1_epi64x((w1.0 >> 32) as i64);
        let s1_lo = _mm256_set1_epi64x((w1.1 & 0xffff_ffff) as i64);
        let s1_hi = _mm256_set1_epi64x((w1.1 >> 32) as i64);
        let w2_lo = _mm256_set1_epi64x((w2.0 & 0xffff_ffff) as i64);
        let w2_hi = _mm256_set1_epi64x((w2.0 >> 32) as i64);
        let s2_lo = _mm256_set1_epi64x((w2.1 & 0xffff_ffff) as i64);
        let s2_hi = _mm256_set1_epi64x((w2.1 >> 32) as i64);

        let p0 = blk.as_mut_ptr();
        let p1 = p0.add(q);
        let p2 = p0.add(2 * q);
        let p3 = p0.add(3 * q);
        let mut j = 0usize;
        while j + 4 <= q {
            let x0 = _mm256_loadu_si256(p0.add(j) as *const __m256i);
            let x1 = _mm256_loadu_si256(p1.add(j) as *const __m256i);
            let x2 = _mm256_loadu_si256(p2.add(j) as *const __m256i);
            let x3 = _mm256_loadu_si256(p3.add(j) as *const __m256i);

            let u0 = _mm256_add_epi64(x0, x1);
            let u1 = mul_shoup62_lazy_x4(
                _mm256_sub_epi64(_mm256_add_epi64(x0, two_q), x1),
                w0_lo, w0_hi, s0_lo, s0_hi,
            );
            let u2 = _mm256_add_epi64(x2, x3);
            let u3 = mul_shoup62_lazy_x4(
                _mm256_sub_epi64(_mm256_add_epi64(x2, two_q), x3),
                w1_lo, w1_hi, s1_lo, s1_hi,
            );

            let o0 = red_q_x4(red_q_x4(_mm256_add_epi64(u0, u2), four_q, zero), two_q, zero);
            let o2 = mul_shoup62_lazy_x4(
                _mm256_sub_epi64(_mm256_add_epi64(u0, four_q), u2),
                w2_lo, w2_hi, s2_lo, s2_hi,
            );
            let o1 = red_q_x4(_mm256_add_epi64(u1, u3), two_q, zero);
            let o3 = mul_shoup62_lazy_x4(
                _mm256_sub_epi64(_mm256_add_epi64(u1, two_q), u3),
                w2_lo, w2_hi, s2_lo, s2_hi,
            );

            _mm256_storeu_si256(p0.add(j) as *mut __m256i, o0);
            _mm256_storeu_si256(p1.add(j) as *mut __m256i, o1);
            _mm256_storeu_si256(p2.add(j) as *mut __m256i, o2);
            _mm256_storeu_si256(p3.add(j) as *mut __m256i, o3);
            j += 4;
        }
    }

    #[target_feature(enable = "avx2")]
    unsafe fn gs_last_radix4_scaled_block_avx2(
        a: &mut [u64],
        w0: (u64, u64),
        w1: (u64, u64),
        n_inv: (u64, u64),
        w1_n_inv: (u64, u64),
    ) {
        let q = a.len() >> 2;
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let four_q = _mm256_set1_epi64x(FOUR_Q as i64);
        let zero = _mm256_setzero_si256();
        let w0_lo = _mm256_set1_epi64x((w0.0 & 0xffff_ffff) as i64);
        let w0_hi = _mm256_set1_epi64x((w0.0 >> 32) as i64);
        let s0_lo = _mm256_set1_epi64x((w0.1 & 0xffff_ffff) as i64);
        let s0_hi = _mm256_set1_epi64x((w0.1 >> 32) as i64);
        let w1_lo = _mm256_set1_epi64x((w1.0 & 0xffff_ffff) as i64);
        let w1_hi = _mm256_set1_epi64x((w1.0 >> 32) as i64);
        let s1_lo = _mm256_set1_epi64x((w1.1 & 0xffff_ffff) as i64);
        let s1_hi = _mm256_set1_epi64x((w1.1 >> 32) as i64);
        let ni_lo = _mm256_set1_epi64x((n_inv.0 & 0xffff_ffff) as i64);
        let ni_hi = _mm256_set1_epi64x((n_inv.0 >> 32) as i64);
        let nis_lo = _mm256_set1_epi64x((n_inv.1 & 0xffff_ffff) as i64);
        let nis_hi = _mm256_set1_epi64x((n_inv.1 >> 32) as i64);
        let wn_lo = _mm256_set1_epi64x((w1_n_inv.0 & 0xffff_ffff) as i64);
        let wn_hi = _mm256_set1_epi64x((w1_n_inv.0 >> 32) as i64);
        let wns_lo = _mm256_set1_epi64x((w1_n_inv.1 & 0xffff_ffff) as i64);
        let wns_hi = _mm256_set1_epi64x((w1_n_inv.1 >> 32) as i64);

        let p0 = a.as_mut_ptr();
        let p1 = p0.add(q);
        let p2 = p0.add(2 * q);
        let p3 = p0.add(3 * q);
        let mut j = 0usize;
        while j + 4 <= q {
            let x0 = _mm256_loadu_si256(p0.add(j) as *const __m256i);
            let x1 = _mm256_loadu_si256(p1.add(j) as *const __m256i);
            let x2 = _mm256_loadu_si256(p2.add(j) as *const __m256i);
            let x3 = _mm256_loadu_si256(p3.add(j) as *const __m256i);

            let u0 = _mm256_add_epi64(x0, x1);
            let u1 = mul_shoup62_lazy_x4(
                _mm256_sub_epi64(_mm256_add_epi64(x0, two_q), x1),
                w0_lo, w0_hi, s0_lo, s0_hi,
            );
            let u2 = _mm256_add_epi64(x2, x3);
            let u3 = mul_shoup62_lazy_x4(
                _mm256_sub_epi64(_mm256_add_epi64(x2, two_q), x3),
                w1_lo, w1_hi, s1_lo, s1_hi,
            );

            let o0 = red_q_x4(
                mul_shoup62_lazy_x4(_mm256_add_epi64(u0, u2), ni_lo, ni_hi, nis_lo, nis_hi),
                q_vec,
                zero,
            );
            let o2 = red_q_x4(
                mul_shoup62_lazy_x4(
                    _mm256_sub_epi64(_mm256_add_epi64(u0, four_q), u2),
                    wn_lo, wn_hi, wns_lo, wns_hi,
                ),
                q_vec,
                zero,
            );
            let o1 = red_q_x4(
                mul_shoup62_lazy_x4(_mm256_add_epi64(u1, u3), ni_lo, ni_hi, nis_lo, nis_hi),
                q_vec,
                zero,
            );
            let o3 = red_q_x4(
                mul_shoup62_lazy_x4(
                    _mm256_sub_epi64(_mm256_add_epi64(u1, two_q), u3),
                    wn_lo, wn_hi, wns_lo, wns_hi,
                ),
                q_vec,
                zero,
            );

            _mm256_storeu_si256(p0.add(j) as *mut __m256i, o0);
            _mm256_storeu_si256(p1.add(j) as *mut __m256i, o1);
            _mm256_storeu_si256(p2.add(j) as *mut __m256i, o2);
            _mm256_storeu_si256(p3.add(j) as *mut __m256i, o3);
            j += 4;
        }
    }

    #[target_feature(enable = "avx2")]
    unsafe fn gs_stage_t1_t2_avx2(a: &mut [u64], t: &NttQTables) {
        let n = a.len();
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let ptr = a.as_mut_ptr();
        let w1_lo_p = t.inv_t1_nat.w_lo.as_ptr();
        let w1_hi_p = t.inv_t1_nat.w_hi.as_ptr();
        let s1_lo_p = t.inv_t1_nat.ws_lo.as_ptr();
        let s1_hi_p = t.inv_t1_nat.ws_hi.as_ptr();
        let w2_lo_p = t.inv_t2.w_lo.as_ptr();
        let w2_hi_p = t.inv_t2.w_hi.as_ptr();
        let s2_lo_p = t.inv_t2.ws_lo.as_ptr();
        let s2_hi_p = t.inv_t2.ws_hi.as_ptr();
        let mut i = 0usize;
        let mut t_off = 0usize;
        while i + 8 <= n {
            let v0 = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            let v1 = _mm256_loadu_si256(ptr.add(i + 4) as *const __m256i);
            let z0 = _mm256_permute2x128_si256::<0x20>(v0, v1);
            let z1 = _mm256_permute2x128_si256::<0x31>(v0, v1);
            let u1 = _mm256_unpacklo_epi64(z0, z1);
            let y1 = _mm256_unpackhi_epi64(z0, z1);
            let u1p = red_q_x4(_mm256_add_epi64(u1, y1), two_q, zero);
            let y1p = mul_shoup62_lazy_x4(
                _mm256_sub_epi64(_mm256_add_epi64(u1, two_q), y1),
                _mm256_loadu_si256(w1_lo_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(w1_hi_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(s1_lo_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(s1_hi_p.add(t_off) as *const __m256i),
            );

            let u2 = _mm256_unpacklo_epi64(u1p, y1p);
            let y2 = _mm256_unpackhi_epi64(u1p, y1p);
            let u2p = red_q_x4(_mm256_add_epi64(u2, y2), two_q, zero);
            let y2p = mul_shoup62_lazy_x4(
                _mm256_sub_epi64(_mm256_add_epi64(u2, two_q), y2),
                _mm256_loadu_si256(w2_lo_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(w2_hi_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(s2_lo_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(s2_hi_p.add(t_off) as *const __m256i),
            );

            let o0 = _mm256_permute2x128_si256::<0x20>(u2p, y2p);
            let o1 = _mm256_permute2x128_si256::<0x31>(u2p, y2p);
            _mm256_storeu_si256(ptr.add(i) as *mut __m256i, o0);
            _mm256_storeu_si256(ptr.add(i + 4) as *mut __m256i, o1);
            i += 8;
            t_off += 4;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn gs_stage_t1_slice_avx2(a: &mut [u64], tw: &PackedStageTwiddles, tw_start: usize) {
        let n = a.len();
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let ptr = a.as_mut_ptr();
        let wl_p = tw.w_lo.as_ptr().add(tw_start);
        let wh_p = tw.w_hi.as_ptr().add(tw_start);
        let sl_p = tw.ws_lo.as_ptr().add(tw_start);
        let sh_p = tw.ws_hi.as_ptr().add(tw_start);
        let mut i = 0usize;
        let mut t_off = 0usize;
        while i + 8 <= n {
            let v0 = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            let v1 = _mm256_loadu_si256(ptr.add(i + 4) as *const __m256i);
            let u = _mm256_unpacklo_epi64(v0, v1);
            let v = _mm256_unpackhi_epi64(v0, v1);
            let xp = red_q_x4(_mm256_add_epi64(u, v), two_q, zero);
            let diff = _mm256_sub_epi64(_mm256_add_epi64(u, two_q), v);
            let yp = mul_shoup62_lazy_x4(
                diff,
                _mm256_loadu_si256(wl_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(wh_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(sl_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(sh_p.add(t_off) as *const __m256i),
            );
            _mm256_storeu_si256(ptr.add(i) as *mut __m256i, _mm256_unpacklo_epi64(xp, yp));
            _mm256_storeu_si256(ptr.add(i + 4) as *mut __m256i, _mm256_unpackhi_epi64(xp, yp));
            i += 8;
            t_off += 4;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn gs_stage_t2_slice_avx2(a: &mut [u64], tw: &PackedStageTwiddles, tw_start: usize) {
        let n = a.len();
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let ptr = a.as_mut_ptr();
        let wl_p = tw.w_lo.as_ptr().add(tw_start);
        let wh_p = tw.w_hi.as_ptr().add(tw_start);
        let sl_p = tw.ws_lo.as_ptr().add(tw_start);
        let sh_p = tw.ws_hi.as_ptr().add(tw_start);
        let mut i = 0usize;
        let mut t_off = 0usize;
        while i + 8 <= n {
            let v0 = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            let v1 = _mm256_loadu_si256(ptr.add(i + 4) as *const __m256i);
            let u = _mm256_permute2x128_si256::<0x20>(v0, v1);
            let v = _mm256_permute2x128_si256::<0x31>(v0, v1);
            let xp = red_q_x4(_mm256_add_epi64(u, v), two_q, zero);
            let diff = _mm256_sub_epi64(_mm256_add_epi64(u, two_q), v);
            let yp = mul_shoup62_lazy_x4(
                diff,
                _mm256_loadu_si256(wl_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(wh_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(sl_p.add(t_off) as *const __m256i),
                _mm256_loadu_si256(sh_p.add(t_off) as *const __m256i),
            );
            _mm256_storeu_si256(ptr.add(i) as *mut __m256i, _mm256_permute2x128_si256::<0x20>(xp, yp));
            _mm256_storeu_si256(ptr.add(i + 4) as *mut __m256i, _mm256_permute2x128_si256::<0x31>(xp, yp));
            i += 8;
            t_off += 4;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn inverse_bitrev_unscaled_lazy_avx2(a: &mut [u64], t: &NttQTables) {
        let n = t.n;
        assert_eq!(a.len(), n);
        if n < 8 {
            super::inverse_bitrev_unscaled_lazy_scalar(a, t);
            return;
        }
        gs_stage_t1_t2_avx2(a, t);
        let mut half = 4usize;
        let mut m = n >> 2;
        while m >= 4 {
            let h1 = m >> 1;
            let h2 = m >> 2;
            for (bi, blk) in a.chunks_exact_mut(4 * half).enumerate() {
                gs_radix4_block_avx2(
                    blk,
                    half,
                    t.inv_tw[h1 + 2 * bi],
                    t.inv_tw[h1 + 2 * bi + 1],
                    t.inv_tw[h2 + bi],
                );
            }
            half <<= 2;
            m = h2;
        }
        if m == 2 {
            let (lo, hi) = a.split_at_mut(half);
            let (w, ws) = t.inv_tw[1];
            gs_block_avx2(lo, hi, w, ws);
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn inverse_bitrev_scaled_avx2(a: &mut [u64], t: &NttQTables) {
        let n = t.n;
        assert_eq!(a.len(), n);
        if n < 8 {
            super::inverse_bitrev_scaled_scalar(a, t);
            return;
        }
        gs_stage_t1_t2_avx2(a, t);
        let mut half = 4usize;
        let mut m = n >> 2;
        if m >= 8 && (m.trailing_zeros() & 1) == 1 {
            let h = m >> 1;
            for (blk, &(w, ws)) in a.chunks_exact_mut(2 * half).zip(&t.inv_tw[h..m]) {
                let (lo, hi) = blk.split_at_mut(half);
                gs_block_avx2(lo, hi, w, ws);
            }
            half <<= 1;
            m = h;
        }
        while m > 4 {
            let h1 = m >> 1;
            let h2 = m >> 2;
            for (bi, blk) in a.chunks_exact_mut(4 * half).enumerate() {
                gs_radix4_block_avx2(
                    blk,
                    half,
                    t.inv_tw[h1 + 2 * bi],
                    t.inv_tw[h1 + 2 * bi + 1],
                    t.inv_tw[h2 + bi],
                );
            }
            half <<= 2;
            m = h2;
        }
        if m == 4 {
            gs_last_radix4_scaled_block_avx2(a, t.inv_tw[2], t.inv_tw[3], t.n_inv, t.w1_n_inv);
        } else {
            let (lo, hi) = a.split_at_mut(half);
            gs_last_scaled_block_avx2(lo, hi, t.n_inv, t.w1_n_inv);
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn pointwise_mul_q_avx2(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vb = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            let prod = mul_q_x4(va, vb, m29, m30, m58, q_vec, two_q, zero);
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, prod);
            i += 4;
        }
        while i < n {
            out[i] = super::mulq(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn pointwise_mul_shoup_lazy_inplace_avx2(a: &mut [u64], w: &[u64], ws62: &[u64]) {
        let n = a.len();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vw = _mm256_loadu_si256(w.as_ptr().add(i) as *const __m256i);
            let vws = _mm256_loadu_si256(ws62.as_ptr().add(i) as *const __m256i);
            let prod = mul_shoup62_lazy_x4(
                va,
                vw,
                _mm256_srli_epi64::<32>(vw),
                vws,
                _mm256_srli_epi64::<32>(vws),
            );
            _mm256_storeu_si256(a.as_mut_ptr().add(i) as *mut __m256i, prod);
            i += 4;
        }
        while i < n {
            a[i] = super::mul_shoup62_lazy(a[i], w[i], ws62[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn pointwise_mul_shoup_q_avx2(a: &[u64], w: &[u64], ws62: &[u64], out: &mut [u64]) {
        let n = out.len();
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vw = _mm256_loadu_si256(w.as_ptr().add(i) as *const __m256i);
            let vws = _mm256_loadu_si256(ws62.as_ptr().add(i) as *const __m256i);
            let prod = red_q_x4(
                mul_shoup62_lazy_x4(
                    va,
                    vw,
                    _mm256_srli_epi64::<32>(vw),
                    vws,
                    _mm256_srli_epi64::<32>(vws),
                ),
                q_vec,
                zero,
            );
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, prod);
            i += 4;
        }
        while i < n {
            out[i] = super::mul_shoup62_q(a[i], w[i], ws62[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn pointwise_dot2_q_avx2(a1: &[u64], s1: &[u64], a2: &[u64], s2: &[u64], out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let p1 = mul_q_x4(
                _mm256_loadu_si256(a1.as_ptr().add(i) as *const __m256i),
                _mm256_loadu_si256(s1.as_ptr().add(i) as *const __m256i),
                m29, m30, m58, q_vec, two_q, zero,
            );
            let p2 = mul_q_x4(
                _mm256_loadu_si256(a2.as_ptr().add(i) as *const __m256i),
                _mm256_loadu_si256(s2.as_ptr().add(i) as *const __m256i),
                m29, m30, m58, q_vec, two_q, zero,
            );
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i) as *mut __m256i,
                add_q_x4(p1, p2, q_vec, zero),
            );
            i += 4;
        }
        while i < n {
            out[i] = super::addq(super::mulq(a1[i], s1[i]), super::mulq(a2[i], s2[i]));
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn pointwise_dot2_shoup_lazy_avx2(
        a1: &[u64],
        w1: &[u64],
        ws1: &[u64],
        a2: &[u64],
        w2: &[u64],
        ws2: &[u64],
        out: &mut [u64],
    ) {
        let n = out.len();
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let vw1 = _mm256_loadu_si256(w1.as_ptr().add(i) as *const __m256i);
            let vws1 = _mm256_loadu_si256(ws1.as_ptr().add(i) as *const __m256i);
            let p1 = mul_shoup62_lazy_x4(
                _mm256_loadu_si256(a1.as_ptr().add(i) as *const __m256i),
                vw1,
                _mm256_srli_epi64::<32>(vw1),
                vws1,
                _mm256_srli_epi64::<32>(vws1),
            );
            let vw2 = _mm256_loadu_si256(w2.as_ptr().add(i) as *const __m256i);
            let vws2 = _mm256_loadu_si256(ws2.as_ptr().add(i) as *const __m256i);
            let p2 = mul_shoup62_lazy_x4(
                _mm256_loadu_si256(a2.as_ptr().add(i) as *const __m256i),
                vw2,
                _mm256_srli_epi64::<32>(vw2),
                vws2,
                _mm256_srli_epi64::<32>(vws2),
            );
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i) as *mut __m256i,
                red_q_x4(_mm256_add_epi64(p1, p2), two_q, zero),
            );
            i += 4;
        }
        while i < n {
            let p1 = super::mul_shoup62_lazy(a1[i], w1[i], ws1[i]);
            let p2 = super::mul_shoup62_lazy(a2[i], w2[i], ws2[i]);
            out[i] = super::red_2q(p1.wrapping_add(p2));
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn pointwise_decrypt_phase_q_avx2(a1: &[u64], a2: &[u64], u_hat: &[u64], out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va1 = _mm256_loadu_si256(a1.as_ptr().add(i) as *const __m256i);
            let va2 = _mm256_loadu_si256(a2.as_ptr().add(i) as *const __m256i);
            let vu = _mm256_loadu_si256(u_hat.as_ptr().add(i) as *const __m256i);
            let vu_rev_raw = _mm256_loadu_si256(u_hat.as_ptr().add(n - i - 4) as *const __m256i);
            let vu_rev = _mm256_permute4x64_epi64::<0x1B>(vu_rev_raw);
            let p1 = mul_q_x4(va1, vu, m29, m30, m58, q_vec, two_q, zero);
            let p2 = mul_q_x4(va2, vu_rev, m29, m30, m58, q_vec, two_q, zero);
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i) as *mut __m256i,
                add_q_x4(p1, p2, q_vec, zero),
            );
            i += 4;
        }
        while i < n {
            out[i] = super::addq(
                super::mulq(a1[i], u_hat[i]),
                super::mulq(a2[i], u_hat[n - 1 - i]),
            );
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn pointwise_mul_shoup_acc_lazy_avx2(acc: &mut [u64], x: &[u64], w: &[u64], ws62: &[u64]) {
        let n = acc.len();
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(acc.as_ptr().add(i) as *const __m256i);
            let vx = _mm256_loadu_si256(x.as_ptr().add(i) as *const __m256i);
            let vw = _mm256_loadu_si256(w.as_ptr().add(i) as *const __m256i);
            let vws = _mm256_loadu_si256(ws62.as_ptr().add(i) as *const __m256i);
            let prod = mul_shoup62_lazy_x4(
                vx,
                vw,
                _mm256_srli_epi64::<32>(vw),
                vws,
                _mm256_srli_epi64::<32>(vws),
            );
            let sum = red_q_x4(_mm256_add_epi64(va, prod), two_q, zero);
            _mm256_storeu_si256(acc.as_mut_ptr().add(i) as *mut __m256i, sum);
            i += 4;
        }
        while i < n {
            acc[i] = super::red_2q(acc[i].wrapping_add(super::mul_shoup62_lazy(x[i], w[i], ws62[i])));
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn mul_scalar_shoup_q_inplace_avx2(a: &mut [u64], w: u64, ws62: u64) {
        let n = a.len();
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let zero = _mm256_setzero_si256();
        let w_lo = _mm256_set1_epi64x((w & 0xffff_ffff) as i64);
        let w_hi = _mm256_set1_epi64x((w >> 32) as i64);
        let ws_lo = _mm256_set1_epi64x((ws62 & 0xffff_ffff) as i64);
        let ws_hi = _mm256_set1_epi64x((ws62 >> 32) as i64);
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let prod = red_q_x4(mul_shoup62_lazy_x4(va, w_lo, w_hi, ws_lo, ws_hi), q_vec, zero);
            _mm256_storeu_si256(a.as_mut_ptr().add(i) as *mut __m256i, prod);
            i += 4;
        }
        while i < n {
            a[i] = super::mul_shoup62_q(a[i], w, ws62);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn fwht_block_q_avx2(chunk: &mut [u64]) {
        let block = chunk.len();
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let zero = _mm256_setzero_si256();
        let mut h = 1usize;
        while h < block && h < 4 {
            let mut base = 0usize;
            while base < block {
                for i in base..base + h {
                    let (a, b) = (chunk[i], chunk[i + h]);
                    chunk[i] = super::addq(a, b);
                    chunk[i + h] = if a >= b {
                        a.wrapping_sub(b)
                    } else {
                        a.wrapping_add(Q_STREAM).wrapping_sub(b)
                    };
                }
                base += 2 * h;
            }
            h <<= 1;
        }
        let ptr = chunk.as_mut_ptr();
        while h < block {
            let mut base = 0usize;
            while base < block {
                let mut i = 0usize;
                while i + 4 <= h {
                    let va = _mm256_loadu_si256(ptr.add(base + i) as *const __m256i);
                    let vb = _mm256_loadu_si256(ptr.add(base + i + h) as *const __m256i);
                    _mm256_storeu_si256(ptr.add(base + i) as *mut __m256i, add_q_x4(va, vb, q_vec, zero));
                    _mm256_storeu_si256(ptr.add(base + i + h) as *mut __m256i, sub_q_x4(va, vb, q_vec, zero));
                    i += 4;
                }
                base += 2 * h;
            }
            h <<= 1;
        }
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn hsum_u64_x4(v: __m256i) -> u128 {
        let mut tmp = [0u64; 4];
        _mm256_storeu_si256(tmp.as_mut_ptr() as *mut __m256i, v);
        (tmp[0] as u128) + (tmp[1] as u128) + (tmp[2] as u128) + (tmp[3] as u128)
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_q_avx2(a: &[u64], b: &[u64]) -> u64 {
        let n = a.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let ap = a.as_ptr();
        let bp = b.as_ptr();
        let (mut total0, mut total1, mut total2) = (0u128, 0u128, 0u128);
        let mut i = 0usize;
        while i + 4 <= n {
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            let mut acc2 = _mm256_setzero_si256();
            let block_end = (i + 32 * 4).min(n & !3);
            while i < block_end {
                let va = _mm256_loadu_si256(ap.add(i) as *const __m256i);
                let vb = _mm256_loadu_si256(bp.add(i) as *const __m256i);
                let a0 = _mm256_and_si256(va, m29);
                let a1 = _mm256_srli_epi64::<29>(va);
                let b0 = _mm256_and_si256(vb, m29);
                let b1 = _mm256_srli_epi64::<29>(vb);
                acc0 = _mm256_add_epi64(acc0, _mm256_mul_epu32(a0, b0));
                acc1 = _mm256_add_epi64(
                    acc1,
                    _mm256_add_epi64(_mm256_mul_epu32(a0, b1), _mm256_mul_epu32(a1, b0)),
                );
                acc2 = _mm256_add_epi64(acc2, _mm256_mul_epu32(a1, b1));
                i += 4;
            }
            total0 = total0.wrapping_add(hsum_u64_x4(acc0));
            total1 = total1.wrapping_add(hsum_u64_x4(acc1));
            total2 = total2.wrapping_add(hsum_u64_x4(acc2));
        }
        let mut res = super::fold_total_limb29_u128(total0, total1, total2);
        if i < n {
            let mut tail = 0u128;
            while i < n {
                tail = tail.wrapping_add((a[i] as u128).wrapping_mul(b[i] as u128));
                i += 1;
            }
            res = super::addq(res, super::reduce_u128_q(tail));
        }
        res
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_q_pair_avx2(a0s: &[u64], a1s: &[u64], b: &[u64]) -> (u64, u64) {
        let n = b.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p0 = a0s.as_ptr();
        let p1 = a1s.as_ptr();
        let bp = b.as_ptr();
        let (mut t00, mut t01, mut t02) = (0u128, 0u128, 0u128);
        let (mut t10, mut t11, mut t12) = (0u128, 0u128, 0u128);
        let mut i = 0usize;
        while i + 4 <= n {
            let (mut x0, mut x1, mut x2) =
                (_mm256_setzero_si256(), _mm256_setzero_si256(), _mm256_setzero_si256());
            let (mut y0, mut y1, mut y2) =
                (_mm256_setzero_si256(), _mm256_setzero_si256(), _mm256_setzero_si256());
            let block_end = (i + 32 * 4).min(n & !3);
            while i < block_end {
                let vb = _mm256_loadu_si256(bp.add(i) as *const __m256i);
                let b0 = _mm256_and_si256(vb, m29);
                let b1 = _mm256_srli_epi64::<29>(vb);

                let va = _mm256_loadu_si256(p0.add(i) as *const __m256i);
                let a0 = _mm256_and_si256(va, m29);
                let a1 = _mm256_srli_epi64::<29>(va);
                x0 = _mm256_add_epi64(x0, _mm256_mul_epu32(a0, b0));
                x1 = _mm256_add_epi64(
                    x1,
                    _mm256_add_epi64(_mm256_mul_epu32(a0, b1), _mm256_mul_epu32(a1, b0)),
                );
                x2 = _mm256_add_epi64(x2, _mm256_mul_epu32(a1, b1));

                let vc = _mm256_loadu_si256(p1.add(i) as *const __m256i);
                let c0 = _mm256_and_si256(vc, m29);
                let c1 = _mm256_srli_epi64::<29>(vc);
                y0 = _mm256_add_epi64(y0, _mm256_mul_epu32(c0, b0));
                y1 = _mm256_add_epi64(
                    y1,
                    _mm256_add_epi64(_mm256_mul_epu32(c0, b1), _mm256_mul_epu32(c1, b0)),
                );
                y2 = _mm256_add_epi64(y2, _mm256_mul_epu32(c1, b1));
                i += 4;
            }
            t00 = t00.wrapping_add(hsum_u64_x4(x0));
            t01 = t01.wrapping_add(hsum_u64_x4(x1));
            t02 = t02.wrapping_add(hsum_u64_x4(x2));
            t10 = t10.wrapping_add(hsum_u64_x4(y0));
            t11 = t11.wrapping_add(hsum_u64_x4(y1));
            t12 = t12.wrapping_add(hsum_u64_x4(y2));
        }
        let mut r0 = super::fold_total_limb29_u128(t00, t01, t02);
        let mut r1 = super::fold_total_limb29_u128(t10, t11, t12);
        if i < n {
            let (mut s0, mut s1) = (0u128, 0u128);
            while i < n {
                let bv = b[i] as u128;
                s0 = s0.wrapping_add((a0s[i] as u128).wrapping_mul(bv));
                s1 = s1.wrapping_add((a1s[i] as u128).wrapping_mul(bv));
                i += 1;
            }
            r0 = super::addq(r0, super::reduce_u128_q(s0));
            r1 = super::addq(r1, super::reduce_u128_q(s1));
        }
        (r0, r1)
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_q_signed_avx2(u: &[u64], b: &[i64]) -> u64 {
        let n = u.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let zero = _mm256_setzero_si256();
        let ones = _mm256_set1_epi64x(-1i64);
        let up = u.as_ptr();
        let bp = b.as_ptr();
        let (mut total0, mut total1, mut total2) = (0u128, 0u128, 0u128);
        let mut bad_bits = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            let mut acc2 = _mm256_setzero_si256();
            let block_end = (i + 32 * 4).min(n & !3);
            while i < block_end {
                let va = _mm256_loadu_si256(up.add(i) as *const __m256i);
                let vy = _mm256_loadu_si256(bp.add(i) as *const __m256i);
                let neg = _mm256_cmpgt_epi64(zero, vy);
                let vb = _mm256_add_epi64(vy, _mm256_and_si256(neg, q_vec));
                let sub = _mm256_sub_epi64(vb, q_vec);
                bad_bits = _mm256_or_si256(
                    bad_bits,
                    _mm256_or_si256(vb, _mm256_xor_si256(sub, ones)),
                );

                let a0 = _mm256_and_si256(va, m29);
                let a1 = _mm256_srli_epi64::<29>(va);
                let b0 = _mm256_and_si256(vb, m29);
                let b1 = _mm256_srli_epi64::<29>(vb);
                acc0 = _mm256_add_epi64(acc0, _mm256_mul_epu32(a0, b0));
                acc1 = _mm256_add_epi64(
                    acc1,
                    _mm256_add_epi64(_mm256_mul_epu32(a0, b1), _mm256_mul_epu32(a1, b0)),
                );
                acc2 = _mm256_add_epi64(acc2, _mm256_mul_epu32(a1, b1));
                i += 4;
            }
            total0 = total0.wrapping_add(hsum_u64_x4(acc0));
            total1 = total1.wrapping_add(hsum_u64_x4(acc1));
            total2 = total2.wrapping_add(hsum_u64_x4(acc2));
        }
        if _mm256_movemask_pd(_mm256_castsi256_pd(bad_bits)) != 0 {
            return super::dot_q_signed_scalar(u, b);
        }
        let mut res = super::fold_total_limb29_u128(total0, total1, total2);
        if i < n {
            let mut tail = 0i128;
            while i < n {
                tail = tail.wrapping_add((u[i] as i128).wrapping_mul(b[i] as i128));
                i += 1;
            }
            res = super::addq(res, super::reduce_i128_q(tail));
        }
        res
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_q_signed_pair_avx2(u0: &[u64], u1: &[u64], b: &[i64]) -> (u64, u64) {
        let n = b.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let zero = _mm256_setzero_si256();
        let ones = _mm256_set1_epi64x(-1i64);
        let p0 = u0.as_ptr();
        let p1 = u1.as_ptr();
        let bp = b.as_ptr();
        let (mut t00, mut t01, mut t02) = (0u128, 0u128, 0u128);
        let (mut t10, mut t11, mut t12) = (0u128, 0u128, 0u128);
        let mut bad_bits = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let (mut x0, mut x1, mut x2) =
                (_mm256_setzero_si256(), _mm256_setzero_si256(), _mm256_setzero_si256());
            let (mut y0, mut y1, mut y2) =
                (_mm256_setzero_si256(), _mm256_setzero_si256(), _mm256_setzero_si256());
            let block_end = (i + 32 * 4).min(n & !3);
            while i < block_end {
                let vy = _mm256_loadu_si256(bp.add(i) as *const __m256i);
                let neg = _mm256_cmpgt_epi64(zero, vy);
                let vb = _mm256_add_epi64(vy, _mm256_and_si256(neg, q_vec));
                let sub = _mm256_sub_epi64(vb, q_vec);
                bad_bits = _mm256_or_si256(
                    bad_bits,
                    _mm256_or_si256(vb, _mm256_xor_si256(sub, ones)),
                );
                let b0 = _mm256_and_si256(vb, m29);
                let b1 = _mm256_srli_epi64::<29>(vb);

                let va = _mm256_loadu_si256(p0.add(i) as *const __m256i);
                let a0 = _mm256_and_si256(va, m29);
                let a1 = _mm256_srli_epi64::<29>(va);
                x0 = _mm256_add_epi64(x0, _mm256_mul_epu32(a0, b0));
                x1 = _mm256_add_epi64(
                    x1,
                    _mm256_add_epi64(_mm256_mul_epu32(a0, b1), _mm256_mul_epu32(a1, b0)),
                );
                x2 = _mm256_add_epi64(x2, _mm256_mul_epu32(a1, b1));

                let vc = _mm256_loadu_si256(p1.add(i) as *const __m256i);
                let c0 = _mm256_and_si256(vc, m29);
                let c1 = _mm256_srli_epi64::<29>(vc);
                y0 = _mm256_add_epi64(y0, _mm256_mul_epu32(c0, b0));
                y1 = _mm256_add_epi64(
                    y1,
                    _mm256_add_epi64(_mm256_mul_epu32(c0, b1), _mm256_mul_epu32(c1, b0)),
                );
                y2 = _mm256_add_epi64(y2, _mm256_mul_epu32(c1, b1));
                i += 4;
            }
            t00 = t00.wrapping_add(hsum_u64_x4(x0));
            t01 = t01.wrapping_add(hsum_u64_x4(x1));
            t02 = t02.wrapping_add(hsum_u64_x4(x2));
            t10 = t10.wrapping_add(hsum_u64_x4(y0));
            t11 = t11.wrapping_add(hsum_u64_x4(y1));
            t12 = t12.wrapping_add(hsum_u64_x4(y2));
        }
        if _mm256_movemask_pd(_mm256_castsi256_pd(bad_bits)) != 0 {
            return (super::dot_q_signed_scalar(u0, b), super::dot_q_signed_scalar(u1, b));
        }
        let mut r0 = super::fold_total_limb29_u128(t00, t01, t02);
        let mut r1 = super::fold_total_limb29_u128(t10, t11, t12);
        if i < n {
            let (mut s0, mut s1) = (0i128, 0i128);
            while i < n {
                let bv = b[i] as i128;
                s0 = s0.wrapping_add((u0[i] as i128).wrapping_mul(bv));
                s1 = s1.wrapping_add((u1[i] as i128).wrapping_mul(bv));
                i += 1;
            }
            r0 = super::addq(r0, super::reduce_i128_q(s0));
            r1 = super::addq(r1, super::reduce_i128_q(s1));
        }
        (r0, r1)
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_q_i8_avx2(w_row: &[i8], rho: &[u64]) -> u64 {
        let n = w_row.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let wp = w_row.as_ptr();
        let rp = rho.as_ptr();
        let (mut total0, mut total1) = (0i128, 0i128);
        let mut i = 0usize;
        while i + 4 <= n {
            let mut acc0 = _mm256_setzero_si256();
            let mut acc1 = _mm256_setzero_si256();
            let block_end = (i + 65536 * 4).min(n & !3);
            while i < block_end {
                let w_bytes = (wp.add(i) as *const [u8; 4]).read_unaligned();
                let vw = _mm256_cvtepi8_epi64(_mm_cvtsi32_si128(i32::from_le_bytes(w_bytes)));
                let vr = _mm256_loadu_si256(rp.add(i) as *const __m256i);
                let r0 = _mm256_and_si256(vr, m29);
                let r1 = _mm256_srli_epi64::<29>(vr);
                acc0 = _mm256_add_epi64(acc0, _mm256_mul_epi32(vw, r0));
                acc1 = _mm256_add_epi64(acc1, _mm256_mul_epi32(vw, r1));
                i += 4;
            }
            let mut t0 = [0i64; 4];
            let mut t1 = [0i64; 4];
            _mm256_storeu_si256(t0.as_mut_ptr() as *mut __m256i, acc0);
            _mm256_storeu_si256(t1.as_mut_ptr() as *mut __m256i, acc1);
            for k in 0..4 {
                total0 = total0.wrapping_add(t0[k] as i128);
                total1 = total1.wrapping_add(t1[k] as i128);
            }
        }
        while i < n {
            let rv = rho[i];
            let wv = w_row[i] as i128;
            total0 = total0.wrapping_add(wv.wrapping_mul((rv & M29) as i128));
            total1 = total1.wrapping_add(wv.wrapping_mul((rv >> 29) as i128));
            i += 1;
        }
        let r0 = super::reduce_i128_q(total0);
        let r1_mod = super::reduce_i128_q(total1);
        let r1 = super::reduce_u128_q((r1_mod as u128) << 29);
        super::addq(r0, r1)
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn fold_limb29_acc_add_q_zero_avx2(
        chat: &mut [u64],
        acc_lo: &mut [u64],
        acc_mid: &mut [u64],
        acc_hi: &mut [u64],
    ) {
        let n = chat.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let cp = chat.as_mut_ptr();
        let lp = acc_lo.as_mut_ptr();
        let mp = acc_mid.as_mut_ptr();
        let hp = acc_hi.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let a0 = _mm256_loadu_si256(lp.add(i) as *const __m256i);
            let a1 = _mm256_loadu_si256(mp.add(i) as *const __m256i);
            let a2 = _mm256_loadu_si256(hp.add(i) as *const __m256i);
            let r = fold_limb29_q_x4(a0, a1, a2, m29, m30, m58, q_vec, two_q, zero);
            let cur = _mm256_loadu_si256(cp.add(i) as *const __m256i);
            _mm256_storeu_si256(cp.add(i) as *mut __m256i, add_q_x4(cur, r, q_vec, zero));
            _mm256_storeu_si256(lp.add(i) as *mut __m256i, zero);
            _mm256_storeu_si256(mp.add(i) as *mut __m256i, zero);
            _mm256_storeu_si256(hp.add(i) as *mut __m256i, zero);
            i += 4;
        }
        if i < n {
            super::fold_limb29_acc_add_q_zero_scalar(
                &mut chat[i..],
                &mut acc_lo[i..],
                &mut acc_mid[i..],
                &mut acc_hi[i..],
            );
        }
    }

    #[target_feature(enable = "avx2")]
    #[allow(clippy::too_many_arguments)]
    pub unsafe fn chain_phase3_ell8_fused_avx2(
        wk: &[u64],
        digp: *const u64,
        a_w: [&[u64]; 8],
        a_ws: [&[u64]; 8],
        c1p: *mut u64,
        n: usize,
        i_lo: usize,
        i_hi: usize,
        ch: usize,
        h: usize,
        rho_p: &[Vec<u64>],
        acc_lo_p: *mut u64,
        acc_mid_p: *mut u64,
        acc_hi_p: *mut u64,
    ) {
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let zero = _mm256_setzero_si256();
        let mask2n = 2 * n - 1;
        let probes = rho_p.len();
        let wkp = wk.as_ptr();

        for s0 in (i_lo..i_hi).step_by(8) {
            let mut acc_lo4 = _mm256_loadu_si256(wkp.add(s0) as *const __m256i);
            let mut acc_hi4 = _mm256_loadu_si256(wkp.add(s0 + 4) as *const __m256i);
            let mut blk = [[0u64; 8]; 8];
            for l in 0..8 {
                let dlp = digp.add(l * n + s0);
                let vdl0 = _mm256_loadu_si256(dlp as *const __m256i);
                let vdl1 = _mm256_loadu_si256(dlp.add(4) as *const __m256i);
                let vw0 = _mm256_loadu_si256(a_w[l].as_ptr().add(s0) as *const __m256i);
                let vw1 = _mm256_loadu_si256(a_w[l].as_ptr().add(s0 + 4) as *const __m256i);
                let vs0 = _mm256_loadu_si256(a_ws[l].as_ptr().add(s0) as *const __m256i);
                let vs1 = _mm256_loadu_si256(a_ws[l].as_ptr().add(s0 + 4) as *const __m256i);
                let p0 = mul_shoup62_lazy_x4(
                    vdl0, vw0, _mm256_srli_epi64::<32>(vw0), vs0, _mm256_srli_epi64::<32>(vs0),
                );
                let p1 = mul_shoup62_lazy_x4(
                    vdl1, vw1, _mm256_srli_epi64::<32>(vw1), vs1, _mm256_srli_epi64::<32>(vs1),
                );
                acc_lo4 = red_q_x4(_mm256_add_epi64(acc_lo4, p0), two_q, zero);
                acc_hi4 = red_q_x4(_mm256_add_epi64(acc_hi4, p1), two_q, zero);
                if probes > 0 {
                    let dl = std::slice::from_raw_parts(dlp, 8);
                    for i in 0..8 {
                        blk[i][l] = dl[i];
                    }
                }
            }
            _mm256_storeu_si256(c1p.add(s0) as *mut __m256i, red_q_x4(acc_lo4, q_vec, zero));
            _mm256_storeu_si256(c1p.add(s0 + 4) as *mut __m256i, red_q_x4(acc_hi4, q_vec, zero));

            if probes > 0 {
                for i in 0..8 {
                    let s = s0 + i;
                    let r = (((2 * s + 1).wrapping_mul(h)) & mask2n) >> 1;
                    let so = if ch == 0 { s } else { n - 1 - s };
                    let dv0 = _mm256_loadu_si256(blk[i].as_ptr() as *const __m256i);
                    let dv1 = _mm256_loadu_si256(blk[i].as_ptr().add(4) as *const __m256i);
                    let d0_0 = _mm256_and_si256(dv0, m29);
                    let d1_0 = _mm256_srli_epi64::<29>(dv0);
                    let d0_1 = _mm256_and_si256(dv1, m29);
                    let d1_1 = _mm256_srli_epi64::<29>(dv1);
                    for (p_idx, rp) in rho_p.iter().enumerate() {
                        let x = *rp.get_unchecked(r);
                        let x0 = _mm256_set1_epi64x((x & M29) as i64);
                        let x1 = _mm256_set1_epi64x((x >> 29) as i64);
                        let off = (p_idx * n + so) * 8;
                        let lp = acc_lo_p.add(off);
                        let mp = acc_mid_p.add(off);
                        let hp = acc_hi_p.add(off);
                        let lo0 = _mm256_add_epi64(_mm256_loadu_si256(lp as *const __m256i), _mm256_mul_epu32(x0, d0_0));
                        let lo1 = _mm256_add_epi64(_mm256_loadu_si256(lp.add(4) as *const __m256i), _mm256_mul_epu32(x0, d0_1));
                        let md0 = _mm256_add_epi64(
                            _mm256_loadu_si256(mp as *const __m256i),
                            _mm256_add_epi64(_mm256_mul_epu32(x0, d1_0), _mm256_mul_epu32(x1, d0_0)),
                        );
                        let md1 = _mm256_add_epi64(
                            _mm256_loadu_si256(mp.add(4) as *const __m256i),
                            _mm256_add_epi64(_mm256_mul_epu32(x0, d1_1), _mm256_mul_epu32(x1, d0_1)),
                        );
                        let hi0 = _mm256_add_epi64(_mm256_loadu_si256(hp as *const __m256i), _mm256_mul_epu32(x1, d1_0));
                        let hi1 = _mm256_add_epi64(_mm256_loadu_si256(hp.add(4) as *const __m256i), _mm256_mul_epu32(x1, d1_1));
                        _mm256_storeu_si256(lp as *mut __m256i, lo0);
                        _mm256_storeu_si256(lp.add(4) as *mut __m256i, lo1);
                        _mm256_storeu_si256(mp as *mut __m256i, md0);
                        _mm256_storeu_si256(mp.add(4) as *mut __m256i, md1);
                        _mm256_storeu_si256(hp as *mut __m256i, hi0);
                        _mm256_storeu_si256(hp.add(4) as *mut __m256i, hi1);
                    }
                }
            }
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn decrypt_round_shift_avx2(
        phase: &[u64],
        b_star: &[u64],
        delta_bits: u32,
        out: &mut [i64],
    ) {
        let n = out.len();
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let q_half = _mm256_set1_epi64x(Q_HALF as i64);
        let zero = _mm256_setzero_si256();
        let half = if delta_bits == 0 { 0i64 } else { 1i64 << (delta_bits - 1) };
        // Bias-shift trick: |cv + half| < 2^58, so adding 2^60 makes it strictly positive for logical srl!
        let bias = 1u64 << 60;
        let add_const = _mm256_set1_epi64x(bias.wrapping_add(half as u64) as i64);
        let sub_bias = _mm256_set1_epi64x((bias >> delta_bits) as i64);
        let shift_cnt = _mm_cvtsi64_si128(delta_bits as i64);
        let pp = phase.as_ptr();
        let bp = b_star.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let v = add_q_x4(
                _mm256_loadu_si256(pp.add(i) as *const __m256i),
                _mm256_loadu_si256(bp.add(i) as *const __m256i),
                q_vec,
                zero,
            );
            let gt = _mm256_cmpgt_epi64(v, q_half);
            let cv = _mm256_sub_epi64(v, _mm256_and_si256(gt, q_vec));
            let pos = _mm256_add_epi64(cv, add_const);
            let rounded = _mm256_sub_epi64(_mm256_srl_epi64(pos, shift_cnt), sub_bias);
            _mm256_storeu_si256(op.add(i) as *mut __m256i, rounded);
            i += 4;
        }
        if i < n {
            super::decrypt_round_shift_scalar(&phase[i..], &b_star[i..], delta_bits, &mut out[i..]);
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn fold64_q_inplace_avx2(a: &mut [u64]) {
        let n = a.len();
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let zero = _mm256_setzero_si256();
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let v = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            _mm256_storeu_si256(ptr.add(i) as *mut __m256i, fold64_q_x4(v, m58, q_vec, zero));
            i += 4;
        }
        while i < n {
            a[i] = super::fold64_q(a[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn adjoint_mac_slice_limb29_avx2(
        acc_lo: &mut [u64],
        acc_mid: &mut [u64],
        acc_hi: &mut [u64],
        x: u64,
        dv: &[u64],
    ) {
        let n = dv.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let x0 = _mm256_set1_epi64x((x & M29) as i64);
        let x1 = _mm256_set1_epi64x((x >> 29) as i64);
        let lp = acc_lo.as_mut_ptr();
        let mp = acc_mid.as_mut_ptr();
        let hp = acc_hi.as_mut_ptr();
        let dp = dv.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vdv = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let d0 = _mm256_and_si256(vdv, m29);
            let d1 = _mm256_srli_epi64::<29>(vdv);
            let lo = _mm256_add_epi64(
                _mm256_loadu_si256(lp.add(i) as *const __m256i),
                _mm256_mul_epu32(x0, d0),
            );
            let mid = _mm256_add_epi64(
                _mm256_loadu_si256(mp.add(i) as *const __m256i),
                _mm256_add_epi64(_mm256_mul_epu32(x0, d1), _mm256_mul_epu32(x1, d0)),
            );
            let hi = _mm256_add_epi64(
                _mm256_loadu_si256(hp.add(i) as *const __m256i),
                _mm256_mul_epu32(x1, d1),
            );
            _mm256_storeu_si256(lp.add(i) as *mut __m256i, lo);
            _mm256_storeu_si256(mp.add(i) as *mut __m256i, mid);
            _mm256_storeu_si256(hp.add(i) as *mut __m256i, hi);
            i += 4;
        }
        if i < n {
            super::adjoint_mac_slice_limb29_scalar(
                &mut acc_lo[i..],
                &mut acc_mid[i..],
                &mut acc_hi[i..],
                x,
                &dv[i..],
            );
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn encrypt_slot_center_i16_avx2(
        mask: &[u64],
        noise: &[i64],
        x: &[i16],
        delta_bits: u32,
        out: &mut [i64],
    ) {
        let n = out.len();
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let q_half = _mm256_set1_epi64x(Q_HALF as i64);
        let zero = _mm256_setzero_si256();
        let shift_cnt = _mm_cvtsi64_si128(delta_bits as i64);
        let mp = mask.as_ptr();
        let np = noise.as_ptr();
        let xp = x.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vm = _mm256_loadu_si256(mp.add(i) as *const __m256i);
            let vn = _mm256_loadu_si256(np.add(i) as *const __m256i);
            let xb = (xp.add(i) as *const [u8; 8]).read_unaligned();
            let vx = _mm256_cvtepi16_epi64(_mm_cvtsi64_si128(i64::from_le_bytes(xb)));
            let term = _mm256_add_epi64(vn, _mm256_sll_epi64(vx, shift_cnt));
            let u = _mm256_add_epi64(_mm256_sub_epi64(two_q, vm), term);
            let r = red_q_x4(red_q_x4(u, two_q, zero), q_vec, zero);
            let gt = _mm256_cmpgt_epi64(r, q_half);
            let cv = _mm256_sub_epi64(r, _mm256_and_si256(gt, q_vec));
            _mm256_storeu_si256(op.add(i) as *mut __m256i, cv);
            i += 4;
        }
        if i < n {
            super::encrypt_slot_center_i16_scalar(&mask[i..], &noise[i..], &x[i..], delta_bits, &mut out[i..]);
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn encrypt_slot_center_i8_avx2(
        mask: &[u64],
        noise: &[i64],
        x: &[i8],
        delta_bits: u32,
        out: &mut [i64],
    ) {
        let n = out.len();
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let q_half = _mm256_set1_epi64x(Q_HALF as i64);
        let zero = _mm256_setzero_si256();
        let shift_cnt = _mm_cvtsi64_si128(delta_bits as i64);
        let mp = mask.as_ptr();
        let np = noise.as_ptr();
        let xp = x.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vm = _mm256_loadu_si256(mp.add(i) as *const __m256i);
            let vn = _mm256_loadu_si256(np.add(i) as *const __m256i);
            let xb = (xp.add(i) as *const [u8; 4]).read_unaligned();
            let vx = _mm256_cvtepi8_epi64(_mm_cvtsi32_si128(i32::from_le_bytes(xb)));
            let term = _mm256_add_epi64(vn, _mm256_sll_epi64(vx, shift_cnt));
            let u = _mm256_add_epi64(_mm256_sub_epi64(two_q, vm), term);
            let r = red_q_x4(red_q_x4(u, two_q, zero), q_vec, zero);
            let gt = _mm256_cmpgt_epi64(r, q_half);
            let cv = _mm256_sub_epi64(r, _mm256_and_si256(gt, q_vec));
            _mm256_storeu_si256(op.add(i) as *mut __m256i, cv);
            i += 4;
        }
        if i < n {
            super::encrypt_slot_center_i8_scalar(&mask[i..], &noise[i..], &x[i..], delta_bits, &mut out[i..]);
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn encrypt_slot_center_zero_avx2(mask: &[u64], noise: &[i64], out: &mut [i64]) {
        let n = out.len();
        let q_vec = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let q_half = _mm256_set1_epi64x(Q_HALF as i64);
        let zero = _mm256_setzero_si256();
        let mp = mask.as_ptr();
        let np = noise.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vm = _mm256_loadu_si256(mp.add(i) as *const __m256i);
            let vn = _mm256_loadu_si256(np.add(i) as *const __m256i);
            let u = _mm256_add_epi64(_mm256_sub_epi64(two_q, vm), vn);
            let r = red_q_x4(red_q_x4(u, two_q, zero), q_vec, zero);
            let gt = _mm256_cmpgt_epi64(r, q_half);
            let cv = _mm256_sub_epi64(r, _mm256_and_si256(gt, q_vec));
            _mm256_storeu_si256(op.add(i) as *mut __m256i, cv);
            i += 4;
        }
        if i < n {
            super::encrypt_slot_center_zero_scalar(&mask[i..], &noise[i..], &mut out[i..]);
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// AArch64 ASIMD kernels (2-wide / 2x-unrolled 4-wide u64, radix-4 + fused t2/t1, fused umlal/smlal MACs)
// ---------------------------------------------------------------------------------------------------------

#[cfg(target_arch = "aarch64")]
mod arm_simd {
    use super::{NttQTables, FOUR_Q, M29, M30, M58, Q_HALF, Q_STREAM, TWO_Q};
    use core::arch::aarch64::*;

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn red_q_x2(x: uint64x2_t, q_vec: uint64x2_t) -> uint64x2_t {
        let ge = vcgeq_u64(x, q_vec);
        vsubq_u64(x, vandq_u64(ge, q_vec))
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn add_q_x2(a: uint64x2_t, b: uint64x2_t, q_vec: uint64x2_t) -> uint64x2_t {
        red_q_x2(vaddq_u64(a, b), q_vec)
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn sub_q_x2(a: uint64x2_t, b: uint64x2_t, q_vec: uint64x2_t) -> uint64x2_t {
        let lt = vcltq_u64(a, b);
        vaddq_u64(vsubq_u64(a, b), vandq_u64(lt, q_vec))
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn fold64_q_x2(v: uint64x2_t, m58: uint64x2_t, q_vec: uint64x2_t) -> uint64x2_t {
        let hi = vshrq_n_u64::<58>(v);
        let hi9 = vaddq_u64(vshlq_n_u64::<3>(hi), hi);
        let r = vsubq_u64(vaddq_u64(vandq_u64(v, m58), vshlq_n_u64::<28>(hi9)), hi);
        red_q_x2(r, q_vec)
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn fold_limb29_q_x2(
        a0: uint64x2_t,
        a1: uint64x2_t,
        a2: uint64x2_t,
        m29: uint64x2_t,
        m30: uint64x2_t,
        m58: uint64x2_t,
        q_vec: uint64x2_t,
        two_q: uint64x2_t,
    ) -> uint64x2_t {
        let t0 = vaddq_u64(vandq_u64(a0, m58), vshlq_n_u64::<29>(vandq_u64(a1, m29)));
        let x0 = vandq_u64(t0, m58);
        let r2 = fold64_q_x2(a2, m58, q_vec);
        let x1 = vaddq_u64(
            vaddq_u64(r2, vshrq_n_u64::<29>(a1)),
            vaddq_u64(vshrq_n_u64::<58>(a0), vshrq_n_u64::<58>(t0)),
        );

        let lo = vandq_u64(x1, m30);
        let hi = vshrq_n_u64::<30>(x1);
        let lo9 = vaddq_u64(vshlq_n_u64::<3>(lo), lo);
        let hi9 = vaddq_u64(vshlq_n_u64::<3>(hi), hi);
        let hi81 = vaddq_u64(vshlq_n_u64::<3>(hi9), hi9);
        let s = vaddq_u64(lo9, hi81);
        let s_lo = vandq_u64(s, m30);
        let s_hi = vshrq_n_u64::<30>(s);
        let s_hi9 = vaddq_u64(vshlq_n_u64::<3>(s_hi), s_hi);

        let pos = vaddq_u64(vaddq_u64(x0, two_q), vshlq_n_u64::<28>(vaddq_u64(s_lo, s_hi9)));
        let neg = vaddq_u64(vaddq_u64(x1, hi9), s_hi);
        let t = vsubq_u64(pos, neg);
        fold64_q_x2(t, m58, q_vec)
    }

    #[inline(always)]
    fn red_4q(x: u64) -> u64 {
        x.min(x.wrapping_sub(FOUR_Q))
    }

    /// Native AArch64 64-bit `UMULH`/`MSUB` Cooley-Tukey block (2x unrolled across both 64-bit MUL pipes).
    #[target_feature(enable = "neon")]
    pub unsafe fn ct_block_arm(lo: &mut [u64], hi: &mut [u64], w: u64, ws62: u64) {
        let len = lo.len();
        let lp = lo.as_mut_ptr();
        let hp = hi.as_mut_ptr();
        let mut j = 0usize;
        while j + 2 <= len {
            let u0 = super::red_2q(*lp.add(j));
            let v0 = super::mul_shoup62_lazy(*hp.add(j), w, ws62);
            let u1 = super::red_2q(*lp.add(j + 1));
            let v1 = super::mul_shoup62_lazy(*hp.add(j + 1), w, ws62);
            *lp.add(j) = u0.wrapping_add(v0);
            *hp.add(j) = u0.wrapping_add(TWO_Q).wrapping_sub(v0);
            *lp.add(j + 1) = u1.wrapping_add(v1);
            *hp.add(j + 1) = u1.wrapping_add(TWO_Q).wrapping_sub(v1);
            j += 2;
        }
        if j < len {
            super::ct_block_scalar(&mut lo[j..], &mut hi[j..], w, ws62);
        }
    }

    /// Radix-4 Cooley-Tukey block using native AArch64 64-bit `UMULH`/`MSUB` Shoup62 (`[0, 4*Q)` lazy range,
    /// skipping intermediate `red_2q` on `u1, u3` because `mul_shoup62_lazy` accepts `[0, 16*Q)`).
    #[target_feature(enable = "neon")]
    unsafe fn ct_radix4_block_arm(
        blk: &mut [u64],
        q: usize,
        w0: (u64, u64),
        w1: (u64, u64),
        w2: (u64, u64),
    ) {
        let p0 = blk.as_mut_ptr();
        let p1 = p0.add(q);
        let p2 = p0.add(2 * q);
        let p3 = p0.add(3 * q);
        let mut j = 0usize;
        while j < q {
            let x0 = *p0.add(j);
            let x1 = *p1.add(j);
            let x2 = *p2.add(j);
            let x3 = *p3.add(j);

            let t0 = super::red_2q(x0);
            let v2 = super::mul_shoup62_lazy(x2, w0.0, w0.1);
            let v3 = super::mul_shoup62_lazy(x3, w0.0, w0.1);

            let u0 = super::red_2q(t0.wrapping_add(v2));
            let u2 = super::red_2q(t0.wrapping_add(TWO_Q).wrapping_sub(v2));
            let u1 = x1.wrapping_add(v3);
            let u3 = x1.wrapping_add(TWO_Q).wrapping_sub(v3);

            let z1 = super::mul_shoup62_lazy(u1, w1.0, w1.1);
            let z3 = super::mul_shoup62_lazy(u3, w2.0, w2.1);

            *p0.add(j) = u0.wrapping_add(z1);
            *p1.add(j) = u0.wrapping_add(TWO_Q).wrapping_sub(z1);
            *p2.add(j) = u2.wrapping_add(z3);
            *p3.add(j) = u2.wrapping_add(TWO_Q).wrapping_sub(z3);
            j += 1;
        }
    }

    /// Fused `half == 2` + `half == 1` forward tail in registers using native AArch64 64-bit Shoup62.
    #[target_feature(enable = "neon")]
    unsafe fn ct_stage_t2_t1_final_arm(a: &mut [u64], t: &NttQTables) {
        let n = a.len();
        let ptr = a.as_mut_ptr();
        let tw2 = &t.fwd_tw[n >> 2..n >> 1];
        let tw1 = &t.fwd_tw[n >> 1..n];
        for blk in 0..tw2.len() {
            let base = 4 * blk;
            let (w0, s0) = *tw2.get_unchecked(blk);
            let (w1, s1) = *tw1.get_unchecked(2 * blk);
            let (w2, s2) = *tw1.get_unchecked(2 * blk + 1);

            let x0 = *ptr.add(base);
            let x1 = *ptr.add(base + 1);
            let x2 = *ptr.add(base + 2);
            let x3 = *ptr.add(base + 3);

            let t0 = super::red_2q(x0);
            let v2 = super::mul_shoup62_lazy(x2, w0, s0);
            let v3 = super::mul_shoup62_lazy(x3, w0, s0);

            let u0 = super::red_2q(t0.wrapping_add(v2));
            let u2 = super::red_2q(t0.wrapping_add(TWO_Q).wrapping_sub(v2));
            let u1 = x1.wrapping_add(v3);
            let u3 = x1.wrapping_add(TWO_Q).wrapping_sub(v3);

            let z1 = super::mul_shoup62_lazy(u1, w1, s1);
            let z3 = super::mul_shoup62_lazy(u3, w2, s2);

            *ptr.add(base) = super::red_q(super::red_2q(u0.wrapping_add(z1)));
            *ptr.add(base + 1) = super::red_q(super::red_2q(u0.wrapping_add(TWO_Q).wrapping_sub(z1)));
            *ptr.add(base + 2) = super::red_q(super::red_2q(u2.wrapping_add(z3)));
            *ptr.add(base + 3) = super::red_q(super::red_2q(u2.wrapping_add(TWO_Q).wrapping_sub(z3)));
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn forward_bitrev_arm(a: &mut [u64], t: &NttQTables) {
        let n = t.n;
        assert_eq!(a.len(), n);
        let (mut half, mut m) = (n >> 1, 1usize);
        // Stages down to half == 4; if count is odd, do 1 radix-2 stage first.
        if half >= 4 && (half.trailing_zeros() & 1) == 0 {
            for (blk, &(w, ws)) in a.chunks_exact_mut(2 * half).zip(&t.fwd_tw[m..2 * m]) {
                let (lo, hi) = blk.split_at_mut(half);
                ct_block_arm(lo, hi, w, ws);
            }
            m <<= 1;
            half >>= 1;
        }
        while half >= 8 {
            let q = half >> 1;
            let m2 = m << 1;
            for (bi, blk) in a.chunks_exact_mut(4 * q).enumerate() {
                ct_radix4_block_arm(
                    blk,
                    q,
                    t.fwd_tw[m + bi],
                    t.fwd_tw[m2 + 2 * bi],
                    t.fwd_tw[m2 + 2 * bi + 1],
                );
            }
            m <<= 2;
            half >>= 2;
        }
        ct_stage_t2_t1_final_arm(a, t);
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn gs_block_arm(lo: &mut [u64], hi: &mut [u64], w: u64, ws62: u64) {
        let len = lo.len();
        let lp = lo.as_mut_ptr();
        let hp = hi.as_mut_ptr();
        let mut j = 0usize;
        while j + 2 <= len {
            let (u0, v0) = (*lp.add(j), *hp.add(j));
            let (u1, v1) = (*lp.add(j + 1), *hp.add(j + 1));
            *lp.add(j) = super::red_2q(u0.wrapping_add(v0));
            *hp.add(j) = super::mul_shoup62_lazy(u0.wrapping_add(TWO_Q).wrapping_sub(v0), w, ws62);
            *lp.add(j + 1) = super::red_2q(u1.wrapping_add(v1));
            *hp.add(j + 1) = super::mul_shoup62_lazy(u1.wrapping_add(TWO_Q).wrapping_sub(v1), w, ws62);
            j += 2;
        }
        if j < len {
            super::gs_block_scalar(&mut lo[j..], &mut hi[j..], w, ws62);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn gs_last_scaled_block_arm(
        lo: &mut [u64],
        hi: &mut [u64],
        n_inv: (u64, u64),
        w1_n_inv: (u64, u64),
    ) {
        let len = lo.len();
        let (ni, nis) = n_inv;
        let (wn, wns) = w1_n_inv;
        let lp = lo.as_mut_ptr();
        let hp = hi.as_mut_ptr();
        let mut j = 0usize;
        while j + 2 <= len {
            let (u0, v0) = (*lp.add(j), *hp.add(j));
            let (u1, v1) = (*lp.add(j + 1), *hp.add(j + 1));
            *lp.add(j) = super::mul_shoup62_q(u0.wrapping_add(v0), ni, nis);
            *hp.add(j) = super::mul_shoup62_q(u0.wrapping_add(TWO_Q).wrapping_sub(v0), wn, wns);
            *lp.add(j + 1) = super::mul_shoup62_q(u1.wrapping_add(v1), ni, nis);
            *hp.add(j + 1) = super::mul_shoup62_q(u1.wrapping_add(TWO_Q).wrapping_sub(v1), wn, wns);
            j += 2;
        }
        if j < len {
            super::gs_last_scaled_block_scalar(&mut lo[j..], &mut hi[j..], n_inv, w1_n_inv);
        }
    }

    #[target_feature(enable = "neon")]
    unsafe fn gs_radix4_block_arm(
        blk: &mut [u64],
        q: usize,
        w0: (u64, u64),
        w1: (u64, u64),
        w2: (u64, u64),
    ) {
        let p0 = blk.as_mut_ptr();
        let p1 = p0.add(q);
        let p2 = p0.add(2 * q);
        let p3 = p0.add(3 * q);
        let mut j = 0usize;
        while j < q {
            let x0 = *p0.add(j);
            let x1 = *p1.add(j);
            let x2 = *p2.add(j);
            let x3 = *p3.add(j);

            let u0 = x0.wrapping_add(x1);
            let u1 = super::mul_shoup62_lazy(x0.wrapping_add(TWO_Q).wrapping_sub(x1), w0.0, w0.1);
            let u2 = x2.wrapping_add(x3);
            let u3 = super::mul_shoup62_lazy(x2.wrapping_add(TWO_Q).wrapping_sub(x3), w1.0, w1.1);

            *p0.add(j) = super::red_2q(red_4q(u0.wrapping_add(u2)));
            *p2.add(j) = super::mul_shoup62_lazy(u0.wrapping_add(FOUR_Q).wrapping_sub(u2), w2.0, w2.1);
            *p1.add(j) = super::red_2q(u1.wrapping_add(u3));
            *p3.add(j) = super::mul_shoup62_lazy(u1.wrapping_add(TWO_Q).wrapping_sub(u3), w2.0, w2.1);
            j += 1;
        }
    }

    #[target_feature(enable = "neon")]
    unsafe fn gs_last_radix4_scaled_block_arm(
        a: &mut [u64],
        w0: (u64, u64),
        w1: (u64, u64),
        n_inv: (u64, u64),
        w1_n_inv: (u64, u64),
    ) {
        let q = a.len() >> 2;
        let p0 = a.as_mut_ptr();
        let p1 = p0.add(q);
        let p2 = p0.add(2 * q);
        let p3 = p0.add(3 * q);
        let mut j = 0usize;
        while j < q {
            let x0 = *p0.add(j);
            let x1 = *p1.add(j);
            let x2 = *p2.add(j);
            let x3 = *p3.add(j);

            let u0 = x0.wrapping_add(x1);
            let u1 = super::mul_shoup62_lazy(x0.wrapping_add(TWO_Q).wrapping_sub(x1), w0.0, w0.1);
            let u2 = x2.wrapping_add(x3);
            let u3 = super::mul_shoup62_lazy(x2.wrapping_add(TWO_Q).wrapping_sub(x3), w1.0, w1.1);

            *p0.add(j) = super::mul_shoup62_q(u0.wrapping_add(u2), n_inv.0, n_inv.1);
            *p2.add(j) = super::mul_shoup62_q(u0.wrapping_add(FOUR_Q).wrapping_sub(u2), w1_n_inv.0, w1_n_inv.1);
            *p1.add(j) = super::mul_shoup62_q(u1.wrapping_add(u3), n_inv.0, n_inv.1);
            *p3.add(j) = super::mul_shoup62_q(u1.wrapping_add(TWO_Q).wrapping_sub(u3), w1_n_inv.0, w1_n_inv.1);
            j += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn gs_stage_t1_slice_arm(a: &mut [u64], tw: &[(u64, u64)]) {
        let ptr = a.as_mut_ptr();
        for (k, &(w, ws)) in tw.iter().enumerate() {
            let u = *ptr.add(2 * k);
            let v = *ptr.add(2 * k + 1);
            *ptr.add(2 * k) = super::red_2q(u.wrapping_add(v));
            *ptr.add(2 * k + 1) = super::mul_shoup62_lazy(u.wrapping_add(TWO_Q).wrapping_sub(v), w, ws);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn gs_stage_t2_slice_arm(a: &mut [u64], tw: &[(u64, u64)]) {
        let ptr = a.as_mut_ptr();
        for (k, &(w, ws)) in tw.iter().enumerate() {
            let base = 4 * k;
            let (u0, v0) = (*ptr.add(base), *ptr.add(base + 2));
            let (u1, v1) = (*ptr.add(base + 1), *ptr.add(base + 3));
            *ptr.add(base) = super::red_2q(u0.wrapping_add(v0));
            *ptr.add(base + 2) = super::mul_shoup62_lazy(u0.wrapping_add(TWO_Q).wrapping_sub(v0), w, ws);
            *ptr.add(base + 1) = super::red_2q(u1.wrapping_add(v1));
            *ptr.add(base + 3) = super::mul_shoup62_lazy(u1.wrapping_add(TWO_Q).wrapping_sub(v1), w, ws);
        }
    }

    /// Fused `half == 1` + `half == 2` inverse head in registers using native AArch64 64-bit Shoup62.
    #[target_feature(enable = "neon")]
    unsafe fn gs_stage_t1_t2_arm(a: &mut [u64], t: &NttQTables) {
        let n = a.len();
        let ptr = a.as_mut_ptr();
        let tw1 = &t.inv_tw[n >> 1..n];
        let tw2 = &t.inv_tw[n >> 2..n >> 1];
        for blk in 0..tw2.len() {
            let base = 4 * blk;
            let (w0, s0) = *tw1.get_unchecked(2 * blk);
            let (w1, s1) = *tw1.get_unchecked(2 * blk + 1);
            let (w2, s2) = *tw2.get_unchecked(blk);

            let x0 = *ptr.add(base);
            let x1 = *ptr.add(base + 1);
            let x2 = *ptr.add(base + 2);
            let x3 = *ptr.add(base + 3);

            let u0 = x0.wrapping_add(x1);
            let u1 = super::mul_shoup62_lazy(x0.wrapping_add(TWO_Q).wrapping_sub(x1), w0, s0);
            let u2 = x2.wrapping_add(x3);
            let u3 = super::mul_shoup62_lazy(x2.wrapping_add(TWO_Q).wrapping_sub(x3), w1, s1);

            *ptr.add(base) = super::red_2q(red_4q(u0.wrapping_add(u2)));
            *ptr.add(base + 2) = super::mul_shoup62_lazy(u0.wrapping_add(FOUR_Q).wrapping_sub(u2), w2, s2);
            *ptr.add(base + 1) = super::red_2q(u1.wrapping_add(u3));
            *ptr.add(base + 3) = super::mul_shoup62_lazy(u1.wrapping_add(TWO_Q).wrapping_sub(u3), w2, s2);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn inverse_bitrev_unscaled_lazy_arm(a: &mut [u64], t: &NttQTables) {
        let n = t.n;
        assert_eq!(a.len(), n);
        gs_stage_t1_t2_arm(a, t);
        let mut half = 4usize;
        let mut m = n >> 2;
        while m >= 4 {
            let h1 = m >> 1;
            let h2 = m >> 2;
            for (bi, blk) in a.chunks_exact_mut(4 * half).enumerate() {
                gs_radix4_block_arm(
                    blk,
                    half,
                    t.inv_tw[h1 + 2 * bi],
                    t.inv_tw[h1 + 2 * bi + 1],
                    t.inv_tw[h2 + bi],
                );
            }
            half <<= 2;
            m = h2;
        }
        if m == 2 {
            let (lo, hi) = a.split_at_mut(half);
            let (w, ws) = t.inv_tw[1];
            gs_block_arm(lo, hi, w, ws);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn inverse_bitrev_scaled_arm(a: &mut [u64], t: &NttQTables) {
        let n = t.n;
        assert_eq!(a.len(), n);
        if n == 4 {
            gs_stage_t1_slice_arm(a, &t.inv_tw[2..4]);
            let (lo, hi) = a.split_at_mut(2);
            gs_last_scaled_block_arm(lo, hi, t.n_inv, t.w1_n_inv);
            return;
        }
        gs_stage_t1_t2_arm(a, t);
        let mut half = 4usize;
        let mut m = n >> 2;
        if m >= 8 && (m.trailing_zeros() & 1) == 1 {
            let h = m >> 1;
            for (blk, &(w, ws)) in a.chunks_exact_mut(2 * half).zip(&t.inv_tw[h..m]) {
                let (lo, hi) = blk.split_at_mut(half);
                gs_block_arm(lo, hi, w, ws);
            }
            half <<= 1;
            m = h;
        }
        while m > 4 {
            let h1 = m >> 1;
            let h2 = m >> 2;
            for (bi, blk) in a.chunks_exact_mut(4 * half).enumerate() {
                gs_radix4_block_arm(
                    blk,
                    half,
                    t.inv_tw[h1 + 2 * bi],
                    t.inv_tw[h1 + 2 * bi + 1],
                    t.inv_tw[h2 + bi],
                );
            }
            half <<= 2;
            m = h2;
        }
        if m == 4 {
            gs_last_radix4_scaled_block_arm(a, t.inv_tw[2], t.inv_tw[3], t.n_inv, t.w1_n_inv);
        } else {
            let (lo, hi) = a.split_at_mut(half);
            gs_last_scaled_block_arm(lo, hi, t.n_inv, t.w1_n_inv);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn pointwise_mul_q_arm(a: &[u64], b: &[u64], out: &mut [u64]) {
        for i in 0..out.len() {
            *out.get_unchecked_mut(i) = super::mulq(*a.get_unchecked(i), *b.get_unchecked(i));
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn pointwise_mul_shoup_lazy_inplace_arm(a: &mut [u64], w: &[u64], ws62: &[u64]) {
        for i in 0..a.len() {
            let v = *a.get_unchecked(i);
            *a.get_unchecked_mut(i) = super::mul_shoup62_lazy(v, *w.get_unchecked(i), *ws62.get_unchecked(i));
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn pointwise_mul_shoup_q_arm(a: &[u64], w: &[u64], ws62: &[u64], out: &mut [u64]) {
        for i in 0..out.len() {
            *out.get_unchecked_mut(i) = super::mul_shoup62_q(
                *a.get_unchecked(i),
                *w.get_unchecked(i),
                *ws62.get_unchecked(i),
            );
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn pointwise_dot2_q_arm(a1: &[u64], s1: &[u64], a2: &[u64], s2: &[u64], out: &mut [u64]) {
        for i in 0..out.len() {
            let p1 = super::mulq(*a1.get_unchecked(i), *s1.get_unchecked(i));
            let p2 = super::mulq(*a2.get_unchecked(i), *s2.get_unchecked(i));
            *out.get_unchecked_mut(i) = super::addq(p1, p2);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn pointwise_dot2_shoup_lazy_arm(
        a1: &[u64],
        w1: &[u64],
        ws1: &[u64],
        a2: &[u64],
        w2: &[u64],
        ws2: &[u64],
        out: &mut [u64],
    ) {
        for i in 0..out.len() {
            let p1 = super::mul_shoup62_lazy(*a1.get_unchecked(i), *w1.get_unchecked(i), *ws1.get_unchecked(i));
            let p2 = super::mul_shoup62_lazy(*a2.get_unchecked(i), *w2.get_unchecked(i), *ws2.get_unchecked(i));
            *out.get_unchecked_mut(i) = super::red_2q(p1.wrapping_add(p2));
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn pointwise_decrypt_phase_q_arm(a1: &[u64], a2: &[u64], u_hat: &[u64], out: &mut [u64]) {
        let n = out.len();
        for i in 0..n {
            let p1 = super::mulq(*a1.get_unchecked(i), *u_hat.get_unchecked(i));
            let p2 = super::mulq(*a2.get_unchecked(i), *u_hat.get_unchecked(n - 1 - i));
            *out.get_unchecked_mut(i) = super::addq(p1, p2);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn pointwise_mul_shoup_acc_lazy_arm(acc: &mut [u64], x: &[u64], w: &[u64], ws62: &[u64]) {
        for i in 0..acc.len() {
            let p = super::mul_shoup62_lazy(*x.get_unchecked(i), *w.get_unchecked(i), *ws62.get_unchecked(i));
            *acc.get_unchecked_mut(i) = super::red_2q((*acc.get_unchecked(i)).wrapping_add(p));
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn mul_scalar_shoup_q_inplace_arm(a: &mut [u64], w: u64, ws62: u64) {
        for v in a.iter_mut() {
            *v = super::mul_shoup62_q(*v, w, ws62);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn fwht_block_q_arm(chunk: &mut [u64]) {
        let block = chunk.len();
        let q_vec = vdupq_n_u64(Q_STREAM);
        if block >= 2 {
            let mut base = 0usize;
            while base < block {
                let (a, b) = (chunk[base], chunk[base + 1]);
                chunk[base] = super::addq(a, b);
                chunk[base + 1] = if a >= b {
                    a.wrapping_sub(b)
                } else {
                    a.wrapping_add(Q_STREAM).wrapping_sub(b)
                };
                base += 2;
            }
        }
        let ptr = chunk.as_mut_ptr();
        let mut h = 2usize;
        while h < block {
            let mut base = 0usize;
            while base < block {
                let mut i = 0usize;
                while i + 2 <= h {
                    let va = vld1q_u64(ptr.add(base + i));
                    let vb = vld1q_u64(ptr.add(base + i + h));
                    vst1q_u64(ptr.add(base + i), add_q_x2(va, vb, q_vec));
                    vst1q_u64(ptr.add(base + i + h), sub_q_x2(va, vb, q_vec));
                    i += 2;
                }
                base += 2 * h;
            }
            h <<= 1;
        }
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn hsum_u64_x2(v: uint64x2_t) -> u128 {
        (vgetq_lane_u64::<0>(v) as u128) + (vgetq_lane_u64::<1>(v) as u128)
    }

    /// 2x-unrolled 4-wide fused `umlal` (`vmlal_u32`) 29-bit inner product, flushing every 32 steps.
    #[target_feature(enable = "neon")]
    pub unsafe fn dot_q_arm(a: &[u64], b: &[u64]) -> u64 {
        let n = a.len();
        let m29 = vdupq_n_u64(M29);
        let ap = a.as_ptr();
        let bp = b.as_ptr();
        let (mut total0, mut total1, mut total2) = (0u128, 0u128, 0u128);
        let mut i = 0usize;
        while i + 4 <= n {
            let (mut a0_0, mut a1_0, mut a2_0) = (vdupq_n_u64(0), vdupq_n_u64(0), vdupq_n_u64(0));
            let (mut a0_1, mut a1_1, mut a2_1) = (vdupq_n_u64(0), vdupq_n_u64(0), vdupq_n_u64(0));
            let block_end = (i + 32 * 4).min(n & !3);
            while i < block_end {
                let va0 = vld1q_u64(ap.add(i));
                let vb0 = vld1q_u64(bp.add(i));
                let x0 = vmovn_u64(vandq_u64(va0, m29));
                let x1 = vshrn_n_u64::<29>(va0);
                let y0 = vmovn_u64(vandq_u64(vb0, m29));
                let y1 = vshrn_n_u64::<29>(vb0);
                a0_0 = vmlal_u32(a0_0, x0, y0);
                a1_0 = vmlal_u32(a1_0, x0, y1);
                a1_0 = vmlal_u32(a1_0, x1, y0);
                a2_0 = vmlal_u32(a2_0, x1, y1);

                let va1 = vld1q_u64(ap.add(i + 2));
                let vb1 = vld1q_u64(bp.add(i + 2));
                let u0 = vmovn_u64(vandq_u64(va1, m29));
                let u1 = vshrn_n_u64::<29>(va1);
                let w0 = vmovn_u64(vandq_u64(vb1, m29));
                let w1 = vshrn_n_u64::<29>(vb1);
                a0_1 = vmlal_u32(a0_1, u0, w0);
                a1_1 = vmlal_u32(a1_1, u0, w1);
                a1_1 = vmlal_u32(a1_1, u1, w0);
                a2_1 = vmlal_u32(a2_1, u1, w1);
                i += 4;
            }
            total0 = total0.wrapping_add(hsum_u64_x2(a0_0)).wrapping_add(hsum_u64_x2(a0_1));
            total1 = total1.wrapping_add(hsum_u64_x2(a1_0)).wrapping_add(hsum_u64_x2(a1_1));
            total2 = total2.wrapping_add(hsum_u64_x2(a2_0)).wrapping_add(hsum_u64_x2(a2_1));
        }
        let mut res = super::fold_total_limb29_u128(total0, total1, total2);
        if i < n {
            let mut tail = 0u128;
            while i < n {
                tail = tail.wrapping_add((a[i] as u128).wrapping_mul(b[i] as u128));
                i += 1;
            }
            res = super::addq(res, super::reduce_u128_q(tail));
        }
        res
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn dot_q_pair_arm(a0s: &[u64], a1s: &[u64], b: &[u64]) -> (u64, u64) {
        let n = b.len();
        let m29 = vdupq_n_u64(M29);
        let p0 = a0s.as_ptr();
        let p1 = a1s.as_ptr();
        let bp = b.as_ptr();
        let (mut t00, mut t01, mut t02) = (0u128, 0u128, 0u128);
        let (mut t10, mut t11, mut t12) = (0u128, 0u128, 0u128);
        let mut i = 0usize;
        while i + 2 <= n {
            let (mut x0, mut x1, mut x2) = (vdupq_n_u64(0), vdupq_n_u64(0), vdupq_n_u64(0));
            let (mut y0, mut y1, mut y2) = (vdupq_n_u64(0), vdupq_n_u64(0), vdupq_n_u64(0));
            let block_end = (i + 32 * 2).min(n & !1);
            while i < block_end {
                let vb = vld1q_u64(bp.add(i));
                let b0 = vmovn_u64(vandq_u64(vb, m29));
                let b1 = vshrn_n_u64::<29>(vb);

                let va = vld1q_u64(p0.add(i));
                let a0 = vmovn_u64(vandq_u64(va, m29));
                let a1 = vshrn_n_u64::<29>(va);
                x0 = vmlal_u32(x0, a0, b0);
                x1 = vmlal_u32(x1, a0, b1);
                x1 = vmlal_u32(x1, a1, b0);
                x2 = vmlal_u32(x2, a1, b1);

                let vc = vld1q_u64(p1.add(i));
                let c0 = vmovn_u64(vandq_u64(vc, m29));
                let c1 = vshrn_n_u64::<29>(vc);
                y0 = vmlal_u32(y0, c0, b0);
                y1 = vmlal_u32(y1, c0, b1);
                y1 = vmlal_u32(y1, c1, b0);
                y2 = vmlal_u32(y2, c1, b1);
                i += 2;
            }
            t00 = t00.wrapping_add(hsum_u64_x2(x0));
            t01 = t01.wrapping_add(hsum_u64_x2(x1));
            t02 = t02.wrapping_add(hsum_u64_x2(x2));
            t10 = t10.wrapping_add(hsum_u64_x2(y0));
            t11 = t11.wrapping_add(hsum_u64_x2(y1));
            t12 = t12.wrapping_add(hsum_u64_x2(y2));
        }
        let mut r0 = super::fold_total_limb29_u128(t00, t01, t02);
        let mut r1 = super::fold_total_limb29_u128(t10, t11, t12);
        if i < n {
            let bv = b[i] as u128;
            r0 = super::addq(r0, super::reduce_u128_q((a0s[i] as u128).wrapping_mul(bv)));
            r1 = super::addq(r1, super::reduce_u128_q((a1s[i] as u128).wrapping_mul(bv)));
        }
        (r0, r1)
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn dot_q_signed_arm(u: &[u64], b: &[i64]) -> u64 {
        let n = u.len();
        let m29 = vdupq_n_u64(M29);
        let q_vec = vdupq_n_u64(Q_STREAM);
        let up = u.as_ptr();
        let bp = b.as_ptr();
        let (mut total0, mut total1, mut total2) = (0u128, 0u128, 0u128);
        let mut bad_acc = vdupq_n_u64(0);
        let mut i = 0usize;
        while i + 2 <= n {
            let (mut acc0, mut acc1, mut acc2) = (vdupq_n_u64(0), vdupq_n_u64(0), vdupq_n_u64(0));
            let block_end = (i + 32 * 2).min(n & !1);
            while i < block_end {
                let va = vld1q_u64(up.add(i));
                let vy = vld1q_s64(bp.add(i));
                let neg = vcltzq_s64(vy);
                let vb = vaddq_u64(vreinterpretq_u64_s64(vy), vandq_u64(neg, q_vec));
                bad_acc = vorrq_u64(bad_acc, vcgeq_u64(vb, q_vec));

                let a0 = vmovn_u64(vandq_u64(va, m29));
                let a1 = vshrn_n_u64::<29>(va);
                let b0 = vmovn_u64(vandq_u64(vb, m29));
                let b1 = vshrn_n_u64::<29>(vb);
                acc0 = vmlal_u32(acc0, a0, b0);
                acc1 = vmlal_u32(acc1, a0, b1);
                acc1 = vmlal_u32(acc1, a1, b0);
                acc2 = vmlal_u32(acc2, a1, b1);
                i += 2;
            }
            total0 = total0.wrapping_add(hsum_u64_x2(acc0));
            total1 = total1.wrapping_add(hsum_u64_x2(acc1));
            total2 = total2.wrapping_add(hsum_u64_x2(acc2));
        }
        if (vgetq_lane_u64::<0>(bad_acc) | vgetq_lane_u64::<1>(bad_acc)) != 0 {
            return super::dot_q_signed_scalar(u, b);
        }
        let mut res = super::fold_total_limb29_u128(total0, total1, total2);
        if i < n {
            res = super::addq(
                res,
                super::reduce_i128_q((u[i] as i128).wrapping_mul(b[i] as i128)),
            );
        }
        res
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn dot_q_signed_pair_arm(u0: &[u64], u1: &[u64], b: &[i64]) -> (u64, u64) {
        let n = b.len();
        let m29 = vdupq_n_u64(M29);
        let q_vec = vdupq_n_u64(Q_STREAM);
        let p0 = u0.as_ptr();
        let p1 = u1.as_ptr();
        let bp = b.as_ptr();
        let (mut t00, mut t01, mut t02) = (0u128, 0u128, 0u128);
        let (mut t10, mut t11, mut t12) = (0u128, 0u128, 0u128);
        let mut bad_acc = vdupq_n_u64(0);
        let mut i = 0usize;
        while i + 2 <= n {
            let (mut x0, mut x1, mut x2) = (vdupq_n_u64(0), vdupq_n_u64(0), vdupq_n_u64(0));
            let (mut y0, mut y1, mut y2) = (vdupq_n_u64(0), vdupq_n_u64(0), vdupq_n_u64(0));
            let block_end = (i + 32 * 2).min(n & !1);
            while i < block_end {
                let vy = vld1q_s64(bp.add(i));
                let neg = vcltzq_s64(vy);
                let vb = vaddq_u64(vreinterpretq_u64_s64(vy), vandq_u64(neg, q_vec));
                bad_acc = vorrq_u64(bad_acc, vcgeq_u64(vb, q_vec));
                let b0 = vmovn_u64(vandq_u64(vb, m29));
                let b1 = vshrn_n_u64::<29>(vb);

                let va = vld1q_u64(p0.add(i));
                let a0 = vmovn_u64(vandq_u64(va, m29));
                let a1 = vshrn_n_u64::<29>(va);
                x0 = vmlal_u32(x0, a0, b0);
                x1 = vmlal_u32(x1, a0, b1);
                x1 = vmlal_u32(x1, a1, b0);
                x2 = vmlal_u32(x2, a1, b1);

                let vc = vld1q_u64(p1.add(i));
                let c0 = vmovn_u64(vandq_u64(vc, m29));
                let c1 = vshrn_n_u64::<29>(vc);
                y0 = vmlal_u32(y0, c0, b0);
                y1 = vmlal_u32(y1, c0, b1);
                y1 = vmlal_u32(y1, c1, b0);
                y2 = vmlal_u32(y2, c1, b1);
                i += 2;
            }
            t00 = t00.wrapping_add(hsum_u64_x2(x0));
            t01 = t01.wrapping_add(hsum_u64_x2(x1));
            t02 = t02.wrapping_add(hsum_u64_x2(x2));
            t10 = t10.wrapping_add(hsum_u64_x2(y0));
            t11 = t11.wrapping_add(hsum_u64_x2(y1));
            t12 = t12.wrapping_add(hsum_u64_x2(y2));
        }
        if (vgetq_lane_u64::<0>(bad_acc) | vgetq_lane_u64::<1>(bad_acc)) != 0 {
            return (super::dot_q_signed_scalar(u0, b), super::dot_q_signed_scalar(u1, b));
        }
        let mut r0 = super::fold_total_limb29_u128(t00, t01, t02);
        let mut r1 = super::fold_total_limb29_u128(t10, t11, t12);
        if i < n {
            let bv = b[i] as i128;
            r0 = super::addq(r0, super::reduce_i128_q((u0[i] as i128).wrapping_mul(bv)));
            r1 = super::addq(r1, super::reduce_i128_q((u1[i] as i128).wrapping_mul(bv)));
        }
        (r0, r1)
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn dot_q_i8_arm(w_row: &[i8], rho: &[u64]) -> u64 {
        let n = w_row.len();
        let m29 = vdupq_n_u64(M29);
        let wp = w_row.as_ptr();
        let rp = rho.as_ptr();
        let (mut total0, mut total1) = (0i128, 0i128);
        let mut i = 0usize;
        while i + 8 <= n {
            let (mut a0_0, mut a1_0) = (vdupq_n_s64(0), vdupq_n_s64(0));
            let (mut a0_1, mut a1_1) = (vdupq_n_s64(0), vdupq_n_s64(0));
            let block_end = (i + 65536 * 8).min(n & !7);
            while i < block_end {
                let w8 = vmovl_s8(vld1_s8(wp.add(i)));
                let w_lo4 = vmovl_s16(vget_low_s16(w8));
                let w_hi4 = vmovl_s16(vget_high_s16(w8));

                let vr0 = vld1q_u64(rp.add(i));
                let vr1 = vld1q_u64(rp.add(i + 2));
                let vr2 = vld1q_u64(rp.add(i + 4));
                let vr3 = vld1q_u64(rp.add(i + 6));

                a0_0 = vmlal_s32(a0_0, vget_low_s32(w_lo4), vreinterpret_s32_u32(vmovn_u64(vandq_u64(vr0, m29))));
                a1_0 = vmlal_s32(a1_0, vget_low_s32(w_lo4), vreinterpret_s32_u32(vshrn_n_u64::<29>(vr0)));
                a0_1 = vmlal_s32(a0_1, vget_high_s32(w_lo4), vreinterpret_s32_u32(vmovn_u64(vandq_u64(vr1, m29))));
                a1_1 = vmlal_s32(a1_1, vget_high_s32(w_lo4), vreinterpret_s32_u32(vshrn_n_u64::<29>(vr1)));
                a0_0 = vmlal_s32(a0_0, vget_low_s32(w_hi4), vreinterpret_s32_u32(vmovn_u64(vandq_u64(vr2, m29))));
                a1_0 = vmlal_s32(a1_0, vget_low_s32(w_hi4), vreinterpret_s32_u32(vshrn_n_u64::<29>(vr2)));
                a0_1 = vmlal_s32(a0_1, vget_high_s32(w_hi4), vreinterpret_s32_u32(vmovn_u64(vandq_u64(vr3, m29))));
                a1_1 = vmlal_s32(a1_1, vget_high_s32(w_hi4), vreinterpret_s32_u32(vshrn_n_u64::<29>(vr3)));
                i += 8;
            }
            total0 = total0
                .wrapping_add(vgetq_lane_s64::<0>(a0_0) as i128)
                .wrapping_add(vgetq_lane_s64::<1>(a0_0) as i128)
                .wrapping_add(vgetq_lane_s64::<0>(a0_1) as i128)
                .wrapping_add(vgetq_lane_s64::<1>(a0_1) as i128);
            total1 = total1
                .wrapping_add(vgetq_lane_s64::<0>(a1_0) as i128)
                .wrapping_add(vgetq_lane_s64::<1>(a1_0) as i128)
                .wrapping_add(vgetq_lane_s64::<0>(a1_1) as i128)
                .wrapping_add(vgetq_lane_s64::<1>(a1_1) as i128);
        }
        while i < n {
            let rv = rho[i];
            let wv = w_row[i] as i128;
            total0 = total0.wrapping_add(wv.wrapping_mul((rv & M29) as i128));
            total1 = total1.wrapping_add(wv.wrapping_mul((rv >> 29) as i128));
            i += 1;
        }
        let r0 = super::reduce_i128_q(total0);
        let r1_mod = super::reduce_i128_q(total1);
        let r1 = super::reduce_u128_q((r1_mod as u128) << 29);
        super::addq(r0, r1)
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn fold_limb29_acc_add_q_zero_arm(
        chat: &mut [u64],
        acc_lo: &mut [u64],
        acc_mid: &mut [u64],
        acc_hi: &mut [u64],
    ) {
        let n = chat.len();
        let m29 = vdupq_n_u64(M29);
        let m30 = vdupq_n_u64(M30);
        let m58 = vdupq_n_u64(M58);
        let q_vec = vdupq_n_u64(Q_STREAM);
        let two_q = vdupq_n_u64(TWO_Q);
        let zero = vdupq_n_u64(0);
        let cp = chat.as_mut_ptr();
        let lp = acc_lo.as_mut_ptr();
        let mp = acc_mid.as_mut_ptr();
        let hp = acc_hi.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let a0 = vld1q_u64(lp.add(i));
            let a1 = vld1q_u64(mp.add(i));
            let a2 = vld1q_u64(hp.add(i));
            let r = fold_limb29_q_x2(a0, a1, a2, m29, m30, m58, q_vec, two_q);
            let cur = vld1q_u64(cp.add(i));
            vst1q_u64(cp.add(i), add_q_x2(cur, r, q_vec));
            vst1q_u64(lp.add(i), zero);
            vst1q_u64(mp.add(i), zero);
            vst1q_u64(hp.add(i), zero);
            i += 2;
        }
        if i < n {
            super::fold_limb29_acc_add_q_zero_scalar(
                &mut chat[i..],
                &mut acc_lo[i..],
                &mut acc_mid[i..],
                &mut acc_hi[i..],
            );
        }
    }

    #[target_feature(enable = "neon")]
    #[allow(clippy::too_many_arguments)]
    pub unsafe fn chain_phase3_ell8_fused_arm(
        wk: &[u64],
        digp: *const u64,
        a_w: [&[u64]; 8],
        a_ws: [&[u64]; 8],
        c1p: *mut u64,
        n: usize,
        i_lo: usize,
        i_hi: usize,
        ch: usize,
        h: usize,
        rho_p: &[Vec<u64>],
        acc_lo_p: *mut u64,
        acc_mid_p: *mut u64,
        acc_hi_p: *mut u64,
    ) {
        let m29 = vdupq_n_u64(M29);
        let mask2n = 2 * n - 1;
        let probes = rho_p.len();

        for s0 in (i_lo..i_hi).step_by(8) {
            let mut acc_c1 = [0u64; 8];
            acc_c1.copy_from_slice(&wk[s0..s0 + 8]);
            let mut blk = [[0u64; 8]; 8];
            for l in 0..8 {
                let dlp = digp.add(l * n + s0);
                let aw = &a_w[l][s0..s0 + 8];
                let aws = &a_ws[l][s0..s0 + 8];
                for i in 0..8 {
                    let d = *dlp.add(i);
                    acc_c1[i] = super::red_2q(acc_c1[i].wrapping_add(super::mul_shoup62_lazy(d, aw[i], aws[i])));
                    if probes > 0 {
                        blk[i][l] = d;
                    }
                }
            }
            for i in 0..8 {
                *c1p.add(s0 + i) = super::red_q(acc_c1[i]);
            }

            if probes > 0 {
                for i in 0..8 {
                    let s = s0 + i;
                    let r = (((2 * s + 1).wrapping_mul(h)) & mask2n) >> 1;
                    let so = if ch == 0 { s } else { n - 1 - s };
                    let dv0 = vld1q_u64(blk[i].as_ptr());
                    let dv1 = vld1q_u64(blk[i].as_ptr().add(2));
                    let dv2 = vld1q_u64(blk[i].as_ptr().add(4));
                    let dv3 = vld1q_u64(blk[i].as_ptr().add(6));
                    let d0 = [
                        vmovn_u64(vandq_u64(dv0, m29)),
                        vmovn_u64(vandq_u64(dv1, m29)),
                        vmovn_u64(vandq_u64(dv2, m29)),
                        vmovn_u64(vandq_u64(dv3, m29)),
                    ];
                    let d1 = [
                        vshrn_n_u64::<29>(dv0),
                        vshrn_n_u64::<29>(dv1),
                        vshrn_n_u64::<29>(dv2),
                        vshrn_n_u64::<29>(dv3),
                    ];
                    for (p_idx, rp) in rho_p.iter().enumerate() {
                        let x = *rp.get_unchecked(r);
                        let x0 = vdup_n_u32((x & M29) as u32);
                        let x1 = vdup_n_u32((x >> 29) as u32);
                        let off = (p_idx * n + so) * 8;
                        let lp = acc_lo_p.add(off);
                        let mp = acc_mid_p.add(off);
                        let hp = acc_hi_p.add(off);
                        for k in 0..4 {
                            let step = 2 * k;
                            let lo = vmlal_u32(vld1q_u64(lp.add(step)), x0, d0[k]);
                            let md = vmlal_u32(vmlal_u32(vld1q_u64(mp.add(step)), x0, d1[k]), x1, d0[k]);
                            let hi = vmlal_u32(vld1q_u64(hp.add(step)), x1, d1[k]);
                            vst1q_u64(lp.add(step), lo);
                            vst1q_u64(mp.add(step), md);
                            vst1q_u64(hp.add(step), hi);
                        }
                    }
                }
            }
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn decrypt_round_shift_arm(
        phase: &[u64],
        b_star: &[u64],
        delta_bits: u32,
        out: &mut [i64],
    ) {
        let n = out.len();
        let q_vec = vdupq_n_u64(Q_STREAM);
        let q_half = vdupq_n_u64(Q_HALF);
        let half = vdupq_n_s64(if delta_bits == 0 { 0 } else { 1i64 << (delta_bits - 1) });
        let neg_shift = vdupq_n_s64(-(delta_bits as i64));
        let pp = phase.as_ptr();
        let bp = b_star.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let v = add_q_x2(vld1q_u64(pp.add(i)), vld1q_u64(bp.add(i)), q_vec);
            let gt = vcgtq_u64(v, q_half);
            let cv = vreinterpretq_s64_u64(vsubq_u64(v, vandq_u64(gt, q_vec)));
            let rounded = vshlq_s64(vaddq_s64(cv, half), neg_shift);
            vst1q_s64(op.add(i), rounded);
            i += 2;
        }
        if i < n {
            super::decrypt_round_shift_scalar(&phase[i..], &b_star[i..], delta_bits, &mut out[i..]);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn fold64_q_inplace_arm(a: &mut [u64]) {
        let n = a.len();
        let m58 = vdupq_n_u64(M58);
        let q_vec = vdupq_n_u64(Q_STREAM);
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let v = vld1q_u64(ptr.add(i));
            vst1q_u64(ptr.add(i), fold64_q_x2(v, m58, q_vec));
            i += 2;
        }
        while i < n {
            a[i] = super::fold64_q(a[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn adjoint_mac_slice_limb29_arm(
        acc_lo: &mut [u64],
        acc_mid: &mut [u64],
        acc_hi: &mut [u64],
        x: u64,
        dv: &[u64],
    ) {
        let n = dv.len();
        let m29 = vdupq_n_u64(M29);
        let x0 = vdup_n_u32((x & M29) as u32);
        let x1 = vdup_n_u32((x >> 29) as u32);
        let lp = acc_lo.as_mut_ptr();
        let mp = acc_mid.as_mut_ptr();
        let hp = acc_hi.as_mut_ptr();
        let dp = dv.as_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let vdv = vld1q_u64(dp.add(i));
            let d0 = vmovn_u64(vandq_u64(vdv, m29));
            let d1 = vshrn_n_u64::<29>(vdv);
            let lo = vmlal_u32(vld1q_u64(lp.add(i)), x0, d0);
            let mid = vmlal_u32(vmlal_u32(vld1q_u64(mp.add(i)), x0, d1), x1, d0);
            let hi = vmlal_u32(vld1q_u64(hp.add(i)), x1, d1);
            vst1q_u64(lp.add(i), lo);
            vst1q_u64(mp.add(i), mid);
            vst1q_u64(hp.add(i), hi);
            i += 2;
        }
        if i < n {
            super::adjoint_mac_slice_limb29_scalar(
                &mut acc_lo[i..],
                &mut acc_mid[i..],
                &mut acc_hi[i..],
                x,
                &dv[i..],
            );
        }
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn center_sub_term_x2(
        vm: uint64x2_t,
        term: int64x2_t,
        two_q: uint64x2_t,
        q_vec: uint64x2_t,
        q_half: uint64x2_t,
    ) -> int64x2_t {
        let u = vaddq_u64(vsubq_u64(two_q, vm), vreinterpretq_u64_s64(term));
        let r = red_q_x2(red_q_x2(u, two_q), q_vec);
        let gt = vcgtq_u64(r, q_half);
        vreinterpretq_s64_u64(vsubq_u64(r, vandq_u64(gt, q_vec)))
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn encrypt_slot_center_i16_arm(
        mask: &[u64],
        noise: &[i64],
        x: &[i16],
        delta_bits: u32,
        out: &mut [i64],
    ) {
        let n = out.len();
        let q_vec = vdupq_n_u64(Q_STREAM);
        let two_q = vdupq_n_u64(TWO_Q);
        let q_half = vdupq_n_u64(Q_HALF);
        let shift_v = vdupq_n_s64(delta_bits as i64);
        let mp = mask.as_ptr();
        let np = noise.as_ptr();
        let xp = x.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let x4 = vmovl_s16(vld1_s16(xp.add(i)));
            let vx0 = vmovl_s32(vget_low_s32(x4));
            let vx1 = vmovl_s32(vget_high_s32(x4));
            let t0 = vaddq_s64(vld1q_s64(np.add(i)), vshlq_s64(vx0, shift_v));
            let t1 = vaddq_s64(vld1q_s64(np.add(i + 2)), vshlq_s64(vx1, shift_v));
            vst1q_s64(op.add(i), center_sub_term_x2(vld1q_u64(mp.add(i)), t0, two_q, q_vec, q_half));
            vst1q_s64(op.add(i + 2), center_sub_term_x2(vld1q_u64(mp.add(i + 2)), t1, two_q, q_vec, q_half));
            i += 4;
        }
        if i < n {
            super::encrypt_slot_center_i16_scalar(&mask[i..], &noise[i..], &x[i..], delta_bits, &mut out[i..]);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn encrypt_slot_center_i8_arm(
        mask: &[u64],
        noise: &[i64],
        x: &[i8],
        delta_bits: u32,
        out: &mut [i64],
    ) {
        let n = out.len();
        let q_vec = vdupq_n_u64(Q_STREAM);
        let two_q = vdupq_n_u64(TWO_Q);
        let q_half = vdupq_n_u64(Q_HALF);
        let shift_v = vdupq_n_s64(delta_bits as i64);
        let mp = mask.as_ptr();
        let np = noise.as_ptr();
        let xp = x.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 8 <= n {
            let x8 = vmovl_s8(vld1_s8(xp.add(i)));
            let x_lo4 = vmovl_s16(vget_low_s16(x8));
            let x_hi4 = vmovl_s16(vget_high_s16(x8));
            let vx0 = vmovl_s32(vget_low_s32(x_lo4));
            let vx1 = vmovl_s32(vget_high_s32(x_lo4));
            let vx2 = vmovl_s32(vget_low_s32(x_hi4));
            let vx3 = vmovl_s32(vget_high_s32(x_hi4));
            let t0 = vaddq_s64(vld1q_s64(np.add(i)), vshlq_s64(vx0, shift_v));
            let t1 = vaddq_s64(vld1q_s64(np.add(i + 2)), vshlq_s64(vx1, shift_v));
            let t2 = vaddq_s64(vld1q_s64(np.add(i + 4)), vshlq_s64(vx2, shift_v));
            let t3 = vaddq_s64(vld1q_s64(np.add(i + 6)), vshlq_s64(vx3, shift_v));
            vst1q_s64(op.add(i), center_sub_term_x2(vld1q_u64(mp.add(i)), t0, two_q, q_vec, q_half));
            vst1q_s64(op.add(i + 2), center_sub_term_x2(vld1q_u64(mp.add(i + 2)), t1, two_q, q_vec, q_half));
            vst1q_s64(op.add(i + 4), center_sub_term_x2(vld1q_u64(mp.add(i + 4)), t2, two_q, q_vec, q_half));
            vst1q_s64(op.add(i + 6), center_sub_term_x2(vld1q_u64(mp.add(i + 6)), t3, two_q, q_vec, q_half));
            i += 8;
        }
        if i < n {
            super::encrypt_slot_center_i8_scalar(&mask[i..], &noise[i..], &x[i..], delta_bits, &mut out[i..]);
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn encrypt_slot_center_zero_arm(mask: &[u64], noise: &[i64], out: &mut [i64]) {
        let n = out.len();
        let q_vec = vdupq_n_u64(Q_STREAM);
        let two_q = vdupq_n_u64(TWO_Q);
        let q_half = vdupq_n_u64(Q_HALF);
        let mp = mask.as_ptr();
        let np = noise.as_ptr();
        let op = out.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let vn = vld1q_s64(np.add(i));
            vst1q_s64(op.add(i), center_sub_term_x2(vld1q_u64(mp.add(i)), vn, two_q, q_vec, q_half));
            i += 2;
        }
        if i < n {
            super::encrypt_slot_center_zero_scalar(&mask[i..], &noise[i..], &mut out[i..]);
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// Runtime-dispatched public entry points
// ---------------------------------------------------------------------------------------------------------

/// Active SIMD backend identifier (diagnostics / microbench reporting).
pub fn active_simd_backend() -> &'static str {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512f") {
            return "avx512f";
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            return "avx2";
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        if cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon") {
            return "aarch64-asimd";
        }
    }
    "scalar"
}

/// Forward Cooley-Tukey negacyclic NTT (natural order -> bit-reversed order, canonical `[0, Q_STREAM)`).
#[inline]
pub fn forward_bitrev(a: &mut [u64], t: &NttQTables) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified via runtime CPUID; `a.len() == t.n` checked inside.
            unsafe { avx512::forward_bitrev_avx512(a, t) };
            return;
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified via runtime CPUID; `a.len() == t.n` checked inside.
            unsafe { avx2::forward_bitrev_avx2(a, t) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon") {
        // SAFETY: AArch64 ASIMD verified via runtime detection; `a.len() == t.n` checked inside.
        unsafe { arm_simd::forward_bitrev_arm(a, t) };
        return;
    }
    forward_bitrev_scalar(a, t);
}

/// Unscaled Gentleman-Sande inverse NTT (bit-reversed order -> natural order, lazy output in `[0, 2*Q_STREAM)`).
#[inline]
pub fn inverse_bitrev_unscaled_lazy(a: &mut [u64], t: &NttQTables) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified via runtime CPUID; `a.len() == t.n` checked inside.
            unsafe { avx512::inverse_bitrev_unscaled_lazy_avx512(a, t) };
            return;
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified via runtime CPUID; `a.len() == t.n` checked inside.
            unsafe { avx2::inverse_bitrev_unscaled_lazy_avx2(a, t) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon") {
        // SAFETY: AArch64 ASIMD verified via runtime detection; `a.len() == t.n` checked inside.
        unsafe { arm_simd::inverse_bitrev_unscaled_lazy_arm(a, t) };
        return;
    }
    inverse_bitrev_unscaled_lazy_scalar(a, t);
}

/// Scaled Gentleman-Sande inverse NTT (bit-reversed order -> natural order, fused `n^{-1}` scaling, canonical `[0, Q_STREAM)`).
#[inline]
pub fn inverse_bitrev_scaled(a: &mut [u64], t: &NttQTables) {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified via runtime CPUID; `a.len() == t.n` checked inside.
            unsafe { avx512::inverse_bitrev_scaled_avx512(a, t) };
            return;
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified via runtime CPUID; `a.len() == t.n` checked inside.
            unsafe { avx2::inverse_bitrev_scaled_avx2(a, t) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon") {
        // SAFETY: AArch64 ASIMD verified via runtime detection; `a.len() == t.n` checked inside.
        unsafe { arm_simd::inverse_bitrev_scaled_arm(a, t) };
        return;
    }
    inverse_bitrev_scaled_scalar(a, t);
}

/// Single Gentleman-Sande butterfly block on contiguous `(lo, hi)` (used by parallel inverse NTT).
#[inline]
pub fn gs_block(lo: &mut [u64], hi: &mut [u64], w: u64, ws62: u64) {
    #[cfg(target_arch = "x86_64")]
    {
        if lo.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; lengths checked by caller.
            unsafe { avx512::gs_block_avx512(lo, hi, w, ws62) };
            return;
        }
        if lo.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; lengths checked by caller.
            unsafe { avx2::gs_block_avx2(lo, hi, w, ws62) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if lo.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; lengths checked by caller.
        unsafe { arm_simd::gs_block_arm(lo, hi, w, ws62) };
        return;
    }
    gs_block_scalar(lo, hi, w, ws62);
}

/// Final scaled Gentleman-Sande butterfly block on contiguous `(lo, hi)`.
#[inline]
pub fn gs_last_scaled_block(lo: &mut [u64], hi: &mut [u64], n_inv: (u64, u64), w1_n_inv: (u64, u64)) {
    #[cfg(target_arch = "x86_64")]
    {
        if lo.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; lengths checked by caller.
            unsafe { avx512::gs_last_scaled_block_avx512(lo, hi, n_inv, w1_n_inv) };
            return;
        }
        if lo.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; lengths checked by caller.
            unsafe { avx2::gs_last_scaled_block_avx2(lo, hi, n_inv, w1_n_inv) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if lo.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; lengths checked by caller.
        unsafe { arm_simd::gs_last_scaled_block_arm(lo, hi, n_inv, w1_n_inv) };
        return;
    }
    gs_last_scaled_block_scalar(lo, hi, n_inv, w1_n_inv);
}

/// Worker-slice Gentleman-Sande `t == 1` stage (`a` holds `2 * blocks` elements).
#[inline]
pub fn gs_stage_t1_slice(a: &mut [u64], t: &NttQTables, block_start: usize) {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len() >= 16
            && (a.len() & 15) == 0
            && (block_start & 7) == 0
            && std::arch::is_x86_feature_detected!("avx512f")
        {
            // SAFETY: AVX-512F verified; `block_start + a.len()/2 <= t.n/2`.
            unsafe { avx512::gs_stage_t1_slice_avx512(a, &t.inv_t1_nat, block_start) };
            return;
        }
        if a.len() >= 8
            && (a.len() & 7) == 0
            && (block_start & 3) == 0
            && std::arch::is_x86_feature_detected!("avx2")
        {
            // SAFETY: AVX2 verified; `block_start + a.len()/2 <= t.n/2`.
            unsafe { avx2::gs_stage_t1_slice_avx2(a, &t.inv_t1, block_start) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 4 && (a.len() & 3) == 0 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        let h = t.n >> 1;
        let pairs = a.len() >> 1;
        // SAFETY: AArch64 ASIMD verified; `block_start + a.len()/2 <= t.n/2`.
        unsafe { arm_simd::gs_stage_t1_slice_arm(a, &t.inv_tw[h + block_start..h + block_start + pairs]) };
        return;
    }
    let h = t.n >> 1;
    for (k, blk) in a.chunks_exact_mut(2).enumerate() {
        let (w, ws) = t.inv_tw[h + block_start + k];
        let (u, v) = (blk[0], blk[1]);
        blk[0] = red_2q(u.wrapping_add(v));
        blk[1] = mul_shoup62_lazy(u.wrapping_add(TWO_Q).wrapping_sub(v), w, ws);
    }
}

/// Worker-slice Gentleman-Sande `t == 2` stage (`a` holds `4 * blocks` elements).
#[inline]
pub fn gs_stage_t2_slice(a: &mut [u64], t: &NttQTables, block_start: usize) {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len() >= 16
            && (a.len() & 15) == 0
            && (block_start & 3) == 0
            && std::arch::is_x86_feature_detected!("avx512f")
        {
            // SAFETY: AVX-512F verified; `tw_start = 2 * block_start`.
            unsafe { avx512::gs_stage_t2_slice_avx512(a, &t.inv_t2, block_start * 2) };
            return;
        }
        if a.len() >= 8
            && (a.len() & 7) == 0
            && (block_start & 1) == 0
            && std::arch::is_x86_feature_detected!("avx2")
        {
            // SAFETY: AVX2 verified; `tw_start = 2 * block_start`.
            unsafe { avx2::gs_stage_t2_slice_avx2(a, &t.inv_t2, block_start * 2) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 4 && (a.len() & 3) == 0 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        let h = t.n >> 2;
        let blocks = a.len() >> 2;
        // SAFETY: AArch64 ASIMD verified; slice bounds checked.
        unsafe { arm_simd::gs_stage_t2_slice_arm(a, &t.inv_tw[h + block_start..h + block_start + blocks]) };
        return;
    }
    let h = t.n >> 2;
    for (k, blk) in a.chunks_exact_mut(4).enumerate() {
        let (w, ws) = t.inv_tw[h + block_start + k];
        let (lo, hi) = blk.split_at_mut(2);
        gs_block_scalar(lo, hi, w, ws);
    }
}

/// Pointwise canonical product `out[i] = a[i] * b[i] mod Q_STREAM`.
#[inline]
pub fn pointwise_mul_q(a: &[u64], b: &[u64], out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    assert_eq!(b.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    {
        if out.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths asserted equal.
            unsafe { avx512::pointwise_mul_q_avx512(a, b, out) };
            return;
        }
        if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths asserted equal.
            unsafe { avx2::pointwise_mul_q_avx2(a, b, out) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths asserted equal.
        unsafe { arm_simd::pointwise_mul_q_arm(a, b, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = mulq(a[i], b[i]);
    }
}

/// In-place lazy Shoup pointwise multiply `a[i] = mul_shoup62_lazy(a[i], w[i], ws62[i])` (output in `[0, 2*Q_STREAM)`).
#[inline]
pub fn pointwise_mul_shoup_lazy_inplace(a: &mut [u64], w: &[u64], ws62: &[u64]) {
    assert_eq!(a.len(), w.len());
    assert_eq!(a.len(), ws62.len());
    #[cfg(target_arch = "x86_64")]
    {
        if a.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths asserted equal.
            unsafe { avx512::pointwise_mul_shoup_lazy_inplace_avx512(a, w, ws62) };
            return;
        }
        if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths asserted equal.
            unsafe { avx2::pointwise_mul_shoup_lazy_inplace_avx2(a, w, ws62) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths asserted equal.
        unsafe { arm_simd::pointwise_mul_shoup_lazy_inplace_arm(a, w, ws62) };
        return;
    }
    for i in 0..a.len() {
        a[i] = mul_shoup62_lazy(a[i], w[i], ws62[i]);
    }
}

/// Canonical Shoup pointwise multiply `out[i] = mul_shoup62_q(a[i], w[i], ws62[i])` (output in `[0, Q_STREAM)`).
#[inline]
pub fn pointwise_mul_shoup_q(a: &[u64], w: &[u64], ws62: &[u64], out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    assert_eq!(w.len(), out.len());
    assert_eq!(ws62.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    {
        if out.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths asserted equal.
            unsafe { avx512::pointwise_mul_shoup_q_avx512(a, w, ws62, out) };
            return;
        }
        if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths asserted equal.
            unsafe { avx2::pointwise_mul_shoup_q_avx2(a, w, ws62, out) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths asserted equal.
        unsafe { arm_simd::pointwise_mul_shoup_q_arm(a, w, ws62, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = mul_shoup62_q(a[i], w[i], ws62[i]);
    }
}

/// Pointwise canonical 2-term dot `out[i] = (a1[i]*s1[i] + a2[i]*s2[i]) mod Q_STREAM`.
#[inline]
pub fn pointwise_dot2_q(a1: &[u64], s1: &[u64], a2: &[u64], s2: &[u64], out: &mut [u64]) {
    assert_eq!(a1.len(), out.len());
    assert_eq!(s1.len(), out.len());
    assert_eq!(a2.len(), out.len());
    assert_eq!(s2.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    {
        if out.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths asserted equal.
            unsafe { avx512::pointwise_dot2_q_avx512(a1, s1, a2, s2, out) };
            return;
        }
        if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths asserted equal.
            unsafe { avx2::pointwise_dot2_q_avx2(a1, s1, a2, s2, out) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths asserted equal.
        unsafe { arm_simd::pointwise_dot2_q_arm(a1, s1, a2, s2, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = addq(mulq(a1[i], s1[i]), mulq(a2[i], s2[i]));
    }
}

/// Pointwise lazy Shoup 2-term dot `out[i] = red_2q(a1[i]*w1[i] + a2[i]*w2[i])` in `[0, 2*Q_STREAM)`.
#[inline]
pub fn pointwise_dot2_shoup_lazy(
    a1: &[u64],
    w1: &[u64],
    ws1: &[u64],
    a2: &[u64],
    w2: &[u64],
    ws2: &[u64],
    out: &mut [u64],
) {
    let n = out.len();
    assert_eq!(a1.len(), n);
    assert_eq!(w1.len(), n);
    assert_eq!(ws1.len(), n);
    assert_eq!(a2.len(), n);
    assert_eq!(w2.len(), n);
    assert_eq!(ws2.len(), n);
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths asserted equal.
            unsafe { avx512::pointwise_dot2_shoup_lazy_avx512(a1, w1, ws1, a2, w2, ws2, out) };
            return;
        }
        if n >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths asserted equal.
            unsafe { avx2::pointwise_dot2_shoup_lazy_avx2(a1, w1, ws1, a2, w2, ws2, out) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if n >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths asserted equal.
        unsafe { arm_simd::pointwise_dot2_shoup_lazy_arm(a1, w1, ws1, a2, w2, ws2, out) };
        return;
    }
    for i in 0..n {
        let p1 = mul_shoup62_lazy(a1[i], w1[i], ws1[i]);
        let p2 = mul_shoup62_lazy(a2[i], w2[i], ws2[i]);
        out[i] = red_2q(p1.wrapping_add(p2));
    }
}

/// Pointwise RLWE decryption phase `out[i] = (a1[i]*u_hat[i] + a2[i]*u_hat[n - 1 - i]) mod Q_STREAM`.
#[inline]
pub fn pointwise_decrypt_phase_q(a1: &[u64], a2: &[u64], u_hat: &[u64], out: &mut [u64]) {
    let n = out.len();
    assert_eq!(a1.len(), n);
    assert_eq!(a2.len(), n);
    assert_eq!(u_hat.len(), n);
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths asserted equal.
            unsafe { avx512::pointwise_decrypt_phase_q_avx512(a1, a2, u_hat, out) };
            return;
        }
        if n >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths asserted equal.
            unsafe { avx2::pointwise_decrypt_phase_q_avx2(a1, a2, u_hat, out) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if n >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths asserted equal.
        unsafe { arm_simd::pointwise_decrypt_phase_q_arm(a1, a2, u_hat, out) };
        return;
    }
    for i in 0..n {
        out[i] = addq(mulq(a1[i], u_hat[i]), mulq(a2[i], u_hat[n - 1 - i]));
    }
}

/// Fused `acc[i] = red_2q(acc[i] + mul_shoup62_lazy(x[i], w[i], ws62[i]))`.
#[inline]
pub fn pointwise_mul_shoup_acc_lazy(acc: &mut [u64], x: &[u64], w: &[u64], ws62: &[u64]) {
    assert_eq!(acc.len(), x.len());
    assert_eq!(acc.len(), w.len());
    assert_eq!(acc.len(), ws62.len());
    #[cfg(target_arch = "x86_64")]
    {
        if acc.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths asserted equal.
            unsafe { avx512::pointwise_mul_shoup_acc_lazy_avx512(acc, x, w, ws62) };
            return;
        }
        if acc.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths asserted equal.
            unsafe { avx2::pointwise_mul_shoup_acc_lazy_avx2(acc, x, w, ws62) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if acc.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths asserted equal.
        unsafe { arm_simd::pointwise_mul_shoup_acc_lazy_arm(acc, x, w, ws62) };
        return;
    }
    for i in 0..acc.len() {
        acc[i] = red_2q(acc[i].wrapping_add(mul_shoup62_lazy(x[i], w[i], ws62[i])));
    }
}

/// In-place scalar Shoup multiply `a[i] = (a[i] * w) mod Q_STREAM` (for `a[i] < 16 * Q_STREAM`).
#[inline]
pub fn mul_scalar_shoup_q_inplace(a: &mut [u64], w: u64, ws62: u64) {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified.
            unsafe { avx512::mul_scalar_shoup_q_inplace_avx512(a, w, ws62) };
            return;
        }
        if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified.
            unsafe { avx2::mul_scalar_shoup_q_inplace_avx2(a, w, ws62) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified.
        unsafe { arm_simd::mul_scalar_shoup_q_inplace_arm(a, w, ws62) };
        return;
    }
    for x in a.iter_mut() {
        *x = mul_shoup62_q(*x, w, ws62);
    }
}

/// Vectorized in-place power-of-two Walsh-Hadamard transform over `Z_{Q_STREAM}` on one block.
#[inline]
pub fn fwht_block_q(chunk: &mut [u64]) {
    let block = chunk.len();
    debug_assert!(block.is_power_of_two());
    if block <= 1 {
        return;
    }
    #[cfg(target_arch = "x86_64")]
    {
        if block >= 16 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; `block` is power of two >= 16.
            unsafe { avx512::fwht_block_q_avx512(chunk) };
            return;
        }
        if block >= 8 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; `block` is power of two >= 8.
            unsafe { avx2::fwht_block_q_avx2(chunk) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if block >= 4 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; `block` is power of two >= 4.
        unsafe { arm_simd::fwht_block_q_arm(chunk) };
        return;
    }
    let mut h = 1usize;
    while h < block {
        for base in (0..block).step_by(2 * h) {
            for i in base..base + h {
                let (a, b) = (chunk[i], chunk[i + h]);
                chunk[i] = addq(a, b);
                chunk[i + h] = if a >= b {
                    a.wrapping_sub(b)
                } else {
                    a.wrapping_add(Q_STREAM).wrapping_sub(b)
                };
            }
        }
        h <<= 1;
    }
}

/// Vectorized `sum a[i] * b[i] mod Q_STREAM` for canonical residues `< Q_STREAM`.
#[inline]
pub fn dot_q(a: &[u64], b: &[u64]) -> u64 {
    assert_eq!(a.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    {
        if a.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths equal.
            return unsafe { avx512::dot_q_avx512(a, b) };
        }
        if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths equal.
            return unsafe { avx2::dot_q_avx2(a, b) };
        }
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 4 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths equal.
        return unsafe { arm_simd::dot_q_arm(a, b) };
    }
    dot_q_scalar(a, b)
}

/// Vectorized fused `tau = 2` probe inner product `(dot_q(a0, b), dot_q(a1, b))` reading `b` once.
#[inline]
pub fn dot_q_pair(a0: &[u64], a1: &[u64], b: &[u64]) -> (u64, u64) {
    assert_eq!(a0.len(), b.len());
    assert_eq!(a1.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    {
        if b.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths equal.
            return unsafe { avx512::dot_q_pair_avx512(a0, a1, b) };
        }
        if b.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths equal.
            return unsafe { avx2::dot_q_pair_avx2(a0, a1, b) };
        }
    }
    #[cfg(target_arch = "aarch64")]
    if b.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths equal.
        return unsafe { arm_simd::dot_q_pair_arm(a0, a1, b) };
    }
    (dot_q_scalar(a0, b), dot_q_scalar(a1, b))
}

/// Vectorized signed inner product `sum u[i] * b[i] mod Q_STREAM` (exact for all `b[i]: i64`).
#[inline]
pub fn dot_q_signed(u: &[u64], b: &[i64]) -> u64 {
    assert_eq!(u.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    {
        if u.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths equal.
            return unsafe { avx512::dot_q_signed_avx512(u, b) };
        }
        if u.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths equal.
            return unsafe { avx2::dot_q_signed_avx2(u, b) };
        }
    }
    #[cfg(target_arch = "aarch64")]
    if u.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths equal.
        return unsafe { arm_simd::dot_q_signed_arm(u, b) };
    }
    dot_q_signed_scalar(u, b)
}

/// Vectorized fused `tau = 2` signed inner product reading & converting `b` once.
#[inline]
pub fn dot_q_signed_pair(u0: &[u64], u1: &[u64], b: &[i64]) -> (u64, u64) {
    assert_eq!(u0.len(), b.len());
    assert_eq!(u1.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    {
        if b.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths equal.
            return unsafe { avx512::dot_q_signed_pair_avx512(u0, u1, b) };
        }
        if b.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths equal.
            return unsafe { avx2::dot_q_signed_pair_avx2(u0, u1, b) };
        }
    }
    #[cfg(target_arch = "aarch64")]
    if b.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths equal.
        return unsafe { arm_simd::dot_q_signed_pair_arm(u0, u1, b) };
    }
    (dot_q_signed_scalar(u0, b), dot_q_signed_scalar(u1, b))
}

/// Vectorized signed `i8 * u64` inner product `sum w_row[i] * rho[i] mod Q_STREAM` for `scan_image`.
#[inline]
pub fn dot_q_i8(w_row: &[i8], rho: &[u64]) -> u64 {
    assert_eq!(w_row.len(), rho.len());
    #[cfg(target_arch = "x86_64")]
    {
        if w_row.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths equal.
            return unsafe { avx512::dot_q_i8_avx512(w_row, rho) };
        }
        if w_row.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths equal.
            return unsafe { avx2::dot_q_i8_avx2(w_row, rho) };
        }
    }
    #[cfg(target_arch = "aarch64")]
    if w_row.len() >= 8 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths equal.
        return unsafe { arm_simd::dot_q_i8_arm(w_row, rho) };
    }
    dot_q_i8_scalar(w_row, rho)
}

/// Vectorized zero-mul Proth-58 fold of 29-bit limb accumulators into `chat` mod `Q_STREAM` + zeroing.
#[inline]
pub fn fold_limb29_acc_add_q_zero(
    chat: &mut [u64],
    acc_lo: &mut [u64],
    acc_mid: &mut [u64],
    acc_hi: &mut [u64],
) {
    assert_eq!(chat.len(), acc_lo.len());
    assert_eq!(chat.len(), acc_mid.len());
    assert_eq!(chat.len(), acc_hi.len());
    #[cfg(target_arch = "x86_64")]
    {
        if chat.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths asserted equal.
            unsafe { avx512::fold_limb29_acc_add_q_zero_avx512(chat, acc_lo, acc_mid, acc_hi) };
            return;
        }
        if chat.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths asserted equal.
            unsafe { avx2::fold_limb29_acc_add_q_zero_avx2(chat, acc_lo, acc_mid, acc_hi) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if chat.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths asserted equal.
        unsafe { arm_simd::fold_limb29_acc_add_q_zero_arm(chat, acc_lo, acc_mid, acc_hi) };
        return;
    }
    fold_limb29_acc_add_q_zero_scalar(chat, acc_lo, acc_mid, acc_hi);
}

/// Fused Horner Phase 3 (`ell == 8`) over `s0 in (i_lo..i_hi).step_by(8)`:
/// accumulates `c1[i_lo..i_hi]` via Shoup62 and updates 29-bit limb adjoint accumulators for all probes.
///
/// # Safety
/// - `i_lo <= i_hi <= n`, `i_lo % 8 == 0`, `i_hi % 8 == 0`, `n` is a power of two.
/// - `digp` points to at least `8 * n` readable `u64`s (`dig[l * n + s]`).
/// - `c1p` points to at least `n` writable `u64`s disjoint from other workers on `i_lo..i_hi`.
/// - When `!rho_p.is_empty()`, every `rp` in `rho_p` has length `n`, and `acc_lo_p`, `acc_mid_p`,
///   `acc_hi_p` each point to `rho_p.len() * n * 8` writable `u64`s disjoint on `so in so_lo..so_hi`.
#[allow(clippy::too_many_arguments)]
#[inline]
pub unsafe fn chain_phase3_ell8_fused_raw(
    wk: &[u64],
    digp: *const u64,
    a_w: [&[u64]; 8],
    a_ws: [&[u64]; 8],
    c1p: *mut u64,
    n: usize,
    i_lo: usize,
    i_hi: usize,
    ch: usize,
    h: usize,
    rho_p: &[Vec<u64>],
    acc_lo_p: *mut u64,
    acc_mid_p: *mut u64,
    acc_hi_p: *mut u64,
) {
    debug_assert!(i_lo <= i_hi && i_hi <= n && (i_lo & 7) == 0 && (i_hi & 7) == 0);
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512f") {
            avx512::chain_phase3_ell8_fused_avx512(
                wk, digp, a_w, a_ws, c1p, n, i_lo, i_hi, ch, h, rho_p, acc_lo_p, acc_mid_p, acc_hi_p,
            );
            return;
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            avx2::chain_phase3_ell8_fused_avx2(
                wk, digp, a_w, a_ws, c1p, n, i_lo, i_hi, ch, h, rho_p, acc_lo_p, acc_mid_p, acc_hi_p,
            );
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon") {
        arm_simd::chain_phase3_ell8_fused_arm(
            wk, digp, a_w, a_ws, c1p, n, i_lo, i_hi, ch, h, rho_p, acc_lo_p, acc_mid_p, acc_hi_p,
        );
        return;
    }
    chain_phase3_ell8_fused_scalar(
        wk, digp, a_w, a_ws, c1p, n, i_lo, i_hi, ch, h, rho_p, acc_lo_p, acc_mid_p, acc_hi_p,
    );
}

/// Vectorized decryption finalize: `out[i] = round(center_q(addq(phase[i], b_star[i])) / 2^delta_bits)`.
#[inline]
pub fn decrypt_round_shift(phase: &[u64], b_star: &[u64], delta_bits: u32, out: &mut [i64]) {
    let n = out.len();
    assert_eq!(phase.len(), n);
    assert_eq!(b_star.len(), n);
    assert!(delta_bits <= 28);
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; slice lengths asserted equal.
            unsafe { avx512::decrypt_round_shift_avx512(phase, b_star, delta_bits, out) };
            return;
        }
        if n >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; slice lengths asserted equal.
            unsafe { avx2::decrypt_round_shift_avx2(phase, b_star, delta_bits, out) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if n >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; slice lengths asserted equal.
        unsafe { arm_simd::decrypt_round_shift_arm(phase, b_star, delta_bits, out) };
        return;
    }
    decrypt_round_shift_scalar(phase, b_star, delta_bits, out);
}

/// Vectorized zero-mul Proth-58 in-place fold `a[i] = a[i] mod Q_STREAM` for arbitrary `u64` entries.
#[inline]
pub fn fold64_q_inplace(a: &mut [u64]) {
    #[cfg(target_arch = "x86_64")]
    {
        if a.len() >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified.
            unsafe { avx512::fold64_q_inplace_avx512(a) };
            return;
        }
        if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified.
            unsafe { avx2::fold64_q_inplace_avx2(a) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified.
        unsafe { arm_simd::fold64_q_inplace_arm(a) };
        return;
    }
    fold64_q_inplace_scalar(a);
}

/// Vectorized 29-bit limb MAC `acc += x * dv` (exact up to 32 steps before `fold_limb29_acc_add_q_zero`).
#[inline]
pub fn adjoint_mac_slice_limb29(
    acc_lo: &mut [u64],
    acc_mid: &mut [u64],
    acc_hi: &mut [u64],
    x: u64,
    dv: &[u64],
) {
    let n = dv.len();
    assert_eq!(acc_lo.len(), n);
    assert_eq!(acc_mid.len(), n);
    assert_eq!(acc_hi.len(), n);
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; lengths asserted equal.
            unsafe { avx512::adjoint_mac_slice_limb29_avx512(acc_lo, acc_mid, acc_hi, x, dv) };
            return;
        }
        if n >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; lengths asserted equal.
            unsafe { avx2::adjoint_mac_slice_limb29_avx2(acc_lo, acc_mid, acc_hi, x, dv) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if n >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; lengths asserted equal.
        unsafe { arm_simd::adjoint_mac_slice_limb29_arm(acc_lo, acc_mid, acc_hi, x, dv) };
        return;
    }
    adjoint_mac_slice_limb29_scalar(acc_lo, acc_mid, acc_hi, x, dv);
}

/// Vectorized branchless RLWE query slot encryption & centering (`i16` activations):
/// `out[i] = center_q((-mask[i] + noise[i] + (x[i] << delta_bits)) mod Q_STREAM)`.
#[inline]
pub fn encrypt_slot_center_i16(
    mask: &[u64],
    noise: &[i64],
    x: &[i16],
    delta_bits: u32,
    out: &mut [i64],
) {
    let n = out.len();
    assert_eq!(mask.len(), n);
    assert_eq!(noise.len(), n);
    assert_eq!(x.len(), n);
    assert!(delta_bits <= 28);
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; lengths asserted equal.
            unsafe { avx512::encrypt_slot_center_i16_avx512(mask, noise, x, delta_bits, out) };
            return;
        }
        if n >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; lengths asserted equal.
            unsafe { avx2::encrypt_slot_center_i16_avx2(mask, noise, x, delta_bits, out) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if n >= 4 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; lengths asserted equal.
        unsafe { arm_simd::encrypt_slot_center_i16_arm(mask, noise, x, delta_bits, out) };
        return;
    }
    encrypt_slot_center_i16_scalar(mask, noise, x, delta_bits, out);
}

/// Vectorized branchless RLWE query slot encryption & centering (`i8` activations).
#[inline]
pub fn encrypt_slot_center_i8(
    mask: &[u64],
    noise: &[i64],
    x: &[i8],
    delta_bits: u32,
    out: &mut [i64],
) {
    let n = out.len();
    assert_eq!(mask.len(), n);
    assert_eq!(noise.len(), n);
    assert_eq!(x.len(), n);
    assert!(delta_bits <= 28);
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; lengths asserted equal.
            unsafe { avx512::encrypt_slot_center_i8_avx512(mask, noise, x, delta_bits, out) };
            return;
        }
        if n >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; lengths asserted equal.
            unsafe { avx2::encrypt_slot_center_i8_avx2(mask, noise, x, delta_bits, out) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if n >= 8 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; lengths asserted equal.
        unsafe { arm_simd::encrypt_slot_center_i8_arm(mask, noise, x, delta_bits, out) };
        return;
    }
    encrypt_slot_center_i8_scalar(mask, noise, x, delta_bits, out);
}

/// Vectorized branchless RLWE query slot encryption & centering for zero-message padding rows.
#[inline]
pub fn encrypt_slot_center_zero(mask: &[u64], noise: &[i64], out: &mut [i64]) {
    let n = out.len();
    assert_eq!(mask.len(), n);
    assert_eq!(noise.len(), n);
    #[cfg(target_arch = "x86_64")]
    {
        if n >= 8 && std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: AVX-512F verified; lengths asserted equal.
            unsafe { avx512::encrypt_slot_center_zero_avx512(mask, noise, out) };
            return;
        }
        if n >= 4 && std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 verified; lengths asserted equal.
            unsafe { avx2::encrypt_slot_center_zero_avx2(mask, noise, out) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    if n >= 2 && (cfg!(target_feature = "neon") || std::arch::is_aarch64_feature_detected!("neon")) {
        // SAFETY: AArch64 ASIMD verified; lengths asserted equal.
        unsafe { arm_simd::encrypt_slot_center_zero_arm(mask, noise, out) };
        return;
    }
    encrypt_slot_center_zero_scalar(mask, noise, out);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stream_reinspire::{inv5_powers, res_q};
    use hfhss_benches::SplitMix64;
    use std::hint::black_box;
    use std::time::Instant;

    fn rand_q(rng: &mut SplitMix64) -> u64 {
        loop {
            let v = rng.next_u64() & M58;
            if v < Q_STREAM {
                return v;
            }
        }
    }

    fn rand_vec_q(n: usize, rng: &mut SplitMix64) -> Vec<u64> {
        (0..n).map(|_| rand_q(rng)).collect()
    }

    #[test]
    fn fold64_and_fold_limb29_and_shoup62_exact_boundaries() {
        let mut rng = SplitMix64::new(0x58F0_1D64);
        let edges: [u64; 18] = [
            0,
            1,
            Q_STREAM - 1,
            Q_STREAM,
            Q_STREAM + 1,
            (1u64 << 58) - 1,
            1u64 << 58,
            TWO_Q - 1,
            TWO_Q,
            4 * Q_STREAM - 1,
            4 * Q_STREAM,
            16 * Q_STREAM - 1,
            32 * Q_STREAM,
            63 * Q_STREAM,
            64 * (Q_STREAM - 1),
            64 * Q_STREAM,
            u64::MAX - 1,
            u64::MAX,
        ];
        for &v in &edges {
            assert_eq!(fold64_q(v), v % Q_STREAM, "fold64_q edge {v}");
        }
        let mut buf: Vec<u64> = edges.to_vec();
        for _ in 0..4096 {
            buf.push(rng.next_u64());
        }
        let expected: Vec<u64> = buf.iter().map(|&v| v % Q_STREAM).collect();
        let mut got = buf.clone();
        fold64_q_inplace(&mut got);
        assert_eq!(got, expected, "fold64_q_inplace dispatched mismatch");
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx2") {
                let mut g = buf.clone();
                unsafe { avx2::fold64_q_inplace_avx2(&mut g) };
                assert_eq!(g, expected, "fold64_q_inplace_avx2 mismatch");
            }
            if std::arch::is_x86_feature_detected!("avx512f") {
                let mut g = buf.clone();
                unsafe { avx512::fold64_q_inplace_avx512(&mut g) };
                assert_eq!(g, expected, "fold64_q_inplace_avx512 mismatch");
            }
        }

        // Exact 29-bit limb fold across full u64 triples, including max 32-step sums and u64::MAX.
        let max_l29 = (1u64 << 29) - 1;
        let limb_edges: [(u64, u64, u64); 8] = [
            (0, 0, 0),
            (1, 0, 0),
            (0, 1, 0),
            (0, 0, 1),
            (32 * max_l29 * max_l29, 64 * max_l29 * max_l29, 32 * max_l29 * max_l29),
            (u64::MAX, 0, 0),
            (0, u64::MAX, 0),
            (u64::MAX, u64::MAX, u64::MAX),
        ];
        for &(a0, a1, a2) in &limb_edges {
            let exact = (((a0 as u128) % Q_STREAM as u128)
                + (((a1 as u128) % Q_STREAM as u128) * ((1u128 << 29) % Q_STREAM as u128))
                + (((a2 as u128) % Q_STREAM as u128) * ((1u128 << 58) % Q_STREAM as u128)))
                % Q_STREAM as u128;
            assert_eq!(fold_limb29_q(a0, a1, a2), exact as u64, "fold_limb29_q edge ({a0},{a1},{a2})");
        }
        for _ in 0..4096 {
            let (a0, a1, a2) = (rng.next_u64(), rng.next_u64(), rng.next_u64());
            let exact = (((a0 as u128) % Q_STREAM as u128)
                + (((a1 as u128) % Q_STREAM as u128) * ((1u128 << 29) % Q_STREAM as u128))
                + (((a2 as u128) % Q_STREAM as u128) * ((1u128 << 58) % Q_STREAM as u128)))
                % Q_STREAM as u128;
            assert_eq!(fold_limb29_q(a0, a1, a2), exact as u64);
        }

        // Exact 62-bit Shoup over full [0, 16 * Q_STREAM) lazy range.
        for _ in 0..4096 {
            let w = rand_q(&mut rng);
            let (_, ws62) = shoup62_q(w);
            let mult = rng.next_u64() & 15;
            let a = mult * Q_STREAM + rand_q(&mut rng);
            let lazy = mul_shoup62_lazy(a, w, ws62);
            assert!(lazy < TWO_Q, "mul_shoup62_lazy exceeded 2*Q");
            let exact = ((a as u128 * w as u128) % Q_STREAM as u128) as u64;
            assert_eq!(red_q(lazy), exact);
            assert_eq!(mul_shoup62_q(a, w, ws62), exact);
        }
    }

    #[test]
    fn ntt_q_simd_bit_exact_parity_all_degrees() {
        let mut rng = SplitMix64::new(0x4770_51AD);
        for &n in &[4usize, 8, 16, 32, 64, 128, 512, 2048, 4096] {
            let tbl = NttQTables::for_degree(n);
            let inputs = [
                rand_vec_q(n, &mut rng),
                (0..n).map(|i| if i & 1 == 0 { Q_STREAM - 1 } else { 0 }).collect(),
                vec![Q_STREAM - 1; n],
            ];
            for orig in &inputs {
                let mut ref_fwd = orig.clone();
                forward_bitrev_scalar(&mut ref_fwd, &tbl);
                assert!(ref_fwd.iter().all(|&v| v < Q_STREAM));

                let mut got_fwd = orig.clone();
                forward_bitrev(&mut got_fwd, &tbl);
                assert_eq!(got_fwd, ref_fwd, "forward_bitrev mismatch at n={n}");

                let mut ref_inv_s = ref_fwd.clone();
                inverse_bitrev_scaled_scalar(&mut ref_inv_s, &tbl);
                assert_eq!(ref_inv_s, *orig, "scalar NTT roundtrip failed at n={n}");

                let mut got_inv_s = ref_fwd.clone();
                inverse_bitrev_scaled(&mut got_inv_s, &tbl);
                assert_eq!(got_inv_s, *orig, "inverse_bitrev_scaled mismatch at n={n}");

                // Lazy [0, 2*Q) input into inverse_bitrev_scaled & inverse_bitrev_unscaled_lazy.
                let lazy_in: Vec<u64> = ref_fwd
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| if i & 1 == 0 { v + Q_STREAM } else { v })
                    .collect();
                let mut got_inv_lazy_in = lazy_in.clone();
                inverse_bitrev_scaled(&mut got_inv_lazy_in, &tbl);
                assert_eq!(got_inv_lazy_in, *orig, "inverse_bitrev_scaled lazy-in mismatch at n={n}");

                let mut ref_unscaled = lazy_in.clone();
                inverse_bitrev_unscaled_lazy_scalar(&mut ref_unscaled, &tbl);
                let mut got_unscaled = lazy_in.clone();
                inverse_bitrev_unscaled_lazy(&mut got_unscaled, &tbl);
                assert!(got_unscaled.iter().all(|&v| v < TWO_Q));
                for i in 0..n {
                    assert_eq!(red_q(got_unscaled[i]), red_q(ref_unscaled[i]), "unscaled mismatch n={n} i={i}");
                }

                // On x86_64 also independently validate AVX2 & AVX-512F paths against scalar.
                #[cfg(target_arch = "x86_64")]
                {
                    if std::arch::is_x86_feature_detected!("avx2") {
                        let mut a = orig.clone();
                        unsafe { avx2::forward_bitrev_avx2(&mut a, &tbl) };
                        assert_eq!(a, ref_fwd, "avx2 forward mismatch n={n}");
                        unsafe { avx2::inverse_bitrev_scaled_avx2(&mut a, &tbl) };
                        assert_eq!(a, *orig, "avx2 inverse_scaled mismatch n={n}");
                        let mut b = lazy_in.clone();
                        unsafe { avx2::inverse_bitrev_unscaled_lazy_avx2(&mut b, &tbl) };
                        for i in 0..n {
                            assert_eq!(red_q(b[i]), red_q(ref_unscaled[i]), "avx2 unscaled mismatch n={n}");
                        }
                    }
                    if std::arch::is_x86_feature_detected!("avx512f") {
                        let mut a = orig.clone();
                        unsafe { avx512::forward_bitrev_avx512(&mut a, &tbl) };
                        assert_eq!(a, ref_fwd, "avx512 forward mismatch n={n}");
                        unsafe { avx512::inverse_bitrev_scaled_avx512(&mut a, &tbl) };
                        assert_eq!(a, *orig, "avx512 inverse_scaled mismatch n={n}");
                        let mut b = lazy_in.clone();
                        unsafe { avx512::inverse_bitrev_unscaled_lazy_avx512(&mut b, &tbl) };
                        for i in 0..n {
                            assert_eq!(red_q(b[i]), red_q(ref_unscaled[i]), "avx512 unscaled mismatch n={n}");
                        }
                    }
                }
            }

            // Pointwise & FWHT & GS slice parity for each n.
            let a = rand_vec_q(n, &mut rng);
            let b = rand_vec_q(n, &mut rng);
            let c = rand_vec_q(n, &mut rng);
            let d = rand_vec_q(n, &mut rng);
            let sp_b = ShoupPoly::from_canonical(&b);
            let sp_d = ShoupPoly::from_canonical(&d);

            let mut out = vec![0u64; n];
            pointwise_mul_q(&a, &b, &mut out);
            for i in 0..n {
                assert_eq!(out[i], mulq(a[i], b[i]), "pointwise_mul_q n={n}");
            }

            let mut lazy_a = a.clone();
            pointwise_mul_shoup_lazy_inplace(&mut lazy_a, &sp_b.w, &sp_b.ws62);
            for i in 0..n {
                assert!(lazy_a[i] < TWO_Q);
                assert_eq!(red_q(lazy_a[i]), mulq(a[i], b[i]));
            }

            pointwise_mul_shoup_q(&a, &sp_b.w, &sp_b.ws62, &mut out);
            for i in 0..n {
                assert_eq!(out[i], mulq(a[i], b[i]));
            }

            pointwise_dot2_q(&a, &b, &c, &d, &mut out);
            for i in 0..n {
                assert_eq!(out[i], addq(mulq(a[i], b[i]), mulq(c[i], d[i])));
            }

            pointwise_dot2_shoup_lazy(&a, &sp_b.w, &sp_b.ws62, &c, &sp_d.w, &sp_d.ws62, &mut out);
            for i in 0..n {
                assert!(out[i] < TWO_Q);
                assert_eq!(red_q(out[i]), addq(mulq(a[i], b[i]), mulq(c[i], d[i])));
            }

            pointwise_decrypt_phase_q(&a, &c, &b, &mut out);
            for i in 0..n {
                assert_eq!(out[i], addq(mulq(a[i], b[i]), mulq(c[i], b[n - 1 - i])));
            }

            let mut acc = a.clone();
            pointwise_mul_shoup_acc_lazy(&mut acc, &c, &sp_d.w, &sp_d.ws62);
            for i in 0..n {
                assert!(acc[i] < TWO_Q);
                assert_eq!(red_q(acc[i]), addq(a[i], mulq(c[i], d[i])));
            }

            let (sc_w, sc_ws) = shoup62_q(rand_q(&mut rng));
            let mut scaled = a.clone();
            mul_scalar_shoup_q_inplace(&mut scaled, sc_w, sc_ws);
            for i in 0..n {
                assert_eq!(scaled[i], mulq(a[i], sc_w));
            }

            let mut fwht_got = a.clone();
            let mut fwht_ref = a.clone();
            fwht_block_q(&mut fwht_got);
            let mut h = 1usize;
            while h < n {
                for base in (0..n).step_by(2 * h) {
                    for i in base..base + h {
                        let (x, y) = (fwht_ref[i], fwht_ref[i + h]);
                        fwht_ref[i] = addq(x, y);
                        fwht_ref[i + h] = if x >= y { x - y } else { x + Q_STREAM - y };
                    }
                }
                h <<= 1;
            }
            assert_eq!(fwht_got, fwht_ref, "fwht_block_q mismatch n={n}");

            // Parallel GS slice helpers.
            let mut t1_got = a.clone();
            let mut t1_ref = a.clone();
            gs_stage_t1_slice(&mut t1_got, &tbl, 0);
            for (k, blk) in t1_ref.chunks_exact_mut(2).enumerate() {
                let (w, ws) = tbl.inv_tw[(n >> 1) + k];
                let (u, v) = (blk[0], blk[1]);
                blk[0] = red_2q(u.wrapping_add(v));
                blk[1] = mul_shoup62_lazy(u.wrapping_add(TWO_Q).wrapping_sub(v), w, ws);
            }
            assert_eq!(t1_got, t1_ref, "gs_stage_t1_slice mismatch n={n}");

            let mut t2_got = a.clone();
            let mut t2_ref = a.clone();
            gs_stage_t2_slice(&mut t2_got, &tbl, 0);
            for (k, blk) in t2_ref.chunks_exact_mut(4).enumerate() {
                let (w, ws) = tbl.inv_tw[(n >> 2) + k];
                let (lo, hi) = blk.split_at_mut(2);
                gs_block_scalar(lo, hi, w, ws);
            }
            assert_eq!(t2_got, t2_ref, "gs_stage_t2_slice mismatch n={n}");
        }
    }

    #[test]
    fn mac_sketch_adjoint_encrypt_decrypt_parity_all_degrees() {
        let mut rng = SplitMix64::new(0x5CE7_C899);
        for &base_n in &[64usize, 128, 512, 2048, 4096] {
            for &extra in &[0usize, 1, 3, 7] {
                let len = base_n + extra;
                let a0 = rand_vec_q(len, &mut rng);
                let a1 = rand_vec_q(len, &mut rng);
                let b = rand_vec_q(len, &mut rng);
                assert_eq!(dot_q(&a0, &b), dot_q_scalar(&a0, &b), "dot_q len={len}");
                assert_eq!(
                    dot_q_pair(&a0, &a1, &b),
                    (dot_q_scalar(&a0, &b), dot_q_scalar(&a1, &b)),
                    "dot_q_pair len={len}"
                );

                // Max-value adversarial stress test for 32-step limb accumulation.
                if extra == 0 {
                    let all_max = vec![Q_STREAM - 1; len];
                    assert_eq!(dot_q(&all_max, &all_max), dot_q_scalar(&all_max, &all_max));
                    assert_eq!(
                        dot_q_pair(&all_max, &a0, &all_max),
                        (dot_q_scalar(&all_max, &all_max), dot_q_scalar(&a0, &all_max))
                    );
                }

                // Signed dot product: normal centered range + extreme out-of-range fallback trigger.
                let b_signed: Vec<i64> = (0..len).map(|_| center_q(rand_q(&mut rng))).collect();
                assert_eq!(dot_q_signed(&a0, &b_signed), dot_q_signed_scalar(&a0, &b_signed));
                assert_eq!(
                    dot_q_signed_pair(&a0, &a1, &b_signed),
                    (dot_q_signed_scalar(&a0, &b_signed), dot_q_signed_scalar(&a1, &b_signed))
                );
                let mut b_extreme = b_signed.clone();
                b_extreme[0] = -(Q_STREAM as i64) - 1;
                b_extreme[len / 2] = i64::MIN;
                b_extreme[len - 1] = i64::MAX;
                assert_eq!(
                    dot_q_signed(&a0, &b_extreme),
                    dot_q_signed_scalar(&a0, &b_extreme),
                    "dot_q_signed extreme fallback len={len}"
                );
                assert_eq!(
                    dot_q_signed_pair(&a0, &a1, &b_extreme),
                    (dot_q_signed_scalar(&a0, &b_extreme), dot_q_signed_scalar(&a1, &b_extreme)),
                    "dot_q_signed_pair extreme fallback len={len}"
                );

                // i8 weight dot product.
                let w_i8: Vec<i8> = (0..len).map(|_| (rng.next_u64() & 0xff) as i8).collect();
                assert_eq!(dot_q_i8(&w_i8, &b), dot_q_i8_scalar(&w_i8, &b), "dot_q_i8 len={len}");

                // Encrypt slot center (i16, i8, zero) vs exact i128 res_q reference.
                let noise: Vec<i64> = (0..len).map(|_| (rng.next_u64() % 1025) as i64 - 512).collect();
                let x16: Vec<i16> = (0..len).map(|_| (rng.next_u64() & 0xffff) as i16).collect();
                let mut got16 = vec![0i64; len];
                let mut got8 = vec![0i64; len];
                let mut got0 = vec![0i64; len];
                for &db in &[1u32, 8, 16, 20, 28] {
                    let delta = 1i128 << db;
                    encrypt_slot_center_i16(&a0, &noise, &x16, db, &mut got16);
                    encrypt_slot_center_i8(&a0, &noise, &w_i8, db, &mut got8);
                    for i in 0..len {
                        let ref16 = center_q(res_q(-(a0[i] as i128) + noise[i] as i128 + delta * x16[i] as i128));
                        let ref8 = center_q(res_q(-(a0[i] as i128) + noise[i] as i128 + delta * w_i8[i] as i128));
                        assert_eq!(got16[i], ref16, "encrypt_i16 len={len} db={db} i={i}");
                        assert_eq!(got8[i], ref8, "encrypt_i8 len={len} db={db} i={i}");
                    }
                }
                encrypt_slot_center_zero(&a0, &noise, &mut got0);
                for i in 0..len {
                    let ref0 = center_q(res_q(-(a0[i] as i128) + noise[i] as i128));
                    assert_eq!(got0[i], ref0, "encrypt_zero len={len} i={i}");
                }

                // Decrypt round-shift vs exact i128 div_euclid reference.
                let mut dec_got = vec![0i64; len];
                for &db in &[0u32, 1, 8, 16, 20, 28] {
                    decrypt_round_shift(&a0, &b, db, &mut dec_got);
                    let delta = 1i128 << db;
                    for i in 0..len {
                        let cv = center_q(addq(a0[i], b[i])) as i128;
                        let expected = if db == 0 { cv as i64 } else { ((cv + delta / 2).div_euclid(delta)) as i64 };
                        assert_eq!(dec_got[i], expected, "decrypt_round_shift len={len} db={db} i={i}");
                    }
                }
            }

            // 32-step 29-bit limb adjoint MAC + zero-mul fold parity against u128 oracle.
            let n = base_n;
            let ell = 8usize;
            let probes = 2usize;
            let hk = inv5_powers(n, 32);
            let wk = rand_vec_q(n, &mut rng);
            let a_polys: Vec<ShoupPoly> = (0..ell)
                .map(|_| ShoupPoly::from_canonical(&rand_vec_q(n, &mut rng)))
                .collect();
            let a_w: [&[u64]; 8] = std::array::from_fn(|l| a_polys[l].w.as_slice());
            let a_ws: [&[u64]; 8] = std::array::from_fn(|l| a_polys[l].ws62.as_slice());
            let rho_p: Vec<Vec<u64>> = (0..probes).map(|_| rand_vec_q(n, &mut rng)).collect();

            for ch in 0..2 {
                let mut c1_simd = vec![0u64; n];
                let mut c1_ref = vec![0u64; n];
                let total = probes * n * ell;
                let mut lo_simd = vec![0u64; total];
                let mut mid_simd = vec![0u64; total];
                let mut hi_simd = vec![0u64; total];
                let mut chat_simd = rand_vec_q(total, &mut rng);
                let mut chat_ref = chat_simd.clone();
                let mut acc_u128 = vec![0u128; total];

                let steps = if n <= 512 { 32 } else { 4 };
                for k in 0..steps {
                    let dig = rand_vec_q(ell * n, &mut rng);
                    let h = hk[k];
                    unsafe {
                        chain_phase3_ell8_fused_raw(
                            &wk,
                            dig.as_ptr(),
                            a_w,
                            a_ws,
                            c1_simd.as_mut_ptr(),
                            n,
                            0,
                            n,
                            ch,
                            h,
                            &rho_p,
                            lo_simd.as_mut_ptr(),
                            mid_simd.as_mut_ptr(),
                            hi_simd.as_mut_ptr(),
                        );
                    }
                    // Independent u128 reference.
                    c1_ref.copy_from_slice(&wk);
                    for l in 0..ell {
                        for s in 0..n {
                            c1_ref[s] = addq(c1_ref[s], mulq(dig[l * n + s], a_w[l][s]));
                        }
                    }
                    assert_eq!(c1_simd, c1_ref, "phase3 c1 mismatch n={n} ch={ch} k={k}");
                    let mask2n = 2 * n - 1;
                    for s in 0..n {
                        let r = (((2 * s + 1).wrapping_mul(h)) & mask2n) >> 1;
                        let so = if ch == 0 { s } else { n - 1 - s };
                        for p_idx in 0..probes {
                            let x = rho_p[p_idx][r] as u128;
                            let off = (p_idx * n + so) * ell;
                            for l in 0..ell {
                                acc_u128[off + l] =
                                    acc_u128[off + l].wrapping_add(x.wrapping_mul(dig[l * n + s] as u128));
                            }
                        }
                    }
                }
                fold_limb29_acc_add_q_zero(&mut chat_simd, &mut lo_simd, &mut mid_simd, &mut hi_simd);
                for i in 0..total {
                    chat_ref[i] = addq(chat_ref[i], reduce_u128_q(acc_u128[i]));
                }
                assert_eq!(chat_simd, chat_ref, "phase3+fold adjoint mismatch n={n} ch={ch}");
                assert!(lo_simd.iter().all(|&v| v == 0) && mid_simd.iter().all(|&v| v == 0) && hi_simd.iter().all(|&v| v == 0));
            }
        }
    }

    #[test]
    fn ntt_q_simd_throughput_all_degrees() {
        let mut rng = SplitMix64::new(0x7480_0607);
        let backend = active_simd_backend();
        eprintln!("Q_STREAM SIMD throughput summary (backend={backend}):");
        for &n in &[64usize, 128, 512, 2048, 4096] {
            let tbl = NttQTables::for_degree(n);
            let a = rand_vec_q(n, &mut rng);
            let b = rand_vec_q(n, &mut rng);
            let b_signed: Vec<i64> = b.iter().map(|&v| center_q(v)).collect();
            let w_i8: Vec<i8> = (0..n).map(|_| (rng.next_u64() & 0xff) as i8).collect();
            let noise: Vec<i64> = (0..n).map(|_| (rng.next_u64() % 1025) as i64 - 512).collect();
            let x16: Vec<i16> = (0..n).map(|_| (rng.next_u64() & 0x3ff) as i16 - 512).collect();

            let iters = match n {
                64 => 4000,
                128 => 2000,
                512 => 600,
                2048 => 200,
                _ => 100,
            };

            let mut buf_simd = a.clone();
            let t0 = Instant::now();
            for _ in 0..iters {
                buf_simd.copy_from_slice(&a);
                forward_bitrev(black_box(&mut buf_simd), &tbl);
                inverse_bitrev_scaled(black_box(&mut buf_simd), &tbl);
            }
            let ntt_simd_us = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;
            assert_eq!(buf_simd, a);

            let mut buf_sc = a.clone();
            let t1 = Instant::now();
            for _ in 0..iters {
                buf_sc.copy_from_slice(&a);
                forward_bitrev_scalar(black_box(&mut buf_sc), &tbl);
                inverse_bitrev_scaled_scalar(black_box(&mut buf_sc), &tbl);
            }
            let ntt_sc_us = t1.elapsed().as_secs_f64() * 1e6 / iters as f64;
            assert_eq!(buf_sc, a);

            let t2 = Instant::now();
            let mut acc_simd = 0u64;
            for _ in 0..iters {
                let (r0, r1) = dot_q_pair(black_box(&a), black_box(&b), black_box(&a));
                let (s0, s1) = dot_q_signed_pair(black_box(&a), black_box(&b), black_box(&b_signed));
                let wi = dot_q_i8(black_box(&w_i8), black_box(&a));
                acc_simd ^= r0 ^ r1 ^ s0 ^ s1 ^ wi;
            }
            let dot_simd_us = t2.elapsed().as_secs_f64() * 1e6 / iters as f64;

            let t3 = Instant::now();
            let mut acc_sc = 0u64;
            for _ in 0..iters {
                let r0 = dot_q_scalar(black_box(&a), black_box(&a));
                let r1 = dot_q_scalar(black_box(&b), black_box(&a));
                let s0 = dot_q_signed_scalar(black_box(&a), black_box(&b_signed));
                let s1 = dot_q_signed_scalar(black_box(&b), black_box(&b_signed));
                let wi = dot_q_i8_scalar(black_box(&w_i8), black_box(&a));
                acc_sc ^= r0 ^ r1 ^ s0 ^ s1 ^ wi;
            }
            let dot_sc_us = t3.elapsed().as_secs_f64() * 1e6 / iters as f64;
            assert_eq!(acc_simd, acc_sc);

            let mut enc_out = vec![0i64; n];
            let mut dec_out = vec![0i64; n];
            let t4 = Instant::now();
            for _ in 0..iters {
                encrypt_slot_center_i16(black_box(&a), black_box(&noise), black_box(&x16), 20, black_box(&mut enc_out));
                decrypt_round_shift(black_box(&a), black_box(&b), 20, black_box(&mut dec_out));
            }
            let encdec_simd_us = t4.elapsed().as_secs_f64() * 1e6 / iters as f64;

            let mut enc_sc = vec![0i64; n];
            let mut dec_sc = vec![0i64; n];
            let t5 = Instant::now();
            for _ in 0..iters {
                encrypt_slot_center_i16_scalar(black_box(&a), black_box(&noise), black_box(&x16), 20, black_box(&mut enc_sc));
                decrypt_round_shift_scalar(black_box(&a), black_box(&b), 20, black_box(&mut dec_sc));
            }
            let encdec_sc_us = t5.elapsed().as_secs_f64() * 1e6 / iters as f64;
            assert_eq!(enc_out, enc_sc);
            assert_eq!(dec_out, dec_sc);

            eprintln!(
                "  n={n:4} | NTT(fwd+inv): {:7.2}us vs {:7.2}us ({:.2}x) | dots(5x): {:6.2}us vs {:6.2}us ({:.2}x) | enc+dec: {:6.2}us vs {:6.2}us ({:.2}x)",
                ntt_simd_us,
                ntt_sc_us,
                ntt_sc_us / ntt_simd_us.max(1e-9),
                dot_simd_us,
                dot_sc_us,
                dot_sc_us / dot_simd_us.max(1e-9),
                encdec_simd_us,
                encdec_sc_us,
                encdec_sc_us / encdec_simd_us.max(1e-9),
            );
        }
    }
}

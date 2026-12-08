// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Cache-tiled, register-blocked lazy-`u128` and SIMD matrix multiplication kernels
//! for 3-party secret-shared arithmetic modulo `M61 = 2^61 - 1` and `P61 = 2^61 - 2^54 + 1`
//! (and dual replicated-share products `X1 * A + X2 * B`).
//!
//! # Exactness & Overflow Bounds
//! - **Lazy `u128` accumulation (`K_TILE = 64` single / `32` dual)**:
//!   Every canonical input satisfies `x <= 2^61 - 1`, so one product is at most `(2^61 - 1)^2 = 2^122 - 2^62 + 1`.
//!   Carrying a folded partial sum `carry <= 2^61` into a `64`-product tile stays strictly below `2^128`:
//!   `2^61 + 64 * (2^61 - 1)^2 = 2^128 - 127 * 2^61 + 64 < 2^128`.
//!   Folding modulo `M61 = 2^61 - 1` uses `2^61 == 1 (mod M61)` with zero divisions:
//!   `s = (acc & M61) + ((acc >> 61) & M61) + (acc >> 122)`, `r = (s & M61) + (s >> 61) <= 2^61`,
//!   and one final conditional subtract at the end of `K` produces the unique canonical residue in `[0, M61)`.
//! - **31/30-bit split-limb SIMD (`AVX-512` 4x8, `AVX2` 4x4, `AArch64 ASIMD` 4x4)**:
//!   Writes `a = a0 + a1 * 2^31` (`a0 < 2^31`, `a1 < 2^30`), so:
//!   - `acc00 += a0 * b0` (`< 2^62` per term, 4 terms `< 2^64`),
//!   - `accmid += a0 * b1 + a1 * b0` (`< 2^62` per term, 4 terms `< 2^64`),
//!   - `acc11 += a1 * b1` (`< 2^60` per term, 8 terms `< 2^63`).
//!   Folding `(acc00, accmid)` every 4 K-steps and `(acc11, tot)` every 8 K-steps maintains the inductive
//!   invariant `tot <= 2^61 + 5`, strictly avoiding `u64` overflow for arbitrary `K` with zero divisions.
//! - **52/9-bit `AVX-512 IFMA` (`vpmadd52`, 4x8)**:
//!   Writes `a = a0 + a1 * 2^52` (`a0 < 2^52`, `a1 < 2^9`), accumulating all `KC = 256` K-steps in
//!   5 `u64` limb vectors with ONE fold at the end of the entire `KC` cache tile.

use crate::par::{num_threads, par_map};
use dark_nonlin::field61::{fp61_reduce128, P61};
use dark_nonlin::rns_trunc::M61;

/// Mersenne-61 prime `2^61 - 1`.
pub const M61_PRIME: u64 = M61;

const M30: u64 = (1u64 << 30) - 1;
const M31: u64 = (1u64 << 31) - 1;
const M60: u64 = (1u64 << 60) - 1;

/// Lazy `u128` K-tile width for single products `A * B` (`64 * (2^61 - 1)^2 + 2^61 < 2^128`).
pub const K_TILE_SINGLE: usize = 64;
/// Lazy `u128` K-tile width for dual replicated products `X1 * A + X2 * B` (`32 * 2 = 64` products).
pub const K_TILE_DUAL: usize = 32;

/// Cache blocking dimensions tuned for L1D (32-64 KiB) and L2 (256-1024 KiB).
const KC: usize = 256;

// =================================================================================================
// Exact Zero-Division Reduction Helpers
// =================================================================================================

/// Fold an arbitrary `acc: u128` modulo `M61 = 2^61 - 1` into `[0, 2^61]` (zero divisions, branchless).
///
/// Feeding this value back into the next `K_TILE_SINGLE = 64` (or `K_TILE_DUAL = 32`) `u128` tile
/// never overflows `u128`.
#[inline(always)]
pub fn m61_fold_u128_lazy(acc: u128) -> u64 {
    let lo = (acc as u64) & M61;
    let mid = ((acc >> 61) as u64) & M61;
    let hi = (acc >> 122) as u64;
    let s = lo.wrapping_add(mid).wrapping_add(hi);
    (s & M61).wrapping_add(s >> 61)
}

/// Canonical reduction of an arbitrary `acc: u128` into `[0, M61)` (zero divisions).
#[inline(always)]
pub fn m61_finalize_u128(acc: u128) -> u64 {
    let r = m61_fold_u128_lazy(acc);
    if r >= M61 {
        r.wrapping_sub(M61)
    } else {
        r
    }
}

/// Canonical `a + b mod M61` using wrapping operations (safe under `overflow-checks = true`).
#[inline(always)]
pub fn m61_add_wrap(a: u64, b: u64) -> u64 {
    let s = a.wrapping_add(b);
    if s >= M61 {
        s.wrapping_sub(M61)
    } else {
        s
    }
}

/// Canonical `a + b mod P61` using wrapping operations.
#[inline(always)]
pub fn fp61_add_wrap(a: u64, b: u64) -> u64 {
    let s = a.wrapping_add(b);
    if s >= P61 {
        s.wrapping_sub(P61)
    } else {
        s
    }
}

// =================================================================================================
// Vector / Dot / Vec-Mat / Mat-Vec Helpers (Lazy u128 K_TILE = 64)
// =================================================================================================

/// Exact inner product `sum_i a[i] * b[i] mod M61` using `K_TILE = 64` lazy `u128` accumulation.
#[inline]
pub fn dot_m61(a: &[u64], b: &[u64]) -> u64 {
    debug_assert_eq!(a.len(), b.len());
    let k = a.len();
    let mut acc = 0u128;
    let mut t = 0usize;
    while t < k {
        let end = (t + K_TILE_SINGLE).min(k);
        let mut s = acc;
        while t + 4 <= end {
            s = s
                .wrapping_add((a[t] as u128).wrapping_mul(b[t] as u128))
                .wrapping_add((a[t + 1] as u128).wrapping_mul(b[t + 1] as u128))
                .wrapping_add((a[t + 2] as u128).wrapping_mul(b[t + 2] as u128))
                .wrapping_add((a[t + 3] as u128).wrapping_mul(b[t + 3] as u128));
            t += 4;
        }
        while t < end {
            s = s.wrapping_add((a[t] as u128).wrapping_mul(b[t] as u128));
            t += 1;
        }
        acc = m61_fold_u128_lazy(s) as u128;
    }
    m61_finalize_u128(acc)
}

/// Exact inner product `sum_i a[i] * b[i] mod P61` using `K_TILE = 64` lazy `u128` accumulation.
#[inline]
pub fn dot_fp61(a: &[u64], b: &[u64]) -> u64 {
    debug_assert_eq!(a.len(), b.len());
    let k = a.len();
    let mut acc = 0u128;
    let mut t = 0usize;
    while t < k {
        let end = (t + K_TILE_SINGLE).min(k);
        let mut s = acc;
        while t + 4 <= end {
            s = s
                .wrapping_add((a[t] as u128).wrapping_mul(b[t] as u128))
                .wrapping_add((a[t + 1] as u128).wrapping_mul(b[t + 1] as u128))
                .wrapping_add((a[t + 2] as u128).wrapping_mul(b[t + 2] as u128))
                .wrapping_add((a[t + 3] as u128).wrapping_mul(b[t + 3] as u128));
            t += 4;
        }
        while t < end {
            s = s.wrapping_add((a[t] as u128).wrapping_mul(b[t] as u128));
            t += 1;
        }
        acc = fp61_reduce128(s) as u128;
    }
    acc as u64
}

/// Exact `s^T * M` (`1 x t` times `t x k`) modulo `M61`, cache-tiled in `k`.
pub fn vec_mat_m61(s: &[u64], m: &[u64], t: usize, k: usize) -> Vec<u64> {
    assert_eq!(s.len(), t);
    assert_eq!(m.len(), t * k);
    let mut out = vec![0u64; k];
    if t == 0 || k == 0 {
        return out;
    }
    const JB: usize = 64;
    let mut acc = [0u128; JB];
    let mut j0 = 0usize;
    while j0 < k {
        let jn = (k - j0).min(JB);
        for a in &mut acc[..jn] {
            *a = 0;
        }
        let mut i0 = 0usize;
        while i0 < t {
            let i1 = (i0 + K_TILE_SINGLE).min(t);
            for i in i0..i1 {
                let si = s[i] as u128;
                let mr = &m[i * k + j0..i * k + j0 + jn];
                for j in 0..jn {
                    acc[j] = acc[j].wrapping_add(si.wrapping_mul(mr[j] as u128));
                }
            }
            for j in 0..jn {
                acc[j] = m61_fold_u128_lazy(acc[j]) as u128;
            }
            i0 = i1;
        }
        for j in 0..jn {
            out[j0 + j] = m61_finalize_u128(acc[j]);
        }
        j0 += jn;
    }
    out
}

/// Exact `s^T * M` (`1 x t` times `t x k`) modulo `P61`, cache-tiled in `k`.
pub fn vec_mat_fp61(s: &[u64], m: &[u64], t: usize, k: usize) -> Vec<u64> {
    assert_eq!(s.len(), t);
    assert_eq!(m.len(), t * k);
    let mut out = vec![0u64; k];
    if t == 0 || k == 0 {
        return out;
    }
    const JB: usize = 64;
    let mut acc = [0u128; JB];
    let mut j0 = 0usize;
    while j0 < k {
        let jn = (k - j0).min(JB);
        for a in &mut acc[..jn] {
            *a = 0;
        }
        let mut i0 = 0usize;
        while i0 < t {
            let i1 = (i0 + K_TILE_SINGLE).min(t);
            for i in i0..i1 {
                let si = s[i] as u128;
                let mr = &m[i * k + j0..i * k + j0 + jn];
                for j in 0..jn {
                    acc[j] = acc[j].wrapping_add(si.wrapping_mul(mr[j] as u128));
                }
            }
            for j in 0..jn {
                acc[j] = fp61_reduce128(acc[j]) as u128;
            }
            i0 = i1;
        }
        for j in 0..jn {
            out[j0 + j] = acc[j] as u64;
        }
        j0 += jn;
    }
    out
}

/// Exact `M * r` (`t x k` times `k x 1`) modulo `M61`.
pub fn mat_vec_m61(m: &[u64], r: &[u64], t: usize, k: usize) -> Vec<u64> {
    assert_eq!(m.len(), t * k);
    assert_eq!(r.len(), k);
    (0..t).map(|i| dot_m61(&m[i * k..(i + 1) * k], r)).collect()
}

/// Exact `M * r` (`t x k` times `k x 1`) modulo `P61`.
pub fn mat_vec_fp61(m: &[u64], r: &[u64], t: usize, k: usize) -> Vec<u64> {
    assert_eq!(m.len(), t * k);
    assert_eq!(r.len(), k);
    (0..t).map(|i| dot_fp61(&m[i * k..(i + 1) * k], r)).collect()
}

// =================================================================================================
// Portable Cache-Tiled Register-Blocked 4x4 Lazy-u128 Microkernels (M61 & P61)
// =================================================================================================

/// Pack a `kc x jn` (`jn <= 4`) tile of `B` (either `k x n` row-major or `n x k` transposed)
/// into contiguous `[u64; kc * 4]` micro-panel with zero-padded tail columns.
#[inline]
fn pack_b4_u64(
    y: &[u64],
    k: usize,
    n: usize,
    ytrans: bool,
    k0: usize,
    kc: usize,
    j0: usize,
    jn: usize,
    dst: &mut [u64],
) {
    debug_assert!(jn <= 4 && dst.len() >= kc * 4);
    if !ytrans {
        if jn == 4 {
            for p in 0..kc {
                let src = &y[(k0 + p) * n + j0..(k0 + p) * n + j0 + 4];
                let d = &mut dst[p * 4..p * 4 + 4];
                d[0] = src[0];
                d[1] = src[1];
                d[2] = src[2];
                d[3] = src[3];
            }
        } else {
            for p in 0..kc {
                let base = (k0 + p) * n + j0;
                let d = &mut dst[p * 4..p * 4 + 4];
                d[0] = if jn > 0 { y[base] } else { 0 };
                d[1] = if jn > 1 { y[base + 1] } else { 0 };
                d[2] = if jn > 2 { y[base + 2] } else { 0 };
                d[3] = 0;
            }
        }
    } else if jn == 4 {
        let r0 = &y[j0 * k + k0..j0 * k + k0 + kc];
        let r1 = &y[(j0 + 1) * k + k0..(j0 + 1) * k + k0 + kc];
        let r2 = &y[(j0 + 2) * k + k0..(j0 + 2) * k + k0 + kc];
        let r3 = &y[(j0 + 3) * k + k0..(j0 + 3) * k + k0 + kc];
        for p in 0..kc {
            let d = &mut dst[p * 4..p * 4 + 4];
            d[0] = r0[p];
            d[1] = r1[p];
            d[2] = r2[p];
            d[3] = r3[p];
        }
    } else {
        for p in 0..kc {
            let d = &mut dst[p * 4..p * 4 + 4];
            d[0] = if jn > 0 { y[j0 * k + k0 + p] } else { 0 };
            d[1] = if jn > 1 { y[(j0 + 1) * k + k0 + p] } else { 0 };
            d[2] = if jn > 2 { y[(j0 + 2) * k + k0 + p] } else { 0 };
            d[3] = 0;
        }
    }
}

/// Accumulate `A[4 x kc] * B_pack[kc x 4]` into `c[4 x 4]` (lazy `[0, 2^61]`) mod `M61`.
#[inline(always)]
fn microkernel_4x4_m61_u128(
    a0: &[u64],
    a1: &[u64],
    a2: &[u64],
    a3: &[u64],
    bp: &[u64],
    kc: usize,
    c: &mut [[u64; 4]; 4],
) {
    let mut acc = [
        [c[0][0] as u128, c[0][1] as u128, c[0][2] as u128, c[0][3] as u128],
        [c[1][0] as u128, c[1][1] as u128, c[1][2] as u128, c[1][3] as u128],
        [c[2][0] as u128, c[2][1] as u128, c[2][2] as u128, c[2][3] as u128],
        [c[3][0] as u128, c[3][1] as u128, c[3][2] as u128, c[3][3] as u128],
    ];
    let mut t0 = 0usize;
    while t0 < kc {
        let t1 = (t0 + K_TILE_SINGLE).min(kc);
        for t in t0..t1 {
            let b0 = bp[t * 4] as u128;
            let b1 = bp[t * 4 + 1] as u128;
            let b2 = bp[t * 4 + 2] as u128;
            let b3 = bp[t * 4 + 3] as u128;

            let x0 = a0[t] as u128;
            acc[0][0] = acc[0][0].wrapping_add(x0.wrapping_mul(b0));
            acc[0][1] = acc[0][1].wrapping_add(x0.wrapping_mul(b1));
            acc[0][2] = acc[0][2].wrapping_add(x0.wrapping_mul(b2));
            acc[0][3] = acc[0][3].wrapping_add(x0.wrapping_mul(b3));

            let x1 = a1[t] as u128;
            acc[1][0] = acc[1][0].wrapping_add(x1.wrapping_mul(b0));
            acc[1][1] = acc[1][1].wrapping_add(x1.wrapping_mul(b1));
            acc[1][2] = acc[1][2].wrapping_add(x1.wrapping_mul(b2));
            acc[1][3] = acc[1][3].wrapping_add(x1.wrapping_mul(b3));

            let x2 = a2[t] as u128;
            acc[2][0] = acc[2][0].wrapping_add(x2.wrapping_mul(b0));
            acc[2][1] = acc[2][1].wrapping_add(x2.wrapping_mul(b1));
            acc[2][2] = acc[2][2].wrapping_add(x2.wrapping_mul(b2));
            acc[2][3] = acc[2][3].wrapping_add(x2.wrapping_mul(b3));

            let x3 = a3[t] as u128;
            acc[3][0] = acc[3][0].wrapping_add(x3.wrapping_mul(b0));
            acc[3][1] = acc[3][1].wrapping_add(x3.wrapping_mul(b1));
            acc[3][2] = acc[3][2].wrapping_add(x3.wrapping_mul(b2));
            acc[3][3] = acc[3][3].wrapping_add(x3.wrapping_mul(b3));
        }
        for r in 0..4 {
            acc[r][0] = m61_fold_u128_lazy(acc[r][0]) as u128;
            acc[r][1] = m61_fold_u128_lazy(acc[r][1]) as u128;
            acc[r][2] = m61_fold_u128_lazy(acc[r][2]) as u128;
            acc[r][3] = m61_fold_u128_lazy(acc[r][3]) as u128;
        }
        t0 = t1;
    }
    for r in 0..4 {
        c[r][0] = acc[r][0] as u64;
        c[r][1] = acc[r][1] as u64;
        c[r][2] = acc[r][2] as u64;
        c[r][3] = acc[r][3] as u64;
    }
}

/// Accumulate `A[1 x kc] * B_pack[kc x 4]` into `c[4]` (lazy `[0, 2^61]`) mod `M61`.
#[inline(always)]
fn microkernel_1x4_m61_u128(a0: &[u64], bp: &[u64], kc: usize, c: &mut [u64; 4]) {
    let mut acc = [c[0] as u128, c[1] as u128, c[2] as u128, c[3] as u128];
    let mut t0 = 0usize;
    while t0 < kc {
        let t1 = (t0 + K_TILE_SINGLE).min(kc);
        for t in t0..t1 {
            let x0 = a0[t] as u128;
            acc[0] = acc[0].wrapping_add(x0.wrapping_mul(bp[t * 4] as u128));
            acc[1] = acc[1].wrapping_add(x0.wrapping_mul(bp[t * 4 + 1] as u128));
            acc[2] = acc[2].wrapping_add(x0.wrapping_mul(bp[t * 4 + 2] as u128));
            acc[3] = acc[3].wrapping_add(x0.wrapping_mul(bp[t * 4 + 3] as u128));
        }
        acc[0] = m61_fold_u128_lazy(acc[0]) as u128;
        acc[1] = m61_fold_u128_lazy(acc[1]) as u128;
        acc[2] = m61_fold_u128_lazy(acc[2]) as u128;
        acc[3] = m61_fold_u128_lazy(acc[3]) as u128;
        t0 = t1;
    }
    c[0] = acc[0] as u64;
    c[1] = acc[1] as u64;
    c[2] = acc[2] as u64;
    c[3] = acc[3] as u64;
}

/// Accumulate `A[4 x kc] * B_pack[kc x 4]` into `c[4 x 4]` mod `P61`.
#[inline(always)]
fn microkernel_4x4_fp61_u128(
    a0: &[u64],
    a1: &[u64],
    a2: &[u64],
    a3: &[u64],
    bp: &[u64],
    kc: usize,
    c: &mut [[u64; 4]; 4],
) {
    let mut acc = [
        [c[0][0] as u128, c[0][1] as u128, c[0][2] as u128, c[0][3] as u128],
        [c[1][0] as u128, c[1][1] as u128, c[1][2] as u128, c[1][3] as u128],
        [c[2][0] as u128, c[2][1] as u128, c[2][2] as u128, c[2][3] as u128],
        [c[3][0] as u128, c[3][1] as u128, c[3][2] as u128, c[3][3] as u128],
    ];
    let mut t0 = 0usize;
    while t0 < kc {
        let t1 = (t0 + K_TILE_SINGLE).min(kc);
        for t in t0..t1 {
            let b0 = bp[t * 4] as u128;
            let b1 = bp[t * 4 + 1] as u128;
            let b2 = bp[t * 4 + 2] as u128;
            let b3 = bp[t * 4 + 3] as u128;

            let x0 = a0[t] as u128;
            acc[0][0] = acc[0][0].wrapping_add(x0.wrapping_mul(b0));
            acc[0][1] = acc[0][1].wrapping_add(x0.wrapping_mul(b1));
            acc[0][2] = acc[0][2].wrapping_add(x0.wrapping_mul(b2));
            acc[0][3] = acc[0][3].wrapping_add(x0.wrapping_mul(b3));

            let x1 = a1[t] as u128;
            acc[1][0] = acc[1][0].wrapping_add(x1.wrapping_mul(b0));
            acc[1][1] = acc[1][1].wrapping_add(x1.wrapping_mul(b1));
            acc[1][2] = acc[1][2].wrapping_add(x1.wrapping_mul(b2));
            acc[1][3] = acc[1][3].wrapping_add(x1.wrapping_mul(b3));

            let x2 = a2[t] as u128;
            acc[2][0] = acc[2][0].wrapping_add(x2.wrapping_mul(b0));
            acc[2][1] = acc[2][1].wrapping_add(x2.wrapping_mul(b1));
            acc[2][2] = acc[2][2].wrapping_add(x2.wrapping_mul(b2));
            acc[2][3] = acc[2][3].wrapping_add(x2.wrapping_mul(b3));

            let x3 = a3[t] as u128;
            acc[3][0] = acc[3][0].wrapping_add(x3.wrapping_mul(b0));
            acc[3][1] = acc[3][1].wrapping_add(x3.wrapping_mul(b1));
            acc[3][2] = acc[3][2].wrapping_add(x3.wrapping_mul(b2));
            acc[3][3] = acc[3][3].wrapping_add(x3.wrapping_mul(b3));
        }
        for r in 0..4 {
            acc[r][0] = fp61_reduce128(acc[r][0]) as u128;
            acc[r][1] = fp61_reduce128(acc[r][1]) as u128;
            acc[r][2] = fp61_reduce128(acc[r][2]) as u128;
            acc[r][3] = fp61_reduce128(acc[r][3]) as u128;
        }
        t0 = t1;
    }
    for r in 0..4 {
        c[r][0] = acc[r][0] as u64;
        c[r][1] = acc[r][1] as u64;
        c[r][2] = acc[r][2] as u64;
        c[r][3] = acc[r][3] as u64;
    }
}

/// Accumulate `A[1 x kc] * B_pack[kc x 4]` into `c[4]` mod `P61`.
#[inline(always)]
fn microkernel_1x4_fp61_u128(a0: &[u64], bp: &[u64], kc: usize, c: &mut [u64; 4]) {
    let mut acc = [c[0] as u128, c[1] as u128, c[2] as u128, c[3] as u128];
    let mut t0 = 0usize;
    while t0 < kc {
        let t1 = (t0 + K_TILE_SINGLE).min(kc);
        for t in t0..t1 {
            let x0 = a0[t] as u128;
            acc[0] = acc[0].wrapping_add(x0.wrapping_mul(bp[t * 4] as u128));
            acc[1] = acc[1].wrapping_add(x0.wrapping_mul(bp[t * 4 + 1] as u128));
            acc[2] = acc[2].wrapping_add(x0.wrapping_mul(bp[t * 4 + 2] as u128));
            acc[3] = acc[3].wrapping_add(x0.wrapping_mul(bp[t * 4 + 3] as u128));
        }
        acc[0] = fp61_reduce128(acc[0]) as u128;
        acc[1] = fp61_reduce128(acc[1]) as u128;
        acc[2] = fp61_reduce128(acc[2]) as u128;
        acc[3] = fp61_reduce128(acc[3]) as u128;
        t0 = t1;
    }
    c[0] = acc[0] as u64;
    c[1] = acc[1] as u64;
    c[2] = acc[2] as u64;
    c[3] = acc[3] as u64;
}

/// Fused dual replicated-share microkernel `X1[4 x kc] * A[kc x 4] + X2[4 x kc] * B[kc x 4]` mod `M61`.
#[inline(always)]
fn microkernel_4x4_gemm2_m61_u128(
    x0: &[u64],
    x1: &[u64],
    x2: &[u64],
    x3: &[u64],
    y0: &[u64],
    y1: &[u64],
    y2: &[u64],
    y3: &[u64],
    ap: &[u64],
    bp: &[u64],
    kc: usize,
    c: &mut [[u64; 4]; 4],
) {
    let mut acc = [
        [c[0][0] as u128, c[0][1] as u128, c[0][2] as u128, c[0][3] as u128],
        [c[1][0] as u128, c[1][1] as u128, c[1][2] as u128, c[1][3] as u128],
        [c[2][0] as u128, c[2][1] as u128, c[2][2] as u128, c[2][3] as u128],
        [c[3][0] as u128, c[3][1] as u128, c[3][2] as u128, c[3][3] as u128],
    ];
    let mut t0 = 0usize;
    while t0 < kc {
        let t1 = (t0 + K_TILE_DUAL).min(kc);
        for t in t0..t1 {
            let a_0 = ap[t * 4] as u128;
            let a_1 = ap[t * 4 + 1] as u128;
            let a_2 = ap[t * 4 + 2] as u128;
            let a_3 = ap[t * 4 + 3] as u128;
            let b_0 = bp[t * 4] as u128;
            let b_1 = bp[t * 4 + 1] as u128;
            let b_2 = bp[t * 4 + 2] as u128;
            let b_3 = bp[t * 4 + 3] as u128;

            let (xv0, yv0) = (x0[t] as u128, y0[t] as u128);
            acc[0][0] = acc[0][0].wrapping_add(xv0.wrapping_mul(a_0)).wrapping_add(yv0.wrapping_mul(b_0));
            acc[0][1] = acc[0][1].wrapping_add(xv0.wrapping_mul(a_1)).wrapping_add(yv0.wrapping_mul(b_1));
            acc[0][2] = acc[0][2].wrapping_add(xv0.wrapping_mul(a_2)).wrapping_add(yv0.wrapping_mul(b_2));
            acc[0][3] = acc[0][3].wrapping_add(xv0.wrapping_mul(a_3)).wrapping_add(yv0.wrapping_mul(b_3));

            let (xv1, yv1) = (x1[t] as u128, y1[t] as u128);
            acc[1][0] = acc[1][0].wrapping_add(xv1.wrapping_mul(a_0)).wrapping_add(yv1.wrapping_mul(b_0));
            acc[1][1] = acc[1][1].wrapping_add(xv1.wrapping_mul(a_1)).wrapping_add(yv1.wrapping_mul(b_1));
            acc[1][2] = acc[1][2].wrapping_add(xv1.wrapping_mul(a_2)).wrapping_add(yv1.wrapping_mul(b_2));
            acc[1][3] = acc[1][3].wrapping_add(xv1.wrapping_mul(a_3)).wrapping_add(yv1.wrapping_mul(b_3));

            let (xv2, yv2) = (x2[t] as u128, y2[t] as u128);
            acc[2][0] = acc[2][0].wrapping_add(xv2.wrapping_mul(a_0)).wrapping_add(yv2.wrapping_mul(b_0));
            acc[2][1] = acc[2][1].wrapping_add(xv2.wrapping_mul(a_1)).wrapping_add(yv2.wrapping_mul(b_1));
            acc[2][2] = acc[2][2].wrapping_add(xv2.wrapping_mul(a_2)).wrapping_add(yv2.wrapping_mul(b_2));
            acc[2][3] = acc[2][3].wrapping_add(xv2.wrapping_mul(a_3)).wrapping_add(yv2.wrapping_mul(b_3));

            let (xv3, yv3) = (x3[t] as u128, y3[t] as u128);
            acc[3][0] = acc[3][0].wrapping_add(xv3.wrapping_mul(a_0)).wrapping_add(yv3.wrapping_mul(b_0));
            acc[3][1] = acc[3][1].wrapping_add(xv3.wrapping_mul(a_1)).wrapping_add(yv3.wrapping_mul(b_1));
            acc[3][2] = acc[3][2].wrapping_add(xv3.wrapping_mul(a_2)).wrapping_add(yv3.wrapping_mul(b_2));
            acc[3][3] = acc[3][3].wrapping_add(xv3.wrapping_mul(a_3)).wrapping_add(yv3.wrapping_mul(b_3));
        }
        for r in 0..4 {
            acc[r][0] = m61_fold_u128_lazy(acc[r][0]) as u128;
            acc[r][1] = m61_fold_u128_lazy(acc[r][1]) as u128;
            acc[r][2] = m61_fold_u128_lazy(acc[r][2]) as u128;
            acc[r][3] = m61_fold_u128_lazy(acc[r][3]) as u128;
        }
        t0 = t1;
    }
    for r in 0..4 {
        c[r][0] = acc[r][0] as u64;
        c[r][1] = acc[r][1] as u64;
        c[r][2] = acc[r][2] as u64;
        c[r][3] = acc[r][3] as u64;
    }
}

/// Fused dual replicated-share microkernel `X1[1 x kc] * A[kc x 4] + X2[1 x kc] * B[kc x 4]` mod `M61`.
#[inline(always)]
fn microkernel_1x4_gemm2_m61_u128(
    x0: &[u64],
    y0: &[u64],
    ap: &[u64],
    bp: &[u64],
    kc: usize,
    c: &mut [u64; 4],
) {
    let mut acc = [c[0] as u128, c[1] as u128, c[2] as u128, c[3] as u128];
    let mut t0 = 0usize;
    while t0 < kc {
        let t1 = (t0 + K_TILE_DUAL).min(kc);
        for t in t0..t1 {
            let (xv0, yv0) = (x0[t] as u128, y0[t] as u128);
            acc[0] = acc[0]
                .wrapping_add(xv0.wrapping_mul(ap[t * 4] as u128))
                .wrapping_add(yv0.wrapping_mul(bp[t * 4] as u128));
            acc[1] = acc[1]
                .wrapping_add(xv0.wrapping_mul(ap[t * 4 + 1] as u128))
                .wrapping_add(yv0.wrapping_mul(bp[t * 4 + 1] as u128));
            acc[2] = acc[2]
                .wrapping_add(xv0.wrapping_mul(ap[t * 4 + 2] as u128))
                .wrapping_add(yv0.wrapping_mul(bp[t * 4 + 2] as u128));
            acc[3] = acc[3]
                .wrapping_add(xv0.wrapping_mul(ap[t * 4 + 3] as u128))
                .wrapping_add(yv0.wrapping_mul(bp[t * 4 + 3] as u128));
        }
        acc[0] = m61_fold_u128_lazy(acc[0]) as u128;
        acc[1] = m61_fold_u128_lazy(acc[1]) as u128;
        acc[2] = m61_fold_u128_lazy(acc[2]) as u128;
        acc[3] = m61_fold_u128_lazy(acc[3]) as u128;
        t0 = t1;
    }
    c[0] = acc[0] as u64;
    c[1] = acc[1] as u64;
    c[2] = acc[2] as u64;
    c[3] = acc[3] as u64;
}

/// Fused dual replicated-share microkernel `X1[4 x kc] * A[kc x 4] + X2[4 x kc] * B[kc x 4]` mod `P61`.
#[inline(always)]
fn microkernel_4x4_gemm2_fp61_u128(
    x0: &[u64],
    x1: &[u64],
    x2: &[u64],
    x3: &[u64],
    y0: &[u64],
    y1: &[u64],
    y2: &[u64],
    y3: &[u64],
    ap: &[u64],
    bp: &[u64],
    kc: usize,
    c: &mut [[u64; 4]; 4],
) {
    let mut acc = [
        [c[0][0] as u128, c[0][1] as u128, c[0][2] as u128, c[0][3] as u128],
        [c[1][0] as u128, c[1][1] as u128, c[1][2] as u128, c[1][3] as u128],
        [c[2][0] as u128, c[2][1] as u128, c[2][2] as u128, c[2][3] as u128],
        [c[3][0] as u128, c[3][1] as u128, c[3][2] as u128, c[3][3] as u128],
    ];
    let mut t0 = 0usize;
    while t0 < kc {
        let t1 = (t0 + K_TILE_DUAL).min(kc);
        for t in t0..t1 {
            let a_0 = ap[t * 4] as u128;
            let a_1 = ap[t * 4 + 1] as u128;
            let a_2 = ap[t * 4 + 2] as u128;
            let a_3 = ap[t * 4 + 3] as u128;
            let b_0 = bp[t * 4] as u128;
            let b_1 = bp[t * 4 + 1] as u128;
            let b_2 = bp[t * 4 + 2] as u128;
            let b_3 = bp[t * 4 + 3] as u128;

            let (xv0, yv0) = (x0[t] as u128, y0[t] as u128);
            acc[0][0] = acc[0][0].wrapping_add(xv0.wrapping_mul(a_0)).wrapping_add(yv0.wrapping_mul(b_0));
            acc[0][1] = acc[0][1].wrapping_add(xv0.wrapping_mul(a_1)).wrapping_add(yv0.wrapping_mul(b_1));
            acc[0][2] = acc[0][2].wrapping_add(xv0.wrapping_mul(a_2)).wrapping_add(yv0.wrapping_mul(b_2));
            acc[0][3] = acc[0][3].wrapping_add(xv0.wrapping_mul(a_3)).wrapping_add(yv0.wrapping_mul(b_3));

            let (xv1, yv1) = (x1[t] as u128, y1[t] as u128);
            acc[1][0] = acc[1][0].wrapping_add(xv1.wrapping_mul(a_0)).wrapping_add(yv1.wrapping_mul(b_0));
            acc[1][1] = acc[1][1].wrapping_add(xv1.wrapping_mul(a_1)).wrapping_add(yv1.wrapping_mul(b_1));
            acc[1][2] = acc[1][2].wrapping_add(xv1.wrapping_mul(a_2)).wrapping_add(yv1.wrapping_mul(b_2));
            acc[1][3] = acc[1][3].wrapping_add(xv1.wrapping_mul(a_3)).wrapping_add(yv1.wrapping_mul(b_3));

            let (xv2, yv2) = (x2[t] as u128, y2[t] as u128);
            acc[2][0] = acc[2][0].wrapping_add(xv2.wrapping_mul(a_0)).wrapping_add(yv2.wrapping_mul(b_0));
            acc[2][1] = acc[2][1].wrapping_add(xv2.wrapping_mul(a_1)).wrapping_add(yv2.wrapping_mul(b_1));
            acc[2][2] = acc[2][2].wrapping_add(xv2.wrapping_mul(a_2)).wrapping_add(yv2.wrapping_mul(b_2));
            acc[2][3] = acc[2][3].wrapping_add(xv2.wrapping_mul(a_3)).wrapping_add(yv2.wrapping_mul(b_3));

            let (xv3, yv3) = (x3[t] as u128, y3[t] as u128);
            acc[3][0] = acc[3][0].wrapping_add(xv3.wrapping_mul(a_0)).wrapping_add(yv3.wrapping_mul(b_0));
            acc[3][1] = acc[3][1].wrapping_add(xv3.wrapping_mul(a_1)).wrapping_add(yv3.wrapping_mul(b_1));
            acc[3][2] = acc[3][2].wrapping_add(xv3.wrapping_mul(a_2)).wrapping_add(yv3.wrapping_mul(b_2));
            acc[3][3] = acc[3][3].wrapping_add(xv3.wrapping_mul(a_3)).wrapping_add(yv3.wrapping_mul(b_3));
        }
        for r in 0..4 {
            acc[r][0] = fp61_reduce128(acc[r][0]) as u128;
            acc[r][1] = fp61_reduce128(acc[r][1]) as u128;
            acc[r][2] = fp61_reduce128(acc[r][2]) as u128;
            acc[r][3] = fp61_reduce128(acc[r][3]) as u128;
        }
        t0 = t1;
    }
    for r in 0..4 {
        c[r][0] = acc[r][0] as u64;
        c[r][1] = acc[r][1] as u64;
        c[r][2] = acc[r][2] as u64;
        c[r][3] = acc[r][3] as u64;
    }
}

/// Fused dual replicated-share microkernel `X1[1 x kc] * A[kc x 4] + X2[1 x kc] * B[kc x 4]` mod `P61`.
#[inline(always)]
fn microkernel_1x4_gemm2_fp61_u128(
    x0: &[u64],
    y0: &[u64],
    ap: &[u64],
    bp: &[u64],
    kc: usize,
    c: &mut [u64; 4],
) {
    let mut acc = [c[0] as u128, c[1] as u128, c[2] as u128, c[3] as u128];
    let mut t0 = 0usize;
    while t0 < kc {
        let t1 = (t0 + K_TILE_DUAL).min(kc);
        for t in t0..t1 {
            let (xv0, yv0) = (x0[t] as u128, y0[t] as u128);
            acc[0] = acc[0]
                .wrapping_add(xv0.wrapping_mul(ap[t * 4] as u128))
                .wrapping_add(yv0.wrapping_mul(bp[t * 4] as u128));
            acc[1] = acc[1]
                .wrapping_add(xv0.wrapping_mul(ap[t * 4 + 1] as u128))
                .wrapping_add(yv0.wrapping_mul(bp[t * 4 + 1] as u128));
            acc[2] = acc[2]
                .wrapping_add(xv0.wrapping_mul(ap[t * 4 + 2] as u128))
                .wrapping_add(yv0.wrapping_mul(bp[t * 4 + 2] as u128));
            acc[3] = acc[3]
                .wrapping_add(xv0.wrapping_mul(ap[t * 4 + 3] as u128))
                .wrapping_add(yv0.wrapping_mul(bp[t * 4 + 3] as u128));
        }
        acc[0] = fp61_reduce128(acc[0]) as u128;
        acc[1] = fp61_reduce128(acc[1]) as u128;
        acc[2] = fp61_reduce128(acc[2]) as u128;
        acc[3] = fp61_reduce128(acc[3]) as u128;
        t0 = t1;
    }
    c[0] = acc[0] as u64;
    c[1] = acc[1] as u64;
    c[2] = acc[2] as u64;
    c[3] = acc[3] as u64;
}

// =================================================================================================
// x86_64 SIMD Split-Limb M61 Microkernels (AVX-512 IFMA 4x8, AVX-512F 4x8, AVX2 4x4)
// =================================================================================================

#[cfg(target_arch = "x86_64")]
mod x86_simd {
    use super::{M30, M31, M60, M61};
    use core::arch::x86_64::*;

    /// Pack a `kc x jn` (`jn <= 8`) tile of `B` into contiguous 31-bit / 30-bit split `u64` panels
    /// `(b0[p*8..+8], b1[p*8..+8])` for zero-mask `vpmuludq` loads.
    #[inline]
    pub fn pack_b8_split31(
        y: &[u64],
        k: usize,
        n: usize,
        ytrans: bool,
        k0: usize,
        kc: usize,
        j0: usize,
        jn: usize,
        b0: &mut [u64],
        b1: &mut [u64],
    ) {
        debug_assert!(jn <= 8 && b0.len() >= kc * 8 && b1.len() >= kc * 8);
        for p in 0..kc {
            let d0 = &mut b0[p * 8..p * 8 + 8];
            let d1 = &mut b1[p * 8..p * 8 + 8];
            for jj in 0..jn {
                let v = if ytrans {
                    y[(j0 + jj) * k + k0 + p]
                } else {
                    y[(k0 + p) * n + j0 + jj]
                };
                d0[jj] = v & M31;
                d1[jj] = v >> 31;
            }
            for jj in jn..8 {
                d0[jj] = 0;
                d1[jj] = 0;
            }
        }
    }

    /// Pack a `kc x jn` (`jn <= 8`) tile of `B` into contiguous 52-bit / 9-bit split `u64` panels
    /// for `AVX-512 IFMA` (`vpmadd52`).
    #[inline]
    pub fn pack_b8_split52(
        y: &[u64],
        k: usize,
        n: usize,
        ytrans: bool,
        k0: usize,
        kc: usize,
        j0: usize,
        jn: usize,
        b0: &mut [u64],
        b1: &mut [u64],
    ) {
        const M52: u64 = (1u64 << 52) - 1;
        debug_assert!(jn <= 8 && b0.len() >= kc * 8 && b1.len() >= kc * 8);
        for p in 0..kc {
            let d0 = &mut b0[p * 8..p * 8 + 8];
            let d1 = &mut b1[p * 8..p * 8 + 8];
            for jj in 0..jn {
                let v = if ytrans {
                    y[(j0 + jj) * k + k0 + p]
                } else {
                    y[(k0 + p) * n + j0 + jj]
                };
                d0[jj] = v & M52;
                d1[jj] = v >> 52;
            }
            for jj in jn..8 {
                d0[jj] = 0;
                d1[jj] = 0;
            }
        }
    }

    /// Pack a `kc x jn` (`jn <= 4`) tile of `B` into contiguous 31-bit / 30-bit split `u64` panels
    /// for `AVX2` `vpmuludq`.
    #[inline]
    pub fn pack_b4_split31(
        y: &[u64],
        k: usize,
        n: usize,
        ytrans: bool,
        k0: usize,
        kc: usize,
        j0: usize,
        jn: usize,
        b0: &mut [u64],
        b1: &mut [u64],
    ) {
        debug_assert!(jn <= 4 && b0.len() >= kc * 4 && b1.len() >= kc * 4);
        for p in 0..kc {
            let d0 = &mut b0[p * 4..p * 4 + 4];
            let d1 = &mut b1[p * 4..p * 4 + 4];
            for jj in 0..jn {
                let v = if ytrans {
                    y[(j0 + jj) * k + k0 + p]
                } else {
                    y[(k0 + p) * n + j0 + jj]
                };
                d0[jj] = v & M31;
                d1[jj] = v >> 31;
            }
            for jj in jn..4 {
                d0[jj] = 0;
                d1[jj] = 0;
            }
        }
    }

    /// AVX-512F 4x8 microkernel over `M61` using 31/30-bit split limbs (`vpmuludq`).
    /// Input/output `c[r]` hold lazy residues `<= 2^61 + 5` (canonicalized once at end of `K`).
    #[target_feature(enable = "avx512f")]
    pub unsafe fn microkernel_4x8_m61_avx512f(
        a0: &[u64],
        a1: &[u64],
        a2: &[u64],
        a3: &[u64],
        b0p: &[u64],
        b1p: &[u64],
        kc: usize,
        c: &mut [[u64; 8]; 4],
    ) {
        let p61 = _mm512_set1_epi64(M61 as i64);
        let m30 = _mm512_set1_epi64(M30 as i64);
        let m60 = _mm512_set1_epi64(M60 as i64);

        let mut tot0 = _mm512_loadu_si512(c[0].as_ptr().cast());
        let mut tot1 = _mm512_loadu_si512(c[1].as_ptr().cast());
        let mut tot2 = _mm512_loadu_si512(c[2].as_ptr().cast());
        let mut tot3 = _mm512_loadu_si512(c[3].as_ptr().cast());

        let mut acc00_0 = _mm512_setzero_si512();
        let mut acc00_1 = _mm512_setzero_si512();
        let mut acc00_2 = _mm512_setzero_si512();
        let mut acc00_3 = _mm512_setzero_si512();

        let mut accm_0 = _mm512_setzero_si512();
        let mut accm_1 = _mm512_setzero_si512();
        let mut accm_2 = _mm512_setzero_si512();
        let mut accm_3 = _mm512_setzero_si512();

        let mut acc11_0 = _mm512_setzero_si512();
        let mut acc11_1 = _mm512_setzero_si512();
        let mut acc11_2 = _mm512_setzero_si512();
        let mut acc11_3 = _mm512_setzero_si512();

        let b0_ptr = b0p.as_ptr();
        let b1_ptr = b1p.as_ptr();

        let mut t = 0usize;
        while t < kc {
            let chunk = (kc - t).min(8);
            let sub1 = chunk.min(4);
            for dt in 0..sub1 {
                let idx = t + dt;
                let vb0 = _mm512_loadu_si512(b0_ptr.add(idx * 8).cast());
                let vb1 = _mm512_loadu_si512(b1_ptr.add(idx * 8).cast());

                macro_rules! step_row {
                    ($arr:expr, $a00:ident, $am:ident, $a11:ident) => {{
                        let x = *$arr.get_unchecked(idx);
                        let x0 = _mm512_set1_epi64((x & M31) as i64);
                        let x1 = _mm512_set1_epi64((x >> 31) as i64);
                        $a00 = _mm512_add_epi64($a00, _mm512_mul_epu32(x0, vb0));
                        $am = _mm512_add_epi64($am, _mm512_add_epi64(_mm512_mul_epu32(x0, vb1), _mm512_mul_epu32(x1, vb0)));
                        $a11 = _mm512_add_epi64($a11, _mm512_mul_epu32(x1, vb1));
                    }};
                }
                step_row!(a0, acc00_0, accm_0, acc11_0);
                step_row!(a1, acc00_1, accm_1, acc11_1);
                step_row!(a2, acc00_2, accm_2, acc11_2);
                step_row!(a3, acc00_3, accm_3, acc11_3);
            }

            macro_rules! fold_0m {
                ($tot:ident, $a00:ident, $am:ident) => {{
                    let t0 = _mm512_add_epi64(_mm512_and_si512($a00, p61), _mm512_srli_epi64::<61>($a00));
                    let tm = _mm512_add_epi64(
                        _mm512_slli_epi64::<31>(_mm512_and_si512($am, m30)),
                        _mm512_srli_epi64::<30>($am),
                    );
                    $tot = _mm512_add_epi64($tot, _mm512_add_epi64(t0, tm));
                    $a00 = _mm512_setzero_si512();
                    $am = _mm512_setzero_si512();
                }};
            }
            fold_0m!(tot0, acc00_0, accm_0);
            fold_0m!(tot1, acc00_1, accm_1);
            fold_0m!(tot2, acc00_2, accm_2);
            fold_0m!(tot3, acc00_3, accm_3);

            if chunk > 4 {
                for dt in 4..chunk {
                    let idx = t + dt;
                    let vb0 = _mm512_loadu_si512(b0_ptr.add(idx * 8) as *const __m512i);
                    let vb1 = _mm512_loadu_si512(b1_ptr.add(idx * 8) as *const __m512i);
                    macro_rules! step_row2 {
                        ($arr:expr, $a00:ident, $am:ident, $a11:ident) => {{
                            let x = *$arr.get_unchecked(idx);
                            let x0 = _mm512_set1_epi64((x & M31) as i64);
                            let x1 = _mm512_set1_epi64((x >> 31) as i64);
                            $a00 = _mm512_add_epi64($a00, _mm512_mul_epu32(x0, vb0));
                            $am = _mm512_add_epi64($am, _mm512_add_epi64(_mm512_mul_epu32(x0, vb1), _mm512_mul_epu32(x1, vb0)));
                            $a11 = _mm512_add_epi64($a11, _mm512_mul_epu32(x1, vb1));
                        }};
                    }
                    step_row2!(a0, acc00_0, accm_0, acc11_0);
                    step_row2!(a1, acc00_1, accm_1, acc11_1);
                    step_row2!(a2, acc00_2, accm_2, acc11_2);
                    step_row2!(a3, acc00_3, accm_3, acc11_3);
                }
                fold_0m!(tot0, acc00_0, accm_0);
                fold_0m!(tot1, acc00_1, accm_1);
                fold_0m!(tot2, acc00_2, accm_2);
                fold_0m!(tot3, acc00_3, accm_3);
            }

            macro_rules! fold_11_and_tot {
                ($tot:ident, $a11:ident) => {{
                    let t1 = _mm512_add_epi64(
                        _mm512_slli_epi64::<1>(_mm512_and_si512($a11, m60)),
                        _mm512_srli_epi64::<60>($a11),
                    );
                    let s = _mm512_add_epi64($tot, t1);
                    $tot = _mm512_add_epi64(_mm512_and_si512(s, p61), _mm512_srli_epi64::<61>(s));
                    $a11 = _mm512_setzero_si512();
                }};
            }
            fold_11_and_tot!(tot0, acc11_0);
            fold_11_and_tot!(tot1, acc11_1);
            fold_11_and_tot!(tot2, acc11_2);
            fold_11_and_tot!(tot3, acc11_3);

            t += chunk;
        }

        _mm512_storeu_si512(c[0].as_mut_ptr().cast(), tot0);
        _mm512_storeu_si512(c[1].as_mut_ptr().cast(), tot1);
        _mm512_storeu_si512(c[2].as_mut_ptr().cast(), tot2);
        _mm512_storeu_si512(c[3].as_mut_ptr().cast(), tot3);
    }

    /// AVX-512F 1x8 tail microkernel over `M61`.
    #[target_feature(enable = "avx512f")]
    pub unsafe fn microkernel_1x8_m61_avx512f(
        a0: &[u64],
        b0p: &[u64],
        b1p: &[u64],
        kc: usize,
        c: &mut [u64; 8],
    ) {
        let p61 = _mm512_set1_epi64(M61 as i64);
        let m30 = _mm512_set1_epi64(M30 as i64);
        let m60 = _mm512_set1_epi64(M60 as i64);
        let mut tot = _mm512_loadu_si512(c.as_ptr().cast());
        let b0_ptr = b0p.as_ptr();
        let b1_ptr = b1p.as_ptr();
        let mut t = 0usize;
        while t < kc {
            let chunk = (kc - t).min(8);
            let sub1 = chunk.min(4);
            let mut acc00 = _mm512_setzero_si512();
            let mut accm = _mm512_setzero_si512();
            let mut acc11 = _mm512_setzero_si512();
            for dt in 0..sub1 {
                let idx = t + dt;
                let vb0 = _mm512_loadu_si512(b0_ptr.add(idx * 8).cast());
                let vb1 = _mm512_loadu_si512(b1_ptr.add(idx * 8).cast());
                let x = *a0.get_unchecked(idx);
                let x0 = _mm512_set1_epi64((x & M31) as i64);
                let x1 = _mm512_set1_epi64((x >> 31) as i64);
                acc00 = _mm512_add_epi64(acc00, _mm512_mul_epu32(x0, vb0));
                accm = _mm512_add_epi64(accm, _mm512_add_epi64(_mm512_mul_epu32(x0, vb1), _mm512_mul_epu32(x1, vb0)));
                acc11 = _mm512_add_epi64(acc11, _mm512_mul_epu32(x1, vb1));
            }
            let t0 = _mm512_add_epi64(_mm512_and_si512(acc00, p61), _mm512_srli_epi64::<61>(acc00));
            let tm = _mm512_add_epi64(
                _mm512_slli_epi64::<31>(_mm512_and_si512(accm, m30)),
                _mm512_srli_epi64::<30>(accm),
            );
            tot = _mm512_add_epi64(tot, _mm512_add_epi64(t0, tm));
            if chunk > 4 {
                acc00 = _mm512_setzero_si512();
                accm = _mm512_setzero_si512();
                for dt in 4..chunk {
                    let idx = t + dt;
                    let vb0 = _mm512_loadu_si512(b0_ptr.add(idx * 8) as *const __m512i);
                    let vb1 = _mm512_loadu_si512(b1_ptr.add(idx * 8) as *const __m512i);
                    let x = *a0.get_unchecked(idx);
                    let x0 = _mm512_set1_epi64((x & M31) as i64);
                    let x1 = _mm512_set1_epi64((x >> 31) as i64);
                    acc00 = _mm512_add_epi64(acc00, _mm512_mul_epu32(x0, vb0));
                    accm = _mm512_add_epi64(accm, _mm512_add_epi64(_mm512_mul_epu32(x0, vb1), _mm512_mul_epu32(x1, vb0)));
                    acc11 = _mm512_add_epi64(acc11, _mm512_mul_epu32(x1, vb1));
                }
                let t0 = _mm512_add_epi64(_mm512_and_si512(acc00, p61), _mm512_srli_epi64::<61>(acc00));
                let tm = _mm512_add_epi64(
                    _mm512_slli_epi64::<31>(_mm512_and_si512(accm, m30)),
                    _mm512_srli_epi64::<30>(accm),
                );
                tot = _mm512_add_epi64(tot, _mm512_add_epi64(t0, tm));
            }
            let t1 = _mm512_add_epi64(
                _mm512_slli_epi64::<1>(_mm512_and_si512(acc11, m60)),
                _mm512_srli_epi64::<60>(acc11),
            );
            let s = _mm512_add_epi64(tot, t1);
            tot = _mm512_add_epi64(_mm512_and_si512(s, p61), _mm512_srli_epi64::<61>(s));
            t += chunk;
        }
        _mm512_storeu_si512(c.as_mut_ptr().cast(), tot);
    }

    /// AVX-512 IFMA 4x8 microkernel over `M61`: accumulates all `kc <= 256` K-steps in
    /// 52/9-bit limbs via `vpmadd52` with ONE single fold at the end of the `kc` tile!
    #[target_feature(enable = "avx512f,avx512ifma")]
    pub unsafe fn microkernel_4x8_m61_avx512_ifma(
        a0: &[u64],
        a1: &[u64],
        a2: &[u64],
        a3: &[u64],
        b0p: &[u64],
        b1p: &[u64],
        kc: usize,
        c: &mut [[u64; 8]; 4],
    ) {
        const M52: u64 = (1u64 << 52) - 1;
        debug_assert!(kc <= 256);

        let mut lo0 = [_mm512_setzero_si512(); 4];
        let mut hi0 = [_mm512_setzero_si512(); 4];
        let mut lo1 = [_mm512_setzero_si512(); 4];
        let mut hi1 = [_mm512_setzero_si512(); 4];
        let mut top = [_mm512_setzero_si512(); 4];

        let b0_ptr = b0p.as_ptr();
        let b1_ptr = b1p.as_ptr();

        for idx in 0..kc {
            let vb0 = _mm512_loadu_si512(b0_ptr.add(idx * 8).cast());
            let vb1 = _mm512_loadu_si512(b1_ptr.add(idx * 8).cast());
            let rows = [
                *a0.get_unchecked(idx),
                *a1.get_unchecked(idx),
                *a2.get_unchecked(idx),
                *a3.get_unchecked(idx),
            ];
            for r in 0..4 {
                let x = rows[r];
                let x0 = _mm512_set1_epi64((x & M52) as i64);
                let x1 = _mm512_set1_epi64((x >> 52) as i64);
                lo0[r] = _mm512_madd52lo_epu64(lo0[r], x0, vb0);
                hi0[r] = _mm512_madd52hi_epu64(hi0[r], x0, vb0);
                lo1[r] = _mm512_madd52lo_epu64(lo1[r], x0, vb1);
                hi1[r] = _mm512_madd52hi_epu64(hi1[r], x0, vb1);
                lo1[r] = _mm512_madd52lo_epu64(lo1[r], x1, vb0);
                hi1[r] = _mm512_madd52hi_epu64(hi1[r], x1, vb0);
                top[r] = _mm512_madd52lo_epu64(top[r], x1, vb1);
            }
        }

        let p61 = _mm512_set1_epi64(M61 as i64);
        let m9 = _mm512_set1_epi64(0x1FF);
        let m18 = _mm512_set1_epi64(0x3_FFFF);

        for r in 0..4 {
            let prev = _mm512_loadu_si512(c[r].as_ptr().cast());
            let s52 = _mm512_add_epi64(hi0[r], lo1[r]);
            let s43 = _mm512_add_epi64(hi1[r], top[r]);
            let t0 = _mm512_add_epi64(_mm512_and_si512(lo0[r], p61), _mm512_srli_epi64::<61>(lo0[r]));
            let t52 = _mm512_add_epi64(
                _mm512_slli_epi64::<52>(_mm512_and_si512(s52, m9)),
                _mm512_srli_epi64::<9>(s52),
            );
            let t43 = _mm512_add_epi64(
                _mm512_slli_epi64::<43>(_mm512_and_si512(s43, m18)),
                _mm512_srli_epi64::<18>(s43),
            );
            let sum = _mm512_add_epi64(_mm512_add_epi64(prev, t0), _mm512_add_epi64(t52, t43));
            let folded = _mm512_add_epi64(_mm512_and_si512(sum, p61), _mm512_srli_epi64::<61>(sum));
            _mm512_storeu_si512(c[r].as_mut_ptr().cast(), folded);
        }
    }

    /// AVX-512 IFMA 1x8 tail microkernel over `M61`.
    #[target_feature(enable = "avx512f,avx512ifma")]
    pub unsafe fn microkernel_1x8_m61_avx512_ifma(
        a0: &[u64],
        b0p: &[u64],
        b1p: &[u64],
        kc: usize,
        c: &mut [u64; 8],
    ) {
        const M52: u64 = (1u64 << 52) - 1;
        debug_assert!(kc <= 256);

        let mut lo0 = _mm512_setzero_si512();
        let mut hi0 = _mm512_setzero_si512();
        let mut lo1 = _mm512_setzero_si512();
        let mut hi1 = _mm512_setzero_si512();
        let mut top = _mm512_setzero_si512();
        let b0_ptr = b0p.as_ptr();
        let b1_ptr = b1p.as_ptr();

        for idx in 0..kc {
            let vb0 = _mm512_loadu_si512(b0_ptr.add(idx * 8).cast());
            let vb1 = _mm512_loadu_si512(b1_ptr.add(idx * 8).cast());
            let x = *a0.get_unchecked(idx);
            let x0 = _mm512_set1_epi64((x & M52) as i64);
            let x1 = _mm512_set1_epi64((x >> 52) as i64);
            lo0 = _mm512_madd52lo_epu64(lo0, x0, vb0);
            hi0 = _mm512_madd52hi_epu64(hi0, x0, vb0);
            lo1 = _mm512_madd52lo_epu64(lo1, x0, vb1);
            hi1 = _mm512_madd52hi_epu64(hi1, x0, vb1);
            lo1 = _mm512_madd52lo_epu64(lo1, x1, vb0);
            hi1 = _mm512_madd52hi_epu64(hi1, x1, vb0);
            top = _mm512_madd52lo_epu64(top, x1, vb1);
        }

        let p61 = _mm512_set1_epi64(M61 as i64);
        let m9 = _mm512_set1_epi64(0x1FF);
        let m18 = _mm512_set1_epi64(0x3_FFFF);
        let prev = _mm512_loadu_si512(c.as_ptr().cast());
        let s52 = _mm512_add_epi64(hi0, lo1);
        let s43 = _mm512_add_epi64(hi1, top);
        let t0 = _mm512_add_epi64(_mm512_and_si512(lo0, p61), _mm512_srli_epi64::<61>(lo0));
        let t52 = _mm512_add_epi64(
            _mm512_slli_epi64::<52>(_mm512_and_si512(s52, m9)),
            _mm512_srli_epi64::<9>(s52),
        );
        let t43 = _mm512_add_epi64(
            _mm512_slli_epi64::<43>(_mm512_and_si512(s43, m18)),
            _mm512_srli_epi64::<18>(s43),
        );
        let sum = _mm512_add_epi64(_mm512_add_epi64(prev, t0), _mm512_add_epi64(t52, t43));
        let folded = _mm512_add_epi64(_mm512_and_si512(sum, p61), _mm512_srli_epi64::<61>(sum));
        _mm512_storeu_si512(c.as_mut_ptr().cast(), folded);
    }

    /// AVX2 4x4 microkernel over `M61` using 31/30-bit split limbs (`vpmuludq`).
    /// Keeps all 12 partial-product accumulators live in YMM registers during each 4-step K burst
    /// (zero spills in the inner multiply loop) and folds into `c[4][4]` every 4/8 K-steps.
    #[target_feature(enable = "avx2")]
    pub unsafe fn microkernel_4x4_m61_avx2(
        a0: &[u64],
        a1: &[u64],
        a2: &[u64],
        a3: &[u64],
        b0p: &[u64],
        b1p: &[u64],
        kc: usize,
        c: &mut [[u64; 4]; 4],
    ) {
        let p61 = _mm256_set1_epi64x(M61 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m60 = _mm256_set1_epi64x(M60 as i64);
        let b0_ptr = b0p.as_ptr();
        let b1_ptr = b1p.as_ptr();

        let mut t = 0usize;
        while t < kc {
            let chunk = (kc - t).min(8);
            let sub1 = chunk.min(4);

            let mut acc00_0 = _mm256_setzero_si256();
            let mut acc00_1 = _mm256_setzero_si256();
            let mut acc00_2 = _mm256_setzero_si256();
            let mut acc00_3 = _mm256_setzero_si256();

            let mut accm_0 = _mm256_setzero_si256();
            let mut accm_1 = _mm256_setzero_si256();
            let mut accm_2 = _mm256_setzero_si256();
            let mut accm_3 = _mm256_setzero_si256();

            let mut acc11_0 = _mm256_setzero_si256();
            let mut acc11_1 = _mm256_setzero_si256();
            let mut acc11_2 = _mm256_setzero_si256();
            let mut acc11_3 = _mm256_setzero_si256();

            for dt in 0..sub1 {
                let idx = t + dt;
                let vb0 = _mm256_loadu_si256(b0_ptr.add(idx * 4) as *const __m256i);
                let vb1 = _mm256_loadu_si256(b1_ptr.add(idx * 4) as *const __m256i);

                macro_rules! step_row {
                    ($arr:expr, $a00:ident, $am:ident, $a11:ident) => {{
                        let x = *$arr.get_unchecked(idx);
                        let x0 = _mm256_set1_epi64x((x & M31) as i64);
                        let x1 = _mm256_set1_epi64x((x >> 31) as i64);
                        $a00 = _mm256_add_epi64($a00, _mm256_mul_epu32(x0, vb0));
                        $am = _mm256_add_epi64($am, _mm256_add_epi64(_mm256_mul_epu32(x0, vb1), _mm256_mul_epu32(x1, vb0)));
                        $a11 = _mm256_add_epi64($a11, _mm256_mul_epu32(x1, vb1));
                    }};
                }
                step_row!(a0, acc00_0, accm_0, acc11_0);
                step_row!(a1, acc00_1, accm_1, acc11_1);
                step_row!(a2, acc00_2, accm_2, acc11_2);
                step_row!(a3, acc00_3, accm_3, acc11_3);
            }

            macro_rules! fold_0m_mem {
                ($row:expr, $a00:ident, $am:ident) => {{
                    let cur = _mm256_loadu_si256(c[$row].as_ptr() as *const __m256i);
                    let t0 = _mm256_add_epi64(_mm256_and_si256($a00, p61), _mm256_srli_epi64::<61>($a00));
                    let tm = _mm256_add_epi64(
                        _mm256_slli_epi64::<31>(_mm256_and_si256($am, m30)),
                        _mm256_srli_epi64::<30>($am),
                    );
                    let upd = _mm256_add_epi64(cur, _mm256_add_epi64(t0, tm));
                    _mm256_storeu_si256(c[$row].as_mut_ptr() as *mut __m256i, upd);
                    $a00 = _mm256_setzero_si256();
                    $am = _mm256_setzero_si256();
                }};
            }
            fold_0m_mem!(0, acc00_0, accm_0);
            fold_0m_mem!(1, acc00_1, accm_1);
            fold_0m_mem!(2, acc00_2, accm_2);
            fold_0m_mem!(3, acc00_3, accm_3);

            if chunk > 4 {
                for dt in 4..chunk {
                    let idx = t + dt;
                    let vb0 = _mm256_loadu_si256(b0_ptr.add(idx * 4) as *const __m256i);
                    let vb1 = _mm256_loadu_si256(b1_ptr.add(idx * 4) as *const __m256i);
                    macro_rules! step_row2 {
                        ($arr:expr, $a00:ident, $am:ident, $a11:ident) => {{
                            let x = *$arr.get_unchecked(idx);
                            let x0 = _mm256_set1_epi64x((x & M31) as i64);
                            let x1 = _mm256_set1_epi64x((x >> 31) as i64);
                            $a00 = _mm256_add_epi64($a00, _mm256_mul_epu32(x0, vb0));
                            $am = _mm256_add_epi64($am, _mm256_add_epi64(_mm256_mul_epu32(x0, vb1), _mm256_mul_epu32(x1, vb0)));
                            $a11 = _mm256_add_epi64($a11, _mm256_mul_epu32(x1, vb1));
                        }};
                    }
                    step_row2!(a0, acc00_0, accm_0, acc11_0);
                    step_row2!(a1, acc00_1, accm_1, acc11_1);
                    step_row2!(a2, acc00_2, accm_2, acc11_2);
                    step_row2!(a3, acc00_3, accm_3, acc11_3);
                }
                fold_0m_mem!(0, acc00_0, accm_0);
                fold_0m_mem!(1, acc00_1, accm_1);
                fold_0m_mem!(2, acc00_2, accm_2);
                fold_0m_mem!(3, acc00_3, accm_3);
            }

            macro_rules! fold_11_mem {
                ($row:expr, $a11:ident) => {{
                    let cur = _mm256_loadu_si256(c[$row].as_ptr() as *const __m256i);
                    let t1 = _mm256_add_epi64(
                        _mm256_slli_epi64::<1>(_mm256_and_si256($a11, m60)),
                        _mm256_srli_epi64::<60>($a11),
                    );
                    let s = _mm256_add_epi64(cur, t1);
                    let folded = _mm256_add_epi64(_mm256_and_si256(s, p61), _mm256_srli_epi64::<61>(s));
                    _mm256_storeu_si256(c[$row].as_mut_ptr() as *mut __m256i, folded);
                }};
            }
            fold_11_mem!(0, acc11_0);
            fold_11_mem!(1, acc11_1);
            fold_11_mem!(2, acc11_2);
            fold_11_mem!(3, acc11_3);

            t += chunk;
        }
    }

    /// AVX2 1x4 tail microkernel over `M61`.
    #[target_feature(enable = "avx2")]
    pub unsafe fn microkernel_1x4_m61_avx2(
        a0: &[u64],
        b0p: &[u64],
        b1p: &[u64],
        kc: usize,
        c: &mut [u64; 4],
    ) {
        let p61 = _mm256_set1_epi64x(M61 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m60 = _mm256_set1_epi64x(M60 as i64);
        let mut tot = _mm256_loadu_si256(c.as_ptr() as *const __m256i);
        let b0_ptr = b0p.as_ptr();
        let b1_ptr = b1p.as_ptr();
        let mut t = 0usize;
        while t < kc {
            let chunk = (kc - t).min(8);
            let sub1 = chunk.min(4);
            let mut acc00 = _mm256_setzero_si256();
            let mut accm = _mm256_setzero_si256();
            let mut acc11 = _mm256_setzero_si256();
            for dt in 0..sub1 {
                let idx = t + dt;
                let vb0 = _mm256_loadu_si256(b0_ptr.add(idx * 4) as *const __m256i);
                let vb1 = _mm256_loadu_si256(b1_ptr.add(idx * 4) as *const __m256i);
                let x = *a0.get_unchecked(idx);
                let x0 = _mm256_set1_epi64x((x & M31) as i64);
                let x1 = _mm256_set1_epi64x((x >> 31) as i64);
                acc00 = _mm256_add_epi64(acc00, _mm256_mul_epu32(x0, vb0));
                accm = _mm256_add_epi64(accm, _mm256_add_epi64(_mm256_mul_epu32(x0, vb1), _mm256_mul_epu32(x1, vb0)));
                acc11 = _mm256_add_epi64(acc11, _mm256_mul_epu32(x1, vb1));
            }
            let t0 = _mm256_add_epi64(_mm256_and_si256(acc00, p61), _mm256_srli_epi64::<61>(acc00));
            let tm = _mm256_add_epi64(
                _mm256_slli_epi64::<31>(_mm256_and_si256(accm, m30)),
                _mm256_srli_epi64::<30>(accm),
            );
            tot = _mm256_add_epi64(tot, _mm256_add_epi64(t0, tm));
            if chunk > 4 {
                acc00 = _mm256_setzero_si256();
                accm = _mm256_setzero_si256();
                for dt in 4..chunk {
                    let idx = t + dt;
                    let vb0 = _mm256_loadu_si256(b0_ptr.add(idx * 4) as *const __m256i);
                    let vb1 = _mm256_loadu_si256(b1_ptr.add(idx * 4) as *const __m256i);
                    let x = *a0.get_unchecked(idx);
                    let x0 = _mm256_set1_epi64x((x & M31) as i64);
                    let x1 = _mm256_set1_epi64x((x >> 31) as i64);
                    acc00 = _mm256_add_epi64(acc00, _mm256_mul_epu32(x0, vb0));
                    accm = _mm256_add_epi64(accm, _mm256_add_epi64(_mm256_mul_epu32(x0, vb1), _mm256_mul_epu32(x1, vb0)));
                    acc11 = _mm256_add_epi64(acc11, _mm256_mul_epu32(x1, vb1));
                }
                let t0 = _mm256_add_epi64(_mm256_and_si256(acc00, p61), _mm256_srli_epi64::<61>(acc00));
                let tm = _mm256_add_epi64(
                    _mm256_slli_epi64::<31>(_mm256_and_si256(accm, m30)),
                    _mm256_srli_epi64::<30>(accm),
                );
                tot = _mm256_add_epi64(tot, _mm256_add_epi64(t0, tm));
            }
            let t1 = _mm256_add_epi64(
                _mm256_slli_epi64::<1>(_mm256_and_si256(acc11, m60)),
                _mm256_srli_epi64::<60>(acc11),
            );
            let s = _mm256_add_epi64(tot, t1);
            tot = _mm256_add_epi64(_mm256_and_si256(s, p61), _mm256_srli_epi64::<61>(s));
            t += chunk;
        }
        _mm256_storeu_si256(c.as_mut_ptr() as *mut __m256i, tot);
    }
}

// =================================================================================================
// AArch64 ASIMD 4x4 Split-Limb M61 Microkernel (vmlal_u32 / vmlal_high_u32)
// =================================================================================================

#[cfg(target_arch = "aarch64")]
mod aarch64_simd {
    use super::{M30, M31, M60, M61};
    use core::arch::aarch64::*;

    /// Pack a `kc x jn` (`jn <= 4`) tile of `B` into contiguous 31-bit / 30-bit `u32` panels
    /// `(b0[p*4..+4], b1[p*4..+4])` for fused `vmlal_u32` + `vmlal_high_u32`.
    #[inline]
    pub fn pack_b4_split31_u32(
        y: &[u64],
        k: usize,
        n: usize,
        ytrans: bool,
        k0: usize,
        kc: usize,
        j0: usize,
        jn: usize,
        b0: &mut [u32],
        b1: &mut [u32],
    ) {
        debug_assert!(jn <= 4 && b0.len() >= kc * 4 && b1.len() >= kc * 4);
        for p in 0..kc {
            let d0 = &mut b0[p * 4..p * 4 + 4];
            let d1 = &mut b1[p * 4..p * 4 + 4];
            for jj in 0..jn {
                let v = if ytrans {
                    y[(j0 + jj) * k + k0 + p]
                } else {
                    y[(k0 + p) * n + j0 + jj]
                };
                d0[jj] = (v & M31) as u32;
                d1[jj] = (v >> 31) as u32;
            }
            for jj in jn..4 {
                d0[jj] = 0;
                d1[jj] = 0;
            }
        }
    }

    #[inline(always)]
    unsafe fn fold_0m_x2(
        tot: uint64x2_t,
        a00: uint64x2_t,
        am: uint64x2_t,
        p61: uint64x2_t,
        m30: uint64x2_t,
    ) -> uint64x2_t {
        let t0 = vaddq_u64(vandq_u64(a00, p61), vshrq_n_u64::<61>(a00));
        let tm = vaddq_u64(vshlq_n_u64::<31>(vandq_u64(am, m30)), vshrq_n_u64::<30>(am));
        vaddq_u64(tot, vaddq_u64(t0, tm))
    }

    #[inline(always)]
    unsafe fn fold_11_tot_x2(
        tot: uint64x2_t,
        a11: uint64x2_t,
        p61: uint64x2_t,
        m60: uint64x2_t,
    ) -> uint64x2_t {
        let t1 = vaddq_u64(vshlq_n_u64::<1>(vandq_u64(a11, m60)), vshrq_n_u64::<60>(a11));
        let s = vaddq_u64(tot, t1);
        vaddq_u64(vandq_u64(s, p61), vshrq_n_u64::<61>(s))
    }

    /// AArch64 ASIMD 4x4 microkernel over `M61` using fused `vmlal_u32` + `vmlal_high_u32`.
    #[inline]
    pub unsafe fn microkernel_4x4_m61_asimd(
        a0: &[u64],
        a1: &[u64],
        a2: &[u64],
        a3: &[u64],
        b0p: &[u32],
        b1p: &[u32],
        kc: usize,
        c: &mut [[u64; 4]; 4],
    ) {
        let p61 = vdupq_n_u64(M61);
        let m30 = vdupq_n_u64(M30);
        let m60 = vdupq_n_u64(M60);
        let b0_ptr = b0p.as_ptr();
        let b1_ptr = b1p.as_ptr();

        let mut tot_lo = [
            vld1q_u64(c[0].as_ptr()),
            vld1q_u64(c[1].as_ptr()),
            vld1q_u64(c[2].as_ptr()),
            vld1q_u64(c[3].as_ptr()),
        ];
        let mut tot_hi = [
            vld1q_u64(c[0].as_ptr().add(2)),
            vld1q_u64(c[1].as_ptr().add(2)),
            vld1q_u64(c[2].as_ptr().add(2)),
            vld1q_u64(c[3].as_ptr().add(2)),
        ];

        let mut t = 0usize;
        while t < kc {
            let chunk = (kc - t).min(8);
            let sub1 = chunk.min(4);

            let z = vdupq_n_u64(0);
            let mut a00_lo = [z; 4];
            let mut a00_hi = [z; 4];
            let mut am_lo = [z; 4];
            let mut am_hi = [z; 4];
            let mut a11_lo = [z; 4];
            let mut a11_hi = [z; 4];

            for dt in 0..sub1 {
                let idx = t + dt;
                let vb0 = vld1q_u32(b0_ptr.add(idx * 4));
                let vb1 = vld1q_u32(b1_ptr.add(idx * 4));
                let vb0_lo = vget_low_u32(vb0);
                let vb1_lo = vget_low_u32(vb1);

                let rows = [
                    *a0.get_unchecked(idx),
                    *a1.get_unchecked(idx),
                    *a2.get_unchecked(idx),
                    *a3.get_unchecked(idx),
                ];
                for r in 0..4 {
                    let x = rows[r];
                    let x0q = vdupq_n_u32((x & M31) as u32);
                    let x1q = vdupq_n_u32((x >> 31) as u32);
                    let x0 = vget_low_u32(x0q);
                    let x1 = vget_low_u32(x1q);
                    a00_lo[r] = vmlal_u32(a00_lo[r], x0, vb0_lo);
                    a00_hi[r] = vmlal_high_u32(a00_hi[r], x0q, vb0);
                    am_lo[r] = vmlal_u32(am_lo[r], x0, vb1_lo);
                    am_lo[r] = vmlal_u32(am_lo[r], x1, vb0_lo);
                    am_hi[r] = vmlal_high_u32(am_hi[r], x0q, vb1);
                    am_hi[r] = vmlal_high_u32(am_hi[r], x1q, vb0);
                    a11_lo[r] = vmlal_u32(a11_lo[r], x1, vb1_lo);
                    a11_hi[r] = vmlal_high_u32(a11_hi[r], x1q, vb1);
                }
            }
            for r in 0..4 {
                tot_lo[r] = fold_0m_x2(tot_lo[r], a00_lo[r], am_lo[r], p61, m30);
                tot_hi[r] = fold_0m_x2(tot_hi[r], a00_hi[r], am_hi[r], p61, m30);
                a00_lo[r] = z;
                a00_hi[r] = z;
                am_lo[r] = z;
                am_hi[r] = z;
            }
            if chunk > 4 {
                for dt in 4..chunk {
                    let idx = t + dt;
                    let vb0 = vld1q_u32(b0_ptr.add(idx * 4));
                    let vb1 = vld1q_u32(b1_ptr.add(idx * 4));
                    let vb0_lo = vget_low_u32(vb0);
                    let vb1_lo = vget_low_u32(vb1);

                    let rows = [
                        *a0.get_unchecked(idx),
                        *a1.get_unchecked(idx),
                        *a2.get_unchecked(idx),
                        *a3.get_unchecked(idx),
                    ];
                    for r in 0..4 {
                        let x = rows[r];
                        let x0q = vdupq_n_u32((x & M31) as u32);
                        let x1q = vdupq_n_u32((x >> 31) as u32);
                        let x0 = vget_low_u32(x0q);
                        let x1 = vget_low_u32(x1q);
                        a00_lo[r] = vmlal_u32(a00_lo[r], x0, vb0_lo);
                        a00_hi[r] = vmlal_high_u32(a00_hi[r], x0q, vb0);
                        am_lo[r] = vmlal_u32(am_lo[r], x0, vb1_lo);
                        am_lo[r] = vmlal_u32(am_lo[r], x1, vb0_lo);
                        am_hi[r] = vmlal_high_u32(am_hi[r], x0q, vb1);
                        am_hi[r] = vmlal_high_u32(am_hi[r], x1q, vb0);
                        a11_lo[r] = vmlal_u32(a11_lo[r], x1, vb1_lo);
                        a11_hi[r] = vmlal_high_u32(a11_hi[r], x1q, vb1);
                    }
                }
                for r in 0..4 {
                    tot_lo[r] = fold_0m_x2(tot_lo[r], a00_lo[r], am_lo[r], p61, m30);
                    tot_hi[r] = fold_0m_x2(tot_hi[r], a00_hi[r], am_hi[r], p61, m30);
                }
            }
            for r in 0..4 {
                tot_lo[r] = fold_11_tot_x2(tot_lo[r], a11_lo[r], p61, m60);
                tot_hi[r] = fold_11_tot_x2(tot_hi[r], a11_hi[r], p61, m60);
            }
            t += chunk;
        }

        for r in 0..4 {
            vst1q_u64(c[r].as_mut_ptr(), tot_lo[r]);
            vst1q_u64(c[r].as_mut_ptr().add(2), tot_hi[r]);
        }
    }

    /// AArch64 ASIMD 1x4 tail microkernel over `M61`.
    #[inline]
    pub unsafe fn microkernel_1x4_m61_asimd(
        a0: &[u64],
        b0p: &[u32],
        b1p: &[u32],
        kc: usize,
        c: &mut [u64; 4],
    ) {
        let p61 = vdupq_n_u64(M61);
        let m30 = vdupq_n_u64(M30);
        let m60 = vdupq_n_u64(M60);
        let b0_ptr = b0p.as_ptr();
        let b1_ptr = b1p.as_ptr();
        let mut tot_lo = vld1q_u64(c.as_ptr());
        let mut tot_hi = vld1q_u64(c.as_ptr().add(2));
        let z = vdupq_n_u64(0);
        let mut t = 0usize;
        while t < kc {
            let chunk = (kc - t).min(8);
            let sub1 = chunk.min(4);
            let (mut a00_lo, mut a00_hi) = (z, z);
            let (mut am_lo, mut am_hi) = (z, z);
            let (mut a11_lo, mut a11_hi) = (z, z);
            for dt in 0..sub1 {
                let idx = t + dt;
                let vb0 = vld1q_u32(b0_ptr.add(idx * 4));
                let vb1 = vld1q_u32(b1_ptr.add(idx * 4));
                let x = *a0.get_unchecked(idx);
                let x0q = vdupq_n_u32((x & M31) as u32);
                let x1q = vdupq_n_u32((x >> 31) as u32);
                let x0 = vget_low_u32(x0q);
                let x1 = vget_low_u32(x1q);
                a00_lo = vmlal_u32(a00_lo, x0, vget_low_u32(vb0));
                a00_hi = vmlal_high_u32(a00_hi, x0q, vb0);
                am_lo = vmlal_u32(am_lo, x0, vget_low_u32(vb1));
                am_lo = vmlal_u32(am_lo, x1, vget_low_u32(vb0));
                am_hi = vmlal_high_u32(am_hi, x0q, vb1);
                am_hi = vmlal_high_u32(am_hi, x1q, vb0);
                a11_lo = vmlal_u32(a11_lo, x1, vget_low_u32(vb1));
                a11_hi = vmlal_high_u32(a11_hi, x1q, vb1);
            }
            tot_lo = fold_0m_x2(tot_lo, a00_lo, am_lo, p61, m30);
            tot_hi = fold_0m_x2(tot_hi, a00_hi, am_hi, p61, m30);
            if chunk > 4 {
                a00_lo = z;
                a00_hi = z;
                am_lo = z;
                am_hi = z;
                for dt in 4..chunk {
                    let idx = t + dt;
                    let vb0 = vld1q_u32(b0_ptr.add(idx * 4));
                    let vb1 = vld1q_u32(b1_ptr.add(idx * 4));
                    let x = *a0.get_unchecked(idx);
                    let x0q = vdupq_n_u32((x & M31) as u32);
                    let x1q = vdupq_n_u32((x >> 31) as u32);
                    let x0 = vget_low_u32(x0q);
                    let x1 = vget_low_u32(x1q);
                    a00_lo = vmlal_u32(a00_lo, x0, vget_low_u32(vb0));
                    a00_hi = vmlal_high_u32(a00_hi, x0q, vb0);
                    am_lo = vmlal_u32(am_lo, x0, vget_low_u32(vb1));
                    am_lo = vmlal_u32(am_lo, x1, vget_low_u32(vb0));
                    am_hi = vmlal_high_u32(am_hi, x0q, vb1);
                    am_hi = vmlal_high_u32(am_hi, x1q, vb0);
                    a11_lo = vmlal_u32(a11_lo, x1, vget_low_u32(vb1));
                    a11_hi = vmlal_high_u32(a11_hi, x1q, vb1);
                }
                tot_lo = fold_0m_x2(tot_lo, a00_lo, am_lo, p61, m30);
                tot_hi = fold_0m_x2(tot_hi, a00_hi, am_hi, p61, m30);
            }
            tot_lo = fold_11_tot_x2(tot_lo, a11_lo, p61, m60);
            tot_hi = fold_11_tot_x2(tot_hi, a11_hi, p61, m60);
            t += chunk;
        }
        vst1q_u64(c.as_mut_ptr(), tot_lo);
        vst1q_u64(c.as_mut_ptr().add(2), tot_hi);
    }
}

// =================================================================================================
// Runtime Dispatch & Tiled Parallel GEMM Drivers
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum M61Kernel {
    #[cfg(target_arch = "x86_64")]
    Avx512Ifma,
    #[cfg(target_arch = "x86_64")]
    Avx512F,
    #[cfg(target_arch = "x86_64")]
    Avx2,
    #[cfg(target_arch = "aarch64")]
    Aarch64Asimd,
    ScalarU128,
}

#[inline]
fn select_m61_kernel() -> M61Kernel {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512ifma")
        {
            return M61Kernel::Avx512Ifma;
        }
        if std::arch::is_x86_feature_detected!("avx512f") {
            return M61Kernel::Avx512F;
        }
        if std::arch::is_x86_feature_detected!("avx2") {
            return M61Kernel::Avx2;
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        // On AArch64, 4x4 ASIMD vmlal_u32 is available unconditionally; callers may also test ScalarU128.
        return M61Kernel::Aarch64Asimd;
    }
    #[allow(unreachable_code)]
    M61Kernel::ScalarU128
}

/// Finalize a lazy `v <= 2^61 + 5` into canonical `[0, M61)`.
#[inline(always)]
fn finalize_lazy_m61_u64(v: u64) -> u64 {
    let f = (v & M61).wrapping_add(v >> 61);
    if f >= M61 {
        f.wrapping_sub(M61)
    } else {
        f
    }
}

/// Evaluate one `(i0..i1) x (j0..j1)` tile of `X (m x k) * Y` modulo `M61` using `kernel`.
fn eval_tile_m61(
    x: &[u64],
    y: &[u64],
    k: usize,
    n: usize,
    ytrans: bool,
    i0: usize,
    i1: usize,
    j0: usize,
    j1: usize,
    kernel: M61Kernel,
) -> Vec<u64> {
    let lm = i1 - i0;
    let ln = j1 - j0;
    let mut out = vec![0u64; lm * ln];

    match kernel {
        #[cfg(target_arch = "x86_64")]
        M61Kernel::Avx512Ifma | M61Kernel::Avx512F => {
            let use_ifma = kernel == M61Kernel::Avx512Ifma;
            let mut b0 = vec![0u64; KC * 8];
            let mut b1 = vec![0u64; KC * 8];
            let mut jj = 0usize;
            while jj < ln {
                let jn = (ln - jj).min(8);
                let mut k0 = 0usize;
                while k0 < k {
                    let kc = (k - k0).min(KC);
                    if use_ifma {
                        x86_simd::pack_b8_split52(y, k, n, ytrans, k0, kc, j0 + jj, jn, &mut b0, &mut b1);
                    } else {
                        x86_simd::pack_b8_split31(y, k, n, ytrans, k0, kc, j0 + jj, jn, &mut b0, &mut b1);
                    }
                    let mut ii = 0usize;
                    while ii + 4 <= lm {
                        let mut c = [[0u64; 8]; 4];
                        if k0 > 0 {
                            for r in 0..4 {
                                c[r][..jn].copy_from_slice(&out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn]);
                            }
                        }
                        let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                        let a1 = &x[(i0 + ii + 1) * k + k0..(i0 + ii + 1) * k + k0 + kc];
                        let a2 = &x[(i0 + ii + 2) * k + k0..(i0 + ii + 2) * k + k0 + kc];
                        let a3 = &x[(i0 + ii + 3) * k + k0..(i0 + ii + 3) * k + k0 + kc];
                        // SAFETY: runtime CPUID verified AVX-512F (+ IFMA when use_ifma).
                        unsafe {
                            if use_ifma {
                                x86_simd::microkernel_4x8_m61_avx512_ifma(a0, a1, a2, a3, &b0, &b1, kc, &mut c);
                            } else {
                                x86_simd::microkernel_4x8_m61_avx512f(a0, a1, a2, a3, &b0, &b1, kc, &mut c);
                            }
                        }
                        for r in 0..4 {
                            out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn].copy_from_slice(&c[r][..jn]);
                        }
                        ii += 4;
                    }
                    while ii < lm {
                        let mut c = [0u64; 8];
                        if k0 > 0 {
                            c[..jn].copy_from_slice(&out[ii * ln + jj..ii * ln + jj + jn]);
                        }
                        let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                        // SAFETY: runtime CPUID verified AVX-512F (+ IFMA when use_ifma).
                        unsafe {
                            if use_ifma {
                                x86_simd::microkernel_1x8_m61_avx512_ifma(a0, &b0, &b1, kc, &mut c);
                            } else {
                                x86_simd::microkernel_1x8_m61_avx512f(a0, &b0, &b1, kc, &mut c);
                            }
                        }
                        out[ii * ln + jj..ii * ln + jj + jn].copy_from_slice(&c[..jn]);
                        ii += 1;
                    }
                    k0 += kc;
                }
                jj += jn;
            }
            for v in &mut out {
                *v = finalize_lazy_m61_u64(*v);
            }
        }
        #[cfg(target_arch = "x86_64")]
        M61Kernel::Avx2 => {
            let mut b0 = vec![0u64; KC * 4];
            let mut b1 = vec![0u64; KC * 4];
            let mut jj = 0usize;
            while jj < ln {
                let jn = (ln - jj).min(4);
                let mut k0 = 0usize;
                while k0 < k {
                    let kc = (k - k0).min(KC);
                    x86_simd::pack_b4_split31(y, k, n, ytrans, k0, kc, j0 + jj, jn, &mut b0, &mut b1);
                    let mut ii = 0usize;
                    while ii + 4 <= lm {
                        let mut c = [[0u64; 4]; 4];
                        if k0 > 0 {
                            for r in 0..4 {
                                c[r][..jn].copy_from_slice(&out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn]);
                            }
                        }
                        let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                        let a1 = &x[(i0 + ii + 1) * k + k0..(i0 + ii + 1) * k + k0 + kc];
                        let a2 = &x[(i0 + ii + 2) * k + k0..(i0 + ii + 2) * k + k0 + kc];
                        let a3 = &x[(i0 + ii + 3) * k + k0..(i0 + ii + 3) * k + k0 + kc];
                        // SAFETY: runtime CPUID verified AVX2.
                        unsafe {
                            x86_simd::microkernel_4x4_m61_avx2(a0, a1, a2, a3, &b0, &b1, kc, &mut c);
                        }
                        for r in 0..4 {
                            out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn].copy_from_slice(&c[r][..jn]);
                        }
                        ii += 4;
                    }
                    while ii < lm {
                        let mut c = [0u64; 4];
                        if k0 > 0 {
                            c[..jn].copy_from_slice(&out[ii * ln + jj..ii * ln + jj + jn]);
                        }
                        let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                        // SAFETY: runtime CPUID verified AVX2.
                        unsafe {
                            x86_simd::microkernel_1x4_m61_avx2(a0, &b0, &b1, kc, &mut c);
                        }
                        out[ii * ln + jj..ii * ln + jj + jn].copy_from_slice(&c[..jn]);
                        ii += 1;
                    }
                    k0 += kc;
                }
                jj += jn;
            }
            for v in &mut out {
                *v = finalize_lazy_m61_u64(*v);
            }
        }
        #[cfg(target_arch = "aarch64")]
        M61Kernel::Aarch64Asimd => {
            let mut b0 = vec![0u32; KC * 4];
            let mut b1 = vec![0u32; KC * 4];
            let mut jj = 0usize;
            while jj < ln {
                let jn = (ln - jj).min(4);
                let mut k0 = 0usize;
                while k0 < k {
                    let kc = (k - k0).min(KC);
                    aarch64_simd::pack_b4_split31_u32(y, k, n, ytrans, k0, kc, j0 + jj, jn, &mut b0, &mut b1);
                    let mut ii = 0usize;
                    while ii + 4 <= lm {
                        let mut c = [[0u64; 4]; 4];
                        if k0 > 0 {
                            for r in 0..4 {
                                c[r][..jn].copy_from_slice(&out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn]);
                            }
                        }
                        let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                        let a1 = &x[(i0 + ii + 1) * k + k0..(i0 + ii + 1) * k + k0 + kc];
                        let a2 = &x[(i0 + ii + 2) * k + k0..(i0 + ii + 2) * k + k0 + kc];
                        let a3 = &x[(i0 + ii + 3) * k + k0..(i0 + ii + 3) * k + k0 + kc];
                        // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
                        unsafe {
                            aarch64_simd::microkernel_4x4_m61_asimd(a0, a1, a2, a3, &b0, &b1, kc, &mut c);
                        }
                        for r in 0..4 {
                            out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn].copy_from_slice(&c[r][..jn]);
                        }
                        ii += 4;
                    }
                    while ii < lm {
                        let mut c = [0u64; 4];
                        if k0 > 0 {
                            c[..jn].copy_from_slice(&out[ii * ln + jj..ii * ln + jj + jn]);
                        }
                        let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                        // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
                        unsafe {
                            aarch64_simd::microkernel_1x4_m61_asimd(a0, &b0, &b1, kc, &mut c);
                        }
                        out[ii * ln + jj..ii * ln + jj + jn].copy_from_slice(&c[..jn]);
                        ii += 1;
                    }
                    k0 += kc;
                }
                jj += jn;
            }
            for v in &mut out {
                *v = finalize_lazy_m61_u64(*v);
            }
        }
        M61Kernel::ScalarU128 => {
            let mut bp = vec![0u64; KC * 4];
            let mut jj = 0usize;
            while jj < ln {
                let jn = (ln - jj).min(4);
                let mut k0 = 0usize;
                while k0 < k {
                    let kc = (k - k0).min(KC);
                    pack_b4_u64(y, k, n, ytrans, k0, kc, j0 + jj, jn, &mut bp);
                    let mut ii = 0usize;
                    while ii + 4 <= lm {
                        let mut c = [[0u64; 4]; 4];
                        if k0 > 0 {
                            for r in 0..4 {
                                c[r][..jn].copy_from_slice(&out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn]);
                            }
                        }
                        let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                        let a1 = &x[(i0 + ii + 1) * k + k0..(i0 + ii + 1) * k + k0 + kc];
                        let a2 = &x[(i0 + ii + 2) * k + k0..(i0 + ii + 2) * k + k0 + kc];
                        let a3 = &x[(i0 + ii + 3) * k + k0..(i0 + ii + 3) * k + k0 + kc];
                        microkernel_4x4_m61_u128(a0, a1, a2, a3, &bp, kc, &mut c);
                        for r in 0..4 {
                            out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn].copy_from_slice(&c[r][..jn]);
                        }
                        ii += 4;
                    }
                    while ii < lm {
                        let mut c = [0u64; 4];
                        if k0 > 0 {
                            c[..jn].copy_from_slice(&out[ii * ln + jj..ii * ln + jj + jn]);
                        }
                        let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                        microkernel_1x4_m61_u128(a0, &bp, kc, &mut c);
                        out[ii * ln + jj..ii * ln + jj + jn].copy_from_slice(&c[..jn]);
                        ii += 1;
                    }
                    k0 += kc;
                }
                jj += jn;
            }
            for v in &mut out {
                *v = finalize_lazy_m61_u64(*v);
            }
        }
    }
    out
}

/// Evaluate one `(i0..i1) x (j0..j1)` tile of `X (m x k) * Y` modulo `P61` using 4x4 lazy-`u128`.
fn eval_tile_fp61(
    x: &[u64],
    y: &[u64],
    k: usize,
    n: usize,
    ytrans: bool,
    i0: usize,
    i1: usize,
    j0: usize,
    j1: usize,
) -> Vec<u64> {
    let lm = i1 - i0;
    let ln = j1 - j0;
    let mut out = vec![0u64; lm * ln];
    let mut bp = vec![0u64; KC * 4];
    let mut jj = 0usize;
    while jj < ln {
        let jn = (ln - jj).min(4);
        let mut k0 = 0usize;
        while k0 < k {
            let kc = (k - k0).min(KC);
            pack_b4_u64(y, k, n, ytrans, k0, kc, j0 + jj, jn, &mut bp);
            let mut ii = 0usize;
            while ii + 4 <= lm {
                let mut c = [[0u64; 4]; 4];
                if k0 > 0 {
                    for r in 0..4 {
                        c[r][..jn].copy_from_slice(&out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn]);
                    }
                }
                let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                let a1 = &x[(i0 + ii + 1) * k + k0..(i0 + ii + 1) * k + k0 + kc];
                let a2 = &x[(i0 + ii + 2) * k + k0..(i0 + ii + 2) * k + k0 + kc];
                let a3 = &x[(i0 + ii + 3) * k + k0..(i0 + ii + 3) * k + k0 + kc];
                microkernel_4x4_fp61_u128(a0, a1, a2, a3, &bp, kc, &mut c);
                for r in 0..4 {
                    out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn].copy_from_slice(&c[r][..jn]);
                }
                ii += 4;
            }
            while ii < lm {
                let mut c = [0u64; 4];
                if k0 > 0 {
                    c[..jn].copy_from_slice(&out[ii * ln + jj..ii * ln + jj + jn]);
                }
                let a0 = &x[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc];
                microkernel_1x4_fp61_u128(a0, &bp, kc, &mut c);
                out[ii * ln + jj..ii * ln + jj + jn].copy_from_slice(&c[..jn]);
                ii += 1;
            }
            k0 += kc;
        }
        jj += jn;
    }
    out
}

/// Multithreaded cache-tiled, register-blocked matrix multiply `X (m x k) * Y` modulo `M61 = 2^61 - 1`
/// (`Y` is `k x n` when `!ytrans`, or `n x k` when `ytrans`), 100% bit-exact mod `M61`.
pub fn matmul_m61(x: &[u64], y: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
    matmul_m61_with_kernel(x, y, m, k, n, ytrans, select_m61_kernel())
}

/// Portable scalar 4x4 register-blocked lazy-`u128` `M61` GEMM (used as fallback and bit-exact reference).
pub fn matmul_m61_scalar_u128(x: &[u64], y: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
    matmul_m61_with_kernel(x, y, m, k, n, ytrans, M61Kernel::ScalarU128)
}

fn matmul_m61_with_kernel(
    x: &[u64],
    y: &[u64],
    m: usize,
    k: usize,
    n: usize,
    ytrans: bool,
    kernel: M61Kernel,
) -> Vec<u64> {
    assert_eq!(x.len(), m * k);
    assert_eq!(y.len(), if ytrans { n * k } else { k * n });
    if m == 0 || n == 0 || k == 0 {
        return vec![0u64; m * n];
    }
    let nth = num_threads().max(1);
    // K-partitioned parallel path for tall-skinny / GEMV shapes (e.g. T=1 decode / Freivalds).
    if m * n <= 256 && k >= 512 && nth > 1 {
        let chunks = nth.min(k / 256).max(1);
        let step = k.div_ceil(chunks);
        let parts = par_map(chunks, |ci| {
            let (k0, k1) = (ci * step, ((ci + 1) * step).min(k));
            let mut out = vec![0u64; m * n];
            if k0 >= k1 {
                return out;
            }
            if !ytrans {
                let mut acc = vec![0u128; n];
                for i in 0..m {
                    let or = &mut out[i * n..(i + 1) * n];
                    acc.fill(0);
                    let mut t0 = k0;
                    while t0 < k1 {
                        let t1 = (t0 + K_TILE_SINGLE).min(k1);
                        for t in t0..t1 {
                            let xv = x[i * k + t] as u128;
                            let yr = &y[t * n..(t + 1) * n];
                            for j in 0..n {
                                acc[j] = acc[j].wrapping_add(xv.wrapping_mul(yr[j] as u128));
                            }
                        }
                        for j in 0..n {
                            acc[j] = m61_fold_u128_lazy(acc[j]) as u128;
                        }
                        t0 = t1;
                    }
                    for j in 0..n {
                        or[j] = m61_finalize_u128(acc[j]);
                    }
                }
            } else {
                for i in 0..m {
                    let xr = &x[i * k + k0..i * k + k1];
                    for j in 0..n {
                        let yr = &y[j * k + k0..j * k + k1];
                        out[i * n + j] = dot_m61(xr, yr);
                    }
                }
            }
            out
        });
        let mut out = vec![0u64; m * n];
        for p in parts {
            for (a, b) in out.iter_mut().zip(p) {
                *a = m61_add_wrap(*a, b);
            }
        }
        return out;
    }

    let mb = if m >= 64 { 32 } else if m >= 16 { 16 } else { m };
    let nb = if n >= 64 { 32 } else if n >= 16 { 16 } else { n };
    let mt = m.div_ceil(mb);
    let nt = n.div_ceil(nb);
    let tiles = mt * nt;

    let run_tile = |tid: usize| -> Vec<u64> {
        let (mi, ni) = (tid / nt, tid % nt);
        let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
        let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
        eval_tile_m61(x, y, k, n, ytrans, i0, i1, j0, j1, kernel)
    };

    let blocks: Vec<Vec<u64>> = if tiles > 1 && m * k * n >= 65_536 && nth > 1 {
        par_map(tiles, run_tile)
    } else {
        (0..tiles).map(run_tile).collect()
    };

    let mut out = vec![0u64; m * n];
    for (tid, blk) in blocks.into_iter().enumerate() {
        let (mi, ni) = (tid / nt, tid % nt);
        let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
        let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
        let ln = j1 - j0;
        for ii in 0..(i1 - i0) {
            out[(i0 + ii) * n + j0..(i0 + ii) * n + j1]
                .copy_from_slice(&blk[ii * ln..(ii + 1) * ln]);
        }
    }
    out
}

/// Multithreaded cache-tiled, 4x4 register-blocked lazy-`u128` matrix multiply `X (m x k) * Y`
/// modulo `P61 = 2^61 - 2^54 + 1` (`Y` is `k x n` when `!ytrans`, or `n x k` when `ytrans`).
pub fn matmul_fp61(x: &[u64], y: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
    assert_eq!(x.len(), m * k);
    assert_eq!(y.len(), if ytrans { n * k } else { k * n });
    if m == 0 || n == 0 || k == 0 {
        return vec![0u64; m * n];
    }
    let nth = num_threads().max(1);
    if m * n <= 256 && k >= 512 && nth > 1 {
        let chunks = nth.min(k / 256).max(1);
        let step = k.div_ceil(chunks);
        let parts = par_map(chunks, |ci| {
            let (k0, k1) = (ci * step, ((ci + 1) * step).min(k));
            let mut out = vec![0u64; m * n];
            if k0 >= k1 {
                return out;
            }
            if !ytrans {
                let mut acc = vec![0u128; n];
                for i in 0..m {
                    let or = &mut out[i * n..(i + 1) * n];
                    acc.fill(0);
                    let mut t0 = k0;
                    while t0 < k1 {
                        let t1 = (t0 + K_TILE_SINGLE).min(k1);
                        for t in t0..t1 {
                            let xv = x[i * k + t] as u128;
                            let yr = &y[t * n..(t + 1) * n];
                            for j in 0..n {
                                acc[j] = acc[j].wrapping_add(xv.wrapping_mul(yr[j] as u128));
                            }
                        }
                        for j in 0..n {
                            acc[j] = fp61_reduce128(acc[j]) as u128;
                        }
                        t0 = t1;
                    }
                    for j in 0..n {
                        or[j] = acc[j] as u64;
                    }
                }
            } else {
                for i in 0..m {
                    let xr = &x[i * k + k0..i * k + k1];
                    for j in 0..n {
                        let yr = &y[j * k + k0..j * k + k1];
                        out[i * n + j] = dot_fp61(xr, yr);
                    }
                }
            }
            out
        });
        let mut out = vec![0u64; m * n];
        for p in parts {
            for (a, b) in out.iter_mut().zip(p) {
                *a = fp61_add_wrap(*a, b);
            }
        }
        return out;
    }

    let mb = if m >= 64 { 32 } else if m >= 16 { 16 } else { m };
    let nb = if n >= 64 { 32 } else if n >= 16 { 16 } else { n };
    let mt = m.div_ceil(mb);
    let nt = n.div_ceil(nb);
    let tiles = mt * nt;

    let run_tile = |tid: usize| -> Vec<u64> {
        let (mi, ni) = (tid / nt, tid % nt);
        let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
        let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
        eval_tile_fp61(x, y, k, n, ytrans, i0, i1, j0, j1)
    };

    let blocks: Vec<Vec<u64>> = if tiles > 1 && m * k * n >= 65_536 && nth > 1 {
        par_map(tiles, run_tile)
    } else {
        (0..tiles).map(run_tile).collect()
    };

    let mut out = vec![0u64; m * n];
    for (tid, blk) in blocks.into_iter().enumerate() {
        let (mi, ni) = (tid / nt, tid % nt);
        let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
        let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
        let ln = j1 - j0;
        for ii in 0..(i1 - i0) {
            out[(i0 + ii) * n + j0..(i0 + ii) * n + j1]
                .copy_from_slice(&blk[ii * ln..(ii + 1) * ln]);
        }
    }
    out
}

/// GPU `X1 * A + X2 * B mod (2^61 - 1)` on an explicitly attached Vulkan device.
///
/// This is the Mersenne-plane counterpart of [`gemm2_m61`], not `gemm2_fp61`: the latter uses
/// `2^61 - 2^54 + 1`. Shape, canonicality, and Vulkan failures are returned; none silently runs
/// the CPU implementation.
#[cfg(feature = "vulkan")]
pub fn gemm2_m61_vulkan(
    dev: &dsig_vulkan::Device,
    x1: &[u64],
    a: &[u64],
    x2: &[u64],
    b: &[u64],
    m: usize,
    k: usize,
    n: usize,
    ytrans: bool,
) -> Result<Vec<u64>, dsig_vulkan::Error> {
    dev.m61_gemm_sum2_words(m, k, n, x1, a, x2, b, ytrans)
}

/// Fused 3PC replicated-share matrix multiply `X1 * A + X2 * B` modulo `M61 = 2^61 - 1`
/// (`A, B` are `k x n` when `!ytrans`, or `n x k` transposed when `ytrans`), avoiding any
/// intermediate transpose allocation and using cache-tiled 4x4/4x8 register blocking.
pub fn gemm2_m61(
    x1: &[u64],
    a: &[u64],
    x2: &[u64],
    b: &[u64],
    m: usize,
    k: usize,
    n: usize,
    ytrans: bool,
) -> Vec<u64> {
    assert_eq!(x1.len(), m * k);
    assert_eq!(x2.len(), m * k);
    let yn = if ytrans { n * k } else { k * n };
    assert_eq!(a.len(), yn);
    assert_eq!(b.len(), yn);
    if m == 0 || n == 0 || k == 0 {
        return vec![0u64; m * n];
    }

    let kernel = select_m61_kernel();
    // On SIMD x86_64/AArch64 hosts, run both halves through the SIMD microkernel into the same
    // tile buffer (single parallel sweep, zero intermediate full-matrix allocation!).
    let nth = num_threads().max(1);
    let mb = if m >= 64 { 32 } else if m >= 16 { 16 } else { m };
    let nb = if n >= 64 { 32 } else if n >= 16 { 16 } else { n };
    let mt = m.div_ceil(mb);
    let nt = n.div_ceil(nb);
    let tiles = mt * nt;

    let run_tile = |tid: usize| -> Vec<u64> {
        let (mi, ni) = (tid / nt, tid % nt);
        let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
        let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
        let lm = i1 - i0;
        let ln = j1 - j0;
        if kernel == M61Kernel::ScalarU128 {
            let mut out = vec![0u64; lm * ln];
            let mut ap = vec![0u64; KC * 4];
            let mut bp = vec![0u64; KC * 4];
            let mut jj = 0usize;
            while jj < ln {
                let jn = (ln - jj).min(4);
                let mut k0 = 0usize;
                while k0 < k {
                    let kc = (k - k0).min(KC);
                    pack_b4_u64(a, k, n, ytrans, k0, kc, j0 + jj, jn, &mut ap);
                    pack_b4_u64(b, k, n, ytrans, k0, kc, j0 + jj, jn, &mut bp);
                    let mut ii = 0usize;
                    while ii + 4 <= lm {
                        let mut c = [[0u64; 4]; 4];
                        if k0 > 0 {
                            for r in 0..4 {
                                c[r][..jn].copy_from_slice(&out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn]);
                            }
                        }
                        microkernel_4x4_gemm2_m61_u128(
                            &x1[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc],
                            &x1[(i0 + ii + 1) * k + k0..(i0 + ii + 1) * k + k0 + kc],
                            &x1[(i0 + ii + 2) * k + k0..(i0 + ii + 2) * k + k0 + kc],
                            &x1[(i0 + ii + 3) * k + k0..(i0 + ii + 3) * k + k0 + kc],
                            &x2[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc],
                            &x2[(i0 + ii + 1) * k + k0..(i0 + ii + 1) * k + k0 + kc],
                            &x2[(i0 + ii + 2) * k + k0..(i0 + ii + 2) * k + k0 + kc],
                            &x2[(i0 + ii + 3) * k + k0..(i0 + ii + 3) * k + k0 + kc],
                            &ap,
                            &bp,
                            kc,
                            &mut c,
                        );
                        for r in 0..4 {
                            out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn].copy_from_slice(&c[r][..jn]);
                        }
                        ii += 4;
                    }
                    while ii < lm {
                        let mut c = [0u64; 4];
                        if k0 > 0 {
                            c[..jn].copy_from_slice(&out[ii * ln + jj..ii * ln + jj + jn]);
                        }
                        microkernel_1x4_gemm2_m61_u128(
                            &x1[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc],
                            &x2[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc],
                            &ap,
                            &bp,
                            kc,
                            &mut c,
                        );
                        out[ii * ln + jj..ii * ln + jj + jn].copy_from_slice(&c[..jn]);
                        ii += 1;
                    }
                    k0 += kc;
                }
                jj += jn;
            }
            for v in &mut out {
                *v = finalize_lazy_m61_u64(*v);
            }
            out
        } else {
            let mut t1 = eval_tile_m61(x1, a, k, n, ytrans, i0, i1, j0, j1, kernel);
            let t2 = eval_tile_m61(x2, b, k, n, ytrans, i0, i1, j0, j1, kernel);
            for (u, v) in t1.iter_mut().zip(t2) {
                *u = m61_add_wrap(*u, v);
            }
            t1
        }
    };

    let blocks: Vec<Vec<u64>> = if tiles > 1 && m * k * n >= 32_768 && nth > 1 {
        par_map(tiles, run_tile)
    } else {
        (0..tiles).map(run_tile).collect()
    };

    let mut out = vec![0u64; m * n];
    for (tid, blk) in blocks.into_iter().enumerate() {
        let (mi, ni) = (tid / nt, tid % nt);
        let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
        let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
        let ln = j1 - j0;
        for ii in 0..(i1 - i0) {
            out[(i0 + ii) * n + j0..(i0 + ii) * n + j1]
                .copy_from_slice(&blk[ii * ln..(ii + 1) * ln]);
        }
    }
    out
}

/// Fused 3PC replicated-share matrix multiply `X1 * A + X2 * B` modulo `P61 = 2^61 - 2^54 + 1`
/// (`A, B` are `k x n` when `!ytrans`, or `n x k` transposed when `ytrans`), cache-tiled 4x4 lazy-`u128`.
pub fn gemm2_fp61(
    x1: &[u64],
    a: &[u64],
    x2: &[u64],
    b: &[u64],
    m: usize,
    k: usize,
    n: usize,
    ytrans: bool,
) -> Vec<u64> {
    assert_eq!(x1.len(), m * k);
    assert_eq!(x2.len(), m * k);
    let yn = if ytrans { n * k } else { k * n };
    assert_eq!(a.len(), yn);
    assert_eq!(b.len(), yn);
    if m == 0 || n == 0 || k == 0 {
        return vec![0u64; m * n];
    }
    let nth = num_threads().max(1);
    let mb = if m >= 64 { 32 } else if m >= 16 { 16 } else { m };
    let nb = if n >= 64 { 32 } else if n >= 16 { 16 } else { n };
    let mt = m.div_ceil(mb);
    let nt = n.div_ceil(nb);
    let tiles = mt * nt;

    let run_tile = |tid: usize| -> Vec<u64> {
        let (mi, ni) = (tid / nt, tid % nt);
        let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
        let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
        let lm = i1 - i0;
        let ln = j1 - j0;
        let mut out = vec![0u64; lm * ln];
        let mut ap = vec![0u64; KC * 4];
        let mut bp = vec![0u64; KC * 4];
        let mut jj = 0usize;
        while jj < ln {
            let jn = (ln - jj).min(4);
            let mut k0 = 0usize;
            while k0 < k {
                let kc = (k - k0).min(KC);
                pack_b4_u64(a, k, n, ytrans, k0, kc, j0 + jj, jn, &mut ap);
                pack_b4_u64(b, k, n, ytrans, k0, kc, j0 + jj, jn, &mut bp);
                let mut ii = 0usize;
                while ii + 4 <= lm {
                    let mut c = [[0u64; 4]; 4];
                    if k0 > 0 {
                        for r in 0..4 {
                            c[r][..jn].copy_from_slice(&out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn]);
                        }
                    }
                    microkernel_4x4_gemm2_fp61_u128(
                        &x1[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc],
                        &x1[(i0 + ii + 1) * k + k0..(i0 + ii + 1) * k + k0 + kc],
                        &x1[(i0 + ii + 2) * k + k0..(i0 + ii + 2) * k + k0 + kc],
                        &x1[(i0 + ii + 3) * k + k0..(i0 + ii + 3) * k + k0 + kc],
                        &x2[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc],
                        &x2[(i0 + ii + 1) * k + k0..(i0 + ii + 1) * k + k0 + kc],
                        &x2[(i0 + ii + 2) * k + k0..(i0 + ii + 2) * k + k0 + kc],
                        &x2[(i0 + ii + 3) * k + k0..(i0 + ii + 3) * k + k0 + kc],
                        &ap,
                        &bp,
                        kc,
                        &mut c,
                    );
                    for r in 0..4 {
                        out[(ii + r) * ln + jj..(ii + r) * ln + jj + jn].copy_from_slice(&c[r][..jn]);
                    }
                    ii += 4;
                }
                while ii < lm {
                    let mut c = [0u64; 4];
                    if k0 > 0 {
                        c[..jn].copy_from_slice(&out[ii * ln + jj..ii * ln + jj + jn]);
                    }
                    microkernel_1x4_gemm2_fp61_u128(
                        &x1[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc],
                        &x2[(i0 + ii) * k + k0..(i0 + ii) * k + k0 + kc],
                        &ap,
                        &bp,
                        kc,
                        &mut c,
                    );
                    out[ii * ln + jj..ii * ln + jj + jn].copy_from_slice(&c[..jn]);
                    ii += 1;
                }
                k0 += kc;
            }
            jj += jn;
        }
        out
    };

    let blocks: Vec<Vec<u64>> = if tiles > 1 && m * k * n >= 32_768 && nth > 1 {
        par_map(tiles, run_tile)
    } else {
        (0..tiles).map(run_tile).collect()
    };

    let mut out = vec![0u64; m * n];
    for (tid, blk) in blocks.into_iter().enumerate() {
        let (mi, ni) = (tid / nt, tid % nt);
        let (i0, i1) = (mi * mb, ((mi + 1) * mb).min(m));
        let (j0, j1) = (ni * nb, ((ni + 1) * nb).min(n));
        let ln = j1 - j0;
        for ii in 0..(i1 - i0) {
            out[(i0 + ii) * n + j0..(i0 + ii) * n + j1]
                .copy_from_slice(&blk[ii * ln..(ii + 1) * ln]);
        }
    }
    out
}

/// Fused two-plane RNS replicated-share matrix multiply `X1 * A + X2 * B` over `Zm = Fp61 x Fm61`.
pub fn gemm2_zm(
    x1: &[(u64, u64)],
    a: &[(u64, u64)],
    x2: &[(u64, u64)],
    b: &[(u64, u64)],
    m: usize,
    k: usize,
    n: usize,
    ytrans: bool,
) -> Vec<(u64, u64)> {
    let (x1p, x1q): (Vec<u64>, Vec<u64>) = x1.iter().copied().unzip();
    let (x2p, x2q): (Vec<u64>, Vec<u64>) = x2.iter().copied().unzip();
    let (ap, aq): (Vec<u64>, Vec<u64>) = a.iter().copied().unzip();
    let (bp, bq): (Vec<u64>, Vec<u64>) = b.iter().copied().unzip();
    let rp = gemm2_fp61(&x1p, &ap, &x2p, &bp, m, k, n, ytrans);
    let rq = gemm2_m61(&x1q, &aq, &x2q, &bq, m, k, n, ytrans);
    rp.into_iter().zip(rq).collect()
}

/// Bilinear form `s^T * M * r` modulo `P61` using lazy-`u128` accumulation (zero per-multiply reductions).
#[inline]
pub fn bilin_fp61(s: &[u64], m: &[u64], r: &[u64], t: usize, n: usize) -> u64 {
    assert_eq!(s.len(), t);
    assert_eq!(m.len(), t * n);
    assert_eq!(r.len(), n);
    let mut acc = 0u128;
    let mut i0 = 0usize;
    while i0 < t {
        let i1 = (i0 + K_TILE_SINGLE).min(t);
        for i in i0..i1 {
            let row = dot_fp61(&m[i * n..(i + 1) * n], r);
            acc = acc.wrapping_add((s[i] as u128).wrapping_mul(row as u128));
        }
        acc = fp61_reduce128(acc) as u128;
        i0 = i1;
    }
    acc as u64
}

/// Reference naive per-multiply-reduce `M61` GEMM for bit-exactness verification and speedup baselines.
#[cfg(test)]
pub fn matmul_m61_naive_ref(x: &[u64], y: &[u64], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<u64> {
    use dark_nonlin::rns_trunc::{m61_add, m61_mul};
    let mut out = vec![0u64; m * n];
    for i in 0..m {
        for j in 0..n {
            let mut acc = 0u64;
            for t in 0..k {
                let yv = if ytrans { y[j * k + t] } else { y[t * n + j] };
                acc = m61_add(acc, m61_mul(x[i * k + t], yv));
            }
            out[i * n + j] = acc;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net::Stream;
    use dark_nonlin::field61::{fp61_add, fp61_mul};
    use dark_nonlin::rns_trunc::{m61_add, m61_mul};

    fn rand_m61(st: &mut Stream, len: usize) -> Vec<u64> {
        (0..len).map(|_| m61_finalize_u128(st.u128())).collect()
    }

    #[test]
    fn m61_fold_u128_exact_on_extremes_and_random() {
        let mut st = Stream::new(&[0x31; 32], "gemm_m61/fold", 0);
        let edges = [
            0u128,
            1,
            M61 as u128 - 1,
            M61 as u128,
            M61 as u128 + 1,
            2 * M61 as u128,
            (M61 as u128 - 1) * (M61 as u128 - 1),
            64u128 * (M61 as u128 - 1) * (M61 as u128 - 1),
            64u128 * (M61 as u128) * (M61 as u128) + (1u128 << 61),
            u128::MAX - 1,
            u128::MAX,
        ];
        for &z in &edges {
            let got = m61_finalize_u128(z);
            assert!(got < M61);
            assert_eq!(got as u128, z % M61 as u128, "edge z={z}");
        }
        for _ in 0..10_000 {
            let z = st.u128();
            let got = m61_finalize_u128(z);
            assert!(got < M61);
            assert_eq!(got as u128, z % M61 as u128);
        }
    }

    #[test]
    fn matmul_m61_simd_and_u128_bit_exact_vs_naive_including_max_elements() {
        let mut st = Stream::new(&[0xA5; 32], "gemm_m61/parity", 0);
        for &(m, k, n, ytrans) in &[
            (1, 1, 1, false),
            (1, 65, 7, false),
            (1, 65, 7, true),
            (3, 129, 5, false),
            (3, 129, 5, true),
            (4, 256, 8, false),
            (4, 256, 8, true),
            (7, 300, 17, false),
            (7, 300, 17, true),
            (35, 270, 41, false),
            (35, 270, 41, true),
            (1, 700, 19, false),
            (1, 700, 19, true),
        ] {
            let x = rand_m61(&mut st, m * k);
            let y = rand_m61(&mut st, if ytrans { n * k } else { k * n });
            let want = matmul_m61_naive_ref(&x, &y, m, k, n, ytrans);
            let got_simd = matmul_m61(&x, &y, m, k, n, ytrans);
            let got_u128 = matmul_m61_scalar_u128(&x, &y, m, k, n, ytrans);
            assert_eq!(got_simd, want, "SIMD M61 mismatch ({m}x{k}x{n}, ytrans={ytrans})");
            assert_eq!(got_u128, want, "u128 M61 mismatch ({m}x{k}x{n}, ytrans={ytrans})");
        }

        // Worst-case maximal field elements (M61 - 1) across > KC=256 K-steps!
        let (m, k, n) = (9, 520, 13);
        let x_max = vec![M61 - 1; m * k];
        let y_max = vec![M61 - 1; k * n];
        let want_val = (k as u64) % M61; // (-1)*(-1) = 1 summed k times
        let got_simd = matmul_m61(&x_max, &y_max, m, k, n, false);
        let got_u128 = matmul_m61_scalar_u128(&x_max, &y_max, m, k, n, false);
        assert!(got_simd.iter().all(|&v| v == want_val));
        assert!(got_u128.iter().all(|&v| v == want_val));
    }

    #[test]
    fn gemm2_m61_and_fp61_bit_exact_both_layouts() {
        let mut st = Stream::new(&[0x7C; 32], "gemm_m61/gemm2", 0);
        for &(m, k, n, ytrans) in &[
            (5, 130, 9, false),
            (5, 130, 9, true),
            (19, 270, 23, false),
            (19, 270, 23, true),
        ] {
            let yn = if ytrans { n * k } else { k * n };
            let (x1, x2, a, b) = (
                rand_m61(&mut st, m * k),
                rand_m61(&mut st, m * k),
                rand_m61(&mut st, yn),
                rand_m61(&mut st, yn),
            );
            let got_m = gemm2_m61(&x1, &a, &x2, &b, m, k, n, ytrans);
            for i in 0..m {
                for j in 0..n {
                    let mut acc = 0u64;
                    for t in 0..k {
                        let (av, bv) = if ytrans {
                            (a[j * k + t], b[j * k + t])
                        } else {
                            (a[t * n + j], b[t * n + j])
                        };
                        acc = m61_add(acc, m61_add(m61_mul(x1[i * k + t], av), m61_mul(x2[i * k + t], bv)));
                    }
                    assert_eq!(got_m[i * n + j], acc, "gemm2_m61 ({m}x{k}x{n}, ytrans={ytrans}) at ({i},{j})");
                }
            }

            let (fx1, fx2, fa, fb) = (st.fps(m * k), st.fps(m * k), st.fps(yn), st.fps(yn));
            let got_p = gemm2_fp61(&fx1, &fa, &fx2, &fb, m, k, n, ytrans);
            for i in 0..m {
                for j in 0..n {
                    let mut acc = 0u64;
                    for t in 0..k {
                        let (av, bv) = if ytrans {
                            (fa[j * k + t], fb[j * k + t])
                        } else {
                            (fa[t * n + j], fb[t * n + j])
                        };
                        acc = fp61_add(acc, fp61_add(fp61_mul(fx1[i * k + t], av), fp61_mul(fx2[i * k + t], bv)));
                    }
                    assert_eq!(got_p[i * n + j], acc, "gemm2_fp61 ({m}x{k}x{n}, ytrans={ytrans}) at ({i},{j})");
                }
            }
        }
    }

    #[test]
    fn vec_mat_mat_vec_dot_and_bilin_exact() {
        let mut st = Stream::new(&[0x5E; 32], "gemm_m61/vec", 0);
        let (t, k) = (73, 137);
        let s_m = rand_m61(&mut st, t);
        let m_m = rand_m61(&mut st, t * k);
        let r_m = rand_m61(&mut st, k);
        let vm = vec_mat_m61(&s_m, &m_m, t, k);
        for c in 0..k {
            let want = (0..t).fold(0u64, |acc, i| m61_add(acc, m61_mul(s_m[i], m_m[i * k + c])));
            assert_eq!(vm[c], want);
        }
        let mv = mat_vec_m61(&m_m, &r_m, t, k);
        for i in 0..t {
            let want = (0..k).fold(0u64, |acc, c| m61_add(acc, m61_mul(m_m[i * k + c], r_m[c])));
            assert_eq!(mv[i], want);
        }
        assert_eq!(dot_m61(&s_m, &mv), dot_m61(&vm, &r_m));

        let s_p = st.fps(t);
        let m_p = st.fps(t * k);
        let r_p = st.fps(k);
        let vp = vec_mat_fp61(&s_p, &m_p, t, k);
        let mp = mat_vec_fp61(&m_p, &r_p, t, k);
        assert_eq!(dot_fp61(&s_p, &mp), dot_fp61(&vp, &r_p));
        assert_eq!(bilin_fp61(&s_p, &m_p, &r_p, t, k), dot_fp61(&s_p, &mp));
    }

    #[test]
    #[ignore = "throughput benchmark comparing naive vs lazy-u128 vs SIMD M61 GEMM"]
    fn bench_m61_gemm_speedup() {
        let mut st = Stream::new(&[0xB1; 32], "gemm_m61/bench", 0);
        for &(m, k, n) in &[(128usize, 256usize, 128usize), (256, 256, 256)] {
            let x = rand_m61(&mut st, m * k);
            let y = rand_m61(&mut st, k * n);
            let t0 = std::time::Instant::now();
            let r_naive = std::hint::black_box(matmul_m61_naive_ref(&x, &y, m, k, n, false));
            let ms_naive = t0.elapsed().as_secs_f64() * 1e3;

            // Single-thread comparison first (fair apples-to-apples kernel speedup!)
            crate::par::set_num_threads(1);
            let ms_u128_1t = (0..5)
                .map(|_| {
                    let t = std::time::Instant::now();
                    let r = std::hint::black_box(matmul_m61_scalar_u128(&x, &y, m, k, n, false));
                    assert_eq!(r[0], r_naive[0]);
                    t.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min);
            let ms_simd_1t = (0..5)
                .map(|_| {
                    let t = std::time::Instant::now();
                    let r = std::hint::black_box(matmul_m61(&x, &y, m, k, n, false));
                    assert_eq!(r[0], r_naive[0]);
                    t.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min);

            // Full multi-core comparison
            crate::par::set_num_threads(0);
            let ms_simd_mt = (0..5)
                .map(|_| {
                    let t = std::time::Instant::now();
                    let r = std::hint::black_box(matmul_m61(&x, &y, m, k, n, false));
                    assert_eq!(r[0], r_naive[0]);
                    t.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min);
            let ms_u128_mt = (0..5)
                .map(|_| {
                    let t = std::time::Instant::now();
                    let r = std::hint::black_box(matmul_m61_scalar_u128(&x, &y, m, k, n, false));
                    assert_eq!(r[0], r_naive[0]);
                    t.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min);

            eprintln!(
                "M61 GEMM {m}x{k}x{n}: naive_1t={ms_naive:.2}ms | u128_1t={ms_u128_1t:.2}ms ({:.2}x) | simd_1t={ms_simd_1t:.2}ms ({:.2}x) | u128_mt={ms_u128_mt:.2}ms ({:.2}x) | simd_mt={ms_simd_mt:.2}ms ({:.2}x)",
                ms_naive / ms_u128_1t,
                ms_naive / ms_simd_1t,
                ms_naive / ms_u128_mt,
                ms_naive / ms_simd_mt,
            );
        }
    }
}

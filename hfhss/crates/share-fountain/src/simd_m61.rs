// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Runtime-dispatched AVX2 (`x86_64`) / NEON (`aarch64`) / portable scalar vector kernels
//! for Mersenne-61 (`M61 = 2^61 - 1`) and 58-bit Proth `Q_STREAM` (`2^58 - 9 * 2^28 + 1`).
//!
//! All modular arithmetic uses explicit wrapping operations (safe under `overflow-checks = true`)
//! and guarantees bit-exact canonical parity with the scalar field primitives in [`crate::packed_pss`].

use crate::packed_pss::{m61_add, m61_mul, m61_neg, m61_reduce128, m61_sub, M61, Q_STREAM};
use crate::stream_bridge::{add_qstream, mul_qstream, sub_qstream};

const M30: u64 = (1u64 << 30) - 1;
const M31_MASK: u64 = (1u64 << 31) - 1;
const M60: u64 = (1u64 << 60) - 1;
const M29: u64 = (1u64 << 29) - 1;
const M58: u64 = (1u64 << 58) - 1;
const TWO_Q: u64 = 2 * Q_STREAM;
const _: () = assert!(Q_STREAM == (1u64 << 58) - 9 * (1u64 << 28) + 1);

// =========================================================================================================
// Scalar reference / fallback helpers
// =========================================================================================================

#[inline]
pub fn m61_dot_scalar(a: &[u64], b: &[u64]) -> u64 {
    debug_assert_eq!(a.len(), b.len());
    let mut res = 0u64;
    for (ca, cb) in a.chunks(32).zip(b.chunks(32)) {
        let mut acc = 0u128;
        for (&x, &y) in ca.iter().zip(cb) {
            acc = acc.wrapping_add((x as u128).wrapping_mul(y as u128));
        }
        res = m61_add(res, m61_reduce128(acc));
    }
    res
}

#[inline]
pub fn qstream_dot_scalar(a: &[u64], b: &[u64]) -> u64 {
    debug_assert_eq!(a.len(), b.len());
    // 58-bit * 58-bit < 2^116: up to 4096 terms fit in u128 without overflow (4096 * 2^116 = 2^128).
    // Use 1024-term chunks + division-free Proth-58 fold via `dark_pouw::stream_reinspire::reduce_u128_q`.
    let mut res = 0u64;
    for (ca, cb) in a.chunks(1024).zip(b.chunks(1024)) {
        let mut acc = 0u128;
        for (&x, &y) in ca.iter().zip(cb) {
            acc = acc.wrapping_add((x as u128).wrapping_mul(y as u128));
        }
        res = add_qstream(res, reduce_u128_qstream(acc));
    }
    res
}

/// Exact division-free reduction `v mod Q_STREAM` for any `v: u128`.
#[inline(always)]
pub fn reduce_u128_qstream(v: u128) -> u64 {
    const FOLD: u64 = (1u64 << 58) - Q_STREAM;
    let x0 = (v as u64) & M58;
    let x1 = ((v >> 58) as u64) & M58;
    let x2 = (v >> 116) as u64; // < 2^12
    let f = FOLD as u128;
    let y = (x2 as u128)
        .wrapping_mul(f)
        .wrapping_mul(f)
        .wrapping_add((x1 as u128).wrapping_mul(f))
        .wrapping_add(x0 as u128);
    // y < 2^12 * 2^64 + 2^58 * 2^32 + 2^58 < 2^91 -> fold once more from bit 58
    let y1 = (y >> 58) as u64; // < 2^33
    let y0 = (y as u64) & M58;
    let z = (y1 as u128).wrapping_mul(f).wrapping_add(y0 as u128); // < 2^65
    let z1 = (z >> 58) as u64; // < 128
    let z0 = (z as u64) & M58;
    let t = z1.wrapping_mul(FOLD).wrapping_add(z0);
    let t = (t >> 58).wrapping_mul(FOLD).wrapping_add(t & M58);
    if t >= Q_STREAM { t.wrapping_sub(Q_STREAM) } else { t }
}

// =========================================================================================================
// AVX2 (x86_64) 4-wide M61 and Q_STREAM kernels
// =========================================================================================================

#[cfg(target_arch = "x86_64")]
mod avx2 {
    use super::{
        add_qstream, m61_add, m61_mul, m61_sub, mul_qstream, reduce_u128_qstream, sub_qstream, M29, M30, M31_MASK, M58,
        M60, M61, Q_STREAM, TWO_Q,
    };
    use core::arch::x86_64::*;

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn red_m61_x4(x: __m256i, p: __m256i, zero: __m256i) -> __m256i {
        let d = _mm256_sub_epi64(x, p);
        let neg = _mm256_cmpgt_epi64(zero, d);
        _mm256_add_epi64(d, _mm256_and_si256(neg, p))
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn m61_add_x4(a: __m256i, b: __m256i, p: __m256i, zero: __m256i) -> __m256i {
        red_m61_x4(_mm256_add_epi64(a, b), p, zero)
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn m61_sub_x4(a: __m256i, b: __m256i, p: __m256i, zero: __m256i) -> __m256i {
        let d = _mm256_sub_epi64(a, b);
        let neg = _mm256_cmpgt_epi64(zero, d);
        _mm256_add_epi64(d, _mm256_and_si256(neg, p))
    }

    /// Exact canonical `(a * b) mod M61` using 4 `vpmuludq` with `32b / 29b` split (`2^61 == 1, 2^64 == 8`):
    /// `vpmuludq` ignores the high 32 bits natively, eliminating BOTH input `vpand` masks!
    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn m61_mul_pre_x4(
        a: __m256i,
        b: __m256i,
        b1: __m256i,
        m29: __m256i,
        p: __m256i,
        zero: __m256i,
    ) -> __m256i {
        let a1 = _mm256_srli_epi64::<32>(a);
        let p00 = _mm256_mul_epu32(a, b);
        let pmid = _mm256_add_epi64(_mm256_mul_epu32(a, b1), _mm256_mul_epu32(a1, b));
        let p11 = _mm256_mul_epu32(a1, b1);

        let t0 = _mm256_add_epi64(_mm256_and_si256(p00, p), _mm256_srli_epi64::<61>(p00));
        let tm = _mm256_add_epi64(
            _mm256_slli_epi64::<32>(_mm256_and_si256(pmid, m29)),
            _mm256_srli_epi64::<29>(pmid),
        );
        let t1 = _mm256_slli_epi64::<3>(p11);
        let sum = _mm256_add_epi64(_mm256_add_epi64(t0, tm), t1);
        let fold = _mm256_add_epi64(_mm256_and_si256(sum, p), _mm256_srli_epi64::<61>(sum));
        red_m61_x4(fold, p, zero)
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn m61_mul_x4(
        a: __m256i,
        b: __m256i,
        m29: __m256i,
        p: __m256i,
        zero: __m256i,
    ) -> __m256i {
        let b1 = _mm256_srli_epi64::<32>(b);
        m61_mul_pre_x4(a, b, b1, m29, p, zero)
    }

    /// Exact canonical `a^2 mod M61` using 3 `vpmuludq` with `32b / 29b` split (zero input masks).
    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn m61_sq_x4(a: __m256i, m29: __m256i, p: __m256i, zero: __m256i) -> __m256i {
        let a1 = _mm256_srli_epi64::<32>(a);
        let p00 = _mm256_mul_epu32(a, a);
        let pmid = _mm256_slli_epi64::<1>(_mm256_mul_epu32(a, a1));
        let p11 = _mm256_mul_epu32(a1, a1);

        let t0 = _mm256_add_epi64(_mm256_and_si256(p00, p), _mm256_srli_epi64::<61>(p00));
        let tm = _mm256_add_epi64(
            _mm256_slli_epi64::<32>(_mm256_and_si256(pmid, m29)),
            _mm256_srli_epi64::<29>(pmid),
        );
        let t1 = _mm256_slli_epi64::<3>(p11);
        let sum = _mm256_add_epi64(_mm256_add_epi64(t0, tm), t1);
        let fold = _mm256_add_epi64(_mm256_and_si256(sum, p), _mm256_srli_epi64::<61>(sum));
        red_m61_x4(fold, p, zero)
    }

    /// Fold lazy 4-term accumulated `(acc00 < 2^64, accmid < 2^64, acc11 < 2^62)` mod `M61`.
    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn fold_lazy_m61_x4(
        acc00: __m256i,
        accmid: __m256i,
        acc11: __m256i,
        m30: __m256i,
        m60: __m256i,
        p: __m256i,
        zero: __m256i,
    ) -> __m256i {
        let t0 = _mm256_add_epi64(_mm256_and_si256(acc00, p), _mm256_srli_epi64::<61>(acc00));
        let tm = _mm256_add_epi64(
            _mm256_slli_epi64::<31>(_mm256_and_si256(accmid, m30)),
            _mm256_srli_epi64::<30>(accmid),
        );
        let t1 = _mm256_add_epi64(
            _mm256_slli_epi64::<1>(_mm256_and_si256(acc11, m60)),
            _mm256_srli_epi64::<60>(acc11),
        );
        let sum = _mm256_add_epi64(_mm256_add_epi64(t0, tm), t1);
        let fold = _mm256_add_epi64(_mm256_and_si256(sum, p), _mm256_srli_epi64::<61>(sum));
        red_m61_x4(fold, p, zero)
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn hsum_m61_x4(v: __m256i) -> u64 {
        let mut tmp = [0u64; 4];
        _mm256_storeu_si256(tmp.as_mut_ptr() as *mut __m256i, v);
        m61_add(m61_add(tmp[0], tmp[1]), m61_add(tmp[2], tmp[3]))
    }

    // ---- Elementwise M61 ----

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_add_slice_avx2(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vb = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, m61_add_x4(va, vb, p, zero));
            i += 4;
        }
        while i < n {
            out[i] = m61_add(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_add_assign_avx2(dst: &mut [u64], src: &[u64]) {
        let n = dst.len();
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vd = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let vs = _mm256_loadu_si256(sp.add(i) as *const __m256i);
            _mm256_storeu_si256(dp.add(i) as *mut __m256i, m61_add_x4(vd, vs, p, zero));
            i += 4;
        }
        while i < n {
            dst[i] = m61_add(dst[i], src[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_sub_slice_avx2(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vb = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, m61_sub_x4(va, vb, p, zero));
            i += 4;
        }
        while i < n {
            out[i] = m61_sub(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_sub_assign_avx2(dst: &mut [u64], src: &[u64]) {
        let n = dst.len();
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vd = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let vs = _mm256_loadu_si256(sp.add(i) as *const __m256i);
            _mm256_storeu_si256(dp.add(i) as *mut __m256i, m61_sub_x4(vd, vs, p, zero));
            i += 4;
        }
        while i < n {
            dst[i] = m61_sub(dst[i], src[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_add_const_inplace_avx2(a: &mut [u64], c: u64) {
        let n = a.len();
        let p = _mm256_set1_epi64x(M61 as i64);
        let vc = _mm256_set1_epi64x(c as i64);
        let zero = _mm256_setzero_si256();
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            _mm256_storeu_si256(ptr.add(i) as *mut __m256i, m61_add_x4(va, vc, p, zero));
            i += 4;
        }
        while i < n {
            a[i] = m61_add(a[i], c);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_add_const_slice_avx2(a: &[u64], c: u64, out: &mut [u64]) {
        let n = out.len();
        let p = _mm256_set1_epi64x(M61 as i64);
        let vc = _mm256_set1_epi64x(c as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, m61_add_x4(va, vc, p, zero));
            i += 4;
        }
        while i < n {
            out[i] = m61_add(a[i], c);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_sub_from_const_slice_avx2(c: u64, a: &[u64], out: &mut [u64]) {
        let n = out.len();
        let p = _mm256_set1_epi64x(M61 as i64);
        let vc = _mm256_set1_epi64x(c as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, m61_sub_x4(vc, va, p, zero));
            i += 4;
        }
        while i < n {
            out[i] = m61_sub(c, a[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_mul_slice_avx2(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vb = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i) as *mut __m256i,
                m61_mul_x4(va, vb, m29, p, zero),
            );
            i += 4;
        }
        while i < n {
            out[i] = m61_mul(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_mul_inplace_avx2(dst: &mut [u64], src: &[u64]) {
        let n = dst.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vd = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let vs = _mm256_loadu_si256(sp.add(i) as *const __m256i);
            _mm256_storeu_si256(dp.add(i) as *mut __m256i, m61_mul_x4(vd, vs, m29, p, zero));
            i += 4;
        }
        while i < n {
            dst[i] = m61_mul(dst[i], src[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_mul_sub_const_inplace_avx2(acc: &mut [u64], xs: &[u64], c: u64) {
        let n = acc.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let vc = _mm256_set1_epi64x(c as i64);
        let zero = _mm256_setzero_si256();
        let ap = acc.as_mut_ptr();
        let xp = xs.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(ap.add(i) as *const __m256i);
            let vx = _mm256_loadu_si256(xp.add(i) as *const __m256i);
            let diff = m61_sub_x4(vx, vc, p, zero);
            _mm256_storeu_si256(ap.add(i) as *mut __m256i, m61_mul_x4(va, diff, m29, p, zero));
            i += 4;
        }
        while i < n {
            acc[i] = m61_mul(acc[i], m61_sub(xs[i], c));
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_mul_scalar_slice_avx2(a: &[u64], s: u64, out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let vs = _mm256_set1_epi64x(s as i64);
        let s1 = _mm256_set1_epi64x((s >> 32) as i64);
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i) as *mut __m256i,
                m61_mul_pre_x4(va, vs, s1, m29, p, zero),
            );
            i += 4;
        }
        while i < n {
            out[i] = m61_mul(a[i], s);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_mul_scalar_inplace_avx2(a: &mut [u64], s: u64) {
        let n = a.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let vs = _mm256_set1_epi64x(s as i64);
        let s1 = _mm256_set1_epi64x((s >> 32) as i64);
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            _mm256_storeu_si256(ptr.add(i) as *mut __m256i, m61_mul_pre_x4(va, vs, s1, m29, p, zero));
            i += 4;
        }
        while i < n {
            a[i] = m61_mul(a[i], s);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_add_mul_scalar_assign_avx2(dst: &mut [u64], src: &[u64], s: u64) {
        let n = dst.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let vs_sc = _mm256_set1_epi64x(s as i64);
        let s1 = _mm256_set1_epi64x((s >> 32) as i64);
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vd = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let vs = _mm256_loadu_si256(sp.add(i) as *const __m256i);
            let prod = m61_mul_pre_x4(vs, vs_sc, s1, m29, p, zero);
            _mm256_storeu_si256(dp.add(i) as *mut __m256i, m61_add_x4(vd, prod, p, zero));
            i += 4;
        }
        while i < n {
            dst[i] = m61_add(dst[i], m61_mul(src[i], s));
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_sub_mul_scalar_assign_avx2(dst: &mut [u64], src: &[u64], s: u64) {
        let n = dst.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let vs_sc = _mm256_set1_epi64x(s as i64);
        let s1 = _mm256_set1_epi64x((s >> 32) as i64);
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vd = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let vs = _mm256_loadu_si256(sp.add(i) as *const __m256i);
            let prod = m61_mul_pre_x4(vs, vs_sc, s1, m29, p, zero);
            _mm256_storeu_si256(dp.add(i) as *mut __m256i, m61_sub_x4(vd, prod, p, zero));
            i += 4;
        }
        while i < n {
            dst[i] = m61_sub(dst[i], m61_mul(src[i], s));
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_fma_assign_avx2(dst: &mut [u64], a: &[u64], b: &[u64]) {
        let n = dst.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let dp = dst.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vd = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vb = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            let prod = m61_mul_x4(va, vb, m29, p, zero);
            _mm256_storeu_si256(dp.add(i) as *mut __m256i, m61_add_x4(vd, prod, p, zero));
            i += 4;
        }
        while i < n {
            dst[i] = m61_add(dst[i], m61_mul(a[i], b[i]));
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_sq_acc_assign_avx2(dst: &mut [u64], a: &[u64]) {
        let n = dst.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let dp = dst.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vd = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let sq = m61_sq_x4(va, m29, p, zero);
            _mm256_storeu_si256(dp.add(i) as *mut __m256i, m61_add_x4(vd, sq, p, zero));
            i += 4;
        }
        while i < n {
            dst[i] = m61_add(dst[i], m61_mul(a[i], a[i]));
            i += 1;
        }
    }

    // ---- Lazy-chunk M61 Dot, Matvec, Multi-dot, Horner, Pow, FWHT ----

    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_dot_avx2(a: &[u64], b: &[u64]) -> u64 {
        let n = a.len();
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m31 = _mm256_set1_epi64x(M31_MASK as i64);
        let m60 = _mm256_set1_epi64x(M60 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let mut total = zero;
        let ap = a.as_ptr();
        let bp = b.as_ptr();
        let mut i = 0usize;
        // 16 elements = 4 vectors per lazy reduction (guaranteed < 2^64).
        while i + 16 <= n {
            let mut acc00 = zero;
            let mut accmid = zero;
            let mut acc11 = zero;
            for k in 0..4 {
                let off = i + k * 4;
                let va = _mm256_loadu_si256(ap.add(off) as *const __m256i);
                let vb = _mm256_loadu_si256(bp.add(off) as *const __m256i);
                let a0 = _mm256_and_si256(va, m31);
                let a1 = _mm256_srli_epi64::<31>(va);
                let b0 = _mm256_and_si256(vb, m31);
                let b1 = _mm256_srli_epi64::<31>(vb);
                acc00 = _mm256_add_epi64(acc00, _mm256_mul_epu32(a0, b0));
                accmid = _mm256_add_epi64(
                    accmid,
                    _mm256_add_epi64(_mm256_mul_epu32(a0, b1), _mm256_mul_epu32(a1, b0)),
                );
                acc11 = _mm256_add_epi64(acc11, _mm256_mul_epu32(a1, b1));
            }
            let chunk = fold_lazy_m61_x4(acc00, accmid, acc11, m30, m60, p, zero);
            total = m61_add_x4(total, chunk, p, zero);
            i += 16;
        }
        if i + 4 <= n {
            let mut acc00 = zero;
            let mut accmid = zero;
            let mut acc11 = zero;
            while i + 4 <= n {
                let va = _mm256_loadu_si256(ap.add(i) as *const __m256i);
                let vb = _mm256_loadu_si256(bp.add(i) as *const __m256i);
                let a0 = _mm256_and_si256(va, m31);
                let a1 = _mm256_srli_epi64::<31>(va);
                let b0 = _mm256_and_si256(vb, m31);
                let b1 = _mm256_srli_epi64::<31>(vb);
                acc00 = _mm256_add_epi64(acc00, _mm256_mul_epu32(a0, b0));
                accmid = _mm256_add_epi64(
                    accmid,
                    _mm256_add_epi64(_mm256_mul_epu32(a0, b1), _mm256_mul_epu32(a1, b0)),
                );
                acc11 = _mm256_add_epi64(acc11, _mm256_mul_epu32(a1, b1));
                i += 4;
            }
            let chunk = fold_lazy_m61_x4(acc00, accmid, acc11, m30, m60, p, zero);
            total = m61_add_x4(total, chunk, p, zero);
        }
        let mut res = hsum_m61_x4(total);
        while i < n {
            res = m61_add(res, m61_mul(a[i], b[i]));
            i += 1;
        }
        res
    }

    /// 2-row tiled flat `M61` matrix-vector multiply reusing `x` splits across both rows.
    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_matvec_flat_avx2(mat: &[u64], rows: usize, cols: usize, x: &[u64], out: &mut [u64]) {
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m31 = _mm256_set1_epi64x(M31_MASK as i64);
        let m60 = _mm256_set1_epi64x(M60 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let xp = x.as_ptr();
        let mut r = 0usize;
        while r + 2 <= rows {
            let r0 = mat.as_ptr().add(r * cols);
            let r1 = mat.as_ptr().add((r + 1) * cols);
            let mut tot0 = zero;
            let mut tot1 = zero;
            let mut c = 0usize;
            while c + 16 <= cols {
                let (mut a00, mut amid, mut a11) = (zero, zero, zero);
                let (mut b00, mut bmid, mut b11) = (zero, zero, zero);
                for k in 0..4 {
                    let off = c + k * 4;
                    let vx = _mm256_loadu_si256(xp.add(off) as *const __m256i);
                    let x0 = _mm256_and_si256(vx, m31);
                    let x1 = _mm256_srli_epi64::<31>(vx);

                    let w0 = _mm256_loadu_si256(r0.add(off) as *const __m256i);
                    let w0_lo = _mm256_and_si256(w0, m31);
                    let w0_hi = _mm256_srli_epi64::<31>(w0);
                    a00 = _mm256_add_epi64(a00, _mm256_mul_epu32(w0_lo, x0));
                    amid = _mm256_add_epi64(
                        amid,
                        _mm256_add_epi64(_mm256_mul_epu32(w0_lo, x1), _mm256_mul_epu32(w0_hi, x0)),
                    );
                    a11 = _mm256_add_epi64(a11, _mm256_mul_epu32(w0_hi, x1));

                    let w1 = _mm256_loadu_si256(r1.add(off) as *const __m256i);
                    let w1_lo = _mm256_and_si256(w1, m31);
                    let w1_hi = _mm256_srli_epi64::<31>(w1);
                    b00 = _mm256_add_epi64(b00, _mm256_mul_epu32(w1_lo, x0));
                    bmid = _mm256_add_epi64(
                        bmid,
                        _mm256_add_epi64(_mm256_mul_epu32(w1_lo, x1), _mm256_mul_epu32(w1_hi, x0)),
                    );
                    b11 = _mm256_add_epi64(b11, _mm256_mul_epu32(w1_hi, x1));
                }
                tot0 = m61_add_x4(tot0, fold_lazy_m61_x4(a00, amid, a11, m30, m60, p, zero), p, zero);
                tot1 = m61_add_x4(tot1, fold_lazy_m61_x4(b00, bmid, b11, m30, m60, p, zero), p, zero);
                c += 16;
            }
            if c + 4 <= cols {
                let (mut a00, mut amid, mut a11) = (zero, zero, zero);
                let (mut b00, mut bmid, mut b11) = (zero, zero, zero);
                while c + 4 <= cols {
                    let vx = _mm256_loadu_si256(xp.add(c) as *const __m256i);
                    let x0 = _mm256_and_si256(vx, m31);
                    let x1 = _mm256_srli_epi64::<31>(vx);

                    let w0 = _mm256_loadu_si256(r0.add(c) as *const __m256i);
                    let w0_lo = _mm256_and_si256(w0, m31);
                    let w0_hi = _mm256_srli_epi64::<31>(w0);
                    a00 = _mm256_add_epi64(a00, _mm256_mul_epu32(w0_lo, x0));
                    amid = _mm256_add_epi64(
                        amid,
                        _mm256_add_epi64(_mm256_mul_epu32(w0_lo, x1), _mm256_mul_epu32(w0_hi, x0)),
                    );
                    a11 = _mm256_add_epi64(a11, _mm256_mul_epu32(w0_hi, x1));

                    let w1 = _mm256_loadu_si256(r1.add(c) as *const __m256i);
                    let w1_lo = _mm256_and_si256(w1, m31);
                    let w1_hi = _mm256_srli_epi64::<31>(w1);
                    b00 = _mm256_add_epi64(b00, _mm256_mul_epu32(w1_lo, x0));
                    bmid = _mm256_add_epi64(
                        bmid,
                        _mm256_add_epi64(_mm256_mul_epu32(w1_lo, x1), _mm256_mul_epu32(w1_hi, x0)),
                    );
                    b11 = _mm256_add_epi64(b11, _mm256_mul_epu32(w1_hi, x1));
                    c += 4;
                }
                tot0 = m61_add_x4(tot0, fold_lazy_m61_x4(a00, amid, a11, m30, m60, p, zero), p, zero);
                tot1 = m61_add_x4(tot1, fold_lazy_m61_x4(b00, bmid, b11, m30, m60, p, zero), p, zero);
            }
            let mut s0 = hsum_m61_x4(tot0);
            let mut s1 = hsum_m61_x4(tot1);
            while c < cols {
                let xc = *xp.add(c);
                s0 = m61_add(s0, m61_mul(*r0.add(c), xc));
                s1 = m61_add(s1, m61_mul(*r1.add(c), xc));
                c += 1;
            }
            out[r] = s0;
            out[r + 1] = s1;
            r += 2;
        }
        if r < rows {
            out[r] = m61_dot_avx2(&mat[r * cols..(r + 1) * cols], x);
        }
    }

    /// Fused 3-way `M61` dot product `<w, t0>, <w, t1>, <w, t2>` reusing `w` splits across all 3 channels.
    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_dot3_avx2(w: &[u64], t0: &[u64], t1: &[u64], t2: &[u64]) -> [u64; 3] {
        let n = w.len();
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m31 = _mm256_set1_epi64x(M31_MASK as i64);
        let m60 = _mm256_set1_epi64x(M60 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let (mut tot0, mut tot1, mut tot2) = (zero, zero, zero);
        let (wp, p0, p1, p2) = (w.as_ptr(), t0.as_ptr(), t1.as_ptr(), t2.as_ptr());
        let mut i = 0usize;
        while i + 16 <= n {
            let (mut a00, mut amid, mut a11) = (zero, zero, zero);
            let (mut b00, mut bmid, mut b11) = (zero, zero, zero);
            let (mut c00, mut cmid, mut c11) = (zero, zero, zero);
            for k in 0..4 {
                let off = i + k * 4;
                let vw = _mm256_loadu_si256(wp.add(off) as *const __m256i);
                let w0 = _mm256_and_si256(vw, m31);
                let w1 = _mm256_srli_epi64::<31>(vw);

                let v0 = _mm256_loadu_si256(p0.add(off) as *const __m256i);
                let v0l = _mm256_and_si256(v0, m31);
                let v0h = _mm256_srli_epi64::<31>(v0);
                a00 = _mm256_add_epi64(a00, _mm256_mul_epu32(w0, v0l));
                amid = _mm256_add_epi64(amid, _mm256_add_epi64(_mm256_mul_epu32(w0, v0h), _mm256_mul_epu32(w1, v0l)));
                a11 = _mm256_add_epi64(a11, _mm256_mul_epu32(w1, v0h));

                let v1 = _mm256_loadu_si256(p1.add(off) as *const __m256i);
                let v1l = _mm256_and_si256(v1, m31);
                let v1h = _mm256_srli_epi64::<31>(v1);
                b00 = _mm256_add_epi64(b00, _mm256_mul_epu32(w0, v1l));
                bmid = _mm256_add_epi64(bmid, _mm256_add_epi64(_mm256_mul_epu32(w0, v1h), _mm256_mul_epu32(w1, v1l)));
                b11 = _mm256_add_epi64(b11, _mm256_mul_epu32(w1, v1h));

                let v2 = _mm256_loadu_si256(p2.add(off) as *const __m256i);
                let v2l = _mm256_and_si256(v2, m31);
                let v2h = _mm256_srli_epi64::<31>(v2);
                c00 = _mm256_add_epi64(c00, _mm256_mul_epu32(w0, v2l));
                cmid = _mm256_add_epi64(cmid, _mm256_add_epi64(_mm256_mul_epu32(w0, v2h), _mm256_mul_epu32(w1, v2l)));
                c11 = _mm256_add_epi64(c11, _mm256_mul_epu32(w1, v2h));
            }
            tot0 = m61_add_x4(tot0, fold_lazy_m61_x4(a00, amid, a11, m30, m60, p, zero), p, zero);
            tot1 = m61_add_x4(tot1, fold_lazy_m61_x4(b00, bmid, b11, m30, m60, p, zero), p, zero);
            tot2 = m61_add_x4(tot2, fold_lazy_m61_x4(c00, cmid, c11, m30, m60, p, zero), p, zero);
            i += 16;
        }
        if i + 4 <= n {
            let (mut a00, mut amid, mut a11) = (zero, zero, zero);
            let (mut b00, mut bmid, mut b11) = (zero, zero, zero);
            let (mut c00, mut cmid, mut c11) = (zero, zero, zero);
            while i + 4 <= n {
                let vw = _mm256_loadu_si256(wp.add(i) as *const __m256i);
                let w0 = _mm256_and_si256(vw, m31);
                let w1 = _mm256_srli_epi64::<31>(vw);

                let v0 = _mm256_loadu_si256(p0.add(i) as *const __m256i);
                let v0l = _mm256_and_si256(v0, m31);
                let v0h = _mm256_srli_epi64::<31>(v0);
                a00 = _mm256_add_epi64(a00, _mm256_mul_epu32(w0, v0l));
                amid = _mm256_add_epi64(amid, _mm256_add_epi64(_mm256_mul_epu32(w0, v0h), _mm256_mul_epu32(w1, v0l)));
                a11 = _mm256_add_epi64(a11, _mm256_mul_epu32(w1, v0h));

                let v1 = _mm256_loadu_si256(p1.add(i) as *const __m256i);
                let v1l = _mm256_and_si256(v1, m31);
                let v1h = _mm256_srli_epi64::<31>(v1);
                b00 = _mm256_add_epi64(b00, _mm256_mul_epu32(w0, v1l));
                bmid = _mm256_add_epi64(bmid, _mm256_add_epi64(_mm256_mul_epu32(w0, v1h), _mm256_mul_epu32(w1, v1l)));
                b11 = _mm256_add_epi64(b11, _mm256_mul_epu32(w1, v1h));

                let v2 = _mm256_loadu_si256(p2.add(i) as *const __m256i);
                let v2l = _mm256_and_si256(v2, m31);
                let v2h = _mm256_srli_epi64::<31>(v2);
                c00 = _mm256_add_epi64(c00, _mm256_mul_epu32(w0, v2l));
                cmid = _mm256_add_epi64(cmid, _mm256_add_epi64(_mm256_mul_epu32(w0, v2h), _mm256_mul_epu32(w1, v2l)));
                c11 = _mm256_add_epi64(c11, _mm256_mul_epu32(w1, v2h));
                i += 4;
            }
            tot0 = m61_add_x4(tot0, fold_lazy_m61_x4(a00, amid, a11, m30, m60, p, zero), p, zero);
            tot1 = m61_add_x4(tot1, fold_lazy_m61_x4(b00, bmid, b11, m30, m60, p, zero), p, zero);
            tot2 = m61_add_x4(tot2, fold_lazy_m61_x4(c00, cmid, c11, m30, m60, p, zero), p, zero);
        }
        let mut r0 = hsum_m61_x4(tot0);
        let mut r1 = hsum_m61_x4(tot1);
        let mut r2 = hsum_m61_x4(tot2);
        while i < n {
            let wi = w[i];
            r0 = m61_add(r0, m61_mul(wi, t0[i]));
            r1 = m61_add(r1, m61_mul(wi, t1[i]));
            r2 = m61_add(r2, m61_mul(wi, t2[i]));
            i += 1;
        }
        [r0, r1, r2]
    }

    /// Fused `sum_k w[k] * (a[k] - b[k]) mod M61` (zero intermediate allocation; used in `MuQuotientScrape`).
    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_dot_diff_avx2(w: &[u64], a: &[u64], b: &[u64]) -> u64 {
        let n = w.len();
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m31 = _mm256_set1_epi64x(M31_MASK as i64);
        let m60 = _mm256_set1_epi64x(M60 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let mut total = zero;
        let (wp, ap, bp) = (w.as_ptr(), a.as_ptr(), b.as_ptr());
        let mut i = 0usize;
        while i + 16 <= n {
            let (mut acc00, mut accmid, mut acc11) = (zero, zero, zero);
            for k in 0..4 {
                let off = i + k * 4;
                let vw = _mm256_loadu_si256(wp.add(off) as *const __m256i);
                let va = _mm256_loadu_si256(ap.add(off) as *const __m256i);
                let vb = _mm256_loadu_si256(bp.add(off) as *const __m256i);
                let vd = m61_sub_x4(va, vb, p, zero);
                let w0 = _mm256_and_si256(vw, m31);
                let w1 = _mm256_srli_epi64::<31>(vw);
                let d0 = _mm256_and_si256(vd, m31);
                let d1 = _mm256_srli_epi64::<31>(vd);
                acc00 = _mm256_add_epi64(acc00, _mm256_mul_epu32(w0, d0));
                accmid = _mm256_add_epi64(
                    accmid,
                    _mm256_add_epi64(_mm256_mul_epu32(w0, d1), _mm256_mul_epu32(w1, d0)),
                );
                acc11 = _mm256_add_epi64(acc11, _mm256_mul_epu32(w1, d1));
            }
            total = m61_add_x4(total, fold_lazy_m61_x4(acc00, accmid, acc11, m30, m60, p, zero), p, zero);
            i += 16;
        }
        if i + 4 <= n {
            let (mut acc00, mut accmid, mut acc11) = (zero, zero, zero);
            while i + 4 <= n {
                let vw = _mm256_loadu_si256(wp.add(i) as *const __m256i);
                let va = _mm256_loadu_si256(ap.add(i) as *const __m256i);
                let vb = _mm256_loadu_si256(bp.add(i) as *const __m256i);
                let vd = m61_sub_x4(va, vb, p, zero);
                let w0 = _mm256_and_si256(vw, m31);
                let w1 = _mm256_srli_epi64::<31>(vw);
                let d0 = _mm256_and_si256(vd, m31);
                let d1 = _mm256_srli_epi64::<31>(vd);
                acc00 = _mm256_add_epi64(acc00, _mm256_mul_epu32(w0, d0));
                accmid = _mm256_add_epi64(
                    accmid,
                    _mm256_add_epi64(_mm256_mul_epu32(w0, d1), _mm256_mul_epu32(w1, d0)),
                );
                acc11 = _mm256_add_epi64(acc11, _mm256_mul_epu32(w1, d1));
                i += 4;
            }
            total = m61_add_x4(total, fold_lazy_m61_x4(acc00, accmid, acc11, m30, m60, p, zero), p, zero);
        }
        let mut res = hsum_m61_x4(total);
        while i < n {
            res = m61_add(res, m61_mul(w[i], m61_sub(a[i], b[i])));
            i += 1;
        }
        res
    }

    /// 8-lane (2x4 ILP) parallel Horner polynomial evaluation `out[i] = poly(xs[i]) * scale[i]`.
    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_horner_eval_multi_avx2(
        coeffs: &[u64],
        xs: &[u64],
        scale: Option<&[u64]>,
        out: &mut [u64],
    ) {
        let n = xs.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 8 <= n {
            let vx0 = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let vx1 = _mm256_loadu_si256(xs.as_ptr().add(i + 4) as *const __m256i);
            let x0_hi = _mm256_srli_epi64::<32>(vx0);
            let x1_hi = _mm256_srli_epi64::<32>(vx1);
            let mut acc0 = zero;
            let mut acc1 = zero;
            for &c in coeffs.iter().rev() {
                let vc = _mm256_set1_epi64x(c as i64);
                acc0 = m61_add_x4(m61_mul_pre_x4(acc0, vx0, x0_hi, m29, p, zero), vc, p, zero);
                acc1 = m61_add_x4(m61_mul_pre_x4(acc1, vx1, x1_hi, m29, p, zero), vc, p, zero);
            }
            if let Some(sc) = scale {
                let vs0 = _mm256_loadu_si256(sc.as_ptr().add(i) as *const __m256i);
                let vs1 = _mm256_loadu_si256(sc.as_ptr().add(i + 4) as *const __m256i);
                acc0 = m61_mul_x4(acc0, vs0, m29, p, zero);
                acc1 = m61_mul_x4(acc1, vs1, m29, p, zero);
            }
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, acc0);
            _mm256_storeu_si256(out.as_mut_ptr().add(i + 4) as *mut __m256i, acc1);
            i += 8;
        }
        while i + 4 <= n {
            let vx = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let x_hi = _mm256_srli_epi64::<32>(vx);
            let mut acc = zero;
            for &c in coeffs.iter().rev() {
                let vc = _mm256_set1_epi64x(c as i64);
                acc = m61_add_x4(m61_mul_pre_x4(acc, vx, x_hi, m29, p, zero), vc, p, zero);
            }
            if let Some(sc) = scale {
                let vs = _mm256_loadu_si256(sc.as_ptr().add(i) as *const __m256i);
                acc = m61_mul_x4(acc, vs, m29, p, zero);
            }
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, acc);
            i += 4;
        }
        while i < n {
            let x = xs[i];
            let mut acc = 0u64;
            for &c in coeffs.iter().rev() {
                acc = m61_add(m61_mul(acc, x), c);
            }
            out[i] = match scale {
                Some(sc) => m61_mul(acc, sc[i]),
                None => acc,
            };
            i += 1;
        }
    }

    /// 8-lane (2x4 ILP) lockstep binary exponentiation `out[i] = bases[i]^exp mod M61`.
    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_pow_slice_avx2(bases: &[u64], exp: u64, out: &mut [u64]) {
        let n = bases.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi64x(1);
        let mut i = 0usize;
        while i + 8 <= n {
            let mut b0 = _mm256_loadu_si256(bases.as_ptr().add(i) as *const __m256i);
            let mut b1 = _mm256_loadu_si256(bases.as_ptr().add(i + 4) as *const __m256i);
            let mut acc0 = one;
            let mut acc1 = one;
            let mut e = exp;
            while e > 0 {
                if e & 1 == 1 {
                    acc0 = m61_mul_x4(acc0, b0, m29, p, zero);
                    acc1 = m61_mul_x4(acc1, b1, m29, p, zero);
                }
                e >>= 1;
                if e > 0 {
                    b0 = m61_sq_x4(b0, m29, p, zero);
                    b1 = m61_sq_x4(b1, m29, p, zero);
                }
            }
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, acc0);
            _mm256_storeu_si256(out.as_mut_ptr().add(i + 4) as *mut __m256i, acc1);
            i += 8;
        }
        while i + 4 <= n {
            let mut b = _mm256_loadu_si256(bases.as_ptr().add(i) as *const __m256i);
            let mut acc = one;
            let mut e = exp;
            while e > 0 {
                if e & 1 == 1 {
                    acc = m61_mul_x4(acc, b, m29, p, zero);
                }
                e >>= 1;
                if e > 0 {
                    b = m61_sq_x4(b, m29, p, zero);
                }
            }
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, acc);
            i += 4;
        }
        while i < n {
            out[i] = crate::packed_pss::m61_pow(bases[i], exp);
            i += 1;
        }
    }

    /// Binary-split geometric sum `G(t, D) = 1 + t + ... + t^{D-1} mod M61` (`D >= 1`, 0 inversions, exact for all `t`).
    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn m61_geom_sum_x4(
        t: __m256i,
        dual_len: u64,
        m29: __m256i,
        p: __m256i,
        zero: __m256i,
        one: __m256i,
    ) -> __m256i {
        let top = 63 - dual_len.leading_zeros();
        let mut g = one;
        let mut pw = t;
        let mut b = top;
        while b > 0 {
            b -= 1;
            let one_plus_pw = m61_add_x4(one, pw, p, zero);
            g = m61_mul_x4(g, one_plus_pw, m29, p, zero);
            let bit_set = ((dual_len >> b) & 1) != 0;
            if b > 0 || bit_set {
                pw = m61_sq_x4(pw, m29, p, zero);
            }
            if bit_set {
                g = m61_add_x4(g, pw, p, zero);
                if b > 0 {
                    pw = m61_mul_x4(pw, t, m29, p, zero);
                }
            }
        }
        g
    }

    /// 8-lane (2x4 ILP) zero-inversion SCRAPE dual weights `out[j] = bary[j] * sum_{k=0}^{D-1} (rho * xs[j])^k mod M61`.
    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_scrape_dual_weights_avx2(
        xs: &[u64],
        bary: &[u64],
        dual_len: u64,
        rho: u64,
        out: &mut [u64],
    ) {
        let n = xs.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi64x(1);
        let rho_lo = _mm256_set1_epi64x((rho & 0xffff_ffff) as i64);
        let rho_hi = _mm256_set1_epi64x((rho >> 32) as i64);
        let top = 63 - dual_len.leading_zeros();
        let mut i = 0usize;
        while i + 8 <= n {
            let x0 = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let x1 = _mm256_loadu_si256(xs.as_ptr().add(i + 4) as *const __m256i);
            let t0 = m61_mul_pre_x4(x0, rho_lo, rho_hi, m29, p, zero);
            let t1 = m61_mul_pre_x4(x1, rho_lo, rho_hi, m29, p, zero);
            let mut g0 = one;
            let mut g1 = one;
            let mut pw0 = t0;
            let mut pw1 = t1;
            let mut b = top;
            while b > 0 {
                b -= 1;
                g0 = m61_mul_x4(g0, m61_add_x4(one, pw0, p, zero), m29, p, zero);
                g1 = m61_mul_x4(g1, m61_add_x4(one, pw1, p, zero), m29, p, zero);
                let bit_set = ((dual_len >> b) & 1) != 0;
                if b > 0 || bit_set {
                    pw0 = m61_sq_x4(pw0, m29, p, zero);
                    pw1 = m61_sq_x4(pw1, m29, p, zero);
                }
                if bit_set {
                    g0 = m61_add_x4(g0, pw0, p, zero);
                    g1 = m61_add_x4(g1, pw1, p, zero);
                    if b > 0 {
                        pw0 = m61_mul_x4(pw0, t0, m29, p, zero);
                        pw1 = m61_mul_x4(pw1, t1, m29, p, zero);
                    }
                }
            }
            let w0 = _mm256_loadu_si256(bary.as_ptr().add(i) as *const __m256i);
            let w1 = _mm256_loadu_si256(bary.as_ptr().add(i + 4) as *const __m256i);
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, m61_mul_x4(w0, g0, m29, p, zero));
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i + 4) as *mut __m256i,
                m61_mul_x4(w1, g1, m29, p, zero),
            );
            i += 8;
        }
        while i + 4 <= n {
            let x = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let t = m61_mul_pre_x4(x, rho_lo, rho_hi, m29, p, zero);
            let g = m61_geom_sum_x4(t, dual_len, m29, p, zero, one);
            let w = _mm256_loadu_si256(bary.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, m61_mul_x4(w, g, m29, p, zero));
            i += 4;
        }
        while i < n {
            out[i] = m61_mul(bary[i], super::m61_geom_sum_scalar(m61_mul(xs[i], rho), dual_len));
            i += 1;
        }
    }

    /// Allocation-free, inversion-free 8-lane SCRAPE dual check dot product over `M61`.
    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_scrape_dual_dot_avx2(xs: &[u64], bary: &[u64], ys: &[u64], dual_len: u64, rho: u64) -> u64 {
        let n = xs.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi64x(1);
        let rho_lo = _mm256_set1_epi64x((rho & 0xffff_ffff) as i64);
        let rho_hi = _mm256_set1_epi64x((rho >> 32) as i64);
        let top = 63 - dual_len.leading_zeros();
        let mut tot0 = zero;
        let mut tot1 = zero;
        let mut i = 0usize;
        while i + 8 <= n {
            let x0 = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let x1 = _mm256_loadu_si256(xs.as_ptr().add(i + 4) as *const __m256i);
            let t0 = m61_mul_pre_x4(x0, rho_lo, rho_hi, m29, p, zero);
            let t1 = m61_mul_pre_x4(x1, rho_lo, rho_hi, m29, p, zero);
            let mut g0 = one;
            let mut g1 = one;
            let mut pw0 = t0;
            let mut pw1 = t1;
            let mut b = top;
            while b > 0 {
                b -= 1;
                g0 = m61_mul_x4(g0, m61_add_x4(one, pw0, p, zero), m29, p, zero);
                g1 = m61_mul_x4(g1, m61_add_x4(one, pw1, p, zero), m29, p, zero);
                let bit_set = ((dual_len >> b) & 1) != 0;
                if b > 0 || bit_set {
                    pw0 = m61_sq_x4(pw0, m29, p, zero);
                    pw1 = m61_sq_x4(pw1, m29, p, zero);
                }
                if bit_set {
                    g0 = m61_add_x4(g0, pw0, p, zero);
                    g1 = m61_add_x4(g1, pw1, p, zero);
                    if b > 0 {
                        pw0 = m61_mul_x4(pw0, t0, m29, p, zero);
                        pw1 = m61_mul_x4(pw1, t1, m29, p, zero);
                    }
                }
            }
            let w0 = _mm256_loadu_si256(bary.as_ptr().add(i) as *const __m256i);
            let w1 = _mm256_loadu_si256(bary.as_ptr().add(i + 4) as *const __m256i);
            let y0 = _mm256_loadu_si256(ys.as_ptr().add(i) as *const __m256i);
            let y1 = _mm256_loadu_si256(ys.as_ptr().add(i + 4) as *const __m256i);
            let wy0 = m61_mul_x4(w0, y0, m29, p, zero);
            let wy1 = m61_mul_x4(w1, y1, m29, p, zero);
            tot0 = m61_add_x4(tot0, m61_mul_x4(wy0, g0, m29, p, zero), p, zero);
            tot1 = m61_add_x4(tot1, m61_mul_x4(wy1, g1, m29, p, zero), p, zero);
            i += 8;
        }
        while i + 4 <= n {
            let x = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let t = m61_mul_pre_x4(x, rho_lo, rho_hi, m29, p, zero);
            let g = m61_geom_sum_x4(t, dual_len, m29, p, zero, one);
            let w = _mm256_loadu_si256(bary.as_ptr().add(i) as *const __m256i);
            let y = _mm256_loadu_si256(ys.as_ptr().add(i) as *const __m256i);
            let wy = m61_mul_x4(w, y, m29, p, zero);
            tot0 = m61_add_x4(tot0, m61_mul_x4(wy, g, m29, p, zero), p, zero);
            i += 4;
        }
        let mut acc = hsum_m61_x4(m61_add_x4(tot0, tot1, p, zero));
        while i < n {
            let g = super::m61_geom_sum_scalar(m61_mul(xs[i], rho), dual_len);
            acc = m61_add(acc, m61_mul(m61_mul(bary[i], ys[i]), g));
            i += 1;
        }
        acc
    }

    /// Vectorized barycentric denominators `denoms[j] = prod_{k != j} (xs[j] - xs[k]) mod M61`.
    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_barycentric_denoms_avx2(xs: &[u64]) -> Vec<u64> {
        let n = xs.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi64x(1);
        let mut denoms = vec![1u64; n];
        let xp = xs.as_ptr();
        for j in 0..n {
            let xj = xs[j];
            let vxj = _mm256_set1_epi64x(xj as i64);
            let mut acc = one;
            let mut k = 0usize;
            // Prefix before j (strictly k < j).
            while k + 4 <= j {
                let vxk = _mm256_loadu_si256(xp.add(k) as *const __m256i);
                let diff = m61_sub_x4(vxj, vxk, p, zero);
                acc = m61_mul_x4(acc, diff, m29, p, zero);
                k += 4;
            }
            let mut scalar_prod = 1u64;
            while k < j {
                scalar_prod = m61_mul(scalar_prod, m61_sub(xj, xs[k]));
                k += 1;
            }
            // Suffix after j (strictly k > j).
            k = j + 1;
            while k + 4 <= n {
                let vxk = _mm256_loadu_si256(xp.add(k) as *const __m256i);
                let diff = m61_sub_x4(vxj, vxk, p, zero);
                acc = m61_mul_x4(acc, diff, m29, p, zero);
                k += 4;
            }
            while k < n {
                scalar_prod = m61_mul(scalar_prod, m61_sub(xj, xs[k]));
                k += 1;
            }
            let mut lanes = [0u64; 4];
            _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, acc);
            let p01 = m61_mul(lanes[0], lanes[1]);
            let p23 = m61_mul(lanes[2], lanes[3]);
            denoms[j] = m61_mul(m61_mul(p01, p23), scalar_prod);
        }
        denoms
    }

    /// Vectorized in-place radix-4 / radix-2 Walsh-Hadamard transform over `F_M61` on one power-of-two block.
    #[target_feature(enable = "avx2")]
    pub unsafe fn m61_fwht_block_avx2(chunk: &mut [u64]) {
        let block = chunk.len();
        let p = _mm256_set1_epi64x(M61 as i64);
        let zero = _mm256_setzero_si256();
        let mut h = 1usize;
        // First stage h = 1..4 (radix-4 on 4 contiguous scalars).
        if block >= 4 {
            let mut base = 0usize;
            while base < block {
                let x0 = chunk[base];
                let x1 = chunk[base + 1];
                let x2 = chunk[base + 2];
                let x3 = chunk[base + 3];
                let a0 = m61_add(x0, x1);
                let a1 = m61_sub(x0, x1);
                let a2 = m61_add(x2, x3);
                let a3 = m61_sub(x2, x3);
                chunk[base] = m61_add(a0, a2);
                chunk[base + 1] = m61_add(a1, a3);
                chunk[base + 2] = m61_sub(a0, a2);
                chunk[base + 3] = m61_sub(a1, a3);
                base += 4;
            }
            h = 4;
        }
        let ptr = chunk.as_mut_ptr();
        while h * 4 <= block {
            let (h2, h3, step) = (2 * h, 3 * h, 4 * h);
            let mut base = 0usize;
            while base < block {
                let mut i = 0usize;
                while i + 4 <= h {
                    let x0 = _mm256_loadu_si256(ptr.add(base + i) as *const __m256i);
                    let x1 = _mm256_loadu_si256(ptr.add(base + i + h) as *const __m256i);
                    let x2 = _mm256_loadu_si256(ptr.add(base + i + h2) as *const __m256i);
                    let x3 = _mm256_loadu_si256(ptr.add(base + i + h3) as *const __m256i);
                    let a0 = m61_add_x4(x0, x1, p, zero);
                    let a1 = m61_sub_x4(x0, x1, p, zero);
                    let a2 = m61_add_x4(x2, x3, p, zero);
                    let a3 = m61_sub_x4(x2, x3, p, zero);
                    _mm256_storeu_si256(ptr.add(base + i) as *mut __m256i, m61_add_x4(a0, a2, p, zero));
                    _mm256_storeu_si256(ptr.add(base + i + h) as *mut __m256i, m61_add_x4(a1, a3, p, zero));
                    _mm256_storeu_si256(ptr.add(base + i + h2) as *mut __m256i, m61_sub_x4(a0, a2, p, zero));
                    _mm256_storeu_si256(ptr.add(base + i + h3) as *mut __m256i, m61_sub_x4(a1, a3, p, zero));
                    i += 4;
                }
                base += step;
            }
            h = step;
        }
        if h < block {
            let mut base = 0usize;
            while base < block {
                let mut i = 0usize;
                while i + 4 <= h {
                    let va = _mm256_loadu_si256(ptr.add(base + i) as *const __m256i);
                    let vb = _mm256_loadu_si256(ptr.add(base + i + h) as *const __m256i);
                    _mm256_storeu_si256(ptr.add(base + i) as *mut __m256i, m61_add_x4(va, vb, p, zero));
                    _mm256_storeu_si256(ptr.add(base + i + h) as *mut __m256i, m61_sub_x4(va, vb, p, zero));
                    i += 4;
                }
                base += 2 * h;
            }
        }
    }

    // ---- AVX2 Q_STREAM (58-bit Proth) vector kernels ----

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn red_q_x4(x: __m256i, q: __m256i, zero: __m256i) -> __m256i {
        let d = _mm256_sub_epi64(x, q);
        let neg = _mm256_cmpgt_epi64(zero, d);
        _mm256_add_epi64(d, _mm256_and_si256(neg, q))
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn add_q_x4(a: __m256i, b: __m256i, q: __m256i, zero: __m256i) -> __m256i {
        red_q_x4(_mm256_add_epi64(a, b), q, zero)
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn sub_q_x4(a: __m256i, b: __m256i, q: __m256i, zero: __m256i) -> __m256i {
        let d = _mm256_sub_epi64(a, b);
        let neg = _mm256_cmpgt_epi64(zero, d);
        _mm256_add_epi64(d, _mm256_and_si256(neg, q))
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn mul_q_pre_x4(
        a: __m256i,
        b0: __m256i,
        b1: __m256i,
        m29: __m256i,
        m30: __m256i,
        m58: __m256i,
        q: __m256i,
        two_q: __m256i,
        zero: __m256i,
    ) -> __m256i {
        let a0 = _mm256_and_si256(a, m29);
        let a1 = _mm256_srli_epi64::<29>(a);
        let p00 = _mm256_mul_epu32(a0, b0);
        let pmid = _mm256_add_epi64(_mm256_mul_epu32(a0, b1), _mm256_mul_epu32(a1, b0));
        let p11 = _mm256_mul_epu32(a1, b1);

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

        let qt = _mm256_srli_epi64::<58>(t);
        let qt9 = _mm256_add_epi64(_mm256_slli_epi64::<3>(qt), qt);
        let qt_f = _mm256_sub_epi64(_mm256_slli_epi64::<28>(qt9), qt);
        let r = _mm256_add_epi64(_mm256_and_si256(t, m58), qt_f);
        red_q_x4(r, q, zero)
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn mul_q_x4(
        a: __m256i,
        b: __m256i,
        m29: __m256i,
        m30: __m256i,
        m58: __m256i,
        q: __m256i,
        two_q: __m256i,
        zero: __m256i,
    ) -> __m256i {
        let b0 = _mm256_and_si256(b, m29);
        let b1 = _mm256_srli_epi64::<29>(b);
        mul_q_pre_x4(a, b0, b1, m29, m30, m58, q, two_q, zero)
    }

    /// 8-lane (2x4 ILP) parallel Horner evaluation mod `Q_STREAM` (used by `PssContext::rand_zero` over `Q_STREAM`!).
    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_horner_eval_multi_avx2(
        coeffs: &[u64],
        xs: &[u64],
        scale: Option<&[u64]>,
        out: &mut [u64],
    ) {
        let n = xs.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 8 <= n {
            let vx0 = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let vx1 = _mm256_loadu_si256(xs.as_ptr().add(i + 4) as *const __m256i);
            let x0_lo = _mm256_and_si256(vx0, m29);
            let x0_hi = _mm256_srli_epi64::<29>(vx0);
            let x1_lo = _mm256_and_si256(vx1, m29);
            let x1_hi = _mm256_srli_epi64::<29>(vx1);
            let mut acc0 = zero;
            let mut acc1 = zero;
            for &c in coeffs.iter().rev() {
                let vc = _mm256_set1_epi64x(c as i64);
                acc0 = add_q_x4(mul_q_pre_x4(acc0, x0_lo, x0_hi, m29, m30, m58, q, two_q, zero), vc, q, zero);
                acc1 = add_q_x4(mul_q_pre_x4(acc1, x1_lo, x1_hi, m29, m30, m58, q, two_q, zero), vc, q, zero);
            }
            if let Some(sc) = scale {
                let vs0 = _mm256_loadu_si256(sc.as_ptr().add(i) as *const __m256i);
                let vs1 = _mm256_loadu_si256(sc.as_ptr().add(i + 4) as *const __m256i);
                acc0 = mul_q_x4(acc0, vs0, m29, m30, m58, q, two_q, zero);
                acc1 = mul_q_x4(acc1, vs1, m29, m30, m58, q, two_q, zero);
            }
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, acc0);
            _mm256_storeu_si256(out.as_mut_ptr().add(i + 4) as *mut __m256i, acc1);
            i += 8;
        }
        while i + 4 <= n {
            let vx = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let x0 = _mm256_and_si256(vx, m29);
            let x1 = _mm256_srli_epi64::<29>(vx);
            let mut acc = zero;
            for &c in coeffs.iter().rev() {
                let vc = _mm256_set1_epi64x(c as i64);
                acc = add_q_x4(mul_q_pre_x4(acc, x0, x1, m29, m30, m58, q, two_q, zero), vc, q, zero);
            }
            if let Some(sc) = scale {
                let vs = _mm256_loadu_si256(sc.as_ptr().add(i) as *const __m256i);
                acc = mul_q_x4(acc, vs, m29, m30, m58, q, two_q, zero);
            }
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, acc);
            i += 4;
        }
        while i < n {
            let x = xs[i];
            let mut acc = 0u64;
            for &c in coeffs.iter().rev() {
                acc = add_qstream(mul_qstream(acc, x), c);
            }
            out[i] = match scale {
                Some(sc) => mul_qstream(acc, sc[i]),
                None => acc,
            };
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_pow_slice_avx2(bases: &[u64], exp: u64, out: &mut [u64]) {
        let n = bases.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi64x(1);
        let mut i = 0usize;
        while i + 4 <= n {
            let mut b = _mm256_loadu_si256(bases.as_ptr().add(i) as *const __m256i);
            let mut acc = one;
            let mut e = exp;
            while e > 0 {
                if e & 1 == 1 {
                    acc = mul_q_x4(acc, b, m29, m30, m58, q, two_q, zero);
                }
                e >>= 1;
                if e > 0 {
                    b = mul_q_x4(b, b, m29, m30, m58, q, two_q, zero);
                }
            }
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, acc);
            i += 4;
        }
        while i < n {
            out[i] = crate::stream_bridge::pow_qstream(bases[i], exp);
            i += 1;
        }
    }

    /// Reduce 16-vector (`<= 64`-element) lazy `(acc00 < 2^62, accmid < 2^63, acc11 < 2^62)` mod `Q_STREAM`.
    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn hfold_lazy_q_x4(acc00: __m256i, accmid: __m256i, acc11: __m256i) -> u64 {
        let mut l00 = [0u64; 4];
        let mut lmid = [0u64; 4];
        let mut l11 = [0u64; 4];
        _mm256_storeu_si256(l00.as_mut_ptr() as *mut __m256i, acc00);
        _mm256_storeu_si256(lmid.as_mut_ptr() as *mut __m256i, accmid);
        _mm256_storeu_si256(l11.as_mut_ptr() as *mut __m256i, acc11);
        let s00 = (l00[0] as u128)
            .wrapping_add(l00[1] as u128)
            .wrapping_add(l00[2] as u128)
            .wrapping_add(l00[3] as u128);
        let smid = (lmid[0] as u128)
            .wrapping_add(lmid[1] as u128)
            .wrapping_add(lmid[2] as u128)
            .wrapping_add(lmid[3] as u128);
        let s11 = (l11[0] as u128)
            .wrapping_add(l11[1] as u128)
            .wrapping_add(l11[2] as u128)
            .wrapping_add(l11[3] as u128);
        let total = s00.wrapping_add(smid << 29).wrapping_add(s11 << 58);
        reduce_u128_qstream(total)
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_dot_avx2(a: &[u64], b: &[u64]) -> u64 {
        let n = a.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let zero = _mm256_setzero_si256();
        let ap = a.as_ptr();
        let bp = b.as_ptr();
        let mut res = 0u64;
        let mut i = 0usize;
        // 16 vectors = 64 elements per lazy Proth-58 fold (zero inner-loop reduction!).
        while i + 4 <= n {
            let chunk_end = (i + 64).min(n & !3);
            let (mut acc00, mut accmid, mut acc11) = (zero, zero, zero);
            while i < chunk_end {
                let va = _mm256_loadu_si256(ap.add(i) as *const __m256i);
                let vb = _mm256_loadu_si256(bp.add(i) as *const __m256i);
                let a0 = _mm256_and_si256(va, m29);
                let a1 = _mm256_srli_epi64::<29>(va);
                let b0 = _mm256_and_si256(vb, m29);
                let b1 = _mm256_srli_epi64::<29>(vb);
                acc00 = _mm256_add_epi64(acc00, _mm256_mul_epu32(a0, b0));
                accmid = _mm256_add_epi64(
                    accmid,
                    _mm256_add_epi64(_mm256_mul_epu32(a0, b1), _mm256_mul_epu32(a1, b0)),
                );
                acc11 = _mm256_add_epi64(acc11, _mm256_mul_epu32(a1, b1));
                i += 4;
            }
            res = add_qstream(res, hfold_lazy_q_x4(acc00, accmid, acc11));
        }
        while i < n {
            res = add_qstream(res, mul_qstream(a[i], b[i]));
            i += 1;
        }
        res
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_matvec_flat_avx2(mat: &[u64], rows: usize, cols: usize, x: &[u64], out: &mut [u64]) {
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let zero = _mm256_setzero_si256();
        let xp = x.as_ptr();
        let mut r = 0usize;
        while r + 2 <= rows {
            let r0 = mat.as_ptr().add(r * cols);
            let r1 = mat.as_ptr().add((r + 1) * cols);
            let mut s0 = 0u64;
            let mut s1 = 0u64;
            let mut c = 0usize;
            while c + 4 <= cols {
                let chunk_end = (c + 64).min(cols & !3);
                let (mut a00, mut amid, mut a11) = (zero, zero, zero);
                let (mut b00, mut bmid, mut b11) = (zero, zero, zero);
                while c < chunk_end {
                    let vx = _mm256_loadu_si256(xp.add(c) as *const __m256i);
                    let x0 = _mm256_and_si256(vx, m29);
                    let x1 = _mm256_srli_epi64::<29>(vx);

                    let w0 = _mm256_loadu_si256(r0.add(c) as *const __m256i);
                    let w0_lo = _mm256_and_si256(w0, m29);
                    let w0_hi = _mm256_srli_epi64::<29>(w0);
                    a00 = _mm256_add_epi64(a00, _mm256_mul_epu32(w0_lo, x0));
                    amid = _mm256_add_epi64(
                        amid,
                        _mm256_add_epi64(_mm256_mul_epu32(w0_lo, x1), _mm256_mul_epu32(w0_hi, x0)),
                    );
                    a11 = _mm256_add_epi64(a11, _mm256_mul_epu32(w0_hi, x1));

                    let w1 = _mm256_loadu_si256(r1.add(c) as *const __m256i);
                    let w1_lo = _mm256_and_si256(w1, m29);
                    let w1_hi = _mm256_srli_epi64::<29>(w1);
                    b00 = _mm256_add_epi64(b00, _mm256_mul_epu32(w1_lo, x0));
                    bmid = _mm256_add_epi64(
                        bmid,
                        _mm256_add_epi64(_mm256_mul_epu32(w1_lo, x1), _mm256_mul_epu32(w1_hi, x0)),
                    );
                    b11 = _mm256_add_epi64(b11, _mm256_mul_epu32(w1_hi, x1));
                    c += 4;
                }
                s0 = add_qstream(s0, hfold_lazy_q_x4(a00, amid, a11));
                s1 = add_qstream(s1, hfold_lazy_q_x4(b00, bmid, b11));
            }
            while c < cols {
                let xc = *xp.add(c);
                s0 = add_qstream(s0, mul_qstream(*r0.add(c), xc));
                s1 = add_qstream(s1, mul_qstream(*r1.add(c), xc));
                c += 1;
            }
            out[r] = s0;
            out[r + 1] = s1;
            r += 2;
        }
        if r < rows {
            out[r] = qstream_dot_avx2(&mat[r * cols..(r + 1) * cols], x);
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_sub_mul_scalar_assign_avx2(dst: &mut [u64], src: &[u64], s: u64) {
        let n = dst.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let s0 = _mm256_set1_epi64x((s & M29) as i64);
        let s1 = _mm256_set1_epi64x((s >> 29) as i64);
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vd = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let vs = _mm256_loadu_si256(sp.add(i) as *const __m256i);
            let prod = mul_q_pre_x4(vs, s0, s1, m29, m30, m58, q, two_q, zero);
            _mm256_storeu_si256(dp.add(i) as *mut __m256i, sub_q_x4(vd, prod, q, zero));
            i += 4;
        }
        while i < n {
            dst[i] = sub_qstream(dst[i], mul_qstream(src[i], s));
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_mul_scalar_inplace_avx2(a: &mut [u64], s: u64) {
        let n = a.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let s0 = _mm256_set1_epi64x((s & M29) as i64);
        let s1 = _mm256_set1_epi64x((s >> 29) as i64);
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            _mm256_storeu_si256(
                ptr.add(i) as *mut __m256i,
                mul_q_pre_x4(va, s0, s1, m29, m30, m58, q, two_q, zero),
            );
            i += 4;
        }
        while i < n {
            a[i] = mul_qstream(a[i], s);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_add_slice_avx2(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vb = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, add_q_x4(va, vb, q, zero));
            i += 4;
        }
        while i < n {
            out[i] = add_qstream(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_sub_slice_avx2(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vb = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(out.as_mut_ptr().add(i) as *mut __m256i, sub_q_x4(va, vb, q, zero));
            i += 4;
        }
        while i < n {
            out[i] = sub_qstream(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_add_const_inplace_avx2(a: &mut [u64], c: u64) {
        let n = a.len();
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let vc = _mm256_set1_epi64x(c as i64);
        let zero = _mm256_setzero_si256();
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            _mm256_storeu_si256(ptr.add(i) as *mut __m256i, add_q_x4(va, vc, q, zero));
            i += 4;
        }
        while i < n {
            a[i] = add_qstream(a[i], c);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_mul_scalar_slice_avx2(a: &[u64], s: u64, out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let s0 = _mm256_set1_epi64x((s & M29) as i64);
        let s1 = _mm256_set1_epi64x((s >> 29) as i64);
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i) as *mut __m256i,
                mul_q_pre_x4(va, s0, s1, m29, m30, m58, q, two_q, zero),
            );
            i += 4;
        }
        while i < n {
            out[i] = mul_qstream(a[i], s);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_mul_slice_avx2(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let vb = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i) as *mut __m256i,
                mul_q_x4(va, vb, m29, m30, m58, q, two_q, zero),
            );
            i += 4;
        }
        while i < n {
            out[i] = mul_qstream(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_mul_inplace_avx2(dst: &mut [u64], src: &[u64]) {
        let n = dst.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let vd = _mm256_loadu_si256(dp.add(i) as *const __m256i);
            let vs = _mm256_loadu_si256(sp.add(i) as *const __m256i);
            _mm256_storeu_si256(dp.add(i) as *mut __m256i, mul_q_x4(vd, vs, m29, m30, m58, q, two_q, zero));
            i += 4;
        }
        while i < n {
            dst[i] = mul_qstream(dst[i], src[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_mul_sub_const_inplace_avx2(acc: &mut [u64], xs: &[u64], c: u64) {
        let n = acc.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let vc = _mm256_set1_epi64x(c as i64);
        let zero = _mm256_setzero_si256();
        let ap = acc.as_mut_ptr();
        let xp = xs.as_ptr();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = _mm256_loadu_si256(ap.add(i) as *const __m256i);
            let vx = _mm256_loadu_si256(xp.add(i) as *const __m256i);
            let diff = sub_q_x4(vx, vc, q, zero);
            _mm256_storeu_si256(ap.add(i) as *mut __m256i, mul_q_x4(va, diff, m29, m30, m58, q, two_q, zero));
            i += 4;
        }
        while i < n {
            acc[i] = mul_qstream(acc[i], sub_qstream(xs[i], c));
            i += 1;
        }
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_barycentric_denoms_avx2(xs: &[u64]) -> Vec<u64> {
        let n = xs.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi64x(1);
        let mut denoms = vec![1u64; n];
        let xp = xs.as_ptr();
        for j in 0..n {
            let xj = xs[j];
            let vxj = _mm256_set1_epi64x(xj as i64);
            let mut acc = one;
            let mut k = 0usize;
            while k + 4 <= j {
                let vxk = _mm256_loadu_si256(xp.add(k) as *const __m256i);
                let diff = sub_q_x4(vxj, vxk, q, zero);
                acc = mul_q_x4(acc, diff, m29, m30, m58, q, two_q, zero);
                k += 4;
            }
            let mut scalar_prod = 1u64;
            while k < j {
                scalar_prod = mul_qstream(scalar_prod, sub_qstream(xj, xs[k]));
                k += 1;
            }
            k = j + 1;
            while k + 4 <= n {
                let vxk = _mm256_loadu_si256(xp.add(k) as *const __m256i);
                let diff = sub_q_x4(vxj, vxk, q, zero);
                acc = mul_q_x4(acc, diff, m29, m30, m58, q, two_q, zero);
                k += 4;
            }
            while k < n {
                scalar_prod = mul_qstream(scalar_prod, sub_qstream(xj, xs[k]));
                k += 1;
            }
            let mut lanes = [0u64; 4];
            _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, acc);
            let p01 = mul_qstream(lanes[0], lanes[1]);
            let p23 = mul_qstream(lanes[2], lanes[3]);
            denoms[j] = mul_qstream(mul_qstream(p01, p23), scalar_prod);
        }
        denoms
    }

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn qstream_geom_sum_x4(
        t: __m256i,
        dual_len: u64,
        m29: __m256i,
        m30: __m256i,
        m58: __m256i,
        q: __m256i,
        two_q: __m256i,
        zero: __m256i,
        one: __m256i,
    ) -> __m256i {
        let top = 63 - dual_len.leading_zeros();
        let mut g = one;
        let mut pw = t;
        let mut b = top;
        while b > 0 {
            b -= 1;
            let one_plus_pw = add_q_x4(one, pw, q, zero);
            g = mul_q_x4(g, one_plus_pw, m29, m30, m58, q, two_q, zero);
            let bit_set = ((dual_len >> b) & 1) != 0;
            if b > 0 || bit_set {
                pw = mul_q_x4(pw, pw, m29, m30, m58, q, two_q, zero);
            }
            if bit_set {
                g = add_q_x4(g, pw, q, zero);
                if b > 0 {
                    pw = mul_q_x4(pw, t, m29, m30, m58, q, two_q, zero);
                }
            }
        }
        g
    }

    /// 8-lane (2x4 ILP) zero-inversion SCRAPE dual weights over `Q_STREAM`.
    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_scrape_dual_weights_avx2(
        xs: &[u64],
        bary: &[u64],
        dual_len: u64,
        rho: u64,
        out: &mut [u64],
    ) {
        let n = xs.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi64x(1);
        let rho_lo = _mm256_set1_epi64x((rho & M29) as i64);
        let rho_hi = _mm256_set1_epi64x((rho >> 29) as i64);
        let top = 63 - dual_len.leading_zeros();
        let mut i = 0usize;
        while i + 8 <= n {
            let x0 = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let x1 = _mm256_loadu_si256(xs.as_ptr().add(i + 4) as *const __m256i);
            let t0 = mul_q_pre_x4(x0, rho_lo, rho_hi, m29, m30, m58, q, two_q, zero);
            let t1 = mul_q_pre_x4(x1, rho_lo, rho_hi, m29, m30, m58, q, two_q, zero);
            let mut g0 = one;
            let mut g1 = one;
            let mut pw0 = t0;
            let mut pw1 = t1;
            let mut b = top;
            while b > 0 {
                b -= 1;
                g0 = mul_q_x4(g0, add_q_x4(one, pw0, q, zero), m29, m30, m58, q, two_q, zero);
                g1 = mul_q_x4(g1, add_q_x4(one, pw1, q, zero), m29, m30, m58, q, two_q, zero);
                let bit_set = ((dual_len >> b) & 1) != 0;
                if b > 0 || bit_set {
                    pw0 = mul_q_x4(pw0, pw0, m29, m30, m58, q, two_q, zero);
                    pw1 = mul_q_x4(pw1, pw1, m29, m30, m58, q, two_q, zero);
                }
                if bit_set {
                    g0 = add_q_x4(g0, pw0, q, zero);
                    g1 = add_q_x4(g1, pw1, q, zero);
                    if b > 0 {
                        pw0 = mul_q_x4(pw0, t0, m29, m30, m58, q, two_q, zero);
                        pw1 = mul_q_x4(pw1, t1, m29, m30, m58, q, two_q, zero);
                    }
                }
            }
            let w0 = _mm256_loadu_si256(bary.as_ptr().add(i) as *const __m256i);
            let w1 = _mm256_loadu_si256(bary.as_ptr().add(i + 4) as *const __m256i);
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i) as *mut __m256i,
                mul_q_x4(w0, g0, m29, m30, m58, q, two_q, zero),
            );
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i + 4) as *mut __m256i,
                mul_q_x4(w1, g1, m29, m30, m58, q, two_q, zero),
            );
            i += 8;
        }
        while i + 4 <= n {
            let x = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let t = mul_q_pre_x4(x, rho_lo, rho_hi, m29, m30, m58, q, two_q, zero);
            let g = qstream_geom_sum_x4(t, dual_len, m29, m30, m58, q, two_q, zero, one);
            let w = _mm256_loadu_si256(bary.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(
                out.as_mut_ptr().add(i) as *mut __m256i,
                mul_q_x4(w, g, m29, m30, m58, q, two_q, zero),
            );
            i += 4;
        }
        while i < n {
            out[i] = mul_qstream(bary[i], super::qstream_geom_sum_scalar(mul_qstream(xs[i], rho), dual_len));
            i += 1;
        }
    }

    /// Allocation-free, inversion-free 8-lane SCRAPE dual check dot product over `Q_STREAM`.
    #[target_feature(enable = "avx2")]
    pub unsafe fn qstream_scrape_dual_dot_avx2(xs: &[u64], bary: &[u64], ys: &[u64], dual_len: u64, rho: u64) -> u64 {
        let n = xs.len();
        let m29 = _mm256_set1_epi64x(M29 as i64);
        let m30 = _mm256_set1_epi64x(M30 as i64);
        let m58 = _mm256_set1_epi64x(M58 as i64);
        let q = _mm256_set1_epi64x(Q_STREAM as i64);
        let two_q = _mm256_set1_epi64x(TWO_Q as i64);
        let zero = _mm256_setzero_si256();
        let one = _mm256_set1_epi64x(1);
        let rho_lo = _mm256_set1_epi64x((rho & M29) as i64);
        let rho_hi = _mm256_set1_epi64x((rho >> 29) as i64);
        let top = 63 - dual_len.leading_zeros();
        let mut tot0 = zero;
        let mut tot1 = zero;
        let mut i = 0usize;
        while i + 8 <= n {
            let x0 = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let x1 = _mm256_loadu_si256(xs.as_ptr().add(i + 4) as *const __m256i);
            let t0 = mul_q_pre_x4(x0, rho_lo, rho_hi, m29, m30, m58, q, two_q, zero);
            let t1 = mul_q_pre_x4(x1, rho_lo, rho_hi, m29, m30, m58, q, two_q, zero);
            let mut g0 = one;
            let mut g1 = one;
            let mut pw0 = t0;
            let mut pw1 = t1;
            let mut b = top;
            while b > 0 {
                b -= 1;
                g0 = mul_q_x4(g0, add_q_x4(one, pw0, q, zero), m29, m30, m58, q, two_q, zero);
                g1 = mul_q_x4(g1, add_q_x4(one, pw1, q, zero), m29, m30, m58, q, two_q, zero);
                let bit_set = ((dual_len >> b) & 1) != 0;
                if b > 0 || bit_set {
                    pw0 = mul_q_x4(pw0, pw0, m29, m30, m58, q, two_q, zero);
                    pw1 = mul_q_x4(pw1, pw1, m29, m30, m58, q, two_q, zero);
                }
                if bit_set {
                    g0 = add_q_x4(g0, pw0, q, zero);
                    g1 = add_q_x4(g1, pw1, q, zero);
                    if b > 0 {
                        pw0 = mul_q_x4(pw0, t0, m29, m30, m58, q, two_q, zero);
                        pw1 = mul_q_x4(pw1, t1, m29, m30, m58, q, two_q, zero);
                    }
                }
            }
            let w0 = _mm256_loadu_si256(bary.as_ptr().add(i) as *const __m256i);
            let w1 = _mm256_loadu_si256(bary.as_ptr().add(i + 4) as *const __m256i);
            let y0 = _mm256_loadu_si256(ys.as_ptr().add(i) as *const __m256i);
            let y1 = _mm256_loadu_si256(ys.as_ptr().add(i + 4) as *const __m256i);
            let wy0 = mul_q_x4(w0, y0, m29, m30, m58, q, two_q, zero);
            let wy1 = mul_q_x4(w1, y1, m29, m30, m58, q, two_q, zero);
            tot0 = add_q_x4(tot0, mul_q_x4(wy0, g0, m29, m30, m58, q, two_q, zero), q, zero);
            tot1 = add_q_x4(tot1, mul_q_x4(wy1, g1, m29, m30, m58, q, two_q, zero), q, zero);
            i += 8;
        }
        while i + 4 <= n {
            let x = _mm256_loadu_si256(xs.as_ptr().add(i) as *const __m256i);
            let t = mul_q_pre_x4(x, rho_lo, rho_hi, m29, m30, m58, q, two_q, zero);
            let g = qstream_geom_sum_x4(t, dual_len, m29, m30, m58, q, two_q, zero, one);
            let w = _mm256_loadu_si256(bary.as_ptr().add(i) as *const __m256i);
            let y = _mm256_loadu_si256(ys.as_ptr().add(i) as *const __m256i);
            let wy = mul_q_x4(w, y, m29, m30, m58, q, two_q, zero);
            tot0 = add_q_x4(tot0, mul_q_x4(wy, g, m29, m30, m58, q, two_q, zero), q, zero);
            i += 4;
        }
        let mut lanes = [0u64; 4];
        _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, add_q_x4(tot0, tot1, q, zero));
        let mut acc = add_qstream(add_qstream(lanes[0], lanes[1]), add_qstream(lanes[2], lanes[3]));
        while i < n {
            let g = super::qstream_geom_sum_scalar(mul_qstream(xs[i], rho), dual_len);
            acc = add_qstream(acc, mul_qstream(mul_qstream(bary[i], ys[i]), g));
            i += 1;
        }
        acc
    }
}

// =========================================================================================================
// NEON (aarch64) 2-wide M61 and Q_STREAM kernels
// =========================================================================================================

#[cfg(target_arch = "aarch64")]
mod neon {
    use super::{
        add_qstream, m61_add, m61_mul, m61_sub, mul_qstream, reduce_u128_qstream, sub_qstream, M29, M30, M31_MASK, M58,
        M60, M61, Q_STREAM, TWO_Q,
    };
    use core::arch::aarch64::*;

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn red_m61_x2(x: uint64x2_t, p: uint64x2_t) -> uint64x2_t {
        vsubq_u64(x, vandq_u64(vcgeq_u64(x, p), p))
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn m61_add_x2(a: uint64x2_t, b: uint64x2_t, p: uint64x2_t) -> uint64x2_t {
        red_m61_x2(vaddq_u64(a, b), p)
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn m61_sub_x2(a: uint64x2_t, b: uint64x2_t, p: uint64x2_t) -> uint64x2_t {
        vaddq_u64(vsubq_u64(a, b), vandq_u64(vcltq_u64(a, b), p))
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn m61_mul_pre_x2(
        a: uint64x2_t,
        b0: uint32x2_t,
        b1: uint32x2_t,
        m30: uint64x2_t,
        m31: uint64x2_t,
        p: uint64x2_t,
    ) -> uint64x2_t {
        let a0 = vmovn_u64(vandq_u64(a, m31));
        let a1 = vmovn_u64(vshrq_n_u64::<31>(a));
        let p00 = vmull_u32(a0, b0);
        let pmid = vmlal_u32(vmull_u32(a0, b1), a1, b0);
        let p11 = vmull_u32(a1, b1);

        let t0 = vaddq_u64(vandq_u64(p00, p), vshrq_n_u64::<61>(p00));
        let tm = vaddq_u64(vshlq_n_u64::<31>(vandq_u64(pmid, m30)), vshrq_n_u64::<30>(pmid));
        let t1 = vshlq_n_u64::<1>(p11);
        let sum = vaddq_u64(vaddq_u64(t0, tm), t1);
        let fold = vaddq_u64(vandq_u64(sum, p), vshrq_n_u64::<61>(sum));
        red_m61_x2(fold, p)
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn m61_mul_x2(
        a: uint64x2_t,
        b: uint64x2_t,
        m30: uint64x2_t,
        m31: uint64x2_t,
        p: uint64x2_t,
    ) -> uint64x2_t {
        let b0 = vmovn_u64(vandq_u64(b, m31));
        let b1 = vmovn_u64(vshrq_n_u64::<31>(b));
        m61_mul_pre_x2(a, b0, b1, m30, m31, p)
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn fold_lazy_m61_x2(
        acc00: uint64x2_t,
        accmid: uint64x2_t,
        acc11: uint64x2_t,
        m30: uint64x2_t,
        m60: uint64x2_t,
        p: uint64x2_t,
    ) -> uint64x2_t {
        let t0 = vaddq_u64(vandq_u64(acc00, p), vshrq_n_u64::<61>(acc00));
        let tm = vaddq_u64(vshlq_n_u64::<31>(vandq_u64(accmid, m30)), vshrq_n_u64::<30>(accmid));
        let t1 = vaddq_u64(vshlq_n_u64::<1>(vandq_u64(acc11, m60)), vshrq_n_u64::<60>(acc11));
        let sum = vaddq_u64(vaddq_u64(t0, tm), t1);
        let fold = vaddq_u64(vandq_u64(sum, p), vshrq_n_u64::<61>(sum));
        red_m61_x2(fold, p)
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_add_slice_neon(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let p = vdupq_n_u64(M61);
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(
                out.as_mut_ptr().add(i),
                m61_add_x2(vld1q_u64(a.as_ptr().add(i)), vld1q_u64(b.as_ptr().add(i)), p),
            );
            i += 2;
        }
        while i < n {
            out[i] = m61_add(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_add_assign_neon(dst: &mut [u64], src: &[u64]) {
        let n = dst.len();
        let p = vdupq_n_u64(M61);
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(dp.add(i), m61_add_x2(vld1q_u64(dp.add(i)), vld1q_u64(sp.add(i)), p));
            i += 2;
        }
        while i < n {
            dst[i] = m61_add(dst[i], src[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_sub_slice_neon(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let p = vdupq_n_u64(M61);
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(
                out.as_mut_ptr().add(i),
                m61_sub_x2(vld1q_u64(a.as_ptr().add(i)), vld1q_u64(b.as_ptr().add(i)), p),
            );
            i += 2;
        }
        while i < n {
            out[i] = m61_sub(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_sub_assign_neon(dst: &mut [u64], src: &[u64]) {
        let n = dst.len();
        let p = vdupq_n_u64(M61);
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(dp.add(i), m61_sub_x2(vld1q_u64(dp.add(i)), vld1q_u64(sp.add(i)), p));
            i += 2;
        }
        while i < n {
            dst[i] = m61_sub(dst[i], src[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_add_const_inplace_neon(a: &mut [u64], c: u64) {
        let n = a.len();
        let p = vdupq_n_u64(M61);
        let vc = vdupq_n_u64(c);
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(ptr.add(i), m61_add_x2(vld1q_u64(ptr.add(i)), vc, p));
            i += 2;
        }
        while i < n {
            a[i] = m61_add(a[i], c);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_add_const_slice_neon(a: &[u64], c: u64, out: &mut [u64]) {
        let n = out.len();
        let p = vdupq_n_u64(M61);
        let vc = vdupq_n_u64(c);
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(out.as_mut_ptr().add(i), m61_add_x2(vld1q_u64(a.as_ptr().add(i)), vc, p));
            i += 2;
        }
        while i < n {
            out[i] = m61_add(a[i], c);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_sub_from_const_slice_neon(c: u64, a: &[u64], out: &mut [u64]) {
        let n = out.len();
        let p = vdupq_n_u64(M61);
        let vc = vdupq_n_u64(c);
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(out.as_mut_ptr().add(i), m61_sub_x2(vc, vld1q_u64(a.as_ptr().add(i)), p));
            i += 2;
        }
        while i < n {
            out[i] = m61_sub(c, a[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_mul_slice_neon(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let p = vdupq_n_u64(M61);
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(
                out.as_mut_ptr().add(i),
                m61_mul_x2(vld1q_u64(a.as_ptr().add(i)), vld1q_u64(b.as_ptr().add(i)), m30, m31, p),
            );
            i += 2;
        }
        while i < n {
            out[i] = m61_mul(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_mul_scalar_slice_neon(a: &[u64], s: u64, out: &mut [u64]) {
        let n = out.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let p = vdupq_n_u64(M61);
        let s0 = vdup_n_u32((s & M31_MASK) as u32);
        let s1 = vdup_n_u32((s >> 31) as u32);
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(
                out.as_mut_ptr().add(i),
                m61_mul_pre_x2(vld1q_u64(a.as_ptr().add(i)), s0, s1, m30, m31, p),
            );
            i += 2;
        }
        while i < n {
            out[i] = m61_mul(a[i], s);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_mul_scalar_inplace_neon(a: &mut [u64], s: u64) {
        let n = a.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let p = vdupq_n_u64(M61);
        let s0 = vdup_n_u32((s & M31_MASK) as u32);
        let s1 = vdup_n_u32((s >> 31) as u32);
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(ptr.add(i), m61_mul_pre_x2(vld1q_u64(ptr.add(i)), s0, s1, m30, m31, p));
            i += 2;
        }
        while i < n {
            a[i] = m61_mul(a[i], s);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_add_mul_scalar_assign_neon(dst: &mut [u64], src: &[u64], s: u64) {
        let n = dst.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let p = vdupq_n_u64(M61);
        let s0 = vdup_n_u32((s & M31_MASK) as u32);
        let s1 = vdup_n_u32((s >> 31) as u32);
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let prod = m61_mul_pre_x2(vld1q_u64(sp.add(i)), s0, s1, m30, m31, p);
            vst1q_u64(dp.add(i), m61_add_x2(vld1q_u64(dp.add(i)), prod, p));
            i += 2;
        }
        while i < n {
            dst[i] = m61_add(dst[i], m61_mul(src[i], s));
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_sub_mul_scalar_assign_neon(dst: &mut [u64], src: &[u64], s: u64) {
        let n = dst.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let p = vdupq_n_u64(M61);
        let s0 = vdup_n_u32((s & M31_MASK) as u32);
        let s1 = vdup_n_u32((s >> 31) as u32);
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let prod = m61_mul_pre_x2(vld1q_u64(sp.add(i)), s0, s1, m30, m31, p);
            vst1q_u64(dp.add(i), m61_sub_x2(vld1q_u64(dp.add(i)), prod, p));
            i += 2;
        }
        while i < n {
            dst[i] = m61_sub(dst[i], m61_mul(src[i], s));
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_fma_assign_neon(dst: &mut [u64], a: &[u64], b: &[u64]) {
        let n = dst.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let p = vdupq_n_u64(M61);
        let dp = dst.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let prod = m61_mul_x2(vld1q_u64(a.as_ptr().add(i)), vld1q_u64(b.as_ptr().add(i)), m30, m31, p);
            vst1q_u64(dp.add(i), m61_add_x2(vld1q_u64(dp.add(i)), prod, p));
            i += 2;
        }
        while i < n {
            dst[i] = m61_add(dst[i], m61_mul(a[i], b[i]));
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_sq_acc_assign_neon(dst: &mut [u64], a: &[u64]) {
        let n = dst.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let p = vdupq_n_u64(M61);
        let dp = dst.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let va = vld1q_u64(a.as_ptr().add(i));
            let sq = m61_mul_x2(va, va, m30, m31, p);
            vst1q_u64(dp.add(i), m61_add_x2(vld1q_u64(dp.add(i)), sq, p));
            i += 2;
        }
        while i < n {
            dst[i] = m61_add(dst[i], m61_mul(a[i], a[i]));
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_dot_neon(a: &[u64], b: &[u64]) -> u64 {
        let n = a.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let m60 = vdupq_n_u64(M60);
        let p = vdupq_n_u64(M61);
        let zero = vdupq_n_u64(0);
        let mut total = zero;
        let (ap, bp) = (a.as_ptr(), b.as_ptr());
        let mut i = 0usize;
        while i + 8 <= n {
            let (mut acc00, mut accmid, mut acc11) = (zero, zero, zero);
            for k in 0..4 {
                let off = i + k * 2;
                let va = vld1q_u64(ap.add(off));
                let vb = vld1q_u64(bp.add(off));
                let a0 = vmovn_u64(vandq_u64(va, m31));
                let a1 = vmovn_u64(vshrq_n_u64::<31>(va));
                let b0 = vmovn_u64(vandq_u64(vb, m31));
                let b1 = vmovn_u64(vshrq_n_u64::<31>(vb));
                acc00 = vmlal_u32(acc00, a0, b0);
                accmid = vmlal_u32(vmlal_u32(accmid, a0, b1), a1, b0);
                acc11 = vmlal_u32(acc11, a1, b1);
            }
            total = m61_add_x2(total, fold_lazy_m61_x2(acc00, accmid, acc11, m30, m60, p), p);
            i += 8;
        }
        if i + 2 <= n {
            let (mut acc00, mut accmid, mut acc11) = (zero, zero, zero);
            while i + 2 <= n {
                let va = vld1q_u64(ap.add(i));
                let vb = vld1q_u64(bp.add(i));
                let a0 = vmovn_u64(vandq_u64(va, m31));
                let a1 = vmovn_u64(vshrq_n_u64::<31>(va));
                let b0 = vmovn_u64(vandq_u64(vb, m31));
                let b1 = vmovn_u64(vshrq_n_u64::<31>(vb));
                acc00 = vmlal_u32(acc00, a0, b0);
                accmid = vmlal_u32(vmlal_u32(accmid, a0, b1), a1, b0);
                acc11 = vmlal_u32(acc11, a1, b1);
                i += 2;
            }
            total = m61_add_x2(total, fold_lazy_m61_x2(acc00, accmid, acc11, m30, m60, p), p);
        }
        let mut res = m61_add(vgetq_lane_u64::<0>(total), vgetq_lane_u64::<1>(total));
        while i < n {
            res = m61_add(res, m61_mul(a[i], b[i]));
            i += 1;
        }
        res
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_horner_eval_multi_neon(
        coeffs: &[u64],
        xs: &[u64],
        scale: Option<&[u64]>,
        out: &mut [u64],
    ) {
        let n = xs.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let p = vdupq_n_u64(M61);
        let zero = vdupq_n_u64(0);
        let mut i = 0usize;
        while i + 2 <= n {
            let vx = vld1q_u64(xs.as_ptr().add(i));
            let x0 = vmovn_u64(vandq_u64(vx, m31));
            let x1 = vmovn_u64(vshrq_n_u64::<31>(vx));
            let mut acc = zero;
            for &c in coeffs.iter().rev() {
                acc = m61_add_x2(m61_mul_pre_x2(acc, x0, x1, m30, m31, p), vdupq_n_u64(c), p);
            }
            if let Some(sc) = scale {
                acc = m61_mul_x2(acc, vld1q_u64(sc.as_ptr().add(i)), m30, m31, p);
            }
            vst1q_u64(out.as_mut_ptr().add(i), acc);
            i += 2;
        }
        while i < n {
            let x = xs[i];
            let mut acc = 0u64;
            for &c in coeffs.iter().rev() {
                acc = m61_add(m61_mul(acc, x), c);
            }
            out[i] = match scale {
                Some(sc) => m61_mul(acc, sc[i]),
                None => acc,
            };
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_pow_slice_neon(bases: &[u64], exp: u64, out: &mut [u64]) {
        let n = bases.len();
        let m30 = vdupq_n_u64(M30);
        let m31 = vdupq_n_u64(M31_MASK);
        let p = vdupq_n_u64(M61);
        let one = vdupq_n_u64(1);
        let mut i = 0usize;
        while i + 2 <= n {
            let mut b = vld1q_u64(bases.as_ptr().add(i));
            let mut acc = one;
            let mut e = exp;
            while e > 0 {
                if e & 1 == 1 {
                    acc = m61_mul_x2(acc, b, m30, m31, p);
                }
                e >>= 1;
                if e > 0 {
                    b = m61_mul_x2(b, b, m30, m31, p);
                }
            }
            vst1q_u64(out.as_mut_ptr().add(i), acc);
            i += 2;
        }
        while i < n {
            out[i] = crate::packed_pss::m61_pow(bases[i], exp);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn m61_fwht_block_neon(chunk: &mut [u64]) {
        let block = chunk.len();
        let p = vdupq_n_u64(M61);
        if block >= 2 {
            let mut base = 0usize;
            while base < block {
                let (a, b) = (chunk[base], chunk[base + 1]);
                chunk[base] = m61_add(a, b);
                chunk[base + 1] = m61_sub(a, b);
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
                    vst1q_u64(ptr.add(base + i), m61_add_x2(va, vb, p));
                    vst1q_u64(ptr.add(base + i + h), m61_sub_x2(va, vb, p));
                    i += 2;
                }
                base += 2 * h;
            }
            h <<= 1;
        }
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn red_q_x2(x: uint64x2_t, q: uint64x2_t) -> uint64x2_t {
        vsubq_u64(x, vandq_u64(vcgeq_u64(x, q), q))
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn add_q_x2(a: uint64x2_t, b: uint64x2_t, q: uint64x2_t) -> uint64x2_t {
        red_q_x2(vaddq_u64(a, b), q)
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn sub_q_x2(a: uint64x2_t, b: uint64x2_t, q: uint64x2_t) -> uint64x2_t {
        vaddq_u64(vsubq_u64(a, b), vandq_u64(vcltq_u64(a, b), q))
    }

    #[target_feature(enable = "neon")]
    #[inline]
    unsafe fn mul_q_pre_x2(
        a: uint64x2_t,
        b0: uint32x2_t,
        b1: uint32x2_t,
        m29: uint64x2_t,
        m30: uint64x2_t,
        m58: uint64x2_t,
        q: uint64x2_t,
        two_q: uint64x2_t,
    ) -> uint64x2_t {
        let a0 = vmovn_u64(vandq_u64(a, m29));
        let a1 = vmovn_u64(vshrq_n_u64::<29>(a));
        let p00 = vmull_u32(a0, b0);
        let pmid = vmlal_u32(vmull_u32(a0, b1), a1, b0);
        let p11 = vmull_u32(a1, b1);

        let t0 = vaddq_u64(p00, vshlq_n_u64::<29>(vandq_u64(pmid, m29)));
        let x0 = vandq_u64(t0, m58);
        let x1 = vaddq_u64(vaddq_u64(p11, vshrq_n_u64::<29>(pmid)), vshrq_n_u64::<58>(t0));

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

        let qt = vshrq_n_u64::<58>(t);
        let qt9 = vaddq_u64(vshlq_n_u64::<3>(qt), qt);
        let qt_f = vsubq_u64(vshlq_n_u64::<28>(qt9), qt);
        let r = vaddq_u64(vandq_u64(t, m58), qt_f);
        red_q_x2(r, q)
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn qstream_horner_eval_multi_neon(
        coeffs: &[u64],
        xs: &[u64],
        scale: Option<&[u64]>,
        out: &mut [u64],
    ) {
        let n = xs.len();
        let m29 = vdupq_n_u64(M29);
        let m30 = vdupq_n_u64(M30);
        let m58 = vdupq_n_u64(M58);
        let q = vdupq_n_u64(Q_STREAM);
        let two_q = vdupq_n_u64(TWO_Q);
        let zero = vdupq_n_u64(0);
        let mut i = 0usize;
        while i + 2 <= n {
            let vx = vld1q_u64(xs.as_ptr().add(i));
            let x0 = vmovn_u64(vandq_u64(vx, m29));
            let x1 = vmovn_u64(vshrq_n_u64::<29>(vx));
            let mut acc = zero;
            for &c in coeffs.iter().rev() {
                acc = add_q_x2(mul_q_pre_x2(acc, x0, x1, m29, m30, m58, q, two_q), vdupq_n_u64(c), q);
            }
            if let Some(sc) = scale {
                let vs = vld1q_u64(sc.as_ptr().add(i));
                let s0 = vmovn_u64(vandq_u64(vs, m29));
                let s1 = vmovn_u64(vshrq_n_u64::<29>(vs));
                acc = mul_q_pre_x2(acc, s0, s1, m29, m30, m58, q, two_q);
            }
            vst1q_u64(out.as_mut_ptr().add(i), acc);
            i += 2;
        }
        while i < n {
            let x = xs[i];
            let mut acc = 0u64;
            for &c in coeffs.iter().rev() {
                acc = add_qstream(mul_qstream(acc, x), c);
            }
            out[i] = match scale {
                Some(sc) => mul_qstream(acc, sc[i]),
                None => acc,
            };
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn qstream_sub_mul_scalar_assign_neon(dst: &mut [u64], src: &[u64], s: u64) {
        let n = dst.len();
        let m29 = vdupq_n_u64(M29);
        let m30 = vdupq_n_u64(M30);
        let m58 = vdupq_n_u64(M58);
        let q = vdupq_n_u64(Q_STREAM);
        let two_q = vdupq_n_u64(TWO_Q);
        let s0 = vdup_n_u32((s & M29) as u32);
        let s1 = vdup_n_u32((s >> 29) as u32);
        let dp = dst.as_mut_ptr();
        let sp = src.as_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            let prod = mul_q_pre_x2(vld1q_u64(sp.add(i)), s0, s1, m29, m30, m58, q, two_q);
            vst1q_u64(dp.add(i), sub_q_x2(vld1q_u64(dp.add(i)), prod, q));
            i += 2;
        }
        while i < n {
            dst[i] = sub_qstream(dst[i], mul_qstream(src[i], s));
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn qstream_add_slice_neon(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let q = vdupq_n_u64(Q_STREAM);
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(
                out.as_mut_ptr().add(i),
                add_q_x2(vld1q_u64(a.as_ptr().add(i)), vld1q_u64(b.as_ptr().add(i)), q),
            );
            i += 2;
        }
        while i < n {
            out[i] = add_qstream(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn qstream_sub_slice_neon(a: &[u64], b: &[u64], out: &mut [u64]) {
        let n = out.len();
        let q = vdupq_n_u64(Q_STREAM);
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(
                out.as_mut_ptr().add(i),
                sub_q_x2(vld1q_u64(a.as_ptr().add(i)), vld1q_u64(b.as_ptr().add(i)), q),
            );
            i += 2;
        }
        while i < n {
            out[i] = sub_qstream(a[i], b[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    pub unsafe fn qstream_add_const_inplace_neon(a: &mut [u64], c: u64) {
        let n = a.len();
        let q = vdupq_n_u64(Q_STREAM);
        let vc = vdupq_n_u64(c);
        let ptr = a.as_mut_ptr();
        let mut i = 0usize;
        while i + 2 <= n {
            vst1q_u64(ptr.add(i), add_q_x2(vld1q_u64(ptr.add(i)), vc, q));
            i += 2;
        }
        while i < n {
            a[i] = add_qstream(a[i], c);
            i += 1;
        }
    }
}

// =========================================================================================================
// Runtime-dispatched public API
// =========================================================================================================

#[inline]
pub fn m61_add_slice(a: &[u64], b: &[u64], out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    assert_eq!(b.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        // SAFETY: AVX2 verified; lengths equal.
        unsafe { avx2::m61_add_slice_avx2(a, b, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_add_slice_neon(a, b, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = m61_add(a[i], b[i]);
    }
}

#[inline]
pub fn m61_add_assign(dst: &mut [u64], src: &[u64]) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_add_assign_avx2(dst, src) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if dst.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_add_assign_neon(dst, src) };
        return;
    }
    for (d, &s) in dst.iter_mut().zip(src) {
        *d = m61_add(*d, s);
    }
}

#[inline]
pub fn m61_sub_slice(a: &[u64], b: &[u64], out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    assert_eq!(b.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_sub_slice_avx2(a, b, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_sub_slice_neon(a, b, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = m61_sub(a[i], b[i]);
    }
}

#[inline]
pub fn m61_sub_assign(dst: &mut [u64], src: &[u64]) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_sub_assign_avx2(dst, src) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if dst.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_sub_assign_neon(dst, src) };
        return;
    }
    for (d, &s) in dst.iter_mut().zip(src) {
        *d = m61_sub(*d, s);
    }
}

#[inline]
pub fn m61_add_const_inplace(a: &mut [u64], c: u64) {
    if c == 0 {
        return;
    }
    #[cfg(target_arch = "x86_64")]
    if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_add_const_inplace_avx2(a, c) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_add_const_inplace_neon(a, c) };
        return;
    }
    for x in a.iter_mut() {
        *x = m61_add(*x, c);
    }
}

#[inline]
pub fn m61_add_const_slice(a: &[u64], c: u64, out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_add_const_slice_avx2(a, c, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_add_const_slice_neon(a, c, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = m61_add(a[i], c);
    }
}

#[inline]
pub fn m61_sub_from_const_slice(c: u64, a: &[u64], out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_sub_from_const_slice_avx2(c, a, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_sub_from_const_slice_neon(c, a, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = m61_sub(c, a[i]);
    }
}

#[inline]
pub fn m61_mul_slice(a: &[u64], b: &[u64], out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    assert_eq!(b.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_mul_slice_avx2(a, b, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_mul_slice_neon(a, b, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = m61_mul(a[i], b[i]);
    }
}

#[inline]
pub fn m61_mul_inplace(dst: &mut [u64], src: &[u64]) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_mul_inplace_avx2(dst, src) };
        return;
    }
    for (d, &s) in dst.iter_mut().zip(src) {
        *d = m61_mul(*d, s);
    }
}

#[inline]
pub fn m61_mul_sub_const_inplace(acc: &mut [u64], xs: &[u64], c: u64) {
    assert_eq!(acc.len(), xs.len());
    #[cfg(target_arch = "x86_64")]
    if acc.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_mul_sub_const_inplace_avx2(acc, xs, c) };
        return;
    }
    for (a, &x) in acc.iter_mut().zip(xs) {
        *a = m61_mul(*a, m61_sub(x, c));
    }
}

#[inline]
pub fn m61_mul_scalar_slice(a: &[u64], s: u64, out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_mul_scalar_slice_avx2(a, s, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_mul_scalar_slice_neon(a, s, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = m61_mul(a[i], s);
    }
}

#[inline]
pub fn m61_mul_scalar_inplace(a: &mut [u64], s: u64) {
    #[cfg(target_arch = "x86_64")]
    if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_mul_scalar_inplace_avx2(a, s) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_mul_scalar_inplace_neon(a, s) };
        return;
    }
    for x in a.iter_mut() {
        *x = m61_mul(*x, s);
    }
}

#[inline]
pub fn m61_add_mul_scalar_assign(dst: &mut [u64], src: &[u64], s: u64) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_add_mul_scalar_assign_avx2(dst, src, s) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if dst.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_add_mul_scalar_assign_neon(dst, src, s) };
        return;
    }
    for (d, &x) in dst.iter_mut().zip(src) {
        *d = m61_add(*d, m61_mul(x, s));
    }
}

#[inline]
pub fn m61_sub_mul_scalar_assign(dst: &mut [u64], src: &[u64], s: u64) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_sub_mul_scalar_assign_avx2(dst, src, s) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if dst.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_sub_mul_scalar_assign_neon(dst, src, s) };
        return;
    }
    for (d, &x) in dst.iter_mut().zip(src) {
        *d = m61_sub(*d, m61_mul(x, s));
    }
}

#[inline]
pub fn m61_fma_assign(dst: &mut [u64], a: &[u64], b: &[u64]) {
    assert_eq!(dst.len(), a.len());
    assert_eq!(dst.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_fma_assign_avx2(dst, a, b) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if dst.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_fma_assign_neon(dst, a, b) };
        return;
    }
    for i in 0..dst.len() {
        dst[i] = m61_add(dst[i], m61_mul(a[i], b[i]));
    }
}

#[inline]
pub fn m61_sq_acc_assign(dst: &mut [u64], a: &[u64]) {
    assert_eq!(dst.len(), a.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_sq_acc_assign_avx2(dst, a) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if dst.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_sq_acc_assign_neon(dst, a) };
        return;
    }
    for i in 0..dst.len() {
        dst[i] = m61_add(dst[i], m61_mul(a[i], a[i]));
    }
}

#[inline]
pub fn m61_dot_simd(a: &[u64], b: &[u64]) -> u64 {
    assert_eq!(a.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        return unsafe { avx2::m61_dot_avx2(a, b) };
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        return unsafe { neon::m61_dot_neon(a, b) };
    }
    m61_dot_scalar(a, b)
}

#[inline]
pub fn m61_matvec_flat(mat: &[u64], rows: usize, cols: usize, x: &[u64], out: &mut [u64]) {
    assert_eq!(mat.len(), rows * cols);
    assert_eq!(x.len(), cols);
    assert_eq!(out.len(), rows);
    #[cfg(target_arch = "x86_64")]
    if cols >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_matvec_flat_avx2(mat, rows, cols, x, out) };
        return;
    }
    for r in 0..rows {
        out[r] = m61_dot_simd(&mat[r * cols..(r + 1) * cols], x);
    }
}

#[inline]
pub fn m61_dot3(w: &[u64], t0: &[u64], t1: &[u64], t2: &[u64]) -> [u64; 3] {
    assert_eq!(w.len(), t0.len());
    assert_eq!(w.len(), t1.len());
    assert_eq!(w.len(), t2.len());
    #[cfg(target_arch = "x86_64")]
    if w.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        return unsafe { avx2::m61_dot3_avx2(w, t0, t1, t2) };
    }
    [m61_dot_simd(w, t0), m61_dot_simd(w, t1), m61_dot_simd(w, t2)]
}

#[inline]
pub fn m61_dot_diff(w: &[u64], a: &[u64], b: &[u64]) -> u64 {
    assert_eq!(w.len(), a.len());
    assert_eq!(w.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if w.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        return unsafe { avx2::m61_dot_diff_avx2(w, a, b) };
    }
    let mut acc = 0u64;
    let mut j = 0usize;
    while j < w.len() {
        let end = (j + 32).min(w.len());
        let mut s = 0u128;
        for k in j..end {
            s = s.wrapping_add((w[k] as u128).wrapping_mul(m61_sub(a[k], b[k]) as u128));
        }
        acc = m61_add(acc, m61_reduce128(s));
        j = end;
    }
    acc
}

#[inline]
pub fn m61_horner_eval_multi(coeffs: &[u64], xs: &[u64], scale: Option<&[u64]>, out: &mut [u64]) {
    assert_eq!(xs.len(), out.len());
    if let Some(sc) = scale {
        assert_eq!(sc.len(), xs.len());
    }
    #[cfg(target_arch = "x86_64")]
    if xs.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_horner_eval_multi_avx2(coeffs, xs, scale, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if xs.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_horner_eval_multi_neon(coeffs, xs, scale, out) };
        return;
    }
    for i in 0..xs.len() {
        let x = xs[i];
        let mut acc = 0u64;
        for &c in coeffs.iter().rev() {
            acc = m61_add(m61_mul(acc, x), c);
        }
        out[i] = match scale {
            Some(sc) => m61_mul(acc, sc[i]),
            None => acc,
        };
    }
}

#[inline]
pub fn m61_pow_slice(bases: &[u64], exp: u64, out: &mut [u64]) {
    assert_eq!(bases.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if bases.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_pow_slice_avx2(bases, exp, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if bases.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_pow_slice_neon(bases, exp, out) };
        return;
    }
    for i in 0..bases.len() {
        out[i] = crate::packed_pss::m61_pow(bases[i], exp);
    }
}

#[inline]
pub fn m61_barycentric_denoms(xs: &[u64]) -> Vec<u64> {
    #[cfg(target_arch = "x86_64")]
    if xs.len() >= 8 && std::arch::is_x86_feature_detected!("avx2") {
        return unsafe { avx2::m61_barycentric_denoms_avx2(xs) };
    }
    let n = xs.len();
    let mut denoms = vec![1u64; n];
    for j in 0..n {
        let mut prod = 1u64;
        for k in 0..n {
            if j != k {
                prod = m61_mul(prod, m61_sub(xs[j], xs[k]));
            }
        }
        denoms[j] = prod;
    }
    denoms
}

#[inline]
pub fn m61_fwht_block(chunk: &mut [u64]) {
    let block = chunk.len();
    debug_assert!(block.is_power_of_two() && block >= 2);
    #[cfg(target_arch = "x86_64")]
    if block >= 8 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_fwht_block_avx2(chunk) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if block >= 4 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::m61_fwht_block_neon(chunk) };
        return;
    }
    let mut h = 1usize;
    while h * 4 <= block {
        let (h2, h3, step) = (2 * h, 3 * h, 4 * h);
        let mut base = 0;
        while base < block {
            for i in 0..h {
                let x0 = chunk[base + i];
                let x1 = chunk[base + i + h];
                let x2 = chunk[base + i + h2];
                let x3 = chunk[base + i + h3];
                let a0 = m61_add(x0, x1);
                let a1 = m61_sub(x0, x1);
                let a2 = m61_add(x2, x3);
                let a3 = m61_sub(x2, x3);
                chunk[base + i] = m61_add(a0, a2);
                chunk[base + i + h] = m61_add(a1, a3);
                chunk[base + i + h2] = m61_sub(a0, a2);
                chunk[base + i + h3] = m61_sub(a1, a3);
            }
            base += step;
        }
        h = step;
    }
    if h < block {
        let mut base = 0;
        while base < block {
            for i in 0..h {
                let a = chunk[base + i];
                let b = chunk[base + i + h];
                chunk[base + i] = m61_add(a, b);
                chunk[base + i + h] = m61_sub(a, b);
            }
            base += 2 * h;
        }
    }
}

#[inline]
pub fn m61_apply_signs_i8(v: &mut [u64], signs: &[i8]) {
    assert_eq!(v.len(), signs.len());
    for (x, &s) in v.iter_mut().zip(signs) {
        if s < 0 {
            *x = m61_neg(*x);
        }
    }
}

// ---- Q_STREAM (58-bit Proth) public SIMD dispatchers ----

#[inline]
pub fn qstream_dot_simd(a: &[u64], b: &[u64]) -> u64 {
    assert_eq!(a.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        return unsafe { avx2::qstream_dot_avx2(a, b) };
    }
    qstream_dot_scalar(a, b)
}

#[inline]
pub fn qstream_matvec_flat(mat: &[u64], rows: usize, cols: usize, x: &[u64], out: &mut [u64]) {
    assert_eq!(mat.len(), rows * cols);
    assert_eq!(x.len(), cols);
    assert_eq!(out.len(), rows);
    #[cfg(target_arch = "x86_64")]
    if cols >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_matvec_flat_avx2(mat, rows, cols, x, out) };
        return;
    }
    for r in 0..rows {
        out[r] = qstream_dot_simd(&mat[r * cols..(r + 1) * cols], x);
    }
}

#[inline]
pub fn qstream_horner_eval_multi(coeffs: &[u64], xs: &[u64], scale: Option<&[u64]>, out: &mut [u64]) {
    assert_eq!(xs.len(), out.len());
    if let Some(sc) = scale {
        assert_eq!(sc.len(), xs.len());
    }
    #[cfg(target_arch = "x86_64")]
    if xs.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_horner_eval_multi_avx2(coeffs, xs, scale, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if xs.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::qstream_horner_eval_multi_neon(coeffs, xs, scale, out) };
        return;
    }
    for i in 0..xs.len() {
        let x = xs[i];
        let mut acc = 0u64;
        for &c in coeffs.iter().rev() {
            acc = add_qstream(mul_qstream(acc, x), c);
        }
        out[i] = match scale {
            Some(sc) => mul_qstream(acc, sc[i]),
            None => acc,
        };
    }
}

#[inline]
pub fn qstream_pow_slice(bases: &[u64], exp: u64, out: &mut [u64]) {
    assert_eq!(bases.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if bases.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_pow_slice_avx2(bases, exp, out) };
        return;
    }
    for i in 0..bases.len() {
        out[i] = crate::stream_bridge::pow_qstream(bases[i], exp);
    }
}

#[inline]
pub fn qstream_sub_mul_scalar_assign(dst: &mut [u64], src: &[u64], s: u64) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_sub_mul_scalar_assign_avx2(dst, src, s) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if dst.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::qstream_sub_mul_scalar_assign_neon(dst, src, s) };
        return;
    }
    for (d, &x) in dst.iter_mut().zip(src) {
        *d = sub_qstream(*d, mul_qstream(x, s));
    }
}

#[inline]
pub fn qstream_mul_scalar_inplace(a: &mut [u64], s: u64) {
    #[cfg(target_arch = "x86_64")]
    if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_mul_scalar_inplace_avx2(a, s) };
        return;
    }
    for x in a.iter_mut() {
        *x = mul_qstream(*x, s);
    }
}

#[inline]
pub fn qstream_add_slice(a: &[u64], b: &[u64], out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    assert_eq!(b.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_add_slice_avx2(a, b, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::qstream_add_slice_neon(a, b, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = add_qstream(a[i], b[i]);
    }
}

#[inline]
pub fn qstream_sub_slice(a: &[u64], b: &[u64], out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    assert_eq!(b.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_sub_slice_avx2(a, b, out) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if out.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::qstream_sub_slice_neon(a, b, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = sub_qstream(a[i], b[i]);
    }
}

#[inline]
pub fn qstream_add_const_inplace(a: &mut [u64], c: u64) {
    if c == 0 {
        return;
    }
    #[cfg(target_arch = "x86_64")]
    if a.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_add_const_inplace_avx2(a, c) };
        return;
    }
    #[cfg(target_arch = "aarch64")]
    if a.len() >= 2 && std::arch::is_aarch64_feature_detected!("neon") {
        unsafe { neon::qstream_add_const_inplace_neon(a, c) };
        return;
    }
    for x in a.iter_mut() {
        *x = add_qstream(*x, c);
    }
}

#[inline]
pub fn qstream_mul_scalar_slice(a: &[u64], s: u64, out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_mul_scalar_slice_avx2(a, s, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = mul_qstream(a[i], s);
    }
}

#[inline]
pub fn qstream_mul_slice(a: &[u64], b: &[u64], out: &mut [u64]) {
    assert_eq!(a.len(), out.len());
    assert_eq!(b.len(), out.len());
    #[cfg(target_arch = "x86_64")]
    if out.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_mul_slice_avx2(a, b, out) };
        return;
    }
    for i in 0..out.len() {
        out[i] = mul_qstream(a[i], b[i]);
    }
}

#[inline]
pub fn qstream_mul_inplace(dst: &mut [u64], src: &[u64]) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if dst.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_mul_inplace_avx2(dst, src) };
        return;
    }
    for (d, &s) in dst.iter_mut().zip(src) {
        *d = mul_qstream(*d, s);
    }
}

#[inline]
pub fn qstream_mul_sub_const_inplace(acc: &mut [u64], xs: &[u64], c: u64) {
    assert_eq!(acc.len(), xs.len());
    #[cfg(target_arch = "x86_64")]
    if acc.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_mul_sub_const_inplace_avx2(acc, xs, c) };
        return;
    }
    for (a, &x) in acc.iter_mut().zip(xs) {
        *a = mul_qstream(*a, sub_qstream(x, c));
    }
}

#[inline]
fn m61_geom_sum_scalar(t: u64, dual_len: u64) -> u64 {
    debug_assert!(dual_len >= 1);
    let top = 63 - dual_len.leading_zeros();
    let mut g = 1u64;
    let mut pw = t;
    let mut b = top;
    while b > 0 {
        b -= 1;
        g = m61_mul(g, m61_add(1, pw));
        let bit_set = ((dual_len >> b) & 1) != 0;
        if b > 0 || bit_set {
            pw = m61_mul(pw, pw);
        }
        if bit_set {
            g = m61_add(g, pw);
            if b > 0 {
                pw = m61_mul(pw, t);
            }
        }
    }
    g
}

#[inline]
fn qstream_geom_sum_scalar(t: u64, dual_len: u64) -> u64 {
    debug_assert!(dual_len >= 1);
    let top = 63 - dual_len.leading_zeros();
    let mut g = 1u64;
    let mut pw = t;
    let mut b = top;
    while b > 0 {
        b -= 1;
        g = mul_qstream(g, add_qstream(1, pw));
        let bit_set = ((dual_len >> b) & 1) != 0;
        if b > 0 || bit_set {
            pw = mul_qstream(pw, pw);
        }
        if bit_set {
            g = add_qstream(g, pw);
            if b > 0 {
                pw = mul_qstream(pw, t);
            }
        }
    }
    g
}

/// Zero-inversion SCRAPE dual weights `out[j] = bary[j] * sum_{k=0}^{dual_len-1} (rho * xs[j])^k mod M61`.
#[inline]
pub fn m61_scrape_dual_weights(xs: &[u64], bary: &[u64], dual_len: u64, rho: u64, out: &mut [u64]) {
    assert_eq!(xs.len(), bary.len());
    assert_eq!(xs.len(), out.len());
    assert!(dual_len >= 1);
    #[cfg(target_arch = "x86_64")]
    if xs.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::m61_scrape_dual_weights_avx2(xs, bary, dual_len, rho, out) };
        return;
    }
    for i in 0..xs.len() {
        out[i] = m61_mul(bary[i], m61_geom_sum_scalar(m61_mul(xs[i], rho), dual_len));
    }
}

/// Allocation-free, inversion-free SCRAPE dual check dot product over `M61`.
#[inline]
pub fn m61_scrape_dual_dot(xs: &[u64], bary: &[u64], ys: &[u64], dual_len: u64, rho: u64) -> u64 {
    assert_eq!(xs.len(), bary.len());
    assert_eq!(xs.len(), ys.len());
    assert!(dual_len >= 1);
    #[cfg(target_arch = "x86_64")]
    if xs.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        return unsafe { avx2::m61_scrape_dual_dot_avx2(xs, bary, ys, dual_len, rho) };
    }
    let mut acc = 0u64;
    for i in 0..xs.len() {
        let g = m61_geom_sum_scalar(m61_mul(xs[i], rho), dual_len);
        acc = m61_add(acc, m61_mul(m61_mul(bary[i], ys[i]), g));
    }
    acc
}

/// Zero-inversion SCRAPE dual weights `out[j] = bary[j] * sum_{k=0}^{dual_len-1} (rho * xs[j])^k mod Q_STREAM`.
#[inline]
pub fn qstream_scrape_dual_weights(xs: &[u64], bary: &[u64], dual_len: u64, rho: u64, out: &mut [u64]) {
    assert_eq!(xs.len(), bary.len());
    assert_eq!(xs.len(), out.len());
    assert!(dual_len >= 1);
    #[cfg(target_arch = "x86_64")]
    if xs.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        unsafe { avx2::qstream_scrape_dual_weights_avx2(xs, bary, dual_len, rho, out) };
        return;
    }
    for i in 0..xs.len() {
        out[i] = mul_qstream(bary[i], qstream_geom_sum_scalar(mul_qstream(xs[i], rho), dual_len));
    }
}

/// Allocation-free, inversion-free SCRAPE dual check dot product over `Q_STREAM`.
#[inline]
pub fn qstream_scrape_dual_dot(xs: &[u64], bary: &[u64], ys: &[u64], dual_len: u64, rho: u64) -> u64 {
    assert_eq!(xs.len(), bary.len());
    assert_eq!(xs.len(), ys.len());
    assert!(dual_len >= 1);
    #[cfg(target_arch = "x86_64")]
    if xs.len() >= 4 && std::arch::is_x86_feature_detected!("avx2") {
        return unsafe { avx2::qstream_scrape_dual_dot_avx2(xs, bary, ys, dual_len, rho) };
    }
    let mut acc = 0u64;
    for i in 0..xs.len() {
        let g = qstream_geom_sum_scalar(mul_qstream(xs[i], rho), dual_len);
        acc = add_qstream(acc, mul_qstream(mul_qstream(bary[i], ys[i]), g));
    }
    acc
}

#[inline]
pub fn qstream_barycentric_denoms(xs: &[u64]) -> Vec<u64> {
    #[cfg(target_arch = "x86_64")]
    if xs.len() >= 8 && std::arch::is_x86_feature_detected!("avx2") {
        return unsafe { avx2::qstream_barycentric_denoms_avx2(xs) };
    }
    let n = xs.len();
    let mut denoms = vec![1u64; n];
    for j in 0..n {
        let mut prod = 1u64;
        for k in 0..n {
            if j != k {
                prod = mul_qstream(prod, sub_qstream(xs[j], xs[k]));
            }
        }
        denoms[j] = prod;
    }
    denoms
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::packed_pss::{m61_pow, FountainRng};
    use crate::stream_bridge::pow_qstream;

    #[test]
    fn simd_m61_and_qstream_bit_exact_parity_vs_scalar() {
        let mut rng = FountainRng::new(0x51_D061);
        for &len in &[1usize, 3, 4, 7, 15, 16, 17, 63, 64, 129, 256, 384] {
            let mut a: Vec<u64> = (0..len).map(|_| rng.next_m61()).collect();
            let mut b: Vec<u64> = (0..len).map(|_| rng.next_m61()).collect();
            if len >= 4 {
                a[0] = 0;
                b[0] = 0;
                a[1] = M61 - 1;
                b[1] = M61 - 1;
                a[2] = M61 - 1;
                b[2] = 1;
                a[3] = 1;
                b[3] = M61 - 1;
            }
            let s = M61 - 17;

            let mut out = vec![0u64; len];
            m61_add_slice(&a, &b, &mut out);
            assert_eq!(out, (0..len).map(|i| m61_add(a[i], b[i])).collect::<Vec<_>>());

            m61_sub_slice(&a, &b, &mut out);
            assert_eq!(out, (0..len).map(|i| m61_sub(a[i], b[i])).collect::<Vec<_>>());

            m61_add_const_slice(&a, s, &mut out);
            assert_eq!(out, a.iter().map(|&v| m61_add(v, s)).collect::<Vec<_>>());

            m61_sub_from_const_slice(s, &a, &mut out);
            assert_eq!(out, a.iter().map(|&v| m61_sub(s, v)).collect::<Vec<_>>());

            m61_mul_slice(&a, &b, &mut out);
            assert_eq!(out, (0..len).map(|i| m61_mul(a[i], b[i])).collect::<Vec<_>>());

            m61_mul_scalar_slice(&a, s, &mut out);
            assert_eq!(out, a.iter().map(|&v| m61_mul(v, s)).collect::<Vec<_>>());

            let mut d = a.clone();
            m61_add_mul_scalar_assign(&mut d, &b, s);
            assert_eq!(d, (0..len).map(|i| m61_add(a[i], m61_mul(b[i], s))).collect::<Vec<_>>());

            let mut d2 = a.clone();
            m61_sub_mul_scalar_assign(&mut d2, &b, s);
            assert_eq!(d2, (0..len).map(|i| m61_sub(a[i], m61_mul(b[i], s))).collect::<Vec<_>>());

            let mut d3 = a.clone();
            m61_fma_assign(&mut d3, &a, &b);
            assert_eq!(d3, (0..len).map(|i| m61_add(a[i], m61_mul(a[i], b[i]))).collect::<Vec<_>>());

            let mut d4 = b.clone();
            m61_sq_acc_assign(&mut d4, &a);
            assert_eq!(d4, (0..len).map(|i| m61_add(b[i], m61_mul(a[i], a[i]))).collect::<Vec<_>>());

            assert_eq!(m61_dot_simd(&a, &b), m61_dot_scalar(&a, &b));
            assert_eq!(
                m61_dot_diff(&a, &b, &d),
                (0..len).fold(0u64, |acc, i| m61_add(acc, m61_mul(a[i], m61_sub(b[i], d[i]))))
            );

            let coeffs: Vec<u64> = (0..19).map(|_| rng.next_m61()).collect();
            let mut horner_out = vec![0u64; len];
            m61_horner_eval_multi(&coeffs, &a, Some(&b), &mut horner_out);
            let horner_ref: Vec<u64> = (0..len)
                .map(|i| m61_mul(crate::packed_pss::poly_eval_m61(&coeffs, a[i]), b[i]))
                .collect();
            assert_eq!(horner_out, horner_ref);

            let mut pow_out = vec![0u64; len];
            m61_pow_slice(&a, 137, &mut pow_out);
            assert_eq!(pow_out, a.iter().map(|&v| m61_pow(v, 137)).collect::<Vec<_>>());

            // Q_STREAM vector parity
            let mut qa: Vec<u64> = (0..len).map(|_| rng.next_below(Q_STREAM)).collect();
            let mut qb: Vec<u64> = (0..len).map(|_| rng.next_below(Q_STREAM)).collect();
            if len >= 4 {
                qa[0] = 0;
                qb[0] = 0;
                qa[1] = Q_STREAM - 1;
                qb[1] = Q_STREAM - 1;
                qa[2] = Q_STREAM - 1;
                qb[2] = 1;
                qa[3] = 1;
                qb[3] = Q_STREAM - 1;
            }
            let qs = Q_STREAM - 19;
            assert_eq!(qstream_dot_simd(&qa, &qb), qstream_dot_scalar(&qa, &qb));

            let qcoeffs: Vec<u64> = (0..17).map(|_| rng.next_below(Q_STREAM)).collect();
            let mut qh_out = vec![0u64; len];
            qstream_horner_eval_multi(&qcoeffs, &qa, Some(&qb), &mut qh_out);
            let qh_ref: Vec<u64> = (0..len)
                .map(|i| {
                    let mut acc = 0u64;
                    for &c in qcoeffs.iter().rev() {
                        acc = add_qstream(mul_qstream(acc, qa[i]), c);
                    }
                    mul_qstream(acc, qb[i])
                })
                .collect();
            assert_eq!(qh_out, qh_ref);

            let mut qp_out = vec![0u64; len];
            qstream_pow_slice(&qa, 91, &mut qp_out);
            assert_eq!(qp_out, qa.iter().map(|&v| pow_qstream(v, 91)).collect::<Vec<_>>());

            let mut qd = qa.clone();
            qstream_sub_mul_scalar_assign(&mut qd, &qb, qs);
            assert_eq!(
                qd,
                (0..len).map(|i| sub_qstream(qa[i], mul_qstream(qb[i], qs))).collect::<Vec<_>>()
            );

            let mut q_mul_out = vec![0u64; len];
            qstream_mul_slice(&qa, &qb, &mut q_mul_out);
            assert_eq!(
                q_mul_out,
                (0..len).map(|i| mul_qstream(qa[i], qb[i])).collect::<Vec<_>>()
            );
            qstream_mul_scalar_slice(&qa, qs, &mut q_mul_out);
            assert_eq!(q_mul_out, qa.iter().map(|&v| mul_qstream(v, qs)).collect::<Vec<_>>());

            // SCRAPE zero-inversion binary-split geometric sum parity (including edge t == 0, t == 1, and odd/even D)
            for dual_len in [1u64, 2, 3, 5, 16, 25, 41] {
                let mut xs_edge = a.clone();
                if len >= 2 {
                    xs_edge[0] = 0;
                    xs_edge[1] = crate::packed_pss::m61_inv(s.max(1));
                }
                let rho_m = s.max(1);
                let mut w_got = vec![0u64; len];
                m61_scrape_dual_weights(&xs_edge, &b, dual_len, rho_m, &mut w_got);
                let w_ref: Vec<u64> = (0..len)
                    .map(|i| {
                        let t = m61_mul(xs_edge[i], rho_m);
                        let g = if t == 1 {
                            dual_len % M61
                        } else {
                            m61_mul(
                                m61_sub(crate::packed_pss::m61_pow(t, dual_len), 1),
                                crate::packed_pss::m61_inv(m61_sub(t, 1)),
                            )
                        };
                        m61_mul(b[i], g)
                    })
                    .collect();
                assert_eq!(w_got, w_ref);
                assert_eq!(m61_scrape_dual_dot(&xs_edge, &b, &a, dual_len, rho_m), m61_dot_scalar(&w_ref, &a));

                let mut qxs_edge = qa.clone();
                if len >= 2 {
                    qxs_edge[0] = 0;
                    qxs_edge[1] = crate::stream_bridge::inv_qstream(qs.max(1));
                }
                let rho_q = qs.max(1);
                let mut qw_got = vec![0u64; len];
                qstream_scrape_dual_weights(&qxs_edge, &qb, dual_len, rho_q, &mut qw_got);
                let qw_ref: Vec<u64> = (0..len)
                    .map(|i| {
                        let t = mul_qstream(qxs_edge[i], rho_q);
                        let g = if t == 1 {
                            dual_len % Q_STREAM
                        } else {
                            mul_qstream(
                                sub_qstream(pow_qstream(t, dual_len), 1),
                                crate::stream_bridge::inv_qstream(sub_qstream(t, 1)),
                            )
                        };
                        mul_qstream(qb[i], g)
                    })
                    .collect();
                assert_eq!(qw_got, qw_ref);
                assert_eq!(
                    qstream_scrape_dual_dot(&qxs_edge, &qb, &qa, dual_len, rho_q),
                    qstream_dot_scalar(&qw_ref, &qa)
                );
            }
        }
    }

    #[test]
    fn simd_m61_microbench_vs_scalar() {
        use std::hint::black_box;
        use std::time::Instant;

        let mut rng = FountainRng::new(0xB3_1C61);
        let n = 256usize;
        let l = 64usize;
        let a: Vec<u64> = (0..n).map(|_| rng.next_m61()).collect();
        let b: Vec<u64> = (0..n).map(|_| rng.next_m61()).collect();
        let mat: Vec<u64> = (0..n * l).map(|_| rng.next_m61()).collect();
        let x: Vec<u64> = (0..l).map(|_| rng.next_m61()).collect();
        let coeffs: Vec<u64> = (0..64).map(|_| rng.next_m61()).collect();
        let scale: Vec<u64> = (0..n).map(|_| rng.next_m61()).collect();

        // 1. m61_dot (len 256)
        let iters = 20_000usize;
        let t0 = Instant::now();
        let mut s_acc = 0u64;
        for _ in 0..iters {
            s_acc = m61_add(s_acc, m61_dot_scalar(black_box(&a), black_box(&b)));
        }
        let dt_dot_scalar = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;

        let t0 = Instant::now();
        let mut v_acc = 0u64;
        for _ in 0..iters {
            v_acc = m61_add(v_acc, m61_dot_simd(black_box(&a), black_box(&b)));
        }
        let dt_dot_simd = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;
        assert_eq!(s_acc, v_acc);

        // 2. m61_matvec_flat (256 x 64)
        let mv_iters = 1_500usize;
        let mut out_s = vec![0u64; n];
        let mut out_v = vec![0u64; n];
        let t0 = Instant::now();
        for _ in 0..mv_iters {
            for r in 0..n {
                out_s[r] = m61_dot_scalar(black_box(&mat[r * l..(r + 1) * l]), black_box(&x));
            }
            black_box(&mut out_s);
        }
        let dt_mv_scalar = t0.elapsed().as_secs_f64() * 1e6 / mv_iters as f64;

        let t0 = Instant::now();
        for _ in 0..mv_iters {
            m61_matvec_flat(black_box(&mat), n, l, black_box(&x), black_box(&mut out_v));
        }
        let dt_mv_simd = t0.elapsed().as_secs_f64() * 1e6 / mv_iters as f64;
        assert_eq!(out_s, out_v);

        // 3. m61_horner_eval_multi (deg 63 at 256 pts)
        let h_iters = 1_000usize;
        let t0 = Instant::now();
        for _ in 0..h_iters {
            for i in 0..n {
                let mut acc = 0u64;
                for &c in coeffs.iter().rev() {
                    acc = m61_add(m61_mul(acc, a[i]), c);
                }
                out_s[i] = m61_mul(acc, scale[i]);
            }
            black_box(&mut out_s);
        }
        let dt_h_scalar = t0.elapsed().as_secs_f64() * 1e6 / h_iters as f64;

        let t0 = Instant::now();
        for _ in 0..h_iters {
            m61_horner_eval_multi(black_box(&coeffs), black_box(&a), Some(black_box(&scale)), black_box(&mut out_v));
        }
        let dt_h_simd = t0.elapsed().as_secs_f64() * 1e6 / h_iters as f64;
        assert_eq!(out_s, out_v);

        // 4. m61_sub_mul_scalar_assign (len 256)
        let mut ds = a.clone();
        let mut dv = a.clone();
        let s_val = M61 - 12345;
        let t0 = Instant::now();
        for _ in 0..iters {
            for i in 0..n {
                ds[i] = m61_sub(ds[i], m61_mul(b[i], s_val));
            }
            black_box(&mut ds);
        }
        let dt_fnma_scalar = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;

        let t0 = Instant::now();
        for _ in 0..iters {
            m61_sub_mul_scalar_assign(black_box(&mut dv), black_box(&b), black_box(s_val));
        }
        let dt_fnma_simd = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;
        assert_eq!(ds, dv);

        // 5. qstream_matvec_flat (256 x 64) vs u128 scalar
        let qmat: Vec<u64> = (0..n * l).map(|_| rng.next_below(Q_STREAM)).collect();
        let qx: Vec<u64> = (0..l).map(|_| rng.next_below(Q_STREAM)).collect();
        let qcoeffs: Vec<u64> = (0..64).map(|_| rng.next_below(Q_STREAM)).collect();
        let qa: Vec<u64> = (0..n).map(|_| rng.next_below(Q_STREAM)).collect();
        let qscale: Vec<u64> = (0..n).map(|_| rng.next_below(Q_STREAM)).collect();

        let t0 = Instant::now();
        for _ in 0..mv_iters {
            for r in 0..n {
                out_s[r] = qstream_dot_scalar(black_box(&qmat[r * l..(r + 1) * l]), black_box(&qx));
            }
            black_box(&mut out_s);
        }
        let dt_qmv_scalar = t0.elapsed().as_secs_f64() * 1e6 / mv_iters as f64;

        let t0 = Instant::now();
        for _ in 0..mv_iters {
            qstream_matvec_flat(black_box(&qmat), n, l, black_box(&qx), black_box(&mut out_v));
        }
        let dt_qmv_simd = t0.elapsed().as_secs_f64() * 1e6 / mv_iters as f64;
        assert_eq!(out_s, out_v);

        // 6. qstream_horner_eval_multi (deg 63 at 256 pts) vs scalar mul_qstream
        let t0 = Instant::now();
        for _ in 0..h_iters {
            for i in 0..n {
                let mut acc = 0u64;
                for &c in qcoeffs.iter().rev() {
                    acc = add_qstream(mul_qstream(acc, qa[i]), c);
                }
                out_s[i] = mul_qstream(acc, qscale[i]);
            }
            black_box(&mut out_s);
        }
        let dt_qh_scalar = t0.elapsed().as_secs_f64() * 1e6 / h_iters as f64;

        let t0 = Instant::now();
        for _ in 0..h_iters {
            qstream_horner_eval_multi(
                black_box(&qcoeffs),
                black_box(&qa),
                Some(black_box(&qscale)),
                black_box(&mut out_v),
            );
        }
        let dt_qh_simd = t0.elapsed().as_secs_f64() * 1e6 / h_iters as f64;
        assert_eq!(out_s, out_v);

        eprintln!(
            "share_fountain::simd_m61 microbench (N={n}, l={l}):\n  m61_dot(256):          scalar={dt_dot_scalar:.3} us  simd={dt_dot_simd:.3} us  ({:.2}x)\n  m61_matvec(256x64):    scalar={dt_mv_scalar:.3} us  simd={dt_mv_simd:.3} us  ({:.2}x)\n  m61_horner(64x256):    scalar={dt_h_scalar:.3} us  simd={dt_h_simd:.3} us  ({:.2}x)\n  m61_sub_mul_s(256):    scalar={dt_fnma_scalar:.3} us  simd={dt_fnma_simd:.3} us  ({:.2}x)\n  qstream_matvec(256x64):scalar={dt_qmv_scalar:.3} us  simd={dt_qmv_simd:.3} us  ({:.2}x)\n  qstream_horner(64x256):scalar={dt_qh_scalar:.3} us  simd={dt_qh_simd:.3} us  ({:.2}x)",
            dt_dot_scalar / dt_dot_simd,
            dt_mv_scalar / dt_mv_simd,
            dt_h_scalar / dt_h_simd,
            dt_fnma_scalar / dt_fnma_simd,
            dt_qmv_scalar / dt_qmv_simd,
            dt_qh_scalar / dt_qh_simd,
        );
    }
}

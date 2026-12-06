//! The Mersenne field `M31 = 2^31 - 1`, a deterministic XOF, and dense matrices over the field.
//!
//! ## Lazy reduction
//! A product of two canonical elements is below `2^62`. [`fold`] maps any `u64` to a congruent value
//! below `2^34`, and `2^34 + 3 * 2^62 < 2^64`, so an accumulator can take three products between folds.
//! The kernels below ([`dot`], [`lincomb`], [`matmul`]) are built on that step alone: their inner loops
//! are straight-line multiply-adds over independent lanes, with no data-dependent branch. They add with
//! `wrapping_*` because the bound above, not a runtime check, rules overflow out: an overflow check per
//! multiply-add would put a branch back into every lane and stop vectorization.
//!
//! On `x86_64` the same kernels are also compiled with AVX2 enabled and chosen at run time when the CPU
//! has it (four `u64` lanes per `vpmuludq` instead of SSE2's two); results are identical either way.

use alloc::vec;
use alloc::vec::Vec;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{Shake256, Shake256Reader};
use zeroize::Zeroize;

pub const P: u32 = 2_147_483_647;

#[inline]
pub fn fadd(a: u32, b: u32) -> u32 {
    let s = a.wrapping_add(b);
    s.min(s.wrapping_sub(P))
}
#[inline]
pub fn fsub(a: u32, b: u32) -> u32 {
    let d = a.wrapping_sub(b);
    d.min(d.wrapping_add(P))
}
#[inline]
pub fn fneg(a: u32) -> u32 {
    if a == 0 { 0 } else { P - a }
}
#[inline]
pub fn fred(x: u64) -> u32 {
    let y = fold(fold(x));
    if y >= P as u64 { (y - P as u64) as u32 } else { y as u32 }
}
/// Full `32 x 32 -> 64`-bit product (one `pmuludq` lane).
#[inline(always)]
fn mul(a: u32, b: u32) -> u64 {
    (a as u64).wrapping_mul(b as u64)
}
/// One lazy-reduction step: congruent to `x` and below `2^34`.
#[inline(always)]
fn fold(x: u64) -> u64 {
    (x & P as u64).wrapping_add(x >> 31)
}
/// Adds up to three products of canonical elements to a folded accumulator and folds again.
#[inline(always)]
fn mac<const N: usize>(acc: u64, products: [u64; N]) -> u64 {
    const { assert!(N <= 3) };
    fold(products.iter().fold(acc, |s, &p| s.wrapping_add(p)))
}
#[inline]
pub fn fmul(a: u32, b: u32) -> u32 {
    fred(a as u64 * b as u64)
}
pub fn fpow(mut a: u32, mut e: u64) -> u32 {
    let mut r = 1u32;
    while e > 0 {
        if e & 1 == 1 {
            r = fmul(r, a);
        }
        a = fmul(a, a);
        e >>= 1;
    }
    r
}
/// Multiplicative inverse; `a` must be nonzero.
pub fn finv(a: u32) -> u32 {
    assert!(a != 0, "inverse of zero");
    fpow(a, P as u64 - 2)
}
/// Inverts every element of `xs` in place with a single [`finv`] and `3 (n - 1)` multiplications
/// (Montgomery's trick). Every element must be nonzero.
pub fn batch_finv(xs: &mut [u32]) {
    let mut prefix = Vec::with_capacity(xs.len());
    let mut acc = 1u32;
    for &x in xs.iter() {
        assert!(x != 0, "inverse of zero");
        prefix.push(acc);
        acc = fmul(acc, x);
    }
    let mut inv = finv(acc);
    for (x, &pre) in xs.iter_mut().zip(&prefix).rev() {
        let xi = *x;
        *x = fmul(inv, pre);
        inv = fmul(inv, xi);
    }
}
/// `[1, a, a^2, ..., a^(n-1)]`.
pub fn powers(a: u32, n: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(n);
    let mut p = 1u32;
    for _ in 0..n {
        out.push(p);
        p = fmul(p, a);
    }
    out
}
/// Lift a signed integer into `[0, P)`.
#[inline]
pub fn lift(i: i64) -> u32 {
    i.rem_euclid(P as i64) as u32
}
/// Centered representative in `(-P/2, P/2]`.
#[inline]
pub fn centered(x: u32) -> i64 {
    if x > P / 2 { x as i64 - P as i64 } else { x as i64 }
}

#[cfg(target_arch = "x86_64")]
cpufeatures::new!(cpu_avx2, "avx2");

/// Explicit AVX2 register-blocked `M31` kernels; call only after `cpu_avx2::get()`.
#[cfg(target_arch = "x86_64")]
mod avx2 {
    use alloc::vec;
    use alloc::vec::Vec;
    use core::arch::x86_64::*;
    use super::{fold, fred, mac, mul, Mat, P};

    /// One lazy M31 fold on four `u64` lanes: maps any `u64` into `[0, 2^34)`.
    #[inline(always)]
    unsafe fn fold_epi64(x: __m256i, vp: __m256i) -> __m256i {
        _mm256_add_epi64(_mm256_and_si256(x, vp), _mm256_srli_epi64::<31>(x))
    }

    /// Canonicalize four even-lane and four odd-lane `u64` accumulators into eight packed `M31` `u32`s.
    #[inline(always)]
    unsafe fn fred_8(acc_e: __m256i, acc_o: __m256i, vp: __m256i) -> __m256i {
        let e = fold_epi64(fold_epi64(acc_e, vp), vp);
        let o = fold_epi64(fold_epi64(acc_o, vp), vp);
        let ec = _mm256_min_epu32(e, _mm256_sub_epi32(e, vp));
        let oc = _mm256_min_epu32(o, _mm256_sub_epi32(o, vp));
        _mm256_or_si256(ec, _mm256_slli_epi64::<32>(oc))
    }

    #[target_feature(enable = "avx2")]
    pub(super) fn dot(a: &[u32], b: &[u32]) -> u32 {
        unsafe {
            let n = a.len();
            let pa = a.as_ptr();
            let pb = b.as_ptr();
            let vp = _mm256_set1_epi64x(P as i64);
            let mut e0 = _mm256_setzero_si256();
            let mut o0 = _mm256_setzero_si256();
            let mut e1 = _mm256_setzero_si256();
            let mut o1 = _mm256_setzero_si256();
            let mut i = 0usize;

            while i + 48 <= n {
                let a0 = _mm256_loadu_si256(pa.add(i) as *const __m256i);
                let b0 = _mm256_loadu_si256(pb.add(i) as *const __m256i);
                let a1 = _mm256_loadu_si256(pa.add(i + 8) as *const __m256i);
                let b1 = _mm256_loadu_si256(pb.add(i + 8) as *const __m256i);
                let a2 = _mm256_loadu_si256(pa.add(i + 16) as *const __m256i);
                let b2 = _mm256_loadu_si256(pb.add(i + 16) as *const __m256i);
                let a3 = _mm256_loadu_si256(pa.add(i + 24) as *const __m256i);
                let b3 = _mm256_loadu_si256(pb.add(i + 24) as *const __m256i);
                let a4 = _mm256_loadu_si256(pa.add(i + 32) as *const __m256i);
                let b4 = _mm256_loadu_si256(pb.add(i + 32) as *const __m256i);
                let a5 = _mm256_loadu_si256(pa.add(i + 40) as *const __m256i);
                let b5 = _mm256_loadu_si256(pb.add(i + 40) as *const __m256i);

                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(a0, b0));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a0), _mm256_srli_epi64::<32>(b0)));
                e1 = _mm256_add_epi64(e1, _mm256_mul_epu32(a1, b1));
                o1 = _mm256_add_epi64(o1, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a1), _mm256_srli_epi64::<32>(b1)));

                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(a2, b2));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a2), _mm256_srli_epi64::<32>(b2)));
                e1 = _mm256_add_epi64(e1, _mm256_mul_epu32(a3, b3));
                o1 = _mm256_add_epi64(o1, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a3), _mm256_srli_epi64::<32>(b3)));

                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(a4, b4));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a4), _mm256_srli_epi64::<32>(b4)));
                e1 = _mm256_add_epi64(e1, _mm256_mul_epu32(a5, b5));
                o1 = _mm256_add_epi64(o1, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a5), _mm256_srli_epi64::<32>(b5)));

                e0 = fold_epi64(e0, vp);
                o0 = fold_epi64(o0, vp);
                e1 = fold_epi64(e1, vp);
                o1 = fold_epi64(o1, vp);
                i += 48;
            }
            while i + 24 <= n {
                let a0 = _mm256_loadu_si256(pa.add(i) as *const __m256i);
                let b0 = _mm256_loadu_si256(pb.add(i) as *const __m256i);
                let a1 = _mm256_loadu_si256(pa.add(i + 8) as *const __m256i);
                let b1 = _mm256_loadu_si256(pb.add(i + 8) as *const __m256i);
                let a2 = _mm256_loadu_si256(pa.add(i + 16) as *const __m256i);
                let b2 = _mm256_loadu_si256(pb.add(i + 16) as *const __m256i);
                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(a0, b0));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a0), _mm256_srli_epi64::<32>(b0)));
                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(a1, b1));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a1), _mm256_srli_epi64::<32>(b1)));
                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(a2, b2));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a2), _mm256_srli_epi64::<32>(b2)));
                e0 = fold_epi64(e0, vp);
                o0 = fold_epi64(o0, vp);
                i += 24;
            }
            while i + 8 <= n {
                let a0 = _mm256_loadu_si256(pa.add(i) as *const __m256i);
                let b0 = _mm256_loadu_si256(pb.add(i) as *const __m256i);
                e0 = fold_epi64(_mm256_add_epi64(e0, _mm256_mul_epu32(a0, b0)), vp);
                o0 = fold_epi64(
                    _mm256_add_epi64(o0, _mm256_mul_epu32(_mm256_srli_epi64::<32>(a0), _mm256_srli_epi64::<32>(b0))),
                    vp,
                );
                i += 8;
            }
            let sum_v = _mm256_add_epi64(_mm256_add_epi64(e0, o0), _mm256_add_epi64(e1, o1));
            let mut lanes = [0u64; 4];
            _mm256_storeu_si256(lanes.as_mut_ptr() as *mut __m256i, sum_v);
            let mut acc = fold(
                lanes[0]
                    .wrapping_add(lanes[1])
                    .wrapping_add(lanes[2])
                    .wrapping_add(lanes[3]),
            );
            while i < n {
                acc = mac(acc, [mul(*pa.add(i), *pb.add(i))]);
                i += 1;
            }
            fred(acc)
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) fn lincomb(out: &mut [u32], terms: &[(u32, &[u32])]) {
        unsafe {
            let n = out.len();
            if terms.is_empty() {
                out.fill(0);
                return;
            }
            let vp = _mm256_set1_epi64x(P as i64);
            let po = out.as_mut_ptr();
            let mut j = 0usize;

            // Keep 16 output columns in 4 YMM registers across ALL terms (zero stack `acc` traffic).
            while j + 16 <= n {
                let mut e0 = _mm256_setzero_si256();
                let mut o0 = _mm256_setzero_si256();
                let mut e1 = _mm256_setzero_si256();
                let mut o1 = _mm256_setzero_si256();
                for ch in terms.chunks(3) {
                    for &(c, v) in ch {
                        let cv = _mm256_set1_epi64x(c as i64);
                        let p = v.as_ptr().add(j);
                        let v0 = _mm256_loadu_si256(p as *const __m256i);
                        let v1 = _mm256_loadu_si256(p.add(8) as *const __m256i);
                        e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(cv, v0));
                        o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(cv, _mm256_srli_epi64::<32>(v0)));
                        e1 = _mm256_add_epi64(e1, _mm256_mul_epu32(cv, v1));
                        o1 = _mm256_add_epi64(o1, _mm256_mul_epu32(cv, _mm256_srli_epi64::<32>(v1)));
                    }
                    e0 = fold_epi64(e0, vp);
                    o0 = fold_epi64(o0, vp);
                    e1 = fold_epi64(e1, vp);
                    o1 = fold_epi64(o1, vp);
                }
                _mm256_storeu_si256(po.add(j) as *mut __m256i, fred_8(e0, o0, vp));
                _mm256_storeu_si256(po.add(j + 8) as *mut __m256i, fred_8(e1, o1, vp));
                j += 16;
            }
            while j + 8 <= n {
                let mut e0 = _mm256_setzero_si256();
                let mut o0 = _mm256_setzero_si256();
                for ch in terms.chunks(3) {
                    for &(c, v) in ch {
                        let cv = _mm256_set1_epi64x(c as i64);
                        let v0 = _mm256_loadu_si256(v.as_ptr().add(j) as *const __m256i);
                        e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(cv, v0));
                        o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(cv, _mm256_srli_epi64::<32>(v0)));
                    }
                    e0 = fold_epi64(e0, vp);
                    o0 = fold_epi64(o0, vp);
                }
                _mm256_storeu_si256(po.add(j) as *mut __m256i, fred_8(e0, o0, vp));
                j += 8;
            }
            while j < n {
                let mut acc = 0u64;
                for ch in terms.chunks(3) {
                    for &(c, v) in ch {
                        acc = acc.wrapping_add(mul(c, *v.as_ptr().add(j)));
                    }
                    acc = fold(acc);
                }
                *po.add(j) = fred(acc);
                j += 1;
            }
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) fn add_slices_into(dst: &mut [u32], a: &[u32], b: &[u32]) {
        unsafe {
            let n = dst.len();
            let pd = dst.as_mut_ptr();
            let pa = a.as_ptr();
            let pb = b.as_ptr();
            let vp = _mm256_set1_epi32(P as i32);
            let mut i = 0usize;
            while i + 8 <= n {
                let va = _mm256_loadu_si256(pa.add(i) as *const __m256i);
                let vb = _mm256_loadu_si256(pb.add(i) as *const __m256i);
                let s = _mm256_add_epi32(va, vb);
                let r = _mm256_min_epu32(s, _mm256_sub_epi32(s, vp));
                _mm256_storeu_si256(pd.add(i) as *mut __m256i, r);
                i = i.wrapping_add(8);
            }
            while i < n {
                *pd.add(i) = super::fadd(*pa.add(i), *pb.add(i));
                i = i.wrapping_add(1);
            }
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) fn add_assign(dst: &mut [u32], src: &[u32]) {
        unsafe {
            let n = dst.len();
            let pd = dst.as_mut_ptr();
            let ps = src.as_ptr();
            let vp = _mm256_set1_epi32(P as i32);
            let mut i = 0usize;
            while i + 8 <= n {
                let a = _mm256_loadu_si256(pd.add(i) as *const __m256i);
                let b = _mm256_loadu_si256(ps.add(i) as *const __m256i);
                let s = _mm256_add_epi32(a, b);
                let r = _mm256_min_epu32(s, _mm256_sub_epi32(s, vp));
                _mm256_storeu_si256(pd.add(i) as *mut __m256i, r);
                i += 8;
            }
            while i < n {
                *pd.add(i) = super::fadd(*pd.add(i), *ps.add(i));
                i += 1;
            }
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) fn sub_assign(dst: &mut [u32], src: &[u32]) {
        unsafe {
            let n = dst.len();
            let pd = dst.as_mut_ptr();
            let ps = src.as_ptr();
            let vp = _mm256_set1_epi32(P as i32);
            let mut i = 0usize;
            while i + 8 <= n {
                let a = _mm256_loadu_si256(pd.add(i) as *const __m256i);
                let b = _mm256_loadu_si256(ps.add(i) as *const __m256i);
                let d = _mm256_sub_epi32(a, b);
                let r = _mm256_min_epu32(d, _mm256_add_epi32(d, vp));
                _mm256_storeu_si256(pd.add(i) as *mut __m256i, r);
                i += 8;
            }
            while i < n {
                *pd.add(i) = super::fsub(*pd.add(i), *ps.add(i));
                i += 1;
            }
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) fn axpy(dst: &mut [u32], s: u32, src: &[u32]) {
        unsafe {
            let n = dst.len();
            let pd = dst.as_mut_ptr();
            let ps = src.as_ptr();
            let vp = _mm256_set1_epi64x(P as i64);
            let vs = _mm256_set1_epi64x(s as i64);
            let mut i = 0usize;
            while i + 8 <= n {
                let a = _mm256_loadu_si256(pd.add(i) as *const __m256i);
                let b = _mm256_loadu_si256(ps.add(i) as *const __m256i);
                let ae = _mm256_and_si256(a, vp);
                let ao = _mm256_srli_epi64::<32>(a);
                let bo = _mm256_srli_epi64::<32>(b);
                let re = _mm256_add_epi64(ae, _mm256_mul_epu32(vs, b));
                let ro = _mm256_add_epi64(ao, _mm256_mul_epu32(vs, bo));
                _mm256_storeu_si256(pd.add(i) as *mut __m256i, fred_8(re, ro, vp));
                i += 8;
            }
            while i < n {
                *pd.add(i) = fred((*pd.add(i) as u64).wrapping_add(mul(s, *ps.add(i))));
                i += 1;
            }
        }
    }

    /// 4x8 register-blocked microkernel over an L1-resident packed `B` micro-panel `bp[0..kl][0..8]`.
    /// Accumulators stay in 8 YMM registers across all `kl` steps (zero L1 acc loads/stores).
    #[inline(always)]
    unsafe fn kernel_4x8_packed(
        kl: usize,
        a0: *const u32,
        a1: *const u32,
        a2: *const u32,
        a3: *const u32,
        bp: *const u32,
        acc_ptr: *mut u64,
    ) {
        let vp = _mm256_set1_epi64x(P as i64);
        let mut e0 = _mm256_loadu_si256(acc_ptr as *const __m256i);
        let mut o0 = _mm256_loadu_si256(acc_ptr.add(4) as *const __m256i);
        let mut e1 = _mm256_loadu_si256(acc_ptr.add(8) as *const __m256i);
        let mut o1 = _mm256_loadu_si256(acc_ptr.add(12) as *const __m256i);
        let mut e2 = _mm256_loadu_si256(acc_ptr.add(16) as *const __m256i);
        let mut o2 = _mm256_loadu_si256(acc_ptr.add(20) as *const __m256i);
        let mut e3 = _mm256_loadu_si256(acc_ptr.add(24) as *const __m256i);
        let mut o3 = _mm256_loadu_si256(acc_ptr.add(28) as *const __m256i);

        let mut k = 0usize;
        let mut bp_cur = bp;
        while k.wrapping_add(3) <= kl {
            // Unrolled 3 k-steps between lazy folds (3 * 2^62 + 2^34 < 2^64); wrapping_add avoids overflow branches.
            for t in 0..3usize {
                let kt = k.wrapping_add(t);
                let bv = _mm256_loadu_si256(bp_cur as *const __m256i);
                let bo = _mm256_srli_epi64::<32>(bv);
                bp_cur = bp_cur.add(8);

                let av0 = _mm256_set1_epi64x(*a0.add(kt) as i64);
                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(av0, bv));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(av0, bo));

                let av1 = _mm256_set1_epi64x(*a1.add(kt) as i64);
                e1 = _mm256_add_epi64(e1, _mm256_mul_epu32(av1, bv));
                o1 = _mm256_add_epi64(o1, _mm256_mul_epu32(av1, bo));

                let av2 = _mm256_set1_epi64x(*a2.add(kt) as i64);
                e2 = _mm256_add_epi64(e2, _mm256_mul_epu32(av2, bv));
                o2 = _mm256_add_epi64(o2, _mm256_mul_epu32(av2, bo));

                let av3 = _mm256_set1_epi64x(*a3.add(kt) as i64);
                e3 = _mm256_add_epi64(e3, _mm256_mul_epu32(av3, bv));
                o3 = _mm256_add_epi64(o3, _mm256_mul_epu32(av3, bo));
            }
            e0 = fold_epi64(e0, vp);
            o0 = fold_epi64(o0, vp);
            e1 = fold_epi64(e1, vp);
            o1 = fold_epi64(o1, vp);
            e2 = fold_epi64(e2, vp);
            o2 = fold_epi64(o2, vp);
            e3 = fold_epi64(e3, vp);
            o3 = fold_epi64(o3, vp);
            k = k.wrapping_add(3);
        }
        if k < kl {
            while k < kl {
                let bv = _mm256_loadu_si256(bp_cur as *const __m256i);
                let bo = _mm256_srli_epi64::<32>(bv);
                bp_cur = bp_cur.add(8);
                let av0 = _mm256_set1_epi64x(*a0.add(k) as i64);
                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(av0, bv));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(av0, bo));
                let av1 = _mm256_set1_epi64x(*a1.add(k) as i64);
                e1 = _mm256_add_epi64(e1, _mm256_mul_epu32(av1, bv));
                o1 = _mm256_add_epi64(o1, _mm256_mul_epu32(av1, bo));
                let av2 = _mm256_set1_epi64x(*a2.add(k) as i64);
                e2 = _mm256_add_epi64(e2, _mm256_mul_epu32(av2, bv));
                o2 = _mm256_add_epi64(o2, _mm256_mul_epu32(av2, bo));
                let av3 = _mm256_set1_epi64x(*a3.add(k) as i64);
                e3 = _mm256_add_epi64(e3, _mm256_mul_epu32(av3, bv));
                o3 = _mm256_add_epi64(o3, _mm256_mul_epu32(av3, bo));
                k = k.wrapping_add(1);
            }
            e0 = fold_epi64(e0, vp);
            o0 = fold_epi64(o0, vp);
            e1 = fold_epi64(e1, vp);
            o1 = fold_epi64(o1, vp);
            e2 = fold_epi64(e2, vp);
            o2 = fold_epi64(o2, vp);
            e3 = fold_epi64(e3, vp);
            o3 = fold_epi64(o3, vp);
        }

        _mm256_storeu_si256(acc_ptr as *mut __m256i, e0);
        _mm256_storeu_si256(acc_ptr.add(4) as *mut __m256i, o0);
        _mm256_storeu_si256(acc_ptr.add(8) as *mut __m256i, e1);
        _mm256_storeu_si256(acc_ptr.add(12) as *mut __m256i, o1);
        _mm256_storeu_si256(acc_ptr.add(16) as *mut __m256i, e2);
        _mm256_storeu_si256(acc_ptr.add(20) as *mut __m256i, o2);
        _mm256_storeu_si256(acc_ptr.add(24) as *mut __m256i, e3);
        _mm256_storeu_si256(acc_ptr.add(28) as *mut __m256i, o3);
    }

    #[inline(always)]
    unsafe fn kernel_1x8_packed(kl: usize, a0: *const u32, bp: *const u32, acc_ptr: *mut u64) {
        let vp = _mm256_set1_epi64x(P as i64);
        let mut e0 = _mm256_loadu_si256(acc_ptr as *const __m256i);
        let mut o0 = _mm256_loadu_si256(acc_ptr.add(4) as *const __m256i);
        let mut k = 0usize;
        while k + 3 <= kl {
            for t in 0..3usize {
                let kt = k + t;
                let bv = _mm256_loadu_si256(bp.add(kt * 8) as *const __m256i);
                let bo = _mm256_srli_epi64::<32>(bv);
                let av0 = _mm256_set1_epi64x(*a0.add(kt) as i64);
                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(av0, bv));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(av0, bo));
            }
            e0 = fold_epi64(e0, vp);
            o0 = fold_epi64(o0, vp);
            k += 3;
        }
        if k < kl {
            while k < kl {
                let bv = _mm256_loadu_si256(bp.add(k * 8) as *const __m256i);
                let bo = _mm256_srli_epi64::<32>(bv);
                let av0 = _mm256_set1_epi64x(*a0.add(k) as i64);
                e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(av0, bv));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(av0, bo));
                k += 1;
            }
            e0 = fold_epi64(e0, vp);
            o0 = fold_epi64(o0, vp);
        }
        _mm256_storeu_si256(acc_ptr as *mut __m256i, e0);
        _mm256_storeu_si256(acc_ptr.add(4) as *mut __m256i, o0);
    }

    /// Streaming row-major `B` matmul for thin `A` (`a.r <= 8`, e.g., `4 x 5120 * 5120 x 17408`).
    /// Eliminates TLB/DRAM thrashing by streaming contiguous `JB`-wide strips of `B` row-by-row,
    /// unrolling `k += 6` (2 folds) per sweep over an L2-resident `acc` tile.
    #[target_feature(enable = "avx2")]
    unsafe fn matmul_thin_a(a: &Mat, b: &Mat, out: &mut Mat) {
        const JB: usize = 2048; // 4 rows * 2048 * 8 B = 64 KiB in L2; 8 KiB = 2 contiguous pages per B row
        let (m, kd, n) = (a.r, a.c, b.c);
        let vp = _mm256_set1_epi64x(P as i64);
        let pb = b.d.as_ptr();
        let po = out.d.as_mut_ptr();

        // Accumulator layout for a chunk of `mr <= 4` rows and `jb_vecs = ceil(jl/8)` 8-col groups:
        // `acc[(v * mr + r) * 8 .. +8]` holds `[e0..e3, o0..o3]` so all `mr` rows of one 8-col group are adjacent!
        let mut acc = vec![0u64; 4 * JB];

        let mut i0 = 0usize;
        while i0 < m {
            let mr = (m - i0).min(4);
            let mut j0 = 0usize;
            while j0 < n {
                let jl = JB.min(n - j0);
                let j_vec = jl & !7usize;
                let n_vecs = j_vec / 8;

                if n_vecs > 0 {
                    acc[..n_vecs * mr * 8].fill(0);
                    let pacc = acc.as_mut_ptr();

                    if mr == 4 {
                        let a0 = a.row(i0).as_ptr();
                        let a1 = a.row(i0 + 1).as_ptr();
                        let a2 = a.row(i0 + 2).as_ptr();
                        let a3 = a.row(i0 + 3).as_ptr();
                        let mut k = 0usize;
                        while k + 6 <= kd {
                            let c0: [__m256i; 6] = core::array::from_fn(|t| _mm256_set1_epi64x(*a0.add(k + t) as i64));
                            let c1: [__m256i; 6] = core::array::from_fn(|t| _mm256_set1_epi64x(*a1.add(k + t) as i64));
                            let c2: [__m256i; 6] = core::array::from_fn(|t| _mm256_set1_epi64x(*a2.add(k + t) as i64));
                            let c3: [__m256i; 6] = core::array::from_fn(|t| _mm256_set1_epi64x(*a3.add(k + t) as i64));
                            let br0 = pb.add(k * n + j0);
                            let br1 = pb.add((k + 1) * n + j0);
                            let br2 = pb.add((k + 2) * n + j0);
                            let br3 = pb.add((k + 3) * n + j0);
                            let br4 = pb.add((k + 4) * n + j0);
                            let br5 = pb.add((k + 5) * n + j0);

                            for v in 0..n_vecs {
                                let off = v * 8;
                                let ap = pacc.add(v * 32);
                                let mut e0 = _mm256_loadu_si256(ap as *const __m256i);
                                let mut o0 = _mm256_loadu_si256(ap.add(4) as *const __m256i);
                                let mut e1 = _mm256_loadu_si256(ap.add(8) as *const __m256i);
                                let mut o1 = _mm256_loadu_si256(ap.add(12) as *const __m256i);
                                let mut e2 = _mm256_loadu_si256(ap.add(16) as *const __m256i);
                                let mut o2 = _mm256_loadu_si256(ap.add(20) as *const __m256i);
                                let mut e3 = _mm256_loadu_si256(ap.add(24) as *const __m256i);
                                let mut o3 = _mm256_loadu_si256(ap.add(28) as *const __m256i);

                                let brs = [br0, br1, br2, br3, br4, br5];
                                for g in 0..2usize {
                                    for s in 0..3usize {
                                        let t = g * 3 + s;
                                        let bv = _mm256_loadu_si256(brs[t].add(off) as *const __m256i);
                                        let bo = _mm256_srli_epi64::<32>(bv);
                                        e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(c0[t], bv));
                                        o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(c0[t], bo));
                                        e1 = _mm256_add_epi64(e1, _mm256_mul_epu32(c1[t], bv));
                                        o1 = _mm256_add_epi64(o1, _mm256_mul_epu32(c1[t], bo));
                                        e2 = _mm256_add_epi64(e2, _mm256_mul_epu32(c2[t], bv));
                                        o2 = _mm256_add_epi64(o2, _mm256_mul_epu32(c2[t], bo));
                                        e3 = _mm256_add_epi64(e3, _mm256_mul_epu32(c3[t], bv));
                                        o3 = _mm256_add_epi64(o3, _mm256_mul_epu32(c3[t], bo));
                                    }
                                    e0 = fold_epi64(e0, vp);
                                    o0 = fold_epi64(o0, vp);
                                    e1 = fold_epi64(e1, vp);
                                    o1 = fold_epi64(o1, vp);
                                    e2 = fold_epi64(e2, vp);
                                    o2 = fold_epi64(o2, vp);
                                    e3 = fold_epi64(e3, vp);
                                    o3 = fold_epi64(o3, vp);
                                }
                                _mm256_storeu_si256(ap as *mut __m256i, e0);
                                _mm256_storeu_si256(ap.add(4) as *mut __m256i, o0);
                                _mm256_storeu_si256(ap.add(8) as *mut __m256i, e1);
                                _mm256_storeu_si256(ap.add(12) as *mut __m256i, o1);
                                _mm256_storeu_si256(ap.add(16) as *mut __m256i, e2);
                                _mm256_storeu_si256(ap.add(20) as *mut __m256i, o2);
                                _mm256_storeu_si256(ap.add(24) as *mut __m256i, e3);
                                _mm256_storeu_si256(ap.add(28) as *mut __m256i, o3);
                            }
                            k += 6;
                        }
                        while k < kd {
                            let step = (kd - k).min(3);
                            let c0: [__m256i; 3] = core::array::from_fn(|t| {
                                if t < step { _mm256_set1_epi64x(*a0.add(k + t) as i64) } else { _mm256_setzero_si256() }
                            });
                            let c1: [__m256i; 3] = core::array::from_fn(|t| {
                                if t < step { _mm256_set1_epi64x(*a1.add(k + t) as i64) } else { _mm256_setzero_si256() }
                            });
                            let c2: [__m256i; 3] = core::array::from_fn(|t| {
                                if t < step { _mm256_set1_epi64x(*a2.add(k + t) as i64) } else { _mm256_setzero_si256() }
                            });
                            let c3: [__m256i; 3] = core::array::from_fn(|t| {
                                if t < step { _mm256_set1_epi64x(*a3.add(k + t) as i64) } else { _mm256_setzero_si256() }
                            });
                            for v in 0..n_vecs {
                                let off = v * 8;
                                let ap = pacc.add(v * 32);
                                let mut e0 = _mm256_loadu_si256(ap as *const __m256i);
                                let mut o0 = _mm256_loadu_si256(ap.add(4) as *const __m256i);
                                let mut e1 = _mm256_loadu_si256(ap.add(8) as *const __m256i);
                                let mut o1 = _mm256_loadu_si256(ap.add(12) as *const __m256i);
                                let mut e2 = _mm256_loadu_si256(ap.add(16) as *const __m256i);
                                let mut o2 = _mm256_loadu_si256(ap.add(20) as *const __m256i);
                                let mut e3 = _mm256_loadu_si256(ap.add(24) as *const __m256i);
                                let mut o3 = _mm256_loadu_si256(ap.add(28) as *const __m256i);
                                for t in 0..step {
                                    let bv = _mm256_loadu_si256(pb.add((k + t) * n + j0 + off) as *const __m256i);
                                    let bo = _mm256_srli_epi64::<32>(bv);
                                    e0 = _mm256_add_epi64(e0, _mm256_mul_epu32(c0[t], bv));
                                    o0 = _mm256_add_epi64(o0, _mm256_mul_epu32(c0[t], bo));
                                    e1 = _mm256_add_epi64(e1, _mm256_mul_epu32(c1[t], bv));
                                    o1 = _mm256_add_epi64(o1, _mm256_mul_epu32(c1[t], bo));
                                    e2 = _mm256_add_epi64(e2, _mm256_mul_epu32(c2[t], bv));
                                    o2 = _mm256_add_epi64(o2, _mm256_mul_epu32(c2[t], bo));
                                    e3 = _mm256_add_epi64(e3, _mm256_mul_epu32(c3[t], bv));
                                    o3 = _mm256_add_epi64(o3, _mm256_mul_epu32(c3[t], bo));
                                }
                                _mm256_storeu_si256(ap as *mut __m256i, fold_epi64(e0, vp));
                                _mm256_storeu_si256(ap.add(4) as *mut __m256i, fold_epi64(o0, vp));
                                _mm256_storeu_si256(ap.add(8) as *mut __m256i, fold_epi64(e1, vp));
                                _mm256_storeu_si256(ap.add(12) as *mut __m256i, fold_epi64(o1, vp));
                                _mm256_storeu_si256(ap.add(16) as *mut __m256i, fold_epi64(e2, vp));
                                _mm256_storeu_si256(ap.add(20) as *mut __m256i, fold_epi64(o2, vp));
                                _mm256_storeu_si256(ap.add(24) as *mut __m256i, fold_epi64(e3, vp));
                                _mm256_storeu_si256(ap.add(28) as *mut __m256i, fold_epi64(o3, vp));
                            }
                            k += step;
                        }
                    } else {
                        for r in 0..mr {
                            let ar = a.row(i0 + r).as_ptr();
                            let mut k = 0usize;
                            while k < kd {
                                let step = (kd - k).min(3);
                                let cr: [__m256i; 3] = core::array::from_fn(|t| {
                                    if t < step { _mm256_set1_epi64x(*ar.add(k + t) as i64) } else { _mm256_setzero_si256() }
                                });
                                for v in 0..n_vecs {
                                    let off = v * 8;
                                    let ap = pacc.add((v * mr + r) * 8);
                                    let mut er = _mm256_loadu_si256(ap as *const __m256i);
                                    let mut or_ = _mm256_loadu_si256(ap.add(4) as *const __m256i);
                                    for t in 0..step {
                                        let bv = _mm256_loadu_si256(pb.add((k + t) * n + j0 + off) as *const __m256i);
                                        let bo = _mm256_srli_epi64::<32>(bv);
                                        er = _mm256_add_epi64(er, _mm256_mul_epu32(cr[t], bv));
                                        or_ = _mm256_add_epi64(or_, _mm256_mul_epu32(cr[t], bo));
                                    }
                                    _mm256_storeu_si256(ap as *mut __m256i, fold_epi64(er, vp));
                                    _mm256_storeu_si256(ap.add(4) as *mut __m256i, fold_epi64(or_, vp));
                                }
                                k += step;
                            }
                        }
                    }

                    for v in 0..n_vecs {
                        let col = j0 + v * 8;
                        for r in 0..mr {
                            let ap = pacc.add((v * mr + r) * 8);
                            let er = _mm256_loadu_si256(ap as *const __m256i);
                            let or_ = _mm256_loadu_si256(ap.add(4) as *const __m256i);
                            _mm256_storeu_si256(po.add((i0 + r) * n + col) as *mut __m256i, fred_8(er, or_, vp));
                        }
                    }
                }

                // Scalar remainder columns (< 8)
                for j in (j0 + j_vec)..(j0 + jl) {
                    for r in 0..mr {
                        let ar = a.row(i0 + r);
                        let mut s = 0u64;
                        let mut k = 0usize;
                        while k + 3 <= kd {
                            s = mac(s, [
                                mul(ar[k], *pb.add(k * n + j)),
                                mul(ar[k + 1], *pb.add((k + 1) * n + j)),
                                mul(ar[k + 2], *pb.add((k + 2) * n + j)),
                            ]);
                            k += 3;
                        }
                        while k < kd {
                            s = mac(s, [mul(ar[k], *pb.add(k * n + j))]);
                            k += 1;
                        }
                        *po.add((i0 + r) * n + j) = fred(s);
                    }
                }
                j0 += jl;
            }
            i0 += mr;
        }
    }

    #[target_feature(enable = "avx2")]
    pub(super) fn matmul(a: &Mat, b: &Mat, out: &mut Mat) {
        let (m, kd, n) = (a.r, a.c, b.c);
        if m == 0 || kd == 0 || n == 0 {
            return;
        }
        unsafe {
            if m <= 8 {
                matmul_thin_a(a, b, out);
                return;
            }
            // General / tall A: pack `NC = 64` (8 panels of 8 cols) x `KC = 255` (85*3) of B into
            // L2/L1-resident micro-panels so B is read once in contiguous 4-cacheline runs and the
            // 4x8 AVX2 microkernel runs strictly in YMM registers with zero stack acc spills!
            const KC: usize = 255;
            const PANELS: usize = 8;
            const NC: usize = PANELS * 8; // 64 cols

            let vp = _mm256_set1_epi64x(P as i64);
            let pb = b.d.as_ptr();
            let po = out.d.as_mut_ptr();
            let max_panels = PANELS.min(n.div_ceil(8));
            let mut bp = if n == 8 { Vec::new() } else { vec![0u32; max_panels * KC * 8] };
            let mut acc_block = vec![0u64; max_panels * m * 8];

            let mut jc = 0usize;
            while jc < n {
                let nc = NC.min(n - jc);
                let num_panels = nc.div_ceil(8);
                acc_block[..num_panels * m * 8].fill(0);

                let mut k0 = 0usize;
                while k0 < kd {
                    let kl = KC.min(kd - k0);

                    // When n == 8, B[k0..k0+kl, 0..8] is already contiguous `kl x 8` (zero packing copy!).
                    if n != 8 {
                        let full_panels = nc / 8;
                        let tail_cols = nc % 8;
                        for kk in 0..kl {
                            let brow = pb.add((k0 + kk) * n + jc);
                            for p in 0..full_panels {
                                let v = _mm256_loadu_si256(brow.add(p * 8) as *const __m256i);
                                _mm256_storeu_si256(
                                    bp.as_mut_ptr().add((p * KC + kk) * 8) as *mut __m256i,
                                    v,
                                );
                            }
                            if tail_cols > 0 {
                                let dst = bp.as_mut_ptr().add((full_panels * KC + kk) * 8);
                                for c in 0..tail_cols {
                                    *dst.add(c) = *brow.add(full_panels * 8 + c);
                                }
                                for c in tail_cols..8 {
                                    *dst.add(c) = 0;
                                }
                            }
                        }
                    }

                    // Run 4x8 AVX2 microkernel across all rows of A against each L1-resident panel!
                    for p in 0..num_panels {
                        let panel_ptr = if n == 8 { pb.add(k0 * 8) } else { bp.as_ptr().add(p * KC * 8) };
                        let p_acc = acc_block.as_mut_ptr().add(p * m * 8);
                        let mut i0 = 0usize;
                        while i0 + 4 <= m {
                            kernel_4x8_packed(
                                kl,
                                a.d.as_ptr().add(i0 * kd + k0),
                                a.d.as_ptr().add((i0 + 1) * kd + k0),
                                a.d.as_ptr().add((i0 + 2) * kd + k0),
                                a.d.as_ptr().add((i0 + 3) * kd + k0),
                                panel_ptr,
                                p_acc.add(i0 * 8),
                            );
                            i0 += 4;
                        }
                        while i0 < m {
                            kernel_1x8_packed(
                                kl,
                                a.d.as_ptr().add(i0 * kd + k0),
                                panel_ptr,
                                p_acc.add(i0 * 8),
                            );
                            i0 += 1;
                        }
                    }
                    k0 += kl;
                }

                // Canonicalize & store `acc_block` into `out[0..m, jc..jc+nc]`.
                let full_panels = nc / 8;
                let tail_cols = nc % 8;
                for p in 0..full_panels {
                    let p_acc = acc_block.as_ptr().add(p * m * 8);
                    let col = jc + p * 8;
                    for i in 0..m {
                        let e = _mm256_loadu_si256(p_acc.add(i * 8) as *const __m256i);
                        let o = _mm256_loadu_si256(p_acc.add(i * 8 + 4) as *const __m256i);
                        _mm256_storeu_si256(po.add(i * n + col) as *mut __m256i, fred_8(e, o, vp));
                    }
                }
                if tail_cols > 0 {
                    let p_acc = acc_block.as_ptr().add(full_panels * m * 8);
                    let col = jc + full_panels * 8;
                    let mut tmp = [0u32; 8];
                    for i in 0..m {
                        let e = _mm256_loadu_si256(p_acc.add(i * 8) as *const __m256i);
                        let o = _mm256_loadu_si256(p_acc.add(i * 8 + 4) as *const __m256i);
                        _mm256_storeu_si256(tmp.as_mut_ptr() as *mut __m256i, fred_8(e, o, vp));
                        for c in 0..tail_cols {
                            *po.add(i * n + col + c) = tmp[c];
                        }
                    }
                }
                jc += nc;
            }
        }
    }
}

/// `sum_i a_i b_i` over `M31` for canonical inputs of equal length.
pub fn dot(a: &[u32], b: &[u32]) -> u32 {
    assert_eq!(a.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if cpu_avx2::get() {
        // SAFETY: the CPU supports AVX2.
        return unsafe { avx2::dot(a, b) };
    }
    dot_kernel(a, b)
}

#[inline(always)]
fn dot_kernel(a: &[u32], b: &[u32]) -> u32 {
    const L: usize = 8;
    let mut lanes = [0u64; L];
    let (ca, cb) = (a.chunks_exact(3 * L), b.chunks_exact(3 * L));
    let (ra, rb) = (ca.remainder(), cb.remainder());
    for (x, y) in ca.zip(cb) {
        let (x, y): (&[u32; 3 * L], &[u32; 3 * L]) = (x.try_into().unwrap(), y.try_into().unwrap());
        for l in 0..L {
            lanes[l] = mac(lanes[l], [mul(x[l], y[l]), mul(x[L + l], y[L + l]), mul(x[2 * L + l], y[2 * L + l])]);
        }
    }
    // Eight folded lanes sum below `2^37`.
    let mut acc = fold(lanes.iter().fold(0u64, |s, &v| s.wrapping_add(v)));
    for (x, y) in ra.iter().zip(rb) {
        acc = mac(acc, [mul(*x, *y)]);
    }
    fred(acc)
}

/// Feeds `values` to `sink` as consecutive little-endian `u32` bytes.
/// On little-endian hosts passes the slice directly without copying so streaming hashers (e.g.
/// BLAKE3 AVX2 multi-block hashing) operate at full memory bandwidth.
pub fn le_blocks(values: &[u32], mut sink: impl FnMut(&[u8])) {
    #[cfg(target_endian = "little")]
    {
        if !values.is_empty() {
            // SAFETY: `u32` has no padding bytes and on little-endian targets its in-memory
            // representation is identical to `to_le_bytes()`.
            let bytes = unsafe {
                core::slice::from_raw_parts(values.as_ptr().cast::<u8>(), core::mem::size_of_val(values))
            };
            sink(bytes);
        }
    }
    #[cfg(not(target_endian = "little"))]
    {
        let mut buf = [0u8; 4096];
        for ch in values.chunks(buf.len() / 4) {
            let b = &mut buf[..4 * ch.len()];
            for (o, v) in b.chunks_exact_mut(4).zip(ch) {
                o.copy_from_slice(&v.to_le_bytes());
            }
            sink(b);
        }
    }
}

/// Columns of a lazily reduced accumulator tile held on the stack.
const TILE: usize = 256;

/// `out = sum_i c_i v_i` over `M31` for canonical coefficients `c_i` and vectors `v_i` of `out.len()`.
pub fn lincomb(out: &mut [u32], terms: &[(u32, &[u32])]) {
    assert!(terms.iter().all(|t| t.1.len() == out.len()), "lincomb: length mismatch");
    #[cfg(target_arch = "x86_64")]
    if cpu_avx2::get() {
        // SAFETY: the CPU supports AVX2.
        return unsafe { avx2::lincomb(out, terms) };
    }
    lincomb_kernel(out, terms)
}

#[inline(always)]
fn lincomb_kernel(out: &mut [u32], terms: &[(u32, &[u32])]) {
    let n = out.len();
    let mut acc = [0u64; TILE];
    for j0 in (0..n).step_by(TILE) {
        let jl = TILE.min(n - j0);
        let acc = &mut acc[..jl];
        acc.fill(0);
        for ch in terms.chunks(3) {
            match *ch {
                [(c0, v0), (c1, v1), (c2, v2)] => {
                    let (v0, v1, v2) = (&v0[j0..j0 + jl], &v1[j0..j0 + jl], &v2[j0..j0 + jl]);
                    for j in 0..jl {
                        acc[j] = mac(acc[j], [mul(c0, v0[j]), mul(c1, v1[j]), mul(c2, v2[j])]);
                    }
                }
                [(c0, v0), (c1, v1)] => {
                    let (v0, v1) = (&v0[j0..j0 + jl], &v1[j0..j0 + jl]);
                    for j in 0..jl {
                        acc[j] = mac(acc[j], [mul(c0, v0[j]), mul(c1, v1[j])]);
                    }
                }
                [(c0, v0)] => {
                    let v0 = &v0[j0..j0 + jl];
                    for j in 0..jl {
                        acc[j] = mac(acc[j], [mul(c0, v0[j])]);
                    }
                }
                _ => unreachable!(),
            }
        }
        for (o, &s) in out[j0..j0 + jl].iter_mut().zip(acc.iter()) {
            *o = fred(s);
        }
    }
}

/// SHAKE256 output bytes buffered per refill: four rate blocks.
const XOF_BUF: usize = 4 * 136;

/// Deterministic extendable-output stream (SHAKE256) with unbiased `M31` sampling by rejection.
/// Every part is length-prefixed, so distinct part lists never collide. Output is buffered in whole
/// sponge blocks; the stream is the same as reading the SHAKE256 reader directly.
pub struct Xof {
    reader: Shake256Reader,
    buf: [u8; XOF_BUF],
    pos: usize,
}

impl Drop for Xof {
    fn drop(&mut self) {
        self.buf.zeroize();
    }
}

impl Xof {
    pub fn new(parts: &[&[u8]]) -> Xof {
        let mut h = Shake256::default();
        for p in parts {
            h.update(&(p.len() as u64).to_le_bytes());
            h.update(p);
        }
        Xof { reader: h.finalize_xof(), buf: [0; XOF_BUF], pos: XOF_BUF }
    }
    #[inline]
    pub fn u64(&mut self) -> u64 {
        if self.pos + 8 > XOF_BUF {
            let mut b = [0u8; 8];
            self.bytes(&mut b);
            return u64::from_le_bytes(b);
        }
        let v = u64::from_le_bytes(self.buf[self.pos..self.pos + 8].try_into().unwrap());
        self.pos += 8;
        v
    }
    pub fn bytes(&mut self, mut out: &mut [u8]) {
        loop {
            let take = out.len().min(XOF_BUF - self.pos);
            out[..take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            out = &mut out[take..];
            if out.is_empty() {
                return;
            }
            if out.len() >= XOF_BUF {
                let whole = out.len() - out.len() % XOF_BUF;
                self.reader.read(&mut out[..whole]);
                out = &mut out[whole..];
                if out.is_empty() {
                    return;
                }
            }
            self.reader.read(&mut self.buf);
            self.pos = 0;
        }
    }
    /// Uniform element of `[0, P)`.
    #[inline]
    pub fn m31(&mut self) -> u32 {
        loop {
            let v = (self.u64() & P as u64) as u32;
            if v != P {
                return v;
            }
        }
    }
    /// Fills `out` with consecutive [`Xof::m31`] draws (the same stream, in bulk).
    pub fn fill_m31(&mut self, out: &mut [u32]) {
        let mut i = 0;
        while i < out.len() {
            let n = ((XOF_BUF - self.pos) / 8).min(out.len() - i);
            if n == 0 {
                out[i] = self.m31();
                i += 1;
                continue;
            }
            let dst = &mut out[i..i + n];
            for (o, w) in dst.iter_mut().zip(self.buf[self.pos..self.pos + 8 * n].chunks_exact(8)) {
                *o = (u64::from_le_bytes(w.try_into().unwrap()) & P as u64) as u32;
            }
            match dst.iter().position(|&v| v == P) {
                None => {
                    self.pos += 8 * n;
                    i += n;
                }
                Some(t) => {
                    // Rejected draw: resume the stream right after it, as `m31` would.
                    self.pos += 8 * (t + 1);
                    out[i + t] = self.m31();
                    i += t + 1;
                }
            }
        }
    }
    /// Uniform element of `[1, P)`.
    pub fn m31_nonzero(&mut self) -> u32 {
        loop {
            let v = self.m31();
            if v != 0 {
                return v;
            }
        }
    }
    /// Uniform integer in `[0, n)` (rejection sampling).
    pub fn below(&mut self, n: u64) -> u64 {
        assert!(n > 0);
        let zone = u64::MAX - (u64::MAX % n);
        loop {
            let v = self.u64();
            if v < zone {
                return v % n;
            }
        }
    }
    /// Uniform float in `[0, 1)`.
    pub fn unit_f64(&mut self) -> f64 {
        (self.u64() >> 11) as f64 / (1u64 << 53) as f64
    }
}

/// Dense row-major matrix over `M31`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mat {
    pub r: usize,
    pub c: usize,
    pub d: Vec<u32>,
}

impl Mat {
    pub fn zeros(r: usize, c: usize) -> Mat {
        Mat { r, c, d: vec![0; r * c] }
    }
    pub fn rand(r: usize, c: usize, x: &mut Xof) -> Mat {
        let mut m = Mat::zeros(r, c);
        x.fill_m31(&mut m.d);
        m
    }
    pub fn from_vec(r: usize, c: usize, d: Vec<u32>) -> Mat {
        assert_eq!(d.len(), r * c);
        Mat { r, c, d }
    }
    #[inline]
    pub fn at(&self, i: usize, j: usize) -> u32 {
        self.d[i * self.c + j]
    }
    pub fn row(&self, i: usize) -> &[u32] {
        &self.d[i * self.c..(i + 1) * self.c]
    }
    pub fn row_mut(&mut self, i: usize) -> &mut [u32] {
        &mut self.d[i * self.c..(i + 1) * self.c]
    }
    pub fn add_assign(&mut self, o: &Mat) {
        assert_eq!((self.r, self.c), (o.r, o.c));
        #[cfg(target_arch = "x86_64")]
        if cpu_avx2::get() {
            // SAFETY: the CPU supports AVX2 and lengths match.
            unsafe { avx2::add_assign(&mut self.d, &o.d) };
            return;
        }
        for (a, &b) in self.d.iter_mut().zip(&o.d) {
            *a = fadd(*a, b);
        }
    }
    pub fn sub_assign(&mut self, o: &Mat) {
        assert_eq!((self.r, self.c), (o.r, o.c));
        #[cfg(target_arch = "x86_64")]
        if cpu_avx2::get() {
            // SAFETY: the CPU supports AVX2 and lengths match.
            unsafe { avx2::sub_assign(&mut self.d, &o.d) };
            return;
        }
        for (a, &b) in self.d.iter_mut().zip(&o.d) {
            *a = fsub(*a, b);
        }
    }
    /// `self += s * o`.
    pub fn axpy(&mut self, s: u32, o: &Mat) {
        assert_eq!((self.r, self.c), (o.r, o.c));
        #[cfg(target_arch = "x86_64")]
        if cpu_avx2::get() {
            // SAFETY: the CPU supports AVX2 and lengths match.
            unsafe { avx2::axpy(&mut self.d, s, &o.d) };
            return;
        }
        for (a, &b) in self.d.iter_mut().zip(&o.d) {
            *a = fred((*a as u64).wrapping_add(mul(s, b)));
        }
    }
    /// Rows `from..to`.
    pub fn rows(&self, from: usize, to: usize) -> Mat {
        Mat { r: to - from, c: self.c, d: self.d[from * self.c..to * self.c].to_vec() }
    }
    /// Columns `from..to`.
    pub fn cols(&self, from: usize, to: usize) -> Mat {
        let w = to - from;
        let mut m = Mat::zeros(self.r, w);
        for i in 0..self.r {
            m.row_mut(i).copy_from_slice(&self.row(i)[from..to]);
        }
        m
    }
    pub fn transpose(&self) -> Mat {
        let mut t = Mat::zeros(self.c, self.r);
        for i in 0..self.r {
            for j in 0..self.c {
                t.d[j * self.r + i] = self.d[i * self.c + j];
            }
        }
        t
    }
}

/// Rows of `a` that share each pass over a tile of `b`.
const MM_ROWS: usize = 4;

/// `dst[i] = fadd(a[i], b[i])` over canonical `M31` slices of equal length.
pub(crate) fn add_slices_into(dst: &mut [u32], a: &[u32], b: &[u32]) {
    debug_assert_eq!(dst.len(), a.len());
    debug_assert_eq!(dst.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if cpu_avx2::get() {
        // SAFETY: CPU supports AVX2 and all three slices have identical length.
        unsafe { avx2::add_slices_into(dst, a, b) };
        return;
    }
    for ((d, &x), &y) in dst.iter_mut().zip(a).zip(b) {
        *d = fadd(x, y);
    }
}

/// `a * b` over `M31`.
///
/// Output columns are cut into [`TILE`]-wide strips; within a strip, [`MM_ROWS`] rows of `a` are
/// accumulated together so every loaded element of `b` feeds `MM_ROWS` multiply-adds, three `k`-steps
/// between folds.
pub fn matmul(a: &Mat, b: &Mat) -> Mat {
    assert_eq!(a.c, b.r);
    let mut out = Mat::zeros(a.r, b.c);
    #[cfg(target_arch = "x86_64")]
    if cpu_avx2::get() {
        // SAFETY: the CPU supports AVX2.
        unsafe { avx2::matmul(a, b, &mut out) };
        return out;
    }
    matmul_kernel(a, b, &mut out);
    out
}

/// `a * b_slice` (`a.r x b_cols`) without cloning `b_slice` into an owned `Mat`.
pub(crate) fn matmul_slice(a: &Mat, b_rows: usize, b_cols: usize, b_data: &[u32]) -> Mat {
    assert_eq!(a.c, b_rows);
    assert_eq!(b_data.len(), b_rows * b_cols);
    let mut out = Mat::zeros(a.r, b_cols);
    if a.r == 0 || b_rows == 0 || b_cols == 0 {
        return out;
    }
    // For thin `a` (like `4 x 64 * 64 x 1088` in fullwidth Freivalds), dispatch directly via lincomb!
    let mut terms: Vec<(u32, &[u32])> = Vec::with_capacity(b_rows);
    for i in 0..a.r {
        terms.clear();
        let arow = a.row(i);
        for (k, &c) in arow.iter().enumerate() {
            terms.push((c, &b_data[k * b_cols..(k + 1) * b_cols]));
        }
        lincomb(out.row_mut(i), &terms);
    }
    out
}

#[inline(always)]
fn matmul_kernel(a: &Mat, b: &Mat, out: &mut Mat) {
    for j0 in (0..b.c).step_by(TILE) {
        let jl = TILE.min(b.c - j0);
        let mut i0 = 0;
        while i0 + MM_ROWS <= a.r {
            matmul_block::<MM_ROWS>(a, b, out, i0, j0, jl);
            i0 += MM_ROWS;
        }
        while i0 < a.r {
            matmul_block::<1>(a, b, out, i0, j0, jl);
            i0 += 1;
        }
    }
}

/// Rows `i0..i0 + R` and columns `j0..j0 + jl` of `a * b` into `out`.
#[inline(always)]
fn matmul_block<const R: usize>(a: &Mat, b: &Mat, out: &mut Mat, i0: usize, j0: usize, jl: usize) {
    assert!(jl <= TILE);
    let (kd, n) = (a.c, b.c);
    let arow: [&[u32]; R] = core::array::from_fn(|r| a.row(i0 + r));
    let bcol = |k: usize| &b.d[k * n + j0..k * n + j0 + jl];
    let mut acc = [[0u64; TILE]; R];
    let mut k = 0;
    while k + 3 <= kd {
        let c: [[u32; 3]; R] = core::array::from_fn(|r| [arow[r][k], arow[r][k + 1], arow[r][k + 2]]);
        let (b0, b1, b2) = (bcol(k), bcol(k + 1), bcol(k + 2));
        for j in 0..jl {
            for r in 0..R {
                acc[r][j] = mac(acc[r][j], [mul(c[r][0], b0[j]), mul(c[r][1], b1[j]), mul(c[r][2], b2[j])]);
            }
        }
        k += 3;
    }
    while k < kd {
        let c: [u32; R] = core::array::from_fn(|r| arow[r][k]);
        let b0 = bcol(k);
        for j in 0..jl {
            for r in 0..R {
                acc[r][j] = mac(acc[r][j], [mul(c[r], b0[j])]);
            }
        }
        k += 1;
    }
    for r in 0..R {
        let o = &mut out.d[(i0 + r) * n + j0..(i0 + r) * n + j0 + jl];
        for (o, &s) in o.iter_mut().zip(&acc[r][..jl]) {
            *o = fred(s);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naive_dot(a: &[u32], b: &[u32]) -> u32 {
        a.iter().zip(b).fold(0, |s, (&x, &y)| fadd(s, fmul(x, y)))
    }

    fn naive_matmul(a: &Mat, b: &Mat) -> Mat {
        let mut out = Mat::zeros(a.r, b.c);
        for i in 0..a.r {
            for j in 0..b.c {
                out.d[i * b.c + j] = (0..a.c).fold(0, |s, k| fadd(s, fmul(a.at(i, k), b.at(k, j))));
            }
        }
        out
    }

    /// Random matrices, and the worst case for the lazy-reduction bound: every entry `P - 1`.
    fn operands(r: usize, c: usize, x: &mut Xof) -> [Mat; 2] {
        [Mat::rand(r, c, x), Mat { r, c, d: vec![P - 1; r * c] }]
    }

    #[test]
    fn matmul_matches_naive_on_ragged_shapes() {
        let mut x = Xof::new(&[b"field-matmul"]);
        for (r, k, c) in [
            (1, 1, 1), (3, 2, 5), (4, 3, 256), (4, 19, 73), (5, 7, 257),
            (8, 64, 300), (9, 10, 513), (13, 260, 71), (17, 515, 135), (2, 0, 3),
        ] {
            for (a, b) in operands(r, k, &mut x).into_iter().zip(operands(k, c, &mut x)) {
                let want = naive_matmul(&a, &b);
                assert_eq!(matmul(&a, &b), want, "{r}x{k} * {k}x{c}");
                // The portable kernel too, whichever one `matmul` dispatched to.
                let mut out = Mat::zeros(r, c);
                matmul_kernel(&a, &b, &mut out);
                assert_eq!(out, want);
            }
        }
    }

    #[test]
    fn dot_and_lincomb_match_naive() {
        let mut x = Xof::new(&[b"field-dot"]);
        for n in [0usize, 1, 2, 3, 23, 24, 25, 49, 300, 5120] {
            for [a, b] in [operands(1, n, &mut x), operands(1, n, &mut x)] {
                assert_eq!(dot(&a.d, &b.d), naive_dot(&a.d, &b.d), "n={n}");
                assert_eq!(dot_kernel(&a.d, &b.d), naive_dot(&a.d, &b.d), "n={n}");
            }
        }
        for terms in 0..8usize {
            for n in [1usize, 255, 256, 600] {
                for worst in [false, true] {
                    let vs: Vec<Mat> = (0..terms)
                        .map(|_| if worst { Mat { r: 1, c: n, d: vec![P - 1; n] } } else { Mat::rand(1, n, &mut x) })
                        .collect();
                    let cs: Vec<u32> = (0..terms).map(|_| if worst { P - 1 } else { x.m31() }).collect();
                    let t: Vec<(u32, &[u32])> = cs.iter().zip(&vs).map(|(&c, v)| (c, &v.d[..])).collect();
                    let mut got = vec![7u32; n];
                    lincomb(&mut got, &t);
                    let mut portable = vec![7u32; n];
                    lincomb_kernel(&mut portable, &t);
                    assert_eq!(portable, got);
                    for j in 0..n {
                        let col: Vec<u32> = vs.iter().map(|v| v.d[j]).collect();
                        assert_eq!(got[j], naive_dot(&cs, &col), "terms={terms} n={n} j={j}");
                    }
                }
            }
        }
    }

    #[test]
    fn field_ops_and_batch_inverse() {
        let mut x = Xof::new(&[b"field-ops"]);
        let edge = [0, 1, 2, P - 2, P - 1];
        for &a in &edge {
            for &b in &edge {
                assert_eq!(fadd(a, b) as u64, (a as u64 + b as u64) % P as u64);
                assert_eq!(fsub(a, b) as u64, (a as u64 + P as u64 - b as u64) % P as u64);
            }
        }
        let mut v: Vec<u32> = (0..100).map(|_| x.m31_nonzero()).collect();
        let want: Vec<u32> = v.iter().map(|&a| finv(a)).collect();
        batch_finv(&mut v);
        assert_eq!(v, want);
        batch_finv(&mut []);
        let mut one = [P - 1];
        batch_finv(&mut one);
        assert_eq!(one, [P - 1]);
    }

    #[test]
    fn buffered_xof_is_the_shake256_stream() {
        let parts: [&[u8]; 2] = [b"kat", b"stream"];
        let mut h = Shake256::default();
        for p in parts {
            h.update(&(p.len() as u64).to_le_bytes());
            h.update(p);
        }
        let mut raw = h.finalize_xof();
        let mut x = Xof::new(&parts);
        // Interleave word reads with odd-sized and multi-block byte reads.
        for len in [8usize, 3, 8, 1000, 8, 544, 5, 8, 8, 2000] {
            let mut want = vec![0u8; len];
            raw.read(&mut want);
            let got = if len == 8 { x.u64().to_le_bytes().to_vec() } else {
                let mut g = vec![0u8; len];
                x.bytes(&mut g);
                g
            };
            assert_eq!(got, want, "len={len}");
        }
    }

    #[test]
    fn fill_m31_is_repeated_m31_including_rejections() {
        let mk = || {
            let mut x = Xof::new(&[b"fill"]);
            // Plant rejected words (low 31 bits all ones) in the buffered block, at its edges too.
            x.bytes(&mut [0u8; 3]);
            for at in [x.pos, x.pos + 8, x.pos + 80, XOF_BUF - 8] {
                x.buf[at..at + 8].copy_from_slice(&(u64::MAX - (1 << 40)).to_le_bytes());
            }
            x
        };
        let (mut a, mut b) = (mk(), mk());
        let mut bulk = vec![0u32; 1000];
        a.fill_m31(&mut bulk);
        let one: Vec<u32> = (0..1000).map(|_| b.m31()).collect();
        assert_eq!(bulk, one);
        assert_eq!(a.u64(), b.u64());
    }
}

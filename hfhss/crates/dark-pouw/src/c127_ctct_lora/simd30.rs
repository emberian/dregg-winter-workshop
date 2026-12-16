// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Prime transforms for the 30-bit C127 backend. All interfaces keep
//! Montgomery R=2^64 and the scalar transform's coefficient order.
use super::*;
use std::arch::x86_64::*;

#[target_feature(enable = "avx512f")]
fn sub_if_ge(x: __m512i, p: __m512i) -> __m512i {
    _mm512_min_epu64(x, _mm512_sub_epi64(x, p))
}

// x < 4p < 2^32. The high word of a 64-bit Shoup constant
// floor(w*2^64/p) is exactly floor(w*2^32/p).
#[target_feature(enable = "avx512f")]
fn shoup(x: __m512i, w: __m512i, ws: __m512i, p: __m512i) -> __m512i {
    let q = _mm512_srli_epi64::<32>(_mm512_mul_epu32(x, ws));
    _mm512_sub_epi64(_mm512_mul_epu32(x, w), _mm512_mul_epu32(q, p))
}

#[target_feature(enable = "avx512f")]
fn butterfly<const INV: bool>(
    u: __m512i,
    v: __m512i,
    w: __m512i,
    ws: __m512i,
    p: __m512i,
    p2: __m512i,
) -> (__m512i, __m512i) {
    if INV {
        let s = sub_if_ge(_mm512_add_epi64(u, v), p2);
        let d = _mm512_sub_epi64(_mm512_add_epi64(u, p2), v);
        (s, shoup(d, w, ws, p))
    } else {
        let a = sub_if_ge(u, p2);
        let b = shoup(v, w, ws, p);
        (
            _mm512_add_epi64(a, b),
            _mm512_sub_epi64(_mm512_add_epi64(a, p2), b),
        )
    }
}

#[target_feature(enable = "avx512f")]
fn narrow<const T: usize, const INV: bool>(
    a: &mut [u64],
    roots: &[(u64, u64)],
    p: __m512i,
    p2: __m512i,
) {
    // A 16-word strip holds eight butterflies. Group the left halves
    // together and the right halves together, then undo that permutation.
    let m = a.len() / (2 * T);
    let left: [u64; 8] = std::array::from_fn(|i| ((i / T) * 2 * T + i % T) as u64);
    let put: [u64; 16] =
        std::array::from_fn(|i| ((i / T % 2) * 8 + i / (2 * T) * T + i % T) as u64);
    // SAFETY: each load/store below stays inside its 8/16-word array.
    unsafe {
        let l = _mm512_loadu_si512(left.as_ptr().cast());
        let r = _mm512_add_epi64(l, _mm512_set1_epi64(T as i64));
        let put0 = _mm512_loadu_si512(put.as_ptr().cast());
        let put1 = _mm512_loadu_si512(put.as_ptr().add(8).cast());
        for (i, chunk) in a.chunks_exact_mut(16).enumerate() {
            let roots = &roots[m + i * (8 / T)..][..8 / T];
            let w: [u64; 8] = std::array::from_fn(|j| roots[j / T].0);
            let ws: [u64; 8] = std::array::from_fn(|j| roots[j / T].1 >> 32);
            let dst = chunk.as_mut_ptr();
            let u = _mm512_loadu_si512(dst.cast());
            let v = _mm512_loadu_si512(dst.add(8).cast());
            let (x, y) = butterfly::<INV>(
                _mm512_permutex2var_epi64(u, l, v),
                _mm512_permutex2var_epi64(u, r, v),
                _mm512_loadu_si512(w.as_ptr().cast()),
                _mm512_loadu_si512(ws.as_ptr().cast()),
                p,
                p2,
            );
            _mm512_storeu_si512(dst.cast(), _mm512_permutex2var_epi64(x, put0, y));
            _mm512_storeu_si512(dst.add(8).cast(), _mm512_permutex2var_epi64(x, put1, y));
        }
    }
}

#[target_feature(enable = "avx512f")]
pub(super) fn transform<const INV: bool>(ntt: &FastNtt, a: &mut [u64]) {
    let n = ntt.n;
    assert_eq!(n, a.len());
    let p = _mm512_set1_epi64(ntt.p as i64);
    let p2 = _mm512_add_epi64(p, p);
    let roots = if INV { &ntt.itw } else { &ntt.tw };
    if INV {
        narrow::<1, true>(a, roots, p, p2);
        narrow::<2, true>(a, roots, p, p2);
        narrow::<4, true>(a, roots, p, p2);
    }
    let mut t = if INV { 8 } else { n / 2 };
    while t >= 8 && t < n {
        let m = n / (2 * t);
        for (chunk, &(w, ws)) in a.chunks_exact_mut(2 * t).zip(&roots[m..2 * m]) {
            let w = _mm512_set1_epi64(w as i64);
            let ws = _mm512_set1_epi64((ws >> 32) as i64);
            let (lo, hi) = chunk.split_at_mut(t);
            for (l, h) in lo.chunks_exact_mut(8).zip(hi.chunks_exact_mut(8)) {
                // SAFETY: chunks do not overlap and both contain eight words.
                unsafe {
                    let (x, y) = butterfly::<INV>(
                        _mm512_loadu_si512(l.as_ptr().cast()),
                        _mm512_loadu_si512(h.as_ptr().cast()),
                        w,
                        ws,
                        p,
                        p2,
                    );
                    _mm512_storeu_si512(l.as_mut_ptr().cast(), x);
                    _mm512_storeu_si512(h.as_mut_ptr().cast(), y);
                }
            }
        }
        if INV {
            t *= 2;
        } else {
            t /= 2;
        }
    }
    if !INV {
        narrow::<4, false>(a, roots, p, p2);
        narrow::<2, false>(a, roots, p, p2);
        narrow::<1, false>(a, roots, p, p2);
    }
    let (w, ws) = ntt.ninv;
    for row in a.chunks_exact_mut(8) {
        // SAFETY: the entire vector lies in this one chunk.
        unsafe {
            let x = _mm512_loadu_si512(row.as_ptr().cast());
            let y = if INV {
                shoup(
                    x,
                    _mm512_set1_epi64(w as i64),
                    _mm512_set1_epi64((ws >> 32) as i64),
                    p,
                )
            } else {
                sub_if_ge(x, p2)
            };
            _mm512_storeu_si512(row.as_mut_ptr().cast(), sub_if_ge(y, p));
        }
    }
}

// One half of a Montgomery reduction, with R=2^32. For nine products
// x <= 9p^2, x+mp < 13*2^60. Combining two such results and reducing
// again produces the original 2^64 scaling and needs just one subtraction.
#[target_feature(enable = "avx512f")]
fn red32(x: __m512i, p: __m512i, inv: __m512i) -> __m512i {
    let m = _mm512_mul_epu32(x, inv);
    _mm512_srli_epi64::<32>(_mm512_add_epi64(x, _mm512_mul_epu32(m, p)))
}

#[target_feature(enable = "avx512f")]
pub(super) fn slots(pr: &PrimeRing, inverse: bool, blk: &mut [u64], n: usize) {
    let matrix = if inverse { &pr.inv } else { &pr.fwd };
    let p = _mm512_set1_epi64(pr.p as i64);
    let inv = _mm512_set1_epi64(pr.ctx().mu_neg_inv as i64);
    assert_eq!(n % 8, 0);
    assert_eq!(blk.len(), DEG_W * n);
    const _: () = assert!(DEG_W == 18);
    for base in (0..n).step_by(8) {
        // SAFETY: n is a multiple of eight. Stage all input lanes before
        // replacing any of the 18 plane segments.
        let data: [__m512i; 18] = std::array::from_fn(|i| unsafe {
            _mm512_loadu_si512(blk.as_ptr().add(i * n + base).cast())
        });
        for (j, weights) in matrix.iter().enumerate() {
            let mut a = _mm512_setzero_si512();
            let mut b = a;
            for i in 0..9 {
                a = _mm512_add_epi64(
                    a,
                    _mm512_mul_epu32(data[i], _mm512_set1_epi64(weights[i] as i64)),
                );
                b = _mm512_add_epi64(
                    b,
                    _mm512_mul_epu32(data[i + 9], _mm512_set1_epi64(weights[i + 9] as i64)),
                );
            }
            let mid = _mm512_add_epi64(red32(a, p, inv), red32(b, p, inv));
            let y = sub_if_ge(red32(mid, p, inv), p);
            // SAFETY: same segment size and bounds as the loads.
            unsafe {
                _mm512_storeu_si512(blk.as_mut_ptr().add(j * n + base).cast(), y);
            }
        }
    }
}

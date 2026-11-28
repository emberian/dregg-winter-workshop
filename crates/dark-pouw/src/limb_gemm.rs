// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Exact small-integer GEMM `C = A_T^T * W` with `A_T in i32^{kdim x t}` (stored transposed) and
//! `W in {i8, i32}^{kdim x n}` into `i32` / `i64` accumulators.
//!
//! The left operand is consumed as transposed rows, so each `kdim` step reads one contiguous row of
//! `W` once for all `t` output rows of a `GEMM_TB x GEMM_NB` block. The inner loop is a branchless
//! widening multiply-accumulate (`smlal` on NEON, `vpmuldq` / `vpmulld` on AVX2). Wide moduli are fed
//! through limb splits (`a = a_hi * 2^s + a_lo`) by the caller; see [`split_limbs_transposed`].

use crate::par::par_map;

pub const GEMM_TB: usize = 32;
pub const GEMM_NB: usize = 256;

pub trait Acc: Copy + Default + Send + Sync {
    fn mac(&mut self, a: i32, w: i32);
}

impl Acc for i32 {
    #[inline(always)]
    fn mac(&mut self, a: i32, w: i32) {
        *self = self.wrapping_add(a.wrapping_mul(w));
    }
}

impl Acc for i64 {
    #[inline(always)]
    fn mac(&mut self, a: i32, w: i32) {
        *self += a as i64 * w as i64;
    }
}

/// `C[i][j] = sum_kk at[kk * t + i] * w[kk * n + j]`, row-major `t x n`.
/// The caller guarantees `kdim * max|a| * max|w|` fits the accumulator.
pub fn gemm_at_w<W: Copy + Into<i32> + Sync, C: Acc>(at: &[i32], t: usize, kdim: usize, w: &[W], n: usize) -> Vec<C> {
    assert_eq!(at.len(), kdim * t);
    assert_eq!(w.len(), kdim * n);
    let mut out = vec![C::default(); t * n];
    if t == 0 || n == 0 {
        return out;
    }
    let (tb_cnt, nb_cnt) = (t.div_ceil(GEMM_TB), n.div_ceil(GEMM_NB));
    let blocks = par_map(tb_cnt * nb_cnt, |blk| {
        let (tb, nb) = (blk / nb_cnt, blk % nb_cnt);
        let (t0, t1) = (tb * GEMM_TB, ((tb + 1) * GEMM_TB).min(t));
        let (n0, n1) = (nb * GEMM_NB, ((nb + 1) * GEMM_NB).min(n));
        let nl = n1 - n0;
        let mut acc = vec![C::default(); (t1 - t0) * nl];
        let mut wrow = vec![0i32; nl];
        for kk in 0..kdim {
            for (dst, &src) in wrow.iter_mut().zip(&w[kk * n + n0..kk * n + n1]) {
                *dst = src.into();
            }
            for (acc_row, &a) in acc.chunks_exact_mut(nl).zip(&at[kk * t + t0..kk * t + t1]) {
                for (c, &wv) in acc_row.iter_mut().zip(&wrow) {
                    c.mac(a, wv);
                }
            }
        }
        acc
    });
    for (blk, acc) in blocks.into_iter().enumerate() {
        let (tb, nb) = (blk / nb_cnt, blk % nb_cnt);
        let (t0, n0) = (tb * GEMM_TB, nb * GEMM_NB);
        let nl = (n - n0).min(GEMM_NB);
        for (tt, row) in acc.chunks_exact(nl).enumerate() {
            out[(t0 + tt) * n + n0..(t0 + tt) * n + n0 + nl].copy_from_slice(row);
        }
    }
    out
}

/// Splits row-major `a in [0, 2^(2 * shift))^{rows x cols}` into `[lo | hi]` limbs (`a = hi * 2^shift + lo`)
/// laid out transposed as one `cols x (2 * rows)` operand: row `c` holds `lo[0..rows]` then `hi[0..rows]`.
pub fn split_limbs_transposed(a: &[u64], rows: usize, cols: usize, shift: u32) -> Vec<i32> {
    assert_eq!(a.len(), rows * cols);
    assert!(shift <= 31);
    let mask = (1u64 << shift) - 1;
    let mut out = vec![0i32; 2 * rows * cols];
    for (r, row) in a.chunks_exact(cols).enumerate() {
        for (c, &v) in row.iter().enumerate() {
            debug_assert!(v >> (2 * shift) == 0);
            out[c * 2 * rows + r] = (v & mask) as i32;
            out[c * 2 * rows + rows + r] = (v >> shift) as i32;
        }
    }
    out
}

/// Transposes row-major `rows x cols` into `cols x rows`.
pub fn transpose<T: Copy + Default>(a: &[T], rows: usize, cols: usize) -> Vec<T> {
    assert_eq!(a.len(), rows * cols);
    let mut out = vec![T::default(); rows * cols];
    for (r, row) in a.chunks_exact(cols).enumerate() {
        for (c, &v) in row.iter().enumerate() {
            out[c * rows + r] = v;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gemm_at_w_matches_naive_across_block_edges() {
        let mut s = 7u64;
        let mut rnd = |m: i64| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 33) as i64 % (2 * m + 1)) - m
        };
        for (t, kdim, n) in [(1, 1, 1), (33, 17, 257), (2 * GEMM_TB + 3, 5, GEMM_NB + 1), (7, 64, 3)] {
            let a: Vec<i32> = (0..t * kdim).map(|_| rnd(1 << 23) as i32).collect();
            let w: Vec<i8> = (0..kdim * n).map(|_| rnd(127) as i8).collect();
            let at = transpose(&a, t, kdim);
            let c: Vec<i64> = gemm_at_w(&at, t, kdim, &w, n);
            for i in 0..t {
                for j in 0..n {
                    let want: i64 = (0..kdim).map(|l| a[i * kdim + l] as i64 * w[l * n + j] as i64).sum();
                    assert_eq!(c[i * n + j], want);
                }
            }
        }
    }

    #[test]
    fn split_limbs_round_trips() {
        let a: Vec<u64> = (0..12u64).map(|i| (i * 0x1234_5678_9ABC) & ((1 << 48) - 1)).collect();
        let st = split_limbs_transposed(&a, 3, 4, 24);
        for r in 0..3 {
            for c in 0..4 {
                let (lo, hi) = (st[c * 6 + r] as u64, st[c * 6 + 3 + r] as u64);
                assert_eq!((hi << 24) + lo, a[r * 4 + c]);
            }
        }
    }
}

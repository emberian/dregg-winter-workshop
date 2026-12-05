// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Packed `i16 x i16 -> u32` GEMM kernel for 8-bit prime residue planes (`p_t <= 251`).
//! Uses `4 x 16` AVX2 `vpmaddwd` register tiles on `x86_64` and auto-vectorized strips elsewhere.

use crate::par::{par_chunks_mut, par_map};

pub const MR: usize = 4;
pub const NR: usize = 16;

/// Right operand `k x n` packed into 16-column strips of interleaved `k`-pairs `(b[2kk], b[2kk+1])`.
#[derive(Clone)]
pub struct PackedB {
    pub k: usize,
    pub n: usize,
    pub data: Vec<i32>,
}

impl PackedB {
    #[inline(always)]
    pub fn offset(&self, kk: usize, j: usize) -> usize {
        ((j / NR) * (self.k / 2) + kk) * NR + (j % NR)
    }

    pub fn pack<T: Copy + Into<u32> + Sync>(b: &[T], k: usize, n: usize) -> Self {
        assert_eq!(b.len(), k * n);
        assert!(k % 2 == 0 && n % NR == 0);
        let mut data = vec![0i32; (k / 2) * n];
        par_chunks_mut(&mut data, (k / 2) * NR, |strip, out| {
            for kk in 0..k / 2 {
                let r0 = &b[2 * kk * n + strip * NR..2 * kk * n + strip * NR + NR];
                let r1 = &b[(2 * kk + 1) * n + strip * NR..(2 * kk + 1) * n + strip * NR + NR];
                for jj in 0..NR {
                    let lo: u32 = r0[jj].into();
                    let hi: u32 = r1[jj].into();
                    out[kk * NR + jj] = (lo | (hi << 16)) as i32;
                }
            }
        });
        Self { k, n, data }
    }
}

#[allow(clippy::too_many_arguments)]
#[inline]
pub fn kernel_block(
    a: &[i16],
    lda: usize,
    b: &PackedB,
    k0: usize,
    kd: usize,
    j0: usize,
    m: usize,
    nc: usize,
    c: &mut [u32],
    ldc: usize,
    accumulate: bool,
) {
    assert!(m % MR == 0 && nc % NR == 0 && k0 % 2 == 0 && kd % 2 == 0);
    assert!(k0 + kd <= b.k && j0 + nc <= b.n);
    assert!(a.len() >= (m - 1) * lda + kd && c.len() >= (m - 1) * ldc + nc);
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: `avx2` verified at runtime; bounds asserted above.
            unsafe { kernel_block_avx2(a, lda, b, k0, kd, j0, m, nc, c, ldc, accumulate) };
            return;
        }
    }
    kernel_block_portable(a, lda, b, k0, kd, j0, m, nc, c, ldc, accumulate);
}

#[allow(clippy::too_many_arguments)]
fn kernel_block_portable(
    a: &[i16],
    lda: usize,
    b: &PackedB,
    k0: usize,
    kd: usize,
    j0: usize,
    m: usize,
    nc: usize,
    c: &mut [u32],
    ldc: usize,
    accumulate: bool,
) {
    let mut acc = vec![0u32; nc];
    for i in 0..m {
        acc.fill(0);
        let arow = &a[i * lda..i * lda + kd];
        for kk in 0..kd / 2 {
            let a0 = arow[2 * kk] as u32;
            let a1 = arow[2 * kk + 1] as u32;
            for (sj, dst16) in acc.chunks_mut(NR).enumerate() {
                let o = b.offset(k0 / 2 + kk, j0 + sj * NR);
                for (dst, &bp) in dst16.iter_mut().zip(&b.data[o..o + NR]) {
                    let bp = bp as u32;
                    *dst = dst.wrapping_add(a0 * (bp & 0xffff) + a1 * (bp >> 16));
                }
            }
        }
        let crow = &mut c[i * ldc..i * ldc + nc];
        if accumulate {
            for (d, &s) in crow.iter_mut().zip(&acc) {
                *d = d.wrapping_add(s);
            }
        } else {
            crow.copy_from_slice(&acc);
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
#[allow(clippy::too_many_arguments)]
unsafe fn kernel_block_avx2(
    a: &[i16],
    lda: usize,
    b: &PackedB,
    k0: usize,
    kd: usize,
    j0: usize,
    m: usize,
    nc: usize,
    c: &mut [u32],
    ldc: usize,
    accumulate: bool,
) {
    use std::arch::x86_64::*;
    let ap = a.as_ptr();
    let bp = b.data.as_ptr();
    let cp = c.as_mut_ptr();
    for i in (0..m).step_by(MR) {
        for j in (0..nc).step_by(NR) {
            let mut c00 = _mm256_setzero_si256();
            let mut c01 = _mm256_setzero_si256();
            let mut c10 = _mm256_setzero_si256();
            let mut c11 = _mm256_setzero_si256();
            let mut c20 = _mm256_setzero_si256();
            let mut c21 = _mm256_setzero_si256();
            let mut c30 = _mm256_setzero_si256();
            let mut c31 = _mm256_setzero_si256();
            let mut brow = bp.add(b.offset(k0 / 2, j0 + j));
            let a0p = ap.add(i * lda) as *const i32;
            let a1p = ap.add((i + 1) * lda) as *const i32;
            let a2p = ap.add((i + 2) * lda) as *const i32;
            let a3p = ap.add((i + 3) * lda) as *const i32;
            for kk in 0..kd / 2 {
                let b0 = _mm256_loadu_si256(brow as *const __m256i);
                let b1 = _mm256_loadu_si256(brow.add(8) as *const __m256i);
                let x0 = _mm256_set1_epi32(a0p.add(kk).read_unaligned());
                let x1 = _mm256_set1_epi32(a1p.add(kk).read_unaligned());
                let x2 = _mm256_set1_epi32(a2p.add(kk).read_unaligned());
                let x3 = _mm256_set1_epi32(a3p.add(kk).read_unaligned());
                c00 = _mm256_add_epi32(c00, _mm256_madd_epi16(x0, b0));
                c01 = _mm256_add_epi32(c01, _mm256_madd_epi16(x0, b1));
                c10 = _mm256_add_epi32(c10, _mm256_madd_epi16(x1, b0));
                c11 = _mm256_add_epi32(c11, _mm256_madd_epi16(x1, b1));
                c20 = _mm256_add_epi32(c20, _mm256_madd_epi16(x2, b0));
                c21 = _mm256_add_epi32(c21, _mm256_madd_epi16(x2, b1));
                c30 = _mm256_add_epi32(c30, _mm256_madd_epi16(x3, b0));
                c31 = _mm256_add_epi32(c31, _mm256_madd_epi16(x3, b1));
                brow = brow.add(NR);
            }
            let rows = [(c00, c01), (c10, c11), (c20, c21), (c30, c31)];
            for (ii, (lo, hi)) in rows.into_iter().enumerate() {
                let dst = cp.add((i + ii) * ldc + j) as *mut __m256i;
                if accumulate {
                    let o0 = _mm256_loadu_si256(dst);
                    let o1 = _mm256_loadu_si256(dst.add(1));
                    _mm256_storeu_si256(dst, _mm256_add_epi32(o0, lo));
                    _mm256_storeu_si256(dst.add(1), _mm256_add_epi32(o1, hi));
                } else {
                    _mm256_storeu_si256(dst, lo);
                    _mm256_storeu_si256(dst.add(1), hi);
                }
            }
        }
    }
}

pub fn gemm(a: &[i16], m: usize, b: &PackedB) -> Vec<u32> {
    let (k, n) = (b.k, b.n);
    assert_eq!(a.len(), m * k);
    assert!(m % MR == 0 && n % NR == 0);
    const RB: usize = 64;
    const KC: usize = 512;
    let mut c = vec![0u32; m * n];
    let run_block = |i0: usize, rows: usize, j0: usize, ncw: usize, out: &mut [u32], ldc: usize| {
        for kc in (0..k).step_by(KC) {
            let kd = KC.min(k - kc);
            kernel_block(&a[i0 * k + kc..], k, b, kc, kd, j0, rows, ncw, out, ldc, kc != 0);
        }
    };
    if m >= 8 * RB || n <= 256 {
        par_chunks_mut(&mut c, RB * n, |blk, cblk| {
            let rows = cblk.len() / n;
            for jc in (0..n).step_by(256) {
                run_block(blk * RB, rows, jc, 256.min(n - jc), &mut cblk[jc..], n);
            }
        });
    } else {
        let tasks: Vec<(usize, usize)> =
            (0..m).step_by(RB).flat_map(|i| (0..n).step_by(256).map(move |j| (i, j))).collect();
        let parts = par_map(tasks.len(), |ti| {
            let (i0, j0) = tasks[ti];
            let (rows, ncw) = (RB.min(m - i0), 256.min(n - j0));
            let mut out = vec![0u32; rows * ncw];
            run_block(i0, rows, j0, ncw, &mut out, ncw);
            out
        });
        for (&(i0, j0), part) in tasks.iter().zip(&parts) {
            let ncw = 256.min(n - j0);
            for (r, row) in part.chunks(ncw).enumerate() {
                c[(i0 + r) * n + j0..(i0 + r) * n + j0 + ncw].copy_from_slice(row);
            }
        }
    }
    c
}

// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Expand-Convolute sparse generator for the public matrix `L^T`, after Raghuraman-Rindal-Tanguy
//! (ePrint 2023/882, "Expand-Convolute Codes for Pseudorandom Correlation Generators from LPN").
//!
//! `G = B C` with `B in F_p^{n1 x K}` having exactly [`EC_B_WEIGHT`] non-zero entries per column (the expander) and
//! `C in F_p^{K x K}` an upper-triangular band of width [`EC_WINDOW`] (the convolution), so column `j` of `G` is
//! `c_{j,0} b_j + c_{j,1} b_{j-1} + c_{j,2} b_{j-2}` and has at most [`EC_B_WEIGHT`] `*` [`EC_WINDOW`] `= 24`
//! non-zero entries. `G` is stored as sparse columns and is the matrix `L^T` of the masked delegation:
//!
//! * the mask `H G` costs `24 K` multiplications per row, against `n1 K` for the dense matrix;
//! * the public hint `G W` costs `24 K N` multiply-adds, against `n1 K N`, and is the same exact integer product
//!   reduced mod `p`, so `G W` stays public and nothing about the exactness of the correction changes.
//!
//! Distance and security. The dense `L^T` is analysed through its dual: the floor `m*` of
//! [`super::LpnParams::dual_floor`] is a first-moment bound for a uniform matrix. Nothing in this file proves that
//! bound for `G`. The columns of `G` are 24-sparse, so a dual word `v` (`G v = 0`) is `B (C v) = 0`: its weight is
//! governed by the dual words of the 8-sparse `B` and by how far the inverse band `C^{-1}` spreads them. RRT prove
//! a high minimum distance for their parameterisation over `F_2`-like rings with a stronger expander and a longer
//! convolution window than the one here, and the field, window and expander here are this repository's own
//! instantiation. The sized noise `t` of a profile is the dense-matrix `t`; the EC generator is an opt-in
//! performance mode ([`super::LpnGenerator::ExpandConvolute`]) whose distance has not been certified, and the
//! dense generator stays the default.

use super::{red31, red31_i64, P31};
use crate::par::par_map;
use crate::xof::{ds, Digest, Ts};

/// Non-zero entries per column of the expander `B`.
pub const EC_B_WEIGHT: usize = 8;
/// Width of the convolution band: column `j` of `G` mixes `b_j, b_{j-1}, .., b_{j-EC_WINDOW+1}`.
pub const EC_WINDOW: usize = 3;
/// Upper bound on the entries of one column of `G`.
pub const EC_COL_WEIGHT_MAX: usize = EC_B_WEIGHT * EC_WINDOW;

/// Sparse `G` (`n1 x K`) in column form: column `j` is `rows[col_ptr[j]..col_ptr[j+1]]` with matching `vals`
/// (entries in `[1, p)`, rows strictly increasing).
pub struct EcMatrix {
    n1: usize,
    k: usize,
    col_ptr: Vec<u32>,
    rows: Vec<u32>,
    vals: Vec<i32>,
}

impl EcMatrix {
    pub fn generate(n1: usize, k: usize, seed: &Digest) -> Self {
        assert!(n1 >= EC_B_WEIGHT && k >= 1);
        // `b_j`: `EC_B_WEIGHT` distinct rows with values in `[1, p)`, and the band coefficients `c_{j, o}`.
        let cols: Vec<(Vec<(u32, u32)>, [u32; EC_WINDOW])> = par_map(k, |j| {
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(seed).absorb(b"lpn_mask/L/expand_convolute").absorb_u32(k as u32).absorb_u32(n1 as u32).absorb_u32(j as u32);
            let mut st = h.reader();
            let mut b: Vec<(u32, u32)> = Vec::with_capacity(EC_B_WEIGHT);
            while b.len() < EC_B_WEIGHT {
                let r = st.next_below(n1 as u64) as u32;
                if b.iter().all(|&(q, _)| q != r) {
                    b.push((r, (1 + st.next_below(P31 - 1)) as u32));
                }
            }
            let c: [u32; EC_WINDOW] = std::array::from_fn(|_| (1 + st.next_below(P31 - 1)) as u32);
            (b, c)
        });
        let mut col_ptr = Vec::with_capacity(k + 1);
        let mut rows = Vec::with_capacity(k * EC_COL_WEIGHT_MAX);
        let mut vals = Vec::with_capacity(k * EC_COL_WEIGHT_MAX);
        col_ptr.push(0u32);
        let mut buf: Vec<(u32, u64)> = Vec::with_capacity(EC_COL_WEIGHT_MAX);
        for j in 0..k {
            buf.clear();
            for o in 0..EC_WINDOW.min(j + 1) {
                let c = cols[j].1[o] as u64;
                for &(r, v) in &cols[j - o].0 {
                    buf.push((r, red31(c * v as u64)));
                }
            }
            buf.sort_unstable_by_key(|&(r, _)| r);
            let mut i = 0;
            while i < buf.len() {
                let r = buf[i].0;
                let mut s = 0u64;
                while i < buf.len() && buf[i].0 == r {
                    s = red31(s + buf[i].1);
                    i += 1;
                }
                if s != 0 {
                    rows.push(r);
                    vals.push(s as i32);
                }
            }
            col_ptr.push(rows.len() as u32);
        }
        Self { n1, k, col_ptr, rows, vals }
    }

    pub fn nnz(&self) -> usize {
        self.rows.len()
    }

    #[inline]
    fn col(&self, j: usize) -> (&[u32], &[i32]) {
        let (a, b) = (self.col_ptr[j] as usize, self.col_ptr[j + 1] as usize);
        (&self.rows[a..b], &self.vals[a..b])
    }

    /// Largest column weight present.
    pub fn max_col_weight(&self) -> usize {
        (0..self.k).map(|j| (self.col_ptr[j + 1] - self.col_ptr[j]) as usize).max().unwrap_or(0)
    }

    /// `H G mod p` for `H in [0, p)^{T x n1}` row-major: `T x K`, row-major.
    pub fn mask_rows(&self, h: &[u32], t_tok: usize) -> Vec<u64> {
        assert_eq!(h.len(), t_tok * self.n1);
        const CB: usize = 1024;
        let nb = self.k.div_ceil(CB);
        let blocks = par_map(t_tok * nb, |blk| {
            let (i, b) = (blk / nb, blk % nb);
            let hrow = &h[i * self.n1..(i + 1) * self.n1];
            (b * CB..((b + 1) * CB).min(self.k))
                .map(|j| {
                    let (rows, vals) = self.col(j);
                    let s: u64 = rows.iter().zip(vals).map(|(&r, &v)| red31(hrow[r as usize] as u64 * v as u64)).sum();
                    red31(s)
                })
                .collect::<Vec<u64>>()
        });
        let mut out = Vec::with_capacity(t_tok * self.k);
        for blk in blocks {
            out.extend(blk);
        }
        out
    }

    /// `G W mod p` (`n1 x n`, row-major, entries in `[0, p)`) for `W` an `i8` matrix `K x n`. The sum is exact in
    /// `i64` before the reduction: an output entry has at most `K` terms of magnitude `< 2^31 * 127`.
    pub fn times_weight(&self, w: &[i8], n: usize) -> Vec<i32> {
        assert_eq!(w.len(), self.k * n);
        assert!((self.k as u128) * (P31 as u128) * 127 < 1u128 << 63);
        const NB: usize = 64;
        let nbk = n.div_ceil(NB);
        let blocks = par_map(nbk, |b| {
            let (c0, c1) = (b * NB, ((b + 1) * NB).min(n));
            let nl = c1 - c0;
            let mut acc = vec![0i64; self.n1 * nl];
            let mut wide = [0i32; NB];
            for j in 0..self.k {
                // Widen once per `W` row so the inner loop is a 32 x 32 -> 64 multiply-accumulate.
                for (d, &wv) in wide.iter_mut().zip(&w[j * n + c0..j * n + c1]) {
                    *d = wv as i32;
                }
                let wrow = &wide[..nl];
                let (rows, vals) = self.col(j);
                for (&r, &v) in rows.iter().zip(vals) {
                    let dst = &mut acc[r as usize * nl..(r as usize + 1) * nl];
                    for (a, &wv) in dst.iter_mut().zip(wrow) {
                        *a += v as i64 * wv as i64;
                    }
                }
            }
            acc.into_iter().map(|v| red31_i64(v) as i32).collect::<Vec<i32>>()
        });
        let mut out = vec![0i32; self.n1 * n];
        for (b, acc) in blocks.into_iter().enumerate() {
            let (c0, c1) = (b * NB, ((b + 1) * NB).min(n));
            let nl = c1 - c0;
            for r in 0..self.n1 {
                out[r * n + c0..r * n + c1].copy_from_slice(&acc[r * nl..(r + 1) * nl]);
            }
        }
        out
    }

    /// The dense `n1 x K` matrix (row-major), for tests and for callers that need the dense form.
    pub fn to_dense(&self) -> Vec<i32> {
        let mut d = vec![0i32; self.n1 * self.k];
        for j in 0..self.k {
            let (rows, vals) = self.col(j);
            for (&r, &v) in rows.iter().zip(vals) {
                d[r as usize * self.k + j] = v;
            }
        }
        d
    }
}

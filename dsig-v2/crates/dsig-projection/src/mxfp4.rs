// SPDX-License-Identifier: AGPL-3.0-or-later
//! `MXFP4`, the 4-bit format of the OCP Microscaling specification v1.0: blocks of 32 `E2M1` elements
//! with one `E8M0` scale, 17 bytes, low nibble first (Lean `Dreggference.Moe.Mxfp4`).
//!
//! An element is `0, 0.5, 1, 1.5, 2, 3, 4, 6` or its negative, and a scale byte `b` is `2^(b - 127)`. So
//! twice an element is a small integer, and a weight is an integer in units of `2^(BIAS - 128)`:
//! `W = twice(nibble) * 2^(b - BIAS)`. The unit is one for the format, so weights of different blocks,
//! experts and matrices are added as they are and nothing is rounded.
//!
//! A block outside the unit's range is refused, unless all its elements are zero; so is a NaN scale (255).
//! Largest weight: `12 * 2^MAX_SHIFT < 2^32`.

use dsig_field::fp::{add_raw, neg_raw};
use dsig_field::par;

use super::{B61Ext5, Fp, LAZY_ADDS, Result, SumcheckVerifyError, Tile, WeightFormat, reduce_p61_lt_8p};

/// The scale byte of the unit: a block scaled by `2^(BIAS - 127)` holds its elements' doubles.
pub const BIAS: u8 = 103;
/// The largest `b - BIAS`.
pub const MAX_SHIFT: u8 = 28;
pub const ELEMS: usize = 32;
pub const BYTES: usize = 17;

/// Twice the element of each code.
pub const TWICE: [i8; 16] = [0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12];

pub enum Mxfp4 {}

impl WeightFormat for Mxfp4 {
    const NAME: &'static [u8] = b"ocp-mxfp4";
    const ELEMS: usize = ELEMS;
    const BYTES: usize = BYTES;
    type Tile = Mxfp4Tile;

    fn decode(rows: usize, cols: usize, raw: &[u8]) -> Result<Mxfp4Tile> {
        let blocks = cols / ELEMS;
        let want = rows.checked_mul(blocks).and_then(|n| n.checked_mul(BYTES));
        if rows == 0 || cols == 0 || cols % ELEMS != 0 || want != Some(raw.len()) {
            return Err(SumcheckVerifyError::InvalidShape(format!("MXFP4 tile {rows} x {cols} of {} bytes", raw.len())));
        }
        let mut shifts = Vec::with_capacity(rows * blocks);
        for b in raw.chunks_exact(BYTES) {
            let zero = b[..16].iter().all(|&v| v & 0x77 == 0);
            shifts.push(match b[16].checked_sub(BIAS) {
                Some(s) if s <= MAX_SHIFT => s,
                _ if zero && b[16] != 255 => 0,
                _ => return Err(SumcheckVerifyError::InvalidShape(format!("MXFP4 scale byte {}", b[16]))),
            });
        }
        Ok(Mxfp4Tile { rows, cols, raw: raw.to_vec(), shifts })
    }
}

/// Rows of `MXFP4` blocks, packed as they came.
pub struct Mxfp4Tile {
    rows: usize,
    cols: usize,
    raw: Vec<u8>,
    /// `b - BIAS` of each block.
    shifts: Vec<u8>,
}

/// `v * TWICE[c]` for every code `c`, limb by limb.
type Table = [[u64; 16]; 5];

fn table(v: [u64; 5]) -> Table {
    v.map(|a| {
        let two = add_raw(a, a);
        let three = add_raw(two, a);
        let (four, six) = (add_raw(two, two), add_raw(three, three));
        let m = [0, a, two, three, four, six, add_raw(four, four), add_raw(six, six)];
        std::array::from_fn(|c| if c < 8 { m[c] } else { neg_raw(m[c - 8]) })
    })
}

/// Sums of a block's 32 columns, limb by limb.
type Sums = [[u64; ELEMS]; 5];

#[inline(always)]
fn add_block(acc: &mut Sums, codes: &[u8; 16], t: &Table) {
    for (a, t) in acc.iter_mut().zip(t) {
        for (pair, &c) in a.chunks_exact_mut(2).zip(codes) {
            pair[0] = pair[0].wrapping_add(t[(c & 15) as usize]);
            pair[1] = pair[1].wrapping_add(t[(c >> 4) as usize]);
        }
    }
}

/// [`add_block`] with two table registers to a limb and a permutation as the lookup.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
fn add_block_avx512(acc: &mut Sums, codes: &[u8; 16], t: &Table) {
    use std::arch::x86_64::*;
    // Safety: every load and store is inside the arrays: 16 bytes of `codes`, 16 words of a table limb and
    // 32 words of a sum limb.
    unsafe {
        let b = _mm_loadu_si128(codes.as_ptr().cast());
        let low = _mm_set1_epi8(15);
        let (lo, hi) = (_mm_and_si128(b, low), _mm_and_si128(_mm_srli_epi16::<4>(b), low));
        let (a, z) = (_mm_unpacklo_epi8(lo, hi), _mm_unpackhi_epi8(lo, hi));
        let idx = [a, _mm_srli_si128::<8>(a), z, _mm_srli_si128::<8>(z)].map(|v| _mm512_cvtepu8_epi64(v));
        for (acc, t) in acc.iter_mut().zip(t) {
            let (t0, t1) = (_mm512_loadu_si512(t.as_ptr().cast()), _mm512_loadu_si512(t.as_ptr().add(8).cast()));
            for (k, i) in idx.iter().enumerate() {
                let p = acc.as_mut_ptr().add(8 * k);
                let v = _mm512_permutex2var_epi64(t0, *i, t1);
                _mm512_storeu_si512(p.cast(), _mm512_add_epi64(_mm512_loadu_si512(p.cast()), v));
            }
        }
    }
}

#[inline(always)]
fn reduce(acc: &mut Sums) {
    acc.iter_mut().flatten().for_each(|a| *a = reduce_p61_lt_8p(*a));
}

impl Mxfp4Tile {
    fn block(&self, r: usize, b: usize) -> (&[u8; 16], u8) {
        let i = r * (self.cols / ELEMS) + b;
        (self.raw[i * BYTES..].first_chunk().expect("a block"), self.shifts[i])
    }

    /// The weight at `(r, c)`.
    pub fn weight(&self, r: usize, c: usize) -> i64 {
        let (codes, s) = self.block(r, c / ELEMS);
        let j = c % ELEMS;
        i64::from(TWICE[(codes[j / 2] >> (4 * (j % 2)) & 15) as usize]) << s
    }

    /// Add rows `at..at + eq.len()` to the sums. Tables are kept for one batch of rows, one to a row and shift.
    #[inline(always)]
    fn bind_with(&self, at: usize, eq: &[B61Ext5], acc: &mut [Sums], add: impl Fn(&mut Sums, &[u8; 16], &Table)) {
        const S: usize = MAX_SHIFT as usize + 1;
        let mut tables = vec![[[0u64; 16]; 5]; LAZY_ADDS * S];
        for (i, eq) in eq.chunks(LAZY_ADDS).enumerate() {
            let first = at + i * LAZY_ADDS;
            let mut made = [0u32; LAZY_ADDS];
            for (b, acc) in acc.iter_mut().enumerate() {
                for (k, e) in eq.iter().enumerate() {
                    let (codes, s) = self.block(first + k, b);
                    let t = &mut tables[k * S + s as usize];
                    if made[k] >> s & 1 == 0 {
                        made[k] |= 1 << s;
                        *t = table(e.mul_base(Fp::new(1 << s)).to_raw_u64s());
                    }
                    add(acc, codes, t);
                }
                reduce(acc);
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx512f")]
    fn bind_avx512(&self, at: usize, eq: &[B61Ext5], acc: &mut [Sums]) {
        self.bind_with(at, eq, acc, |a, c, t| add_block_avx512(a, c, t));
    }

    fn bind(&self, at: usize, eq: &[B61Ext5], acc: &mut [Sums]) {
        #[cfg(target_arch = "x86_64")]
        if std::is_x86_feature_detected!("avx512f") {
            // Safety: the feature is there.
            return unsafe { self.bind_avx512(at, eq, acc) };
        }
        self.bind_with(at, eq, acc, add_block);
    }

    /// [`Tile::bind_rows`] with `bind` as its kernel, on as many threads as there are.
    fn bind_rows_by(&self, eq: &[B61Ext5], bind: impl Fn(usize, &[B61Ext5], &mut [Sums]) + Sync) -> Vec<B61Ext5> {
        assert!(eq.len() >= self.rows, "a challenge for each row");
        let zero = || vec![[[0u64; ELEMS]; 5]; self.cols / ELEMS];
        let parts = par::threads().min(self.rows.div_ceil(64)).max(1);
        let per = self.rows.div_ceil(parts).next_multiple_of(LAZY_ADDS);
        let sums = par::map_range(self.rows.div_ceil(per), 1, |i| {
            let mut acc = zero();
            bind(i * per, &eq[i * per..self.rows.min((i + 1) * per)], &mut acc);
            acc
        });
        let mut sums = sums.into_iter();
        let mut acc = sums.next().expect("a row");
        for part in sums {
            for (a, b) in acc.iter_mut().flatten().flatten().zip(part.iter().flatten().flatten()) {
                *a = add_raw(*a, *b);
            }
        }
        let column = |b: &Sums, j: usize| B61Ext5::from_raw_u64s(std::array::from_fn(|l| b[l][j])).expect("reduced");
        acc.iter().flat_map(|b| (0..ELEMS).map(move |j| column(b, j))).collect()
    }

    /// The kernel every machine has.
    #[cfg(test)]
    pub(crate) fn bind_rows_portable(&self, eq: &[B61Ext5]) -> Vec<B61Ext5> {
        self.bind_rows_by(eq, |at, eq, acc| self.bind_with(at, eq, acc, add_block))
    }

    /// `sum_c W[r][c] x[t][c]` for every row `r` of the tile and row `t` of `x`, as `out[t * rows + r]`. Exact:
    /// a block's sum is below `32 * 12 * 2^15`, and `cols * 12 * 2^MAX_SHIFT * 2^15 < 2^63` for up to `2^15` columns.
    pub fn product(&self, x: &[i16]) -> Vec<i64> {
        assert!(x.len() % self.cols == 0 && self.cols <= 1 << 15, "rows of the tile's width");
        let t = x.len() / self.cols;
        let rows = par::map_range(self.rows, 16, |r| {
            let mut w = vec![0i16; self.cols];
            for (b, w) in w.chunks_exact_mut(ELEMS).enumerate() {
                let codes = self.block(r, b).0;
                for (w, &c) in w.chunks_exact_mut(2).zip(codes) {
                    w[0] = TWICE[(c & 15) as usize].into();
                    w[1] = TWICE[(c >> 4) as usize].into();
                }
            }
            let shifts = &self.shifts[r * (self.cols / ELEMS)..][..self.cols / ELEMS];
            let dot = |x: &[i16]| -> i64 {
                let blocks = x.as_chunks::<ELEMS>().0.iter().zip(w.as_chunks::<ELEMS>().0).zip(shifts);
                blocks.map(|((x, w), s)| i64::from(x.iter().zip(w).map(|(&x, &w)| i32::from(x) * i32::from(w)).sum::<i32>()) << s).sum()
            };
            x.chunks_exact(self.cols).map(dot).collect::<Vec<i64>>()
        });
        (0..t).flat_map(|t| rows.iter().map(move |r| r[t])).collect()
    }
}

impl Tile for Mxfp4Tile {
    fn rows(&self) -> usize {
        self.rows
    }

    fn cols(&self) -> usize {
        self.cols
    }

    fn bind_rows(&self, eq: &[B61Ext5]) -> Vec<B61Ext5> {
        self.bind_rows_by(eq, |at, eq, acc| self.bind(at, eq, acc))
    }

    fn fill(&self, region: &mut [Fp], col_vars: usize) {
        let n = region.len().min(self.rows << col_vars);
        par::for_each_aligned_chunk_mut(&mut region[..n], 1 << col_vars, 1 << 14, |at, part| {
            for (i, row) in part.chunks_exact_mut(1 << col_vars).enumerate() {
                for (b, out) in row[..self.cols].chunks_exact_mut(ELEMS).enumerate() {
                    let (codes, s) = self.block((at >> col_vars) + i, b);
                    let of: [Fp; 16] = TWICE.map(|v| Fp::from_i64(i64::from(v) << s));
                    for (out, &c) in out.chunks_exact_mut(2).zip(codes) {
                        out[0] = of[(c & 15) as usize];
                        out[1] = of[(c >> 4) as usize];
                    }
                }
            }
        });
    }

    fn magnitude(&self) -> u64 {
        let blocks = self.raw.chunks_exact(BYTES).zip(&self.shifts);
        let top = |b: &[u8]| b[..16].iter().flat_map(|&c| [c & 7, c >> 4 & 7]).max().expect("codes");
        blocks.map(|(b, &s)| (TWICE[top(b) as usize] as u64) << s).max().unwrap_or(0)
    }
}

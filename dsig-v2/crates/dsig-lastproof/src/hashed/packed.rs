// SPDX-License-Identifier: AGPL-3.0-or-later
//! The table's rows with their first variables bound, made from the digits when a round reads them.
//!
//! After `m` rounds row `j` of what is left is `Σ_h eq(x, h) T(j + h 2^(k - m))`, over the `2^m` rows of digits that it stands for
//! (`Dsig.Piop.SplitEqSvo.bound_eq_sum`, and `Dsig.LastProof.bound_read` with the rows' order and those above the first). A digit is below
//! five, so a cell's part from two of these rows is one of 25 elements, found by the two digits together
//! (`Dsig.Piop.SplitEqSvo.bound_eq_pairs`). A thread makes the few rows its pairs read, and the table of elements is built once it is
//! `2^CUT` times smaller than the digits' was.

use super::{Bound, Kept, Lane, Round, Rows, WORD, WORDS, pairs};
use crate::circuit::{BASE, ROW};
use crate::field::{E, reversed};
use crate::lanes::factor;
use crate::prover::eq_table;
use rayon::prelude::*;

/// The variables bound when the table of elements is built.
pub(super) const CUT: usize = 5;
/// Pairs of a round a thread takes at a time, whose rows it keeps.
const SOME: usize = 1 << 4;
const CELLS: usize = 1 << ROW;

/// A word's 64 places side by side, a byte each: the digits of two rows as one number.
type Codes = [[u8; 64]; WORDS];
/// A coordinate at a time, the elements of the codes.
type Lookup = [[u32; 32]; 6];

/// A table of digits with some of its rows' variables bound.
pub(super) struct Packed<'a> {
    table: &'a [u8],
    /// Rows left.
    rows: usize,
    /// Of each two rows of digits that a row is of: how far the first is from it, and what the two digits stand for. The second is half the
    /// table further on.
    parts: Vec<(usize, Lookup)>,
    kernel: Kernel,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kernel {
    Plain,
    #[cfg(target_arch = "x86_64")]
    Avx2,
    #[cfg(target_arch = "x86_64")]
    Avx512,
}

impl Kernel {
    fn best() -> Kernel {
        #[cfg(target_arch = "x86_64")]
        {
            if crate::field::has_512() {
                return Kernel::Avx512;
            }
            if is_x86_feature_detected!("avx2") {
                return Kernel::Avx2;
            }
        }
        Kernel::Plain
    }
    /// What the second digit of a code is multiplied by. Vectors of 256 bits look the digits up one by one, by three bits each.
    fn by(self) -> u8 {
        match self {
            #[cfg(target_arch = "x86_64")]
            Kernel::Avx2 => 8,
            _ => BASE as u8,
        }
    }
}

/// `x + y` for residues.
#[inline(always)]
fn add(x: u32, y: u32) -> u32 {
    crate::field::add(x, y)
}

/// The codes of two rows of digits: cell `b + 32 u` to place `u` of word `b`, by six steps that each turn an index by one bit.
#[inline(always)]
fn codes(lo: &[u8; CELLS], hi: &[u8; CELLS], by: u8, out: &mut Codes) {
    let mut a = [0u8; CELLS];
    for i in 0..CELLS {
        a[i] = lo[i] + by * hi[i];
    }
    for _ in 0..6 {
        let mut next = [0u8; CELLS];
        let (first, second) = a.split_at(CELLS / 2);
        for i in 0..CELLS / 2 {
            next[2 * i] = first[i];
            next[2 * i + 1] = second[i];
        }
        a = next;
    }
    out.as_flattened_mut().copy_from_slice(&a);
}

fn sums(codes: &[Codes], parts: &[(usize, Lookup)], out: &mut [u32]) {
    for (b, word) in out.as_chunks_mut::<WORD>().0.iter_mut().enumerate() {
        for (c, lane) in word.as_chunks_mut::<64>().0.iter_mut().enumerate() {
            for (u, o) in lane.iter_mut().enumerate() {
                *o = codes.iter().zip(parts).fold(0, |s, (codes, (_, of))| add(s, of[c][codes[b][u] as usize]));
            }
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
fn sums_avx2(codes: &[Codes], parts: &[(usize, Lookup)], out: &mut [u32]) {
    use crate::field::P;
    use std::arch::x86_64::*;
    assert!(out.len() == WORDS * WORD && codes.len() == parts.len());
    let p = _mm256_set1_epi32(P as i32);
    let plus = |x: __m256i, y: __m256i| {
        let s = _mm256_add_epi32(x, y);
        _mm256_min_epu32(s, _mm256_sub_epi32(s, p))
    };
    // A digit alone: the first's elements, and the second's, which are five apart.
    let ones: Vec<[[[u32; 8]; 6]; 2]> = parts
        .iter()
        .map(|(_, of)| [1, BASE as usize].map(|by| std::array::from_fn(|c| std::array::from_fn(|d| if d < BASE as usize { of[c][by * d] } else { 0 }))))
        .collect();
    for b in 0..WORDS {
        for q in 0..8 {
            let mut acc = [_mm256_setzero_si256(); 6];
            for (codes, ones) in codes.iter().zip(&ones) {
                // SAFETY: eight bytes of a word's 64; whole arrays of eight words.
                unsafe {
                    let first = _mm256_cvtepu8_epi32(_mm_loadl_epi64(codes[b].as_ptr().add(8 * q).cast()));
                    let second = _mm256_srli_epi32(first, 3);
                    for (c, acc) in acc.iter_mut().enumerate() {
                        let x = _mm256_permutevar8x32_epi32(_mm256_loadu_si256(ones[0][c].as_ptr().cast()), first);
                        let y = _mm256_permutevar8x32_epi32(_mm256_loadu_si256(ones[1][c].as_ptr().cast()), second);
                        *acc = plus(*acc, plus(x, y));
                    }
                }
            }
            for (c, acc) in acc.iter().enumerate() {
                // SAFETY: `b < 32`, `c < 6`, `q < 8`: within the row's words.
                unsafe { _mm256_storeu_si256(out.as_mut_ptr().add(b * WORD + 64 * c + 8 * q).cast(), *acc) };
            }
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
fn sums_avx512(codes: &[Codes], parts: &[(usize, Lookup)], out: &mut [u32]) {
    use crate::field::P;
    use std::arch::x86_64::*;
    assert!(out.len() == WORDS * WORD && codes.len() == parts.len());
    let p = _mm512_set1_epi32(P as i32);
    for b in 0..WORDS {
        for q in 0..4 {
            let mut acc = [_mm512_setzero_si512(); 6];
            for (codes, (_, of)) in codes.iter().zip(parts) {
                // SAFETY: sixteen bytes of a word's 64; the two halves of 32 words.
                unsafe {
                    let code = _mm512_cvtepu8_epi32(_mm_loadu_si128(codes[b].as_ptr().add(16 * q).cast()));
                    for (acc, of) in acc.iter_mut().zip(of) {
                        let (low, high) = (_mm512_loadu_si512(of.as_ptr().cast()), _mm512_loadu_si512(of.as_ptr().add(16).cast()));
                        let s = _mm512_add_epi32(*acc, _mm512_permutex2var_epi32(low, code, high));
                        *acc = _mm512_min_epu32(s, _mm512_sub_epi32(s, p));
                    }
                }
            }
            for (c, acc) in acc.iter().enumerate() {
                // SAFETY: `b < 32`, `c < 6`, `q < 4`: within the row's words.
                unsafe { _mm512_storeu_si512(out.as_mut_ptr().add(b * WORD + 64 * c + 16 * q).cast(), *acc) };
            }
        }
    }
}

impl<'a> Packed<'a> {
    /// A table of `2^k` rows of digits below five, with its first variables, a row's bits from the top, at `at`: one at least.
    pub(super) fn new(table: &'a [u8], k: usize, at: &[E]) -> Packed<'a> {
        Packed::with(table, k, at, Kernel::best())
    }

    fn with(table: &'a [u8], k: usize, at: &[E], kernel: Kernel) -> Packed<'a> {
        let m = at.len();
        assert!(table.len() == CELLS << k && 0 < m && m <= k);
        let rows = 1 << (k - m);
        let eq = eq_table(at);
        let parts = eq.as_chunks::<2>().0.iter().enumerate().map(|(i, [lo, hi])| {
            let mut of = [[0; 32]; 6];
            for code in 0..BASE * BASE {
                let e = factor(lo.scale(code % BASE) + hi.scale(code / BASE));
                (0..6).for_each(|c| of[c][code as usize] = e.0[c]);
            }
            (reversed(i, m - 1) * rows, of)
        });
        Packed { table, rows, parts: parts.collect(), kernel }
    }

    /// Row `row`, from -2 on, as a table of elements has it. `kept` has a place for each two rows of digits.
    fn row(&self, row: isize, kept: &mut [Codes], out: &mut [u32]) {
        #[inline(always)]
        fn all(p: &Packed, row: isize, kept: &mut [Codes]) {
            let (by, half) = (p.kernel.by(), p.table.len() / CELLS / 2);
            // A row above the first is the first.
            let digits = |r: isize| -> &[u8; CELLS] { p.table[r.max(0) as usize * CELLS..].first_chunk().expect("a row of the table") };
            for ((from, _), out) in p.parts.iter().zip(kept) {
                let r = row + *from as isize;
                codes(digits(r), digits(r + half as isize), by, out);
            }
        }
        crate::field::wide(
            #[inline(always)]
            || all(self, row, kept),
        );
        match self.kernel {
            Kernel::Plain => sums(kept, &self.parts, out),
            // SAFETY: the processor has what the kernel is chosen by.
            #[cfg(target_arch = "x86_64")]
            Kernel::Avx2 => unsafe { sums_avx2(kept, &self.parts, out) },
            #[cfg(target_arch = "x86_64")]
            Kernel::Avx512 => unsafe { sums_avx512(kept, &self.parts, out) },
        }
    }

    fn places(&self) -> Vec<Codes> {
        vec![[[0; 64]; WORDS]; self.parts.len()]
    }

    /// The table of elements.
    pub(super) fn bound(&self) -> Bound {
        let mut cells = vec![0u32; (self.rows + 2) * WORDS * WORD];
        cells
            .par_chunks_exact_mut(WORDS * WORD)
            .enumerate()
            .for_each_init(|| self.places(), |kept, (i, out)| self.row(i as isize - 2, kept, out));
        Bound { cells }
    }

    /// A round over the rows, as `super::round` makes it of the table of elements.
    pub(super) fn round(&self, r: &Round) -> [E; 6] {
        assert_eq!(2 * r.half, self.rows);
        (0..r.half.div_ceil(SOME))
            .into_par_iter()
            .map_init(
                || (Kept::new(), Window::new(r.half), self.places()),
                |(k, window, kept), part| {
                    let (from, to) = (part * SOME, ((part + 1) * SOME).min(r.half));
                    window.make(self, from, to, kept);
                    pairs(window, r, from, to, k)
                },
            )
            .reduce(|| [E::ZERO; 6], |a, b| std::array::from_fn(|i| a[i] + b[i]))
    }
}

/// The rows that a few pairs read: from two before the first of them up to the last, and the same `half` further on.
struct Window {
    from: usize,
    to: usize,
    half: usize,
    rows: Bound,
}

/// Rows of a half.
const HELD: usize = SOME + 2;

impl Window {
    fn new(half: usize) -> Window {
        Window { from: 0, to: 0, half, rows: Bound { cells: vec![0; 2 * HELD * WORDS * WORD] } }
    }

    fn make(&mut self, of: &Packed, from: usize, to: usize, kept: &mut [Codes]) {
        (self.from, self.to) = (from, to);
        for (upper, rows) in self.rows.cells.chunks_exact_mut(HELD * WORDS * WORD).enumerate() {
            for (i, out) in rows.chunks_exact_mut(WORDS * WORD).enumerate().take(to - from + 2) {
                of.row((from + upper * self.half + i) as isize - 2, kept, out);
            }
        }
    }

    /// Where the row is among those held, which count from -2.
    #[inline(always)]
    fn place(&self, row: isize) -> isize {
        let at = row - self.from as isize;
        // The last two rows made of the lower half may be the first two of the upper.
        if row < self.to as isize { at } else { at - self.half as isize + HELD as isize }
    }
}

impl Rows for Window {
    #[inline]
    fn word(&self, row: isize, b: usize, out: &mut Lane) {
        self.rows.word(self.place(row), b, out)
    }
    #[inline]
    fn flag(&self, row: isize, u: usize) -> E {
        self.rows.flag(self.place(row), u)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::random;

    fn kernels() -> Vec<Kernel> {
        let mut all = vec![Kernel::Plain];
        #[cfg(target_arch = "x86_64")]
        {
            all.extend(is_x86_feature_detected!("avx2").then_some(Kernel::Avx2));
            all.extend(crate::field::has_512().then_some(Kernel::Avx512));
        }
        all
    }

    /// Whatever the digits, the rows made from them are those of the table of elements folded a variable at a time, and so are the rounds.
    #[test]
    fn rows_from_digits_are_the_folded_rows() {
        let k = 7;
        let mut next = random(11);
        let table: Vec<u8> = (0..CELLS << k).map(|_| (next() % BASE as u64) as u8).collect();
        let mut element = || E(std::array::from_fn(|_| (next() % crate::field::P as u64) as u32));
        let at: Vec<E> = (0..k).map(|_| element()).collect();
        let (lam, eqw, eqp) = (element(), eq_table(&at[..5]), eq_table(&at[..6]));
        let mut folded = Bound::first(&table, 1 << (k - 1), at[0]);
        for m in 1..=k {
            if m > 1 {
                folded.fold(1 << (k - m), at[m - 1]);
            }
            for kernel in kernels() {
                let packed = Packed::with(&table, k, &at[..m], kernel);
                assert!(packed.bound().cells == folded.cells, "{m} variables bound, {kernel:?}");
                if m < k {
                    let r = Round { half: 1 << (k - 1 - m), eqr: &eq_table(&at[m + 1..]), eqw: &eqw, eqp: &eqp, lam };
                    assert_eq!(packed.round(&r), super::super::round(&folded, &r), "round {m}, {kernel:?}");
                }
            }
        }
    }
}

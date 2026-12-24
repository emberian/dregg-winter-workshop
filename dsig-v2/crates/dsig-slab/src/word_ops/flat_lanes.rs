// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rows of a flat [`WordSystem`] in many lanes, eight lanes at a time.
//!
//! Every [`ShiftOp`] is one form, `((x rotr32 r) rotr rot >>a ash) & mask` with `rotr32` on both halves ([`Form`]), so a term
//! takes no branch and is the same few vector instructions on the word of eight lanes. The lanes' words are
//! transposed once a batch, and the finished rows are transposed back, eight at a time, where they belong.

use std::collections::BTreeMap;

use super::{ShiftOp, WordSystem};

/// Lanes of a batch, and rows written back at once.
const N: usize = 8;

/// `((x rotr32 r32) rotr rot >>a ash) & mask`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Form {
    /// The rotation of the halves, in both halves of the word.
    r32: u64,
    rot: u64,
    ash: u64,
    mask: u64,
}

impl Form {
    /// The form of `op`; `None` when it is zero.
    fn of(op: ShiftOp) -> Option<Self> {
        let rsm = |rot: u32, ash: u32, mask: u64| Some(Self { r32: 0, rot: u64::from(rot & 63), ash: u64::from(ash & 63), mask });
        let halves = |m: u32| u64::from(m) | (u64::from(m) << 32);
        let r32 = |r: u8| u64::from(r & 31) | (u64::from(r & 31) << 32);
        match op {
            ShiftOp::Id => rsm(0, 0, u64::MAX),
            ShiftOp::Sll(s) if s < 64 => rsm(64 - u32::from(s), 0, u64::MAX << s),
            ShiftOp::Srl(s) if s < 64 => rsm(u32::from(s), 0, u64::MAX >> s),
            ShiftOp::Sar(s) => rsm(0, u32::from(s.min(63)), u64::MAX),
            ShiftOp::Rotr64(s) => rsm(u32::from(s), 0, u64::MAX),
            ShiftOp::Sll32(s) if s < 32 => rsm(64 - u32::from(s), 0, halves(u32::MAX << s)),
            ShiftOp::Srl32(s) if s < 32 => rsm(u32::from(s), 0, halves(u32::MAX >> s)),
            ShiftOp::Sll(_) | ShiftOp::Srl(_) | ShiftOp::Sll32(_) | ShiftOp::Srl32(_) => None,
            ShiftOp::Rotr32(s) => Some(Self { r32: r32(s), rot: 0, ash: 0, mask: u64::MAX }),
            // The rotated half moves to its place, one bit further with `sll1`, whose lowest bit is zero.
            ShiftOp::LaneRot32 { src_hi, dst_hi, rotr, sll1 } => {
                let (from, to) = (32 * u64::from(src_hi), 32 * u64::from(dst_hi) + u64::from(sll1));
                let half = if sll1 { u32::MAX - 1 } else { u32::MAX };
                Some(Self { r32: r32(rotr), rot: from.wrapping_sub(to) & 63, ash: 0, mask: u64::from(half) << (32 * u32::from(dst_hi)) })
            }
            ShiftOp::Rsm { rot, ash, mask } => rsm(u32::from(rot), u32::from(ash), mask.bits()),
        }
    }

    #[inline(always)]
    fn apply(&self, x: u64) -> u64 {
        let r = self.r32 as u32;
        let y = u64::from((x as u32).rotate_right(r)) | (u64::from(((x >> 32) as u32).rotate_right(r)) << 32);
        (((y.rotate_right(self.rot as u32) as i64) >> self.ash) as u64) & self.mask
    }
}

/// A flat system's rows with their operations as [`Form`]s.
pub(super) struct FlatRows<'a> {
    /// The forms the terms name.
    forms: Vec<Form>,
    /// `(word, form)`; those of side `s` of row `i` are `ends[3 i + s - 1] .. ends[3 i + s]` (from `0` for the first).
    terms: Vec<(u32, u32)>,
    ends: Vec<u32>,
    consts: &'a [[u64; 3]],
    /// The words of a lane that are read.
    words: usize,
}

/// The words of eight lanes, word `w` of lane `l` at `[w][l]`.
#[derive(Clone, Copy)]
#[repr(align(64))]
struct Column([u64; N]);

/// What a thread keeps between the batches it evaluates.
#[derive(Default)]
pub(super) struct Scratch(Vec<Column>);

impl<'a> FlatRows<'a> {
    pub(super) fn new(sys: &'a WordSystem) -> Self {
        assert!(sys.blocks.is_empty(), "a flat WordSystem");
        let (mut forms, mut at) = (Vec::new(), BTreeMap::new());
        let mut terms = Vec::with_capacity(sys.terms.len());
        let mut ends = Vec::with_capacity(3 * sys.consts.len());
        for i in 0..sys.consts.len() {
            for side in 0..3 {
                for t in sys.row_terms(i, side) {
                    assert!((t.word_idx as usize) < sys.word_count, "a term's word is one of the lane's");
                    let Some(form) = Form::of(t.shift_op()) else { continue };
                    let id = *at.entry(t.op).or_insert_with(|| {
                        forms.push(form);
                        forms.len() as u32 - 1
                    });
                    terms.push((t.word_idx, id));
                }
                ends.push(terms.len() as u32);
            }
        }
        Self { forms, terms, ends, consts: &sys.consts, words: sys.word_count }
    }

    /// The rows of every lane of `lane_words` (`lane_stride` words each): those of lane `l` are written from
    /// `l * row_stride` on in each side, and the words between a lane's last row and the next lane are left as they are.
    pub(super) fn eval(&self, lane_words: &[u64], lane_stride: usize, row_stride: usize, sides: [&mut [u64]; 3], scratch: &mut Scratch) {
        let m = self.consts.len();
        assert!(lane_stride >= self.words && m <= row_stride, "lanes of the system's words and rows");
        if m == 0 || lane_words.is_empty() {
            return;
        }
        assert!(lane_words.len().is_multiple_of(lane_stride), "whole lanes");
        let lanes = lane_words.len() / lane_stride;
        assert!(sides.iter().all(|s| s.len() >= (lanes - 1) * row_stride + m), "room for every lane's rows");
        scratch.0.resize(self.words.next_multiple_of(N), Column([0; N]));
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx512f") {
            // SAFETY: the feature is present.
            return unsafe { self.eval_avx512(lane_words, lane_stride, row_stride, sides, &mut scratch.0) };
        }
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx2") {
            // SAFETY: the feature is present.
            return unsafe { self.eval_avx2(lane_words, lane_stride, row_stride, sides, &mut scratch.0) };
        }
        self.eval_portable(lane_words, lane_stride, row_stride, sides, &mut scratch.0);
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    fn eval_avx2(&self, lane_words: &[u64], lane_stride: usize, row_stride: usize, sides: [&mut [u64]; 3], cols: &mut [Column]) {
        self.eval_portable(lane_words, lane_stride, row_stride, sides, cols);
    }

    #[inline(always)]
    fn eval_portable(&self, lane_words: &[u64], lane_stride: usize, row_stride: usize, mut sides: [&mut [u64]; 3], cols: &mut [Column]) {
        let m = self.consts.len();
        for (batch, words) in lane_words.chunks(N * lane_stride).enumerate() {
            for (l, lane) in words.chunks_exact(lane_stride).enumerate() {
                for (col, &w) in cols.iter_mut().zip(&lane[..self.words]) {
                    col.0[l] = w;
                }
            }
            let live = words.len() / lane_stride;
            let mut from = 0;
            for i in 0..m {
                for (s, side) in sides.iter_mut().enumerate() {
                    let to = self.ends[3 * i + s] as usize;
                    let mut acc = [self.consts[i][s]; N];
                    for &(w, f) in &self.terms[from..to] {
                        let (x, form) = (&cols[w as usize].0, self.forms[f as usize]);
                        for (a, &x) in acc.iter_mut().zip(x) {
                            *a ^= form.apply(x);
                        }
                    }
                    from = to;
                    for (l, &a) in acc[..live].iter().enumerate() {
                        side[(N * batch + l) * row_stride + i] = a;
                    }
                }
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx512f")]
    fn eval_avx512(&self, lane_words: &[u64], lane_stride: usize, row_stride: usize, mut sides: [&mut [u64]; 3], cols: &mut [Column]) {
        use core::arch::x86_64::*;
        let m = self.consts.len();
        for (batch, words) in lane_words.chunks(N * lane_stride).enumerate() {
            let live = words.len() / lane_stride;
            for (g, out) in cols.as_chunks_mut::<N>().0.iter_mut().enumerate() {
                // The last group of a lane may hold fewer words, and the last batch fewer lanes: the rest reads zero.
                let take = (self.words - N * g).min(N);
                let some = ((1u16 << take) - 1) as __mmask8;
                let mut rows = [_mm512_setzero_si512(); N];
                for (l, row) in rows[..live].iter_mut().enumerate() {
                    let src = &words[l * lane_stride + N * g..][..take];
                    // SAFETY: the mask reads the `take` words of `src`.
                    *row = unsafe { _mm512_maskz_loadu_epi64(some, src.as_ptr().cast()) };
                }
                for (col, v) in out.iter_mut().zip(transpose8(rows)) {
                    // SAFETY: a column is 64 bytes at a 64-byte boundary.
                    unsafe { _mm512_store_si512(col.0.as_mut_ptr().cast(), v) };
                }
            }
            let mut from = 0;
            for first in (0..m).step_by(N) {
                let take = (m - first).min(N);
                let mut acc = [[_mm512_setzero_si512(); N]; 3];
                for k in 0..take {
                    let i = first + k;
                    for (s, acc) in acc.iter_mut().enumerate() {
                        let to = self.ends[3 * i + s] as usize;
                        let mut sum = _mm512_set1_epi64(self.consts[i][s] as i64);
                        for &(w, f) in &self.terms[from..to] {
                            // SAFETY: `new` gave every term a word below `words <= cols.len()` and a form of `forms`.
                            let (x, form) = unsafe { (_mm512_load_si512(cols.get_unchecked(w as usize).0.as_ptr().cast()), self.forms.get_unchecked(f as usize)) };
                            let y = _mm512_rorv_epi32(x, _mm512_set1_epi64(form.r32 as i64));
                            let y = _mm512_rorv_epi64(y, _mm512_set1_epi64(form.rot as i64));
                            let y = _mm512_srav_epi64(y, _mm512_set1_epi64(form.ash as i64));
                            sum = _mm512_xor_si512(sum, _mm512_and_si512(y, _mm512_set1_epi64(form.mask as i64)));
                        }
                        from = to;
                        acc[k] = sum;
                    }
                }
                let some = ((1u16 << take) - 1) as __mmask8;
                for (side, acc) in sides.iter_mut().zip(acc) {
                    for (l, v) in transpose8(acc)[..live].iter().enumerate() {
                        let dst = &mut side[(N * batch + l) * row_stride + first..][..take];
                        // SAFETY: the mask writes the `take` words of `dst`.
                        unsafe { _mm512_mask_storeu_epi64(dst.as_mut_ptr().cast(), some, *v) };
                    }
                }
            }
        }
    }
}

/// Word `j` of vector `i` of the result is word `i` of vector `j`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
fn transpose8(r: [core::arch::x86_64::__m512i; N]) -> [core::arch::x86_64::__m512i; N] {
    use core::arch::x86_64::*;
    let quarter = |a: __m512i, b: __m512i, c: __m512i, d: __m512i| {
        let (even0, even1) = (_mm512_shuffle_i64x2::<0x88>(a, b), _mm512_shuffle_i64x2::<0x88>(c, d));
        let (odd0, odd1) = (_mm512_shuffle_i64x2::<0xdd>(a, b), _mm512_shuffle_i64x2::<0xdd>(c, d));
        [
            _mm512_shuffle_i64x2::<0x88>(even0, even1),
            _mm512_shuffle_i64x2::<0x88>(odd0, odd1),
            _mm512_shuffle_i64x2::<0xdd>(even0, even1),
            _mm512_shuffle_i64x2::<0xdd>(odd0, odd1),
        ]
    };
    let lo = |i: usize| _mm512_unpacklo_epi64(r[i], r[i + 1]);
    let hi = |i: usize| _mm512_unpackhi_epi64(r[i], r[i + 1]);
    let [a, c, e, g] = quarter(lo(0), lo(2), lo(4), lo(6));
    let [b, d, f, h] = quarter(hi(0), hi(2), hi(4), hi(6));
    [a, b, c, d, e, f, g, h]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::word_ops::{BitAndEntry, MaskCode, WordLin};
    use dsig_field::rng::XofRng;

    /// Every kind of operation at every amount a term can carry.
    fn all_ops() -> Vec<ShiftOp> {
        let mut ops = vec![ShiftOp::Id];
        for s in (0..70).chain([127, 255]) {
            ops.extend([ShiftOp::Sll(s), ShiftOp::Srl(s), ShiftOp::Sar(s), ShiftOp::Rotr32(s), ShiftOp::Rotr64(s), ShiftOp::Sll32(s), ShiftOp::Srl32(s)]);
            for flags in 0..8 {
                ops.push(ShiftOp::LaneRot32 { src_hi: flags & 1 != 0, dst_hi: flags & 2 != 0, rotr: s, sll1: flags & 4 != 0 });
            }
        }
        for k in 0..=6 {
            for (rot, ash, start, lenm1) in [(0, 0, 0, 0), (1, 0, 3, 5), (63, 63, 0, 63), (17, 9, 40, 20), (32, 1, 15, 0)] {
                ops.push(ShiftOp::Rsm { rot, ash, mask: MaskCode { k, start, lenm1 } });
            }
        }
        ops
    }

    #[test]
    fn a_form_is_its_operation() {
        let mut rng = XofRng::from_seed([0x21; 32]);
        for op in all_ops() {
            for x in [0, 1, 1 << 31, 1 << 32, 1 << 63, u64::MAX].into_iter().chain((0..8).map(|_| rng.next_u64())) {
                assert_eq!(Form::of(op).map_or(0, |f| f.apply(x)), op.apply(x), "{op:?} of {x:#x}");
            }
        }
    }

    /// Every kernel gives each lane the rows that [`WordSystem::eval_into`] gives it alone, with numbers of lanes, words and rows
    /// that do not fill a batch, and leaves what lies between the lanes' rows.
    #[test]
    fn lanes_have_the_rows_each_has_alone() {
        let mut rng = XofRng::from_seed([0x22; 32]);
        let ops = all_ops();
        for (words, rows, lanes) in [(1, 1, 1), (8, 8, 8), (13, 21, 7), (37, 5, 19), (29, 400, 64)] {
            let mut sys = WordSystem::new(words);
            for _ in 0..rows {
                let mut lin = || {
                    (0..rng.next_u64() % 6).fold(WordLin::from_const(rng.next_u64()), |l, _| {
                        l.xor_with(&WordLin::shifted((rng.next_u64() % words as u64) as usize, ops[(rng.next_u64() % ops.len() as u64) as usize]))
                    })
                };
                sys.push(BitAndEntry { a: lin(), b: lin(), c: lin() });
            }
            let (stride, room) = (words + 3, rows + 2);
            let table: Vec<u64> = (0..lanes * stride).map(|_| rng.next_u64()).collect();
            let flat = FlatRows::new(&sys);
            type Kernel = fn(&FlatRows<'_>, &[u64], usize, usize, [&mut [u64]; 3]);
            let kernels: [Kernel; 2] = [
                |f, t, s, r, out| f.eval(t, s, r, out, &mut Scratch::default()),
                |f, t, s, r, out| f.eval_portable(t, s, r, out, &mut vec![Column([0; N]); f.words.next_multiple_of(N)]),
            ];
            for kernel in kernels {
                let mut got = [0; 3].map(|_: u64| vec![7u64; lanes * room]);
                let [a, b, c] = &mut got;
                kernel(&flat, &table, stride, room, [a, b, c]);
                for l in 0..lanes {
                    let mut want = [0; 3].map(|_: u64| vec![7u64; room]);
                    let [a, b, c] = &mut want;
                    sys.eval_into(&table[l * stride..][..words], a, b, c);
                    for (got, want) in got.iter().zip(&want) {
                        assert_eq!(got[l * room..][..room], want[..], "lane {l} of {lanes}, {words} words, {rows} rows");
                    }
                }
            }
        }
    }
}

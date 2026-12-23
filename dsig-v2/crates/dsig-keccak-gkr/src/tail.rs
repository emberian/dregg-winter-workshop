//! The pack rounds after the skip, on the table of one row per group (step 4b of [`crate::layer`]).
//!
//! # The summand
//!
//! A row `x` (a field element per position) contributes `F(x) = sum_j w[j] x[j1] x[j2] +
//! sum_j lin[j] x[j]`, `j1`, `j2` one and two columns along. With `c[j] = lin[j2] =
//! kappa (w[j] + w[j2])` this is `F(x) = sum_j B[j] x[j2]` where `B[j] = w[j] x[j1] + c[j]`, and
//! its quadratic part `Q(x)` is the same without `c`. `B` without `c` is linear in the row, so the
//! products by the weights are taken once a row, and a sum of rows has the sum of their `B`.
//!
//! # Two rounds a pass
//!
//! A round binds the lowest row variable: over pairs of rows `(R0, R1)` with weight `eq` at the
//! later coordinates, it needs `q(0) = sum eq F(R0)` and `q(inf) = sum eq Q(R0 + R1)`. A pass
//! over quads `R0..R3` sums `F(R0)`, `Q(R0 + R1)`, `F(R2)`, `Q(R2 + R3)` (this round, the quad's
//! two pairs split by the next coordinate) and `F(R1)`, `Q(R0 + R2)`, `Q(R1 + R3)`,
//! `Q(R0 + R1 + R2 + R3)` ([`Quad`]): once this round binds `r`, the next round's pairs are
//! `A = R0 + r (R0 + R1)`, `B = R2 + r (R2 + R3)`, and as `F` is quadratic
//! `F(X + r Y) = F(X) + r (F(X + Y) + F(X) + Q(Y)) + r^2 Q(Y)` (likewise `Q`) gives `F(A)` and
//! `Q(A + B)` from those sums. The rows are then folded at both challenges in the next pass, which
//! sums the next two rounds over what it has just written, while it is in cache.
//!
//! The scheme is leanVM's (github.com/leanEthereum/leanVM, `crates/prover/keccak_gkr`,
//! `Round::pass`, MIT/Apache-2.0), there in the power basis of `s` over `GF(2^192)`; here the
//! elements stay in the standard basis of the challenge field. At `GF(2^320)` the vector kernel's
//! product is a Karatsuba product of five words with nine 128-bit coefficients, folded by
//! `Y^5 = Y^2 + 1` and reduced a word at a time; at `GF(2^192)` it is one of three words with five
//! coefficients, folded by `Z^3 = Z + 1`; the portable kernels are the field's slice
//! products at either width.
//!
//! # Layout
//!
//! A row is one plane of [`STATE_BITS`] words for each word of an element: word `k` of position `j`
//! at `k * 1600 + j` ([`row_words`] words a row, [`ROW`] at `GF(2^320)`). On x86-64 with AVX-512 and
//! VPCLMULQDQ a register then holds word `k` of eight consecutive positions; the even positions'
//! products are the `0x00` carry-less products of a register pair and the odd ones' the `0x11`
//! products.

use dsig_binfield::{BinExt192, ChallengeField, GF2_64};
use dsig_field::keccak::bitsliced::maps;
use dsig_field::arena::Buf;
use dsig_field::par;

use crate::field::GkrField;
use crate::layer::{GkrChannel, pack_round_with};
use crate::layout::STATE_BITS;

/// Words of a row at `GF(2^320)`: five planes.
#[cfg_attr(not(any(test, target_arch = "x86_64")), allow(dead_code))]
pub(crate) const ROW: usize = 5 * STATE_BITS;

/// Words of a row over `E`: a plane for each word of an element.
#[inline(always)]
pub(crate) const fn row_words<E: ChallengeField>() -> usize {
    E::WORDS * STATE_BITS
}

/// Position `j` of a row.
#[inline(always)]
pub(crate) fn get<E: ChallengeField>(row: &[u64], j: usize) -> E {
    let mut v = E::ZERO;
    for (k, w) in v.words_mut().iter_mut().enumerate() {
        *w = GF2_64(row[k * STATE_BITS + j]);
    }
    v
}

#[inline(always)]
pub(crate) fn set<E: ChallengeField>(row: &mut [u64], j: usize, v: E) {
    for (k, w) in v.words().iter().enumerate() {
        row[k * STATE_BITS + j] = w.0;
    }
}

/// The weights of a layer's passes, as rows: `w`, and `c[j] = kappa (w[j] + w[j2])`.
pub struct Weights<E: ChallengeField> {
    pub(crate) w: Vec<u64>,
    pub(crate) c: Vec<u64>,
    field: core::marker::PhantomData<E>,
}

impl<E: ChallengeField> Weights<E> {
    pub(crate) fn new(weights: &[E], kappa: E) -> Self {
        let m = maps();
        let (mut w, mut c) = (vec![0u64; row_words::<E>()], vec![0u64; row_words::<E>()]);
        for j in 0..STATE_BITS {
            set(&mut w, j, weights[j]);
            set(&mut c, j, kappa * (weights[j] ^ weights[m.next2[j] as usize]));
        }
        Self { w, c, field: core::marker::PhantomData }
    }
}

/// The eight sums of a quad of rows, in the order `F(R0)`, `Q(R0 + R1)`, `F(R2)`, `Q(R2 + R3)`,
/// `F(R1)`, `Q(R0 + R2)`, `Q(R1 + R3)`, `Q(R0 + R1 + R2 + R3)`.
pub(crate) type Sums<E> = [E; 8];

/// The rows of each term of [`Sums`] (bit `r` for row `r`) and whether it carries `c`.
const TERMS: [(u8, bool); 8] =
    [(0b0001, true), (0b0011, false), (0b0100, true), (0b1100, false), (0b0010, true), (0b0101, false), (0b1010, false), (0b1111, false)];

/// The round after a pass's first, from the quads' sums once the first binds `r` (module docs).
struct Quad<E>([E; 6]);

impl<E: ChallengeField> Quad<E> {
    fn at(&self, r: E) -> (E, E) {
        let [f0, f1, q01, q02, q13, q0123] = self.0;
        let r2 = r.square();
        (f0 ^ r * (f0 ^ f1 ^ q01) ^ r2 * q01, q02 ^ r * (q02 ^ q13 ^ q0123) ^ r2 * q0123)
    }
}

/// The sums of one quad of rows.
pub(crate) fn quad_sums<E: GkrField>(weights: &Weights<E>, rows: [&[u64]; 4]) -> Sums<E> {
    E::quad_sums(weights, rows).unwrap_or_else(|| quad_sums_portable(weights, rows))
}

/// [`quad_sums`] by the vector kernel at `GF(2^320)`, on a CPU that has it.
pub(crate) fn quad_sums_320(weights: &Weights<dsig_binfield::BinExt>, rows: [&[u64]; 4]) -> Option<Sums<dsig_binfield::BinExt>> {
    #[cfg(target_arch = "x86_64")]
    if x86::available() {
        // SAFETY: `available` found the features; every row is `ROW` words.
        return Some(unsafe { x86::quad_sums(weights, rows) });
    }
    let _ = (weights, rows);
    None
}

/// [`quad_sums`] by the vector kernel at `GF(2^192)`, on a CPU that has it.
pub(crate) fn quad_sums_192(weights: &Weights<BinExt192>, rows: [&[u64]; 4]) -> Option<Sums<BinExt192>> {
    #[cfg(target_arch = "x86_64")]
    if x86::available() {
        // SAFETY: `available` found the features.
        return Some(unsafe { x86_192::quad_sums(weights, rows) });
    }
    let _ = (weights, rows);
    None
}

/// [`quad_sums`] with the field's slice products, a run of 64 positions at a time.
fn quad_sums_portable<E: ChallengeField>(weights: &Weights<E>, rows: [&[u64]; 4]) -> Sums<E> {
    use dsig_binfield::ext::{dot, mul_slice};
    let mut sums = [E::ZERO; 8];
    let run_of = |row: &[u64], lane: usize, out: &mut [E; 64]| {
        for (z, v) in out.iter_mut().enumerate() {
            *v = get(row, 64 * lane + z);
        }
    };
    let (mut w, mut c) = ([E::ZERO; 64], [E::ZERO; 64]);
    let mut x1 = [[E::ZERO; 64]; 4];
    let mut b = [[E::ZERO; 64]; 4];
    let mut y = [[E::ZERO; 64]; 4];
    for lane in 0..25 {
        let (x, row_y) = (lane % 5, lane / 5);
        let (l1, l2) = ((x + 1) % 5 + 5 * row_y, (x + 2) % 5 + 5 * row_y);
        run_of(&weights.w, lane, &mut w);
        run_of(&weights.c, lane, &mut c);
        for r in 0..4 {
            run_of(rows[r], l1, &mut x1[r]);
            run_of(rows[r], l2, &mut y[r]);
            mul_slice(&w, &x1[r], &mut b[r]);
        }
        for (sum, &(mask, with_c)) in sums.iter_mut().zip(&TERMS) {
            let mut bt = if with_c { c } else { [E::ZERO; 64] };
            let mut yt = [E::ZERO; 64];
            for r in (0..4).filter(|r| mask >> r & 1 == 1) {
                for z in 0..64 {
                    bt[z] ^= b[r][z];
                    yt[z] ^= y[r][z];
                }
            }
            *sum ^= dot(&bt, &yt);
        }
    }
    sums
}

/// `F` of one row (the value at one of a round whose coordinate is zero).
fn row_value<E: GkrField>(weights: &Weights<E>, row: &[u64]) -> E {
    quad_sums(weights, [row, row, row, row])[0]
}

/// `dst[j] = sum_b e[b] src[b][j]` for weights summing to one, as
/// `src[0][j] + sum_{b > 0} e[b] (src[0][j] + src[b][j])`.
pub(crate) fn fold<E: GkrField>(dst: &mut [u64], src: &[&[u64]], e: &[E]) {
    if E::fold(dst, src, e) {
        return;
    }
    for j in 0..STATE_BITS {
        let lo: E = get(src[0], j);
        let mut v = lo;
        for (row, &e) in src.iter().zip(e).skip(1) {
            v ^= e * (lo ^ get(row, j));
        }
        set(dst, j, v);
    }
}

/// [`fold`] by the vector kernel at `GF(2^320)`, on a CPU that has it: whether it ran.
pub(crate) fn fold_320(dst: &mut [u64], src: &[&[u64]], e: &[dsig_binfield::BinExt]) -> bool {
    #[cfg(target_arch = "x86_64")]
    if x86::available() {
        // SAFETY: `available` found the features; every row is `ROW` words.
        unsafe { x86::fold(dst, src, e) };
        return true;
    }
    let _ = (dst, src, e);
    false
}

/// [`fold`] by the vector kernel at `GF(2^192)`, on a CPU that has it: whether it ran.
pub(crate) fn fold_192(dst: &mut [u64], src: &[&[u64]], e: &[BinExt192]) -> bool {
    #[cfg(target_arch = "x86_64")]
    if x86::available() {
        // SAFETY: `available` found the features.
        unsafe { x86_192::fold(dst, src, e) };
        return true;
    }
    let _ = (dst, src, e);
    false
}

/// A pointer the passes' tasks write their own rows through.
#[derive(Clone, Copy)]
struct Out(*mut u64);
// SAFETY: each task writes a disjoint range of rows ([`pass`]).
unsafe impl Send for Out {}
unsafe impl Sync for Out {}

impl Out {
    fn at(self, word: usize) -> *mut u64 {
        // SAFETY: the callers stay inside the buffer `self` points to.
        unsafe { self.0.add(word) }
    }
}

/// The rows of a round: the first `live` of `n` kept in `rows`, each later one the row `pad`
/// (the row of every group of pads, which a fold leaves as it is: its weights sum to one).
#[derive(Clone, Copy)]
struct Rows<'a> {
    rows: &'a [u64],
    live: usize,
    n: usize,
    pad: &'a [u64],
    /// Words of a row.
    row: usize,
}

impl<'a> Rows<'a> {
    #[inline]
    fn get(&self, r: usize) -> &'a [u64] {
        if r < self.live { &self.rows[r * self.row..(r + 1) * self.row] } else { self.pad }
    }
}

/// One pass: fold the rows of `src` at `bound` (no challenge: `src` as it is) into `dst`, and sum
/// over what it wrote, quads of rows when `quads` (weights `eq(later)` a quad), else pairs summed as
/// the quads `(R0, R1, R0, R1)` (weights `eq(later)` a pair). Only the rows with a live row among
/// their sources are folded and summed; the groups of pad rows add the pad row's sums once, weighted
/// by the sum of their `eq`. Returns the sums and the live rows written.
fn pass<E: GkrField>(weights: &Weights<E>, src: Rows<'_>, dst: &mut [u64], bound: &[E], quads: bool, later: &[E]) -> (Sums<E>, usize) {
    let row_len = row_words::<E>();
    let fan = 1usize << bound.len();
    let live = src.live.div_ceil(fan);
    let group = if quads { 4 } else { 2 };
    let eq = dsig_binfield::poly::eq_table(later);
    debug_assert_eq!(eq.len() * group * fan, src.n);
    let live_groups = live.div_ceil(group);
    let e = dsig_binfield::poly::eq_table(bound);
    let out = Out(dst.as_mut_ptr());
    debug_assert!(bound.is_empty() || dst.len() >= live * row_len);
    let mut sums = par::fold_range(
        live_groups,
        1,
        || [E::ZERO; 8],
        |mut acc, g| {
            let first = g * group;
            let written: Vec<&[u64]> = (first..first + group)
                .map(|r| {
                    if bound.is_empty() {
                        return src.get(r);
                    }
                    if r >= live {
                        return src.pad;
                    }
                    // SAFETY: task `g` alone writes rows `first .. first + group` of `dst`, which
                    // holds the `live` rows.
                    let row = unsafe { core::slice::from_raw_parts_mut(out.at(r * row_len), row_len) };
                    let from: Vec<&[u64]> = (0..fan).map(|b| src.get(r * fan + b)).collect();
                    fold(row, &from, &e);
                    &*row
                })
                .collect();
            let quad = if quads { [written[0], written[1], written[2], written[3]] } else { [written[0], written[1], written[0], written[1]] };
            let s = quad_sums(weights, quad);
            for (a, v) in acc.iter_mut().zip(s) {
                *a ^= eq[g] * v;
            }
            acc
        },
        |a, b| core::array::from_fn(|k| a[k] ^ b[k]),
    );
    if live_groups < eq.len() {
        let w = eq[live_groups..].iter().fold(E::ZERO, |a, &x| a ^ x);
        let p = src.pad;
        for (a, v) in sums.iter_mut().zip(quad_sums(weights, [p, p, p, p])) {
            *a ^= w * v;
        }
    }
    (sums, if bound.is_empty() { src.live } else { live })
}

/// `q(1)` of a round from its rows: `sum over pairs of eq(later) F(R1)`.
fn value_at_one<E: GkrField>(weights: &Weights<E>, rows: Rows<'_>, later: &[E]) -> E {
    let eq = dsig_binfield::poly::eq_table(later);
    let live = (rows.live / 2).min(eq.len());
    let at = eq[..live].iter().enumerate().fold(E::ZERO, |acc, (a, &e)| acc ^ e * row_value(weights, rows.get(2 * a + 1)));
    if live == eq.len() {
        return at;
    }
    at ^ eq[live..].iter().fold(E::ZERO, |a, &x| a ^ x) * row_value(weights, rows.pad)
}

/// The pack rounds on `table` (rows of [`row_words`] words, one per group, the count `2^point.len()`;
/// with `live`, only the first `live` rows and then the row of every later group, the pad row):
/// sends each round's `(c1, c2)`, pushes its challenge to `rho_y` and its message to `packs`, keeps
/// `value`, and returns the last row, folded at every challenge, position by position.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_tail<E: GkrField, C: GkrChannel<E>>(
    table: Buf<u64>,
    live: Option<usize>,
    weights: &Weights<E>,
    point: &[E],
    value: &mut E,
    ch: &mut C,
    packs: &mut Vec<E>,
    rho_y: &mut Vec<E>,
) -> Vec<E> {
    let row = row_words::<E>();
    let v = point.len();
    let mut n = 1usize << v;
    let (mut live, pad) = match live {
        Some(l) => (l, table[l * row..(l + 1) * row].to_vec()),
        None => (n, Vec::new()),
    };
    debug_assert!(live <= n && table.len() >= live * row);
    // The live rows of the round about to be summed are the first `live` of `src`; a pass that
    // folds writes them into `spare` (from the pool, sized by the first fold) and the two swap.
    let mut src = table;
    let mut spare: Buf<u64> = Buf::empty();
    let mut bound: Vec<E> = Vec::new();
    let mut i = 0;
    while i < v {
        let quads = v - i >= 2 && point[i + 1] != E::ZERO;
        let later = if quads { &point[i + 2..] } else { &point[i + 1..] };
        let rows = Rows { rows: &src[..live * row], live, n, pad: &pad, row };
        let sums = if bound.is_empty() {
            pass(weights, rows, &mut [], &bound, quads, later).0
        } else {
            let want = live.div_ceil(1 << bound.len());
            if spare.len() < want * row {
                // SAFETY: a pass writes every word of the rows it folds into before anything reads them.
                spare = unsafe { dsig_field::arena::uninit(want * row) };
            }
            let (sums, written) = pass(weights, rows, &mut spare[..want * row], &bound, quads, later);
            core::mem::swap(&mut src, &mut spare);
            n >>= bound.len();
            live = written;
            sums
        };
        debug_assert_eq!(n << i, 1 << v);
        bound.clear();
        let [f0, q01, f2, q23, f1, q02, q13, q0123] = sums;
        let (q0, qinf) = if quads {
            let p = point[i + 1];
            (f0 ^ p * (f0 ^ f2), q01 ^ p * (q01 ^ q23))
        } else {
            (f0, q01)
        };
        let r = point[i];
        // The claim is `(1 + r) q(0) + r q(1)`.
        let q1 = if r == E::ZERO {
            value_at_one(weights, Rows { rows: &src[..live * row], live, n, pad: &pad, row }, &point[i + 1..])
        } else {
            (*value ^ q0 ^ r * q0) * r.inverse()
        };
        let x = pack_round_with(ch, packs, q0, q1, qinf, value);
        rho_y.push(x);
        bound.push(x);
        i += 1;
        if quads {
            let (q0, qinf) = Quad([f0, f1, q01, q02, q13, q0123]).at(x);
            let r = point[i];
            let q1 = (*value ^ q0 ^ r * q0) * r.inverse();
            let x = pack_round_with(ch, packs, q0, q1, qinf, value);
            rho_y.push(x);
            bound.push(x);
            i += 1;
        }
    }
    let rows = Rows { rows: &src[..live * row], live, n, pad: &pad, row };
    let mut last = vec![0u64; row];
    if bound.is_empty() {
        last.copy_from_slice(rows.get(0));
    } else {
        let from: Vec<&[u64]> = (0..n).map(|r| rows.get(r)).collect();
        fold(&mut last, &from, &dsig_binfield::poly::eq_table(&bound));
    }
    (0..STATE_BITS).map(|j| get(&last, j)).collect()
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use core::arch::x86_64::*;

    use super::{ROW, Sums, TERMS, Weights};
    use crate::layout::STATE_BITS;
    use dsig_binfield::{BinExt, GF2_64};

    /// Whether this process runs the vector kernels of either field: every feature their entry
    /// points enable.
    pub(super) fn available() -> bool {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let cpu = *ON.get_or_init(|| {
            std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512vl")
                && std::arch::is_x86_feature_detected!("avx512dq")
                && std::arch::is_x86_feature_detected!("vpclmulqdq")
        });
        crate::field::vector() && cpu
    }

    type V5 = [__m512i; 5];
    /// Karatsuba's fifteen products of two five-word values: `a_i b_i` (0..5), then
    /// `(a_i + a_k)(b_i + b_k)` for the pairs below, in order.
    type Raw = [__m512i; 15];
    const PAIRS: [(usize, usize); 10] = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)];

    #[inline]
    #[target_feature(enable = "avx512f")]
    pub(super) fn xor3(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        _mm512_ternarylogic_epi64::<0x96>(a, b, c)
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn load5(row: *const u64, j: usize) -> V5 {
        unsafe {
            [
                _mm512_loadu_si512(row.add(j).cast()),
                _mm512_loadu_si512(row.add(STATE_BITS + j).cast()),
                _mm512_loadu_si512(row.add(2 * STATE_BITS + j).cast()),
                _mm512_loadu_si512(row.add(3 * STATE_BITS + j).cast()),
                _mm512_loadu_si512(row.add(4 * STATE_BITS + j).cast()),
            ]
        }
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn store5(row: *mut u64, j: usize, v: &V5) {
        unsafe {
            for k in 0..5 {
                _mm512_storeu_si512(row.add(k * STATE_BITS + j).cast(), v[k]);
            }
        }
    }

    /// The pair sums of a value's words.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn pair_sums(a: &V5) -> [__m512i; 10] {
        let mut out = [_mm512_setzero_si512(); 10];
        for p in 0..10 {
            out[p] = _mm512_xor_si512(a[PAIRS[p].0], a[PAIRS[p].1]);
        }
        out
    }

    /// `acc += ` the fifteen products of `a`, `b` at both halves of every lane.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn add_raw(acc: &mut Raw, a: &V5, b: &V5) {
        for i in 0..5 {
            acc[i] = xor3(acc[i], _mm512_clmulepi64_epi128::<0x00>(a[i], b[i]), _mm512_clmulepi64_epi128::<0x11>(a[i], b[i]));
        }
        let (sa, sb) = (pair_sums(a), pair_sums(b));
        for p in 0..10 {
            acc[5 + p] = xor3(acc[5 + p], _mm512_clmulepi64_epi128::<0x00>(sa[p], sb[p]), _mm512_clmulepi64_epi128::<0x11>(sa[p], sb[p]));
        }
    }

    /// The fifteen products of one half of every lane (`IMM` `0x00` or `0x11`), `b` given with its
    /// pair sums.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn raw_half<const IMM: i32>(a: &V5, b: &V5, sb: &[__m512i; 10]) -> Raw {
        let mut out = [_mm512_setzero_si512(); 15];
        for i in 0..5 {
            out[i] = _mm512_clmulepi64_epi128::<IMM>(a[i], b[i]);
        }
        let sa = pair_sums(a);
        for p in 0..10 {
            out[5 + p] = _mm512_clmulepi64_epi128::<IMM>(sa[p], sb[p]);
        }
        out
    }

    /// The five 128-bit coefficients of the products, folded by `Y^5 = Y^2 + 1`.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn combine(r: &Raw) -> V5 {
        let [p0, p1, p2, p3, p4, m01, m02, m03, m04, m12, m13, m14, m23, m24, m34] = *r;
        let p01 = _mm512_xor_si512(p0, p1);
        let p34 = _mm512_xor_si512(p3, p4);
        let p234 = _mm512_xor_si512(p2, p34);
        let c0 = p0;
        let c1 = xor3(m01, p0, p1);
        let c2 = xor3(m02, p01, p2);
        let c3 = xor3(xor3(m03, m12, p01), p2, p3);
        let c4 = xor3(xor3(m04, m13, p01), p234, _mm512_setzero_si512());
        let c5 = xor3(m14, m23, xor3(p1, p2, p34));
        let c6 = xor3(m24, p234, _mm512_setzero_si512());
        let c7 = xor3(m34, p3, p4);
        let c8 = p4;
        [xor3(c0, c5, c8), _mm512_xor_si512(c1, c6), xor3(xor3(c2, c5, c7), c8, _mm512_setzero_si512()), xor3(c3, c6, c8), _mm512_xor_si512(c4, c7)]
    }

    /// The low word of each lane: the lane's 128-bit value modulo `X^64 + X^4 + X^3 + X + 1`.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    pub(super) fn reduce(v: __m512i, k: __m512i) -> __m512i {
        let t = _mm512_clmulepi64_epi128::<0x01>(v, k);
        let u = _mm512_clmulepi64_epi128::<0x01>(t, k);
        xor3(v, t, u)
    }

    /// The products of eight positions' values `a` by `b` (pair sums `sb`), reduced.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn mul(a: &V5, b: &V5, sb: &[__m512i; 10], k: __m512i) -> V5 {
        let even = combine(&raw_half::<0x00>(a, b, sb));
        let odd = combine(&raw_half::<0x11>(a, b, sb));
        let mut out = [_mm512_setzero_si512(); 5];
        for w in 0..5 {
            out[w] = _mm512_unpacklo_epi64(reduce(even[w], k), reduce(odd[w], k));
        }
        out
    }

    /// A sum of 128-bit coefficients over every lane, reduced: one element.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn finish(r: &Raw) -> BinExt {
        let c = combine(r);
        let mut limbs = [GF2_64(0); 5];
        for w in 0..5 {
            let x = _mm512_extracti64x4_epi64::<0>(c[w]);
            let y = _mm512_extracti64x4_epi64::<1>(c[w]);
            let s = _mm256_xor_si256(x, y);
            let s = _mm_xor_si128(_mm256_castsi256_si128(s), _mm256_extracti128_si256::<1>(s));
            let lo = _mm_cvtsi128_si64(s) as u64;
            let hi = _mm_extract_epi64::<1>(s) as u64;
            limbs[w] = GF2_64(dsig_binfield::gf64::reduce128((hi as u128) << 64 | lo as u128));
        }
        BinExt(limbs)
    }

    /// One term of [`Sums`] over a run of 64 positions: `sum_z (B[mask] + c?) y[mask]`.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn term<const MASK: u8, const C: bool>(acc: &mut Raw, b: &[[V5; 8]; 4], y: &[[V5; 8]; 4], c: &[V5; 8]) {
        for blk in 0..8 {
            let mut bt = if C { c[blk] } else { [_mm512_setzero_si512(); 5] };
            let mut yt = [_mm512_setzero_si512(); 5];
            for r in 0..4 {
                if MASK >> r & 1 == 1 {
                    for w in 0..5 {
                        bt[w] = _mm512_xor_si512(bt[w], b[r][blk][w]);
                        yt[w] = _mm512_xor_si512(yt[w], y[r][blk][w]);
                    }
                }
            }
            add_raw(acc, &bt, &yt);
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512dq,vpclmulqdq")]
    pub(super) unsafe fn quad_sums(weights: &Weights<BinExt>, rows: [&[u64]; 4]) -> Sums<BinExt> {
        unsafe {
            assert!(rows.iter().all(|r| r.len() >= ROW));
            let k = _mm512_set1_epi64(dsig_binfield::gf64::MOD_POLY_LOW as i64);
            let mut acc = [[_mm512_setzero_si512(); 15]; 8];
            let mut b = [[[_mm512_setzero_si512(); 5]; 8]; 4];
            let mut y = [[[_mm512_setzero_si512(); 5]; 8]; 4];
            let mut c = [[_mm512_setzero_si512(); 5]; 8];
            for lane in 0..25 {
                let (x, ry) = (lane % 5, lane / 5);
                let (l1, l2) = (64 * ((x + 1) % 5 + 5 * ry), 64 * ((x + 2) % 5 + 5 * ry));
                for blk in 0..8 {
                    let j = 64 * lane + 8 * blk;
                    let w = load5(weights.w.as_ptr(), j);
                    let sw = pair_sums(&w);
                    c[blk] = load5(weights.c.as_ptr(), j);
                    for r in 0..4 {
                        let x1 = load5(rows[r].as_ptr(), l1 + 8 * blk);
                        b[r][blk] = mul(&x1, &w, &sw, k);
                        y[r][blk] = load5(rows[r].as_ptr(), l2 + 8 * blk);
                    }
                }
                term::<{ TERMS[0].0 }, { TERMS[0].1 }>(&mut acc[0], &b, &y, &c);
                term::<{ TERMS[1].0 }, { TERMS[1].1 }>(&mut acc[1], &b, &y, &c);
                term::<{ TERMS[2].0 }, { TERMS[2].1 }>(&mut acc[2], &b, &y, &c);
                term::<{ TERMS[3].0 }, { TERMS[3].1 }>(&mut acc[3], &b, &y, &c);
                term::<{ TERMS[4].0 }, { TERMS[4].1 }>(&mut acc[4], &b, &y, &c);
                term::<{ TERMS[5].0 }, { TERMS[5].1 }>(&mut acc[5], &b, &y, &c);
                term::<{ TERMS[6].0 }, { TERMS[6].1 }>(&mut acc[6], &b, &y, &c);
                term::<{ TERMS[7].0 }, { TERMS[7].1 }>(&mut acc[7], &b, &y, &c);
            }
            let mut out = [BinExt::ZERO; 8];
            for t in 0..8 {
                out[t] = finish(&acc[t]);
            }
            out
        }
    }

    /// [`super::fold`]: `dst = src[0] + sum_{b > 0} e[b] (src[0] + src[b])`, the products summed
    /// unreduced and reduced once.
    #[target_feature(enable = "avx512f,avx512vl,avx512dq,vpclmulqdq")]
    pub(super) unsafe fn fold(dst: &mut [u64], src: &[&[u64]], e: &[BinExt]) {
        unsafe {
            assert!(dst.len() >= ROW && src.len() == e.len() && (2..=4).contains(&src.len()));
            assert!(src.iter().all(|r| r.len() >= ROW));
            let k = _mm512_set1_epi64(dsig_binfield::gf64::MOD_POLY_LOW as i64);
            // Each weight's words broadcast, and their pair sums.
            let mut ew = [[_mm512_setzero_si512(); 5]; 4];
            let mut es = [[_mm512_setzero_si512(); 10]; 4];
            for b in 1..src.len() {
                for w in 0..5 {
                    ew[b][w] = _mm512_set1_epi64(e[b].0[w].0 as i64);
                }
                es[b] = pair_sums(&ew[b]);
            }
            for j in (0..STATE_BITS).step_by(8) {
                let lo = load5(src[0].as_ptr(), j);
                let mut even = [_mm512_setzero_si512(); 15];
                let mut odd = [_mm512_setzero_si512(); 15];
                for b in 1..src.len() {
                    let d = load5(src[b].as_ptr(), j);
                    let mut diff = [_mm512_setzero_si512(); 5];
                    for w in 0..5 {
                        diff[w] = _mm512_xor_si512(lo[w], d[w]);
                    }
                    let re = raw_half::<0x00>(&diff, &ew[b], &es[b]);
                    let ro = raw_half::<0x11>(&diff, &ew[b], &es[b]);
                    for t in 0..15 {
                        even[t] = _mm512_xor_si512(even[t], re[t]);
                        odd[t] = _mm512_xor_si512(odd[t], ro[t]);
                    }
                }
                let (ce, co) = (combine(&even), combine(&odd));
                let mut out = [_mm512_setzero_si512(); 5];
                for w in 0..5 {
                    out[w] = _mm512_xor_si512(lo[w], _mm512_unpacklo_epi64(reduce(ce[w], k), reduce(co[w], k)));
                }
                store5(dst.as_mut_ptr(), j, &out);
            }
        }
    }
}

/// The passes' kernels over `GF(2^192) = GF(2^64)[Z] / (Z^3 + Z + 1)`, three planes a row.
#[cfg(target_arch = "x86_64")]
mod x86_192 {
    use core::arch::x86_64::*;

    use super::x86::{reduce, xor3};
    use super::{Sums, TERMS, Weights};
    use crate::layout::STATE_BITS;
    use dsig_binfield::{BinExt192, GF2_64};

    const ROW: usize = 3 * STATE_BITS;

    type V3 = [__m512i; 3];
    /// Karatsuba's six products of two three-word values: `a_i b_i`, then
    /// `(a_i + a_k)(b_i + b_k)` for the pairs below, in order.
    type Raw = [__m512i; 6];
    const PAIRS: [(usize, usize); 3] = [(0, 1), (0, 2), (1, 2)];

    #[inline]
    #[target_feature(enable = "avx512f")]
    unsafe fn load3(row: *const u64, j: usize) -> V3 {
        unsafe {
            [
                _mm512_loadu_si512(row.add(j).cast()),
                _mm512_loadu_si512(row.add(STATE_BITS + j).cast()),
                _mm512_loadu_si512(row.add(2 * STATE_BITS + j).cast()),
            ]
        }
    }

    /// The pair sums of a value's words.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn pair_sums(a: &V3) -> V3 {
        let mut out = [_mm512_setzero_si512(); 3];
        for p in 0..3 {
            out[p] = _mm512_xor_si512(a[PAIRS[p].0], a[PAIRS[p].1]);
        }
        out
    }

    /// `acc += ` the six products of `a`, `b` at both halves of every lane.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn add_raw(acc: &mut Raw, a: &V3, b: &V3) {
        for i in 0..3 {
            acc[i] = xor3(acc[i], _mm512_clmulepi64_epi128::<0x00>(a[i], b[i]), _mm512_clmulepi64_epi128::<0x11>(a[i], b[i]));
        }
        let (sa, sb) = (pair_sums(a), pair_sums(b));
        for p in 0..3 {
            acc[3 + p] = xor3(acc[3 + p], _mm512_clmulepi64_epi128::<0x00>(sa[p], sb[p]), _mm512_clmulepi64_epi128::<0x11>(sa[p], sb[p]));
        }
    }

    /// The six products of one half of every lane (`IMM` `0x00` or `0x11`), `b` given with its pair
    /// sums.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn raw_half<const IMM: i32>(a: &V3, b: &V3, sb: &V3) -> Raw {
        let sa = pair_sums(a);
        [
            _mm512_clmulepi64_epi128::<IMM>(a[0], b[0]),
            _mm512_clmulepi64_epi128::<IMM>(a[1], b[1]),
            _mm512_clmulepi64_epi128::<IMM>(a[2], b[2]),
            _mm512_clmulepi64_epi128::<IMM>(sa[0], sb[0]),
            _mm512_clmulepi64_epi128::<IMM>(sa[1], sb[1]),
            _mm512_clmulepi64_epi128::<IMM>(sa[2], sb[2]),
        ]
    }

    /// The three 128-bit coefficients, folded by `Z^3 = Z + 1`.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn combine(r: &Raw) -> V3 {
        let [p0, p1, p2, m01, m02, m12] = *r;
        let c0 = p0;
        let c1 = xor3(m01, p0, p1);
        let c2 = xor3(xor3(m02, p0, p2), p1, _mm512_setzero_si512());
        let c3 = xor3(m12, p1, p2);
        let c4 = p2;
        [_mm512_xor_si512(c0, c3), xor3(c1, c3, c4), _mm512_xor_si512(c2, c4)]
    }

    /// The products of eight positions' values `a` by `b` (pair sums `sb`), reduced.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn mul(a: &V3, b: &V3, sb: &V3, k: __m512i) -> V3 {
        let even = combine(&raw_half::<0x00>(a, b, sb));
        let odd = combine(&raw_half::<0x11>(a, b, sb));
        let mut out = [_mm512_setzero_si512(); 3];
        for w in 0..3 {
            out[w] = _mm512_unpacklo_epi64(reduce(even[w], k), reduce(odd[w], k));
        }
        out
    }

    /// A sum of 128-bit coefficients over every lane, reduced: one element.
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn finish(r: &Raw) -> BinExt192 {
        let c = combine(r);
        let mut out = [GF2_64(0); 3];
        for w in 0..3 {
            let s = _mm256_xor_si256(_mm512_extracti64x4_epi64::<0>(c[w]), _mm512_extracti64x4_epi64::<1>(c[w]));
            let s = _mm_xor_si128(_mm256_castsi256_si128(s), _mm256_extracti128_si256::<1>(s));
            let (lo, hi) = (_mm_cvtsi128_si64(s) as u64, _mm_extract_epi64::<1>(s) as u64);
            out[w] = GF2_64(dsig_binfield::gf64::reduce128((hi as u128) << 64 | lo as u128));
        }
        BinExt192(out)
    }

    /// One term of [`Sums`] over a run of 64 positions: `sum_z (B[mask] + c?) y[mask]`.
    #[inline]
    #[target_feature(enable = "avx512f,vpclmulqdq")]
    fn term<const MASK: u8, const C: bool>(acc: &mut Raw, b: &[[V3; 8]; 4], y: &[[V3; 8]; 4], c: &[V3; 8]) {
        for blk in 0..8 {
            let mut bt = if C { c[blk] } else { [_mm512_setzero_si512(); 3] };
            let mut yt = [_mm512_setzero_si512(); 3];
            for r in 0..4 {
                if MASK >> r & 1 == 1 {
                    for w in 0..3 {
                        bt[w] = _mm512_xor_si512(bt[w], b[r][blk][w]);
                        yt[w] = _mm512_xor_si512(yt[w], y[r][blk][w]);
                    }
                }
            }
            add_raw(acc, &bt, &yt);
        }
    }

    /// [`super::quad_sums`] at three words.
    #[target_feature(enable = "avx512f,avx512vl,avx512dq,vpclmulqdq")]
    pub(super) unsafe fn quad_sums(weights: &Weights<BinExt192>, rows: [&[u64]; 4]) -> Sums<BinExt192> {
        unsafe {
            assert!(rows.iter().all(|r| r.len() >= ROW));
            let k = _mm512_set1_epi64(dsig_binfield::gf64::MOD_POLY_LOW as i64);
            let mut acc = [[_mm512_setzero_si512(); 6]; 8];
            let mut b = [[[_mm512_setzero_si512(); 3]; 8]; 4];
            let mut y = [[[_mm512_setzero_si512(); 3]; 8]; 4];
            let mut cc = [[_mm512_setzero_si512(); 3]; 8];
            for lane in 0..25 {
                let (x, ry) = (lane % 5, lane / 5);
                let (l1, l2) = (64 * ((x + 1) % 5 + 5 * ry), 64 * ((x + 2) % 5 + 5 * ry));
                for blk in 0..8 {
                    let j = 64 * lane + 8 * blk;
                    let wv = load3(weights.w.as_ptr(), j);
                    let sw = pair_sums(&wv);
                    cc[blk] = load3(weights.c.as_ptr(), j);
                    for r in 0..4 {
                        b[r][blk] = mul(&load3(rows[r].as_ptr(), l1 + 8 * blk), &wv, &sw, k);
                        y[r][blk] = load3(rows[r].as_ptr(), l2 + 8 * blk);
                    }
                }
                term::<{ TERMS[0].0 }, { TERMS[0].1 }>(&mut acc[0], &b, &y, &cc);
                term::<{ TERMS[1].0 }, { TERMS[1].1 }>(&mut acc[1], &b, &y, &cc);
                term::<{ TERMS[2].0 }, { TERMS[2].1 }>(&mut acc[2], &b, &y, &cc);
                term::<{ TERMS[3].0 }, { TERMS[3].1 }>(&mut acc[3], &b, &y, &cc);
                term::<{ TERMS[4].0 }, { TERMS[4].1 }>(&mut acc[4], &b, &y, &cc);
                term::<{ TERMS[5].0 }, { TERMS[5].1 }>(&mut acc[5], &b, &y, &cc);
                term::<{ TERMS[6].0 }, { TERMS[6].1 }>(&mut acc[6], &b, &y, &cc);
                term::<{ TERMS[7].0 }, { TERMS[7].1 }>(&mut acc[7], &b, &y, &cc);
            }
            let mut out = [BinExt192::ZERO; 8];
            for t in 0..8 {
                out[t] = finish(&acc[t]);
            }
            out
        }
    }

    /// [`super::fold`] at three words.
    #[target_feature(enable = "avx512f,avx512vl,avx512dq,vpclmulqdq")]
    pub(super) unsafe fn fold(dst: &mut [u64], src: &[&[u64]], e: &[BinExt192]) {
        unsafe {
            assert!(dst.len() >= ROW && src.len() == e.len() && (2..=4).contains(&src.len()));
            assert!(src.iter().all(|r| r.len() >= ROW));
            let k = _mm512_set1_epi64(dsig_binfield::gf64::MOD_POLY_LOW as i64);
            let mut ew = [[_mm512_setzero_si512(); 3]; 4];
            let mut es = [[_mm512_setzero_si512(); 3]; 4];
            for b in 1..src.len() {
                for w in 0..3 {
                    ew[b][w] = _mm512_set1_epi64(e[b].0[w].0 as i64);
                }
                es[b] = pair_sums(&ew[b]);
            }
            for j in (0..STATE_BITS).step_by(8) {
                let lo = load3(src[0].as_ptr(), j);
                let mut even = [_mm512_setzero_si512(); 6];
                let mut odd = [_mm512_setzero_si512(); 6];
                for b in 1..src.len() {
                    let d = load3(src[b].as_ptr(), j);
                    let diff = [_mm512_xor_si512(lo[0], d[0]), _mm512_xor_si512(lo[1], d[1]), _mm512_xor_si512(lo[2], d[2])];
                    let re = raw_half::<0x00>(&diff, &ew[b], &es[b]);
                    let ro = raw_half::<0x11>(&diff, &ew[b], &es[b]);
                    for t in 0..6 {
                        even[t] = _mm512_xor_si512(even[t], re[t]);
                        odd[t] = _mm512_xor_si512(odd[t], ro[t]);
                    }
                }
                let (ce, co) = (combine(&even), combine(&odd));
                for w in 0..3 {
                    let v = _mm512_xor_si512(lo[w], _mm512_unpacklo_epi64(reduce(ce[w], k), reduce(co[w], k)));
                    _mm512_storeu_si512(dst.as_mut_ptr().add(w * STATE_BITS + j).cast(), v);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinExt;
    use dsig_binfield::ext::{dot, mul_slice};
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    fn rows_of(aos: &[Vec<BinExt>]) -> Vec<u64> {
        let mut out = vec![0u64; aos.len() * ROW];
        for (r, row) in aos.iter().enumerate() {
            for (j, &v) in row.iter().enumerate() {
                set(&mut out[r * ROW..(r + 1) * ROW], j, v);
            }
        }
        out
    }

    // The tail as it was before the passes: one round a pass over standard-basis rows of
    // `BinExt`, the products slice by slice, and a separate fold.

    fn quadratic(row: &[BinExt], weights: &[BinExt], prod: &mut [BinExt; 64]) -> BinExt {
        let mut q = BinExt::ZERO;
        for y in 0..5 {
            for x in 0..5 {
                let (l, l1, l2) = (x + 5 * y, (x + 1) % 5 + 5 * y, (x + 2) % 5 + 5 * y);
                mul_slice(&row[64 * l1..64 * l1 + 64], &row[64 * l2..64 * l2 + 64], prod);
                q ^= dot(&weights[64 * l..64 * l + 64], prod);
            }
        }
        q
    }

    fn tail_round(rows: &[BinExt], lin: &[BinExt], weights: &[BinExt], later: &[BinExt]) -> (BinExt, BinExt, BinExt) {
        let eq = dsig_binfield::poly::eq_table(later);
        let mut prod = [BinExt::ZERO; 64];
        let (mut z, mut o, mut i) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for (a, &e) in eq.iter().enumerate() {
            let r0 = &rows[2 * a * STATE_BITS..(2 * a + 1) * STATE_BITS];
            let r1 = &rows[(2 * a + 1) * STATE_BITS..(2 * a + 2) * STATE_BITS];
            let delta: Vec<BinExt> = r0.iter().zip(r1).map(|(&x, &y)| x ^ y).collect();
            z ^= e * (quadratic(r0, weights, &mut prod) ^ dot(lin, r0));
            o ^= e * (quadratic(r1, weights, &mut prod) ^ dot(lin, r1));
            i ^= e * quadratic(&delta, weights, &mut prod);
        }
        (z, o, i)
    }

    fn fold_rows(rows: &[BinExt], x: BinExt) -> Vec<BinExt> {
        let pairs = rows.len() / (2 * STATE_BITS);
        let mut out = vec![BinExt::ZERO; pairs * STATE_BITS];
        for a in 0..pairs {
            for j in 0..STATE_BITS {
                let (u, v) = (rows[2 * a * STATE_BITS + j], rows[(2 * a + 1) * STATE_BITS + j]);
                out[a * STATE_BITS + j] = u ^ x * (u ^ v);
            }
        }
        out
    }

    /// A transcript stand-in: records what is sent, draws from a seeded generator.
    struct Ch(SplitMix64, Vec<BinExt>);
    impl GkrChannel for Ch {
        fn send(&mut self, _: &[u8], vals: &[BinExt]) -> Vec<BinExt> {
            self.1.extend_from_slice(vals);
            vals.to_vec()
        }
        fn draw(&mut self) -> BinExt {
            rand_ext(&mut self.0)
        }
    }

    /// Every round's message, challenge and the last row are the one-round-a-pass tail's, for odd and
    /// even round counts and for coordinates that are zero (the value at one summed directly), and
    /// so they are when the rows past a live prefix are one pad row, given once.
    #[test]
    fn passes_are_the_one_round_tail() {
        let mut rng = SplitMix64::new(77);
        let m = maps();
        let cases = [(0usize, None), (1, None), (2, None), (3, None), (4, Some(1usize)), (5, Some(0)), (6, Some(4)), (6, None), (7, Some(6))];
        for ((vars, zero_at), live) in cases.into_iter().flat_map(|c| {
            let n = 1usize << c.0;
            [None, Some(1), Some(5 * n / 8), Some(n - 1)].into_iter().filter(move |l| l.is_none_or(|l| l >= 1 && l < n)).map(move |l| (c, l))
        }) {
            let weights: Vec<BinExt> = (0..STATE_BITS).map(|_| rand_ext(&mut rng)).collect();
            let kappa = rand_ext(&mut rng);
            let lin: Vec<BinExt> = (0..STATE_BITS).map(|j| kappa * (weights[j] ^ weights[m.prev2[j] as usize])).collect();
            let mut aos: Vec<Vec<BinExt>> = (0..1 << vars).map(|_| (0..STATE_BITS).map(|_| rand_ext(&mut rng)).collect()).collect();
            if let Some(l) = live {
                for r in l + 1..aos.len() {
                    aos[r] = aos[l].clone();
                }
            }
            let mut point: Vec<BinExt> = (0..vars).map(|_| rand_ext(&mut rng)).collect();
            if let Some(z) = zero_at {
                point[z] = BinExt::ZERO;
            }
            // The claim the rounds start from.
            let flat: Vec<BinExt> = aos.concat();
            let eq = dsig_binfield::poly::eq_table(&point);
            let mut prod = [BinExt::ZERO; 64];
            let start = eq.iter().enumerate().fold(BinExt::ZERO, |a, (g, &e)| {
                let row = &flat[g * STATE_BITS..(g + 1) * STATE_BITS];
                a ^ e * (quadratic(row, &weights, &mut prod) ^ dot(&lin, row))
            });

            let seed = rng.next_u64();
            let mut want_ch = Ch(SplitMix64::new(seed), Vec::new());
            let (mut want_value, mut want_packs, mut want_rho) = (start, Vec::new(), Vec::new());
            let mut rows = flat.clone();
            for i in 0..vars {
                let r = point[i];
                let (q0, q1, qinf) = tail_round(&rows, &lin, &weights, &point[i + 1..]);
                let q1 = if r == BinExt::ZERO { q1 } else { (want_value ^ q0 ^ r * q0) * r.inverse() };
                let x = pack_round_with(&mut want_ch, &mut want_packs, q0, q1, qinf, &mut want_value);
                want_rho.push(x);
                rows = fold_rows(&rows, x);
            }

            let mut got_ch = Ch(SplitMix64::new(seed), Vec::new());
            let (mut value, mut packs, mut rho) = (start, Vec::new(), Vec::new());
            let kept = live.map_or(aos.len(), |l| l + 1);
            let last = prove_tail(dsig_field::arena::copied(&rows_of(&aos[..kept])), live, &Weights::new(&weights, kappa), &point, &mut value, &mut got_ch, &mut packs, &mut rho);
            assert_eq!(packs, want_packs, "vars {vars} live {live:?}: messages");
            assert_eq!(rho, want_rho, "vars {vars} live {live:?}: challenges");
            assert_eq!(value, want_value, "vars {vars} live {live:?}: claim");
            assert_eq!(last, rows, "vars {vars} live {live:?}: last row");
        }
    }

    /// The vector kernels are the portable ones.
    #[test]
    fn vector_kernels_are_the_portable_ones() {
        #[cfg(target_arch = "x86_64")]
        if x86::available() {
            let mut rng = SplitMix64::new(5);
            let w: Vec<BinExt> = (0..STATE_BITS).map(|_| rand_ext(&mut rng)).collect();
            let weights = Weights::new(&w, rand_ext(&mut rng));
            let aos: Vec<Vec<BinExt>> = (0..4).map(|_| (0..STATE_BITS).map(|_| rand_ext(&mut rng)).collect()).collect();
            let rows = rows_of(&aos);
            let r: Vec<&[u64]> = rows.chunks_exact(ROW).collect();
            // SAFETY: `available`.
            let got = unsafe { x86::quad_sums(&weights, [r[0], r[1], r[2], r[3]]) };
            assert_eq!(got, quad_sums_portable(&weights, [r[0], r[1], r[2], r[3]]));
            let e: Vec<BinExt> = (0..4).map(|_| rand_ext(&mut rng)).collect();
            let mut dst = vec![0u64; ROW];
            // SAFETY: `available`.
            unsafe { x86::fold(&mut dst, &r, &e) };
            for j in 0..STATE_BITS {
                let lo = aos[0][j];
                let want = (1..4).fold(lo, |v, b| v ^ e[b] * (lo ^ aos[b][j]));
                assert_eq!(get::<BinExt>(&dst, j), want, "fold at {j}");
            }
        }
    }
}

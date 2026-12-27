// SPDX-License-Identifier: AGPL-3.0-or-later
//! The hashing's check (`Dsig.LastProof.Hashed`): `Σ_y eq(τ', y) (hashDefect + λ hashBit) (hCell k y) = 0` over the cells of the table.
//!
//! The index `y` has the row's bits reversed in its low `k` bits, then the word's five, then the place's six, so the first variable bound
//! is the row's top bit and a round pairs row `t` with row `t + half`. The summand reads the table 42 ways ([`read`]), each the cell
//! of a fixed word and place of the row itself or of the row one or two above; a row above the first is the first. So the rows are kept as
//! one table with two rows before the first, which fold as the others do, and every read folds with it.
//!
//! [`form`] is `hashForm` as Lean has it, over any ring. The rounds of the rows' variables do not go through it: a row has one kind, or after
//! some rounds a few, and a kind's equation is sums over a word's 64 places of products of at most four cells, which are made eight places
//! at a time ([`crate::lanes`]). Chi of a row's state is read by the rows one and two below it and is made once. A table of digits is bound
//! where a round reads it ([`packed`]), and becomes a table of elements after the first few rounds.

mod packed;
mod second;

use crate::circuit::ROW;
use crate::field::{E, P, wide};
use crate::hashing::RATE;
use crate::lanes::{self, By, Eight, Es, factor, plain, widest};
use crate::prover::{Wire, eq_table, fold};
use crate::wired::{EqRounds, interpolate};
use dsig_field::keccak::{PI_SRC, RHO};
use packed::Packed;
use rayon::prelude::*;

/// The ways the check reads the table, and its public tables.
pub const READS: usize = 42;
pub const PUBLIC: usize = 11;
/// The cells of word 31 that say a row's kind, in the order of the reads 35 to 41: the first round's parities and its state after theta, a
/// first state after another call and a chain's first, a later round's parities and its state, the state after the twelfth round.
const KINDS: [usize; 7] = [3, 4, 5, 6, 26, 27, 28];
const FIN: usize = 25;
const PAD: usize = 8;
const TAKEN: usize = 32;

/// Read `j` beside cell `u` of word `b`: how many rows up, the word and the place (`Dsig.LastProof.hashRead`).
pub fn read(j: usize, b: usize, u: usize) -> (usize, usize, usize) {
    // One of chi's three cells of a lane of the state after theta.
    let chi = |up: usize, lane: usize, i: usize| {
        let s = PI_SRC[(lane % 5 + i) % 5 + 5 * (lane / 5)];
        (up, s, (u + 64 - RHO[s] as usize) % 64)
    };
    match j {
        0..3 => (j, b, u),
        3..7 => (1, b % 5 + 5 * (j - 2), u),
        7 => (0, 10 + b % 5, u),
        8 => (0, (b + 4) % 5, u),
        9 => (0, (b + 1) % 5, (u + 63) % 64),
        10 => (1, 5 + b % 5, u),
        11..14 => chi(1, b % 25, j - 11),
        14..26 => chi(1, b % 5 + 5 * ((j - 14) / 3 + 1), (j - 14) % 3),
        26 => (0, 25, u),
        27 => (0, 27, u),
        28..31 => chi(2, b % 25, j - 28),
        31 => (1, 25, u),
        32 => (0, 31, FIN),
        33 => (0, 31, PAD + b),
        34 => (0, 31, TAKEN + b),
        _ => (0, 31, KINDS[j - 35]),
    }
}

/// Public table `j` at word `b` and place `u` (`Dsig.LastProof.pubAt`).
pub fn public(j: usize, b: usize, u: usize) -> bool {
    match j {
        0 => b < 5,
        1 => (5..10).contains(&b),
        2 => b == 0,
        3 => (1..5).contains(&b),
        4 => b < 25,
        5 => (1..25).contains(&b),
        6 => b == 25,
        7 => b < 17,
        8 => (17..25).contains(&b),
        9 => b < 17 && u < 8,
        _ => b == 16 && u == 63,
    }
}

/// What [`form`] is computed over.
pub trait Ring: Copy + std::ops::Add<Output = Self> + std::ops::Sub<Output = Self> + std::ops::Mul<Output = Self> {
    fn of(n: u32) -> Self;
}
impl Ring for E {
    fn of(n: u32) -> E {
        E::base(n)
    }
}
impl Ring for i128 {
    fn of(n: u32) -> i128 {
        n as i128
    }
}

/// `Dsig.LastProof.hashForm`: a cell's two equations as one, by the coin `lam`, from the public tables' values `w` and the reads' `v`.
pub fn form<R: Ring>(lam: R, w: &[R; PUBLIC], v: &[R; READS]) -> R {
    let (one, two) = (R::of(1), R::of(2));
    let xor = |x: R, y: R| x + y - two * (x * y);
    let chi = |b0: R, b1: R, b2: R| xor(b0, b2 - b1 * b2);
    let bit = |x: R| x * (x - one);
    let theta = w[1] * (v[0] - xor(v[8], v[9]));
    let pad = w[9] * (v[33] * v[27]) + w[10] * v[32];
    let theta0 = w[0] * ((v[0] + two * v[7]) - (v[1] + v[3] + v[4] + v[5] + v[6])) + theta;
    let sigma0 = w[4] * (v[0] - xor(v[2], v[10]));
    let taken = v[34] * v[1];
    let absorb = w[7] * ((v[0] + two * (v[2] * taken)) - (v[2] + taken)) + (two * v[2] - one) * pad + w[8] * (v[0] - v[2]);
    let first = w[7] * ((one - v[34]) * v[0]) - (one - v[34]) * pad + w[8] * v[0];
    let c = chi(v[11], v[12], v[13]);
    let column = chi(v[14], v[15], v[16]) + chi(v[17], v[18], v[19]) + chi(v[20], v[21], v[22]) + chi(v[23], v[24], v[25]);
    let later = w[0] * (v[0] + two * v[7]) - w[2] * v[26] - w[3] * c - w[0] * column + theta + w[6] * (v[0] - xor(c, v[27]));
    let sigma = w[5] * (v[0] - xor(chi(v[28], v[29], v[30]), v[10])) + w[2] * (v[0] - xor(v[31], v[10]));
    let out = w[5] * (v[0] - c) + w[2] * (v[0] - xor(c, v[27]));
    let a = v[35] * theta0 + v[36] * sigma0 + v[37] * absorb + v[38] * first + v[39] * later + v[40] * sigma + v[41] * out;
    let b = (v[35] + v[39]) * (w[0] * bit(v[0])) + (v[37] + v[38]) * (w[4] * bit(v[0]));
    a + lam * b
}

/// The 64 places of a word, a coordinate at a time, each element times `2^32` as [`crate::lanes`] multiplies them.
type Lane = [[u32; 64]; 6];
const NONE: Lane = [[0; 64]; 6];
/// The words of a row: a lane each.
const WORD: usize = 6 * 64;
const WORDS: usize = 32;

/// A lane of the lower row of a pair, and what the upper one has more.
#[derive(Clone)]
struct Line {
    lo: Lane,
    d: Lane,
}

/// The table as a round finds it. Rows -2 and -1 are what the first rows read two rows and one row up.
trait Rows: Sync {
    fn word(&self, row: isize, b: usize, out: &mut Lane);
    /// Cell `u` of word 31, as it is.
    fn flag(&self, row: isize, u: usize) -> E;
}

/// The table of digits.
struct Bytes<'a> {
    table: &'a [u8],
    /// A byte times `2^32`.
    factors: [u32; 256],
}

impl Rows for Bytes<'_> {
    #[inline]
    fn word(&self, row: isize, b: usize, out: &mut Lane) {
        let cells = &self.table[((row.max(0) as usize) << ROW) + b..];
        for (u, o) in out[0].iter_mut().enumerate() {
            *o = self.factors[cells[32 * u] as usize];
        }
        out[1..].iter_mut().for_each(|c| *c = [0; 64]);
    }
    #[inline]
    fn flag(&self, row: isize, u: usize) -> E {
        E::base(self.table[((row.max(0) as usize) << ROW) + 31 + 32 * u] as u32)
    }
}

/// The table with some of its rows' variables bound: row `j` is at `j + 2`.
struct Bound {
    cells: Vec<u32>,
}

impl Rows for Bound {
    #[inline]
    fn word(&self, row: isize, b: usize, out: &mut Lane) {
        let at = ((row + 2) as usize * WORDS + b) * WORD;
        out.as_flattened_mut().copy_from_slice(&self.cells[at..at + WORD]);
    }
    #[inline]
    fn flag(&self, row: isize, u: usize) -> E {
        let at = ((row + 2) as usize * WORDS + 31) * WORD + u;
        plain(E(std::array::from_fn(|c| self.cells[at + 64 * c])))
    }
}

impl Bound {
    /// The table of digits with its first variable at `x`: row `j` and row `j + half`, for `j` from -2 on.
    fn first(table: &[u8], half: usize, x: E) -> Bound {
        let low: Vec<E> = (0..256).map(|d| factor((E::ONE - x).scale(d))).collect();
        let high: Vec<E> = (0..256).map(|d| factor(x.scale(d))).collect();
        let mut cells = vec![0u32; (half + 2) * WORDS * WORD];
        cells.par_chunks_exact_mut(WORDS * WORD).enumerate().for_each(|(i, row)| {
            let lo = &table[i.saturating_sub(2) << ROW..][..1 << ROW];
            let hi = &table[(i + half - 2) << ROW..][..1 << ROW];
            for (b, word) in row.chunks_exact_mut(WORD).enumerate() {
                for u in 0..64 {
                    let e = low[lo[b + 32 * u] as usize] + high[hi[b + 32 * u] as usize];
                    (0..6).for_each(|c| word[64 * c + u] = e.0[c]);
                }
            }
        });
        Bound { cells }
    }

    /// The next variable at `x`: row `j` becomes itself and what row `j + half` has more, times `x`.
    fn fold(&mut self, half: usize, x: E) {
        let row = WORDS * WORD;
        let (kept, upper) = self.cells.split_at_mut((half + 2) * row);
        // The two rows before the first are folded with rows that are folded themselves.
        for i in 0..2 {
            let (this, later) = kept[i * row..].split_at_mut(row);
            fold_words(this, &later[(half - 1) * row..][..row], x);
        }
        kept[2 * row..].par_chunks_exact_mut(row).zip(upper.par_chunks_exact(row)).for_each(|(this, with)| fold_words(this, with, x));
        self.cells.truncate((half + 2) * row);
    }

    /// The rows two up, one up and the row itself of a table bound to one row, by cell, as they are.
    fn ends(&self) -> [Vec<E>; 3] {
        std::array::from_fn(|up| {
            let row = &self.cells[(2 - up) * WORDS * WORD..][..WORDS * WORD];
            (0..1 << ROW).map(|c| plain(E(std::array::from_fn(|l| row[(c % 32) * WORD + 64 * l + c / 32])))).collect()
        })
    }
}

/// `this += (with - this) x`, lane by lane.
fn fold_words(this: &mut [u32], with: &[u32], x: E) {
    #[inline(always)]
    fn go<V: Eight>(this: &mut [u32], with: &[u32], x: E) {
        let x = lanes::by(lanes::all::<V>(factor(x)));
        for (this, with) in this.chunks_exact_mut(WORD).zip(with.chunks_exact(WORD)) {
            for j in 0..8 {
                let (mut a, mut b) = ([V::all(0); 6], [V::all(0); 6]);
                for c in 0..6 {
                    a[c] = unsafe { V::residues(this.as_ptr().add(64 * c + 8 * j)) };
                    b[c] = unsafe { V::residues(with.as_ptr().add(64 * c + 8 * j)) };
                }
                let y = lanes::add(a, lanes::times(lanes::sub(b, a), &x));
                for c in 0..6 {
                    unsafe { y[c].put(this.as_mut_ptr().add(64 * c + 8 * j)) };
                }
            }
        }
    }
    widest!(go::<_>(this, with, x))
}

#[inline(always)]
fn ld<V: Eight>(a: &Lane, j: usize) -> Es<V> {
    let mut x = [V::all(0); 6];
    for c in 0..6 {
        x[c] = unsafe { V::residues(a[c].as_ptr().add(8 * j)) };
    }
    x
}
#[inline(always)]
fn st<V: Eight>(x: Es<V>, a: &mut Lane, j: usize) {
    for c in 0..6 {
        unsafe { x[c].put(a[c].as_mut_ptr().add(8 * j)) };
    }
}
// Kernels on a lane, each compiled once for a kind of vectors. [`pair`] calls them at some hundred places.
#[inline(always)]
fn add_to<V: Eight>(acc: &mut Lane, a: &Lane) {
    V::apart(
        #[inline(always)]
        || {
            for j in 0..8 {
                st(lanes::add(ld::<V>(acc, j), ld::<V>(a, j)), acc, j);
            }
        },
    )
}
#[inline(always)]
fn sub_to<V: Eight>(acc: &mut Lane, a: &Lane) {
    V::apart(
        #[inline(always)]
        || {
            for j in 0..8 {
                st(lanes::sub(ld::<V>(acc, j), ld::<V>(a, j)), acc, j);
            }
        },
    )
}
/// `out = a b`.
#[inline(always)]
fn mul<V: Eight>(a: &Lane, b: &Lane, out: &mut Lane) {
    V::apart(
        #[inline(always)]
        || {
            for j in 0..8 {
                st(lanes::times(ld::<V>(a, j), &lanes::by(ld::<V>(b, j))), out, j);
            }
        },
    )
}
/// `acc += s a`.
#[inline(always)]
fn more<V: Eight>(acc: &mut Lane, s: &By<V>, a: &Lane) {
    V::apart(
        #[inline(always)]
        || {
            for j in 0..8 {
                st(lanes::add(ld::<V>(acc, j), lanes::times(ld::<V>(a, j), s)), acc, j);
            }
        },
    )
}
/// `acc -= s a`.
#[inline(always)]
fn less<V: Eight>(acc: &mut Lane, s: &By<V>, a: &Lane) {
    V::apart(
        #[inline(always)]
        || {
            for j in 0..8 {
                st(lanes::sub(ld::<V>(acc, j), lanes::times(ld::<V>(a, j), s)), acc, j);
            }
        },
    )
}
/// `out = 1 - 2 a`.
#[inline(always)]
fn sign<V: Eight>(a: &Lane, out: &mut Lane) {
    V::apart(
        #[inline(always)]
        || {
            let (zero, one) = (V::all(0), V::all(lanes::R));
            for j in 0..8 {
                let a = ld::<V>(a, j);
                let mut x = lanes::sub([zero; 6], lanes::add(a, a));
                x[0] = x[0].add(one);
                st(x, out, j);
            }
        },
    )
}
/// A line at `i`.
#[inline(always)]
fn at<V: Eight>(l: &Line, i: usize, out: &mut Lane) {
    V::apart(
        #[inline(always)]
        || {
            *out = l.lo;
            for _ in 0..i {
                add_to::<V>(out, &l.d);
            }
        },
    )
}
/// `Σ_u a[u] e[u]` as it is, for `e` as it is.
#[inline(always)]
fn dot<V: Eight>(a: &Lane, e: &[By<V>; 8]) -> E {
    V::apart(
        #[inline(always)]
        || {
            let mut s = lanes::all::<V>(E::ZERO);
            for j in 0..8 {
                s = lanes::add(s, lanes::times(ld::<V>(a, j), &e[j]));
            }
            lanes::total(s)
        },
    )
}
#[inline(always)]
fn scalar<V: Eight>(s: E) -> By<V> {
    V::apart(
        #[inline(always)]
        || {
            lanes::by(lanes::all::<V>(factor(s)))
        },
    )
}
/// `out[u] = a[u - by]`, around the word.
fn turned(a: &Lane, by: usize, out: &mut Lane) {
    for c in 0..6 {
        out[c][by..].copy_from_slice(&a[c][..64 - by]);
        out[c][..by].copy_from_slice(&a[c][64 - by..]);
    }
}

/// Values of a polynomial of degree below `known` at `0, 1, …`: those from `known` on, from the ones before.
fn extend(v: &mut [E; 6], known: usize) {
    // The rows of Pascal's triangle with alternating signs: a difference of order `known` is zero.
    const BY: [&[i32]; 6] = [&[], &[1], &[-1, 2], &[1, -3, 3], &[-1, 4, -6, 4], &[1, -5, 10, -10, 5]];
    for j in known..6 {
        v[j] = BY[known].iter().enumerate().fold(E::ZERO, |s, (i, c)| {
            let x = v[j - known + i].scale(c.unsigned_abs());
            if *c < 0 { s - x } else { s + x }
        });
    }
}

/// Chi of the state after theta in the rows `of` and `of + half`: lane `l` at the points 0 to 4, and by columns the sums of the lanes but
/// lane 0, each times its word's weight.
struct Chi {
    of: isize,
    weighted: bool,
    lanes: Vec<[Lane; 5]>,
    columns: Vec<[Lane; 5]>,
}

/// The lines of a pair's rows that one thread works on.
struct Lines {
    own: Vec<Line>,
    up1: Vec<Line>,
    up2: Vec<Line>,
    turned: Vec<Line>,
    p: Vec<Lane>,
    q: Vec<Lane>,
}

/// The two chis one thread keeps between the pairs of a round: of the rows one and two above a pair.
struct Chis {
    chi: [Chi; 2],
    /// The lanes of a state after rho and pi, and their values at a point.
    state: Vec<Line>,
    now: Vec<Lane>,
}

struct Kept {
    lines: Lines,
    chis: Chis,
}

impl Kept {
    fn new() -> Kept {
        let line = Line { lo: NONE, d: NONE };
        let chi = || Chi { of: isize::MIN, weighted: false, lanes: vec![[NONE; 5]; 25], columns: vec![[NONE; 5]; 5] };
        let lines = Lines {
            own: vec![line.clone(); 28],
            up1: vec![line.clone(); 26],
            up2: vec![line.clone(); 25],
            turned: vec![line.clone(); 5],
            p: vec![NONE; 5],
            q: vec![NONE; 5],
        };
        Kept { lines, chis: Chis { chi: [chi(), chi()], state: vec![line; 25], now: vec![NONE; 25] } }
    }
}

/// A round: the pairs are row `t` and row `t + half`, and `eqr[t]`, `eqw[b]`, `eqp[u]` are `eq` of the variables left at the row, the word
/// and the place.
struct Round<'a> {
    half: usize,
    eqr: &'a [E],
    eqw: &'a [E],
    eqp: &'a [E],
    lam: E,
}

/// The weights of a round as factors.
struct Weights<V: Eight> {
    w: [By<V>; 26],
    /// Of a column's five lanes together.
    column: [By<V>; 5],
    places: [By<V>; 8],
}

#[inline(always)]
fn line<V: Eight>(rows: &dyn Rows, half: usize, row: isize, b: usize, out: &mut Line) {
    rows.word(row, b, &mut out.lo);
    rows.word(row + half as isize, b, &mut out.d);
    sub_to::<V>(&mut out.d, &out.lo);
}

/// Chi of the rows `of` and `of + half` into `k.chi[which]`.
#[inline(always)]
fn make_chi<V: Eight>(rows: &dyn Rows, half: usize, of: isize, k: &mut Chis, which: usize) {
    V::apart(
        #[inline(always)]
        || {
            let mut word = NONE;
            for (l, line) in k.state.iter_mut().enumerate() {
                let s = PI_SRC[l];
                rows.word(of, s, &mut word);
                turned(&word, RHO[s] as usize, &mut line.lo);
                rows.word(of + half as isize, s, &mut word);
                turned(&word, RHO[s] as usize, &mut line.d);
                sub_to::<V>(&mut line.d, &line.lo);
                k.now[l] = line.lo;
            }
            let chi = &mut k.chi[which];
            (chi.of, chi.weighted) = (of, false);
            let (mut n, mut t, mut prod) = (NONE, NONE, NONE);
            for i in 0..4 {
                for l in 0..25 {
                    let (l1, l2) = ((l + 1) % 5 + 5 * (l / 5), (l + 2) % 5 + 5 * (l / 5));
                    // `B0 + N (1 - 2 B0)`, `N = B2 (1 - B1)`
                    sign::<V>(&k.now[l1], &mut t);
                    add_to::<V>(&mut t, &k.now[l1]);
                    mul::<V>(&k.now[l2], &t, &mut n);
                    sign::<V>(&k.now[l], &mut t);
                    mul::<V>(&n, &t, &mut prod);
                    add_to::<V>(&mut prod, &k.now[l]);
                    chi.lanes[l][i] = prod;
                }
                for l in 0..25 {
                    add_to::<V>(&mut k.now[l], &k.state[l].d);
                }
            }
            // Of degree three: its fifth value from the four.
            for c in chi.lanes.iter_mut() {
                // `4 (c3 + c1) - 6 c2 - c0`
                let [c0, c1, c2, c3, c4] = c;
                *c4 = *c3;
                add_to::<V>(c4, c1);
                for _ in 0..2 {
                    let twice = *c4;
                    add_to::<V>(c4, &twice);
                }
                for _ in 0..6 {
                    sub_to::<V>(c4, c2);
                }
                sub_to::<V>(c4, c0);
            }
        },
    )
}

/// Chi of the rows `of` and `of + half`, in one of the two that are kept: the one that has it, or the one of the row further up.
#[inline(always)]
fn chi_of<'a, V: Eight>(rows: &dyn Rows, half: usize, of: isize, k: &'a mut Chis) -> &'a mut Chi {
    let which = if k.chi[0].of == of {
        0
    } else if k.chi[1].of == of {
        1
    } else {
        let which = if k.chi[0].of <= k.chi[1].of { 0 } else { 1 };
        make_chi::<V>(rows, half, of, k, which);
        which
    };
    &mut k.chi[which]
}

/// The columns' weighted sums of a chi.
#[inline(always)]
fn weigh<V: Eight>(chi: &mut Chi, by: &Weights<V>) {
    if chi.weighted {
        return;
    }
    V::apart(
        #[inline(always)]
        || {
            chi.weighted = true;
            for x in 0..5 {
                for i in 0..5 {
                    let mut s = NONE;
                    for l in (x..25).step_by(5).filter(|l| *l > 0) {
                        more::<V>(&mut s, &by.w[l], &chi.lanes[l][i]);
                    }
                    chi.columns[x][i] = s;
                }
            }
        },
    )
}

/// What the pair of rows `t` and `t + half` adds to the round's polynomial, less `eq` of its rows: its values at 0 to 5. None where neither
/// row has a kind.
#[inline(always)]
fn pair<V: Eight>(rows: &dyn Rows, r: &Round, by: &Weights<V>, t: usize, kept: &mut Kept) -> Option<[E; 6]> {
    let Kept { lines: k, chis } = kept;
    let (half, row) = (r.half, t as isize);
    let flag = |u: usize| {
        let lo = rows.flag(row, u);
        [lo, rows.flag(row + half as isize, u) - lo]
    };
    let sel = KINDS.map(flag);
    let on: [bool; 7] = std::array::from_fn(|i| sel[i] != [E::ZERO; 2]);
    if !on.contains(&true) {
        return None;
    }
    let [first_round, first_state, absorb, first, later, state, out] = on;
    let value = |f: &[E; 2], i: usize| f[0] + f[1].scale(i as u32);
    for b in (0..26).chain([27]) {
        line::<V>(rows, half, row, b, &mut k.own[b]);
    }
    if first_round || first_state || absorb || first {
        (0..25).for_each(|b| line::<V>(rows, half, row - 1, b, &mut k.up1[b]));
    } else if state {
        (5..10).for_each(|b| line::<V>(rows, half, row - 1, b, &mut k.up1[b]));
    }
    if state {
        line::<V>(rows, half, row - 1, 25, &mut k.up1[25]);
    }
    if first_state || absorb {
        (0..25).for_each(|b| line::<V>(rows, half, row - 2, b, &mut k.up2[b]));
    }
    let mut g = [[E::ZERO; 6]; 7];
    let (mut offsets, mut parities, mut states) = ([E::ZERO; 6], [E::ZERO; 6], [E::ZERO; 6]);
    let (mut t1, mut t2, mut t3, mut prod, mut acc) = (NONE, NONE, NONE, NONE, NONE);

    if first_round || later {
        // (theta) of the offsets, and the parities as bits: the same in a first round and a later one.
        for x in 0..5 {
            turned(&k.own[x].lo, 1, &mut k.turned[x].lo);
            turned(&k.own[x].d, 1, &mut k.turned[x].d);
        }
        for i in 0..3 {
            acc = NONE;
            let mut bits = NONE;
            for x in 0..5 {
                at::<V>(&k.own[x], i, &mut k.p[x]);
                at::<V>(&k.turned[x], i, &mut k.q[x]);
            }
            for x in 0..5 {
                let (a, b) = (&k.p[(x + 4) % 5], &k.q[(x + 1) % 5]);
                mul::<V>(a, b, &mut prod);
                at::<V>(&k.own[5 + x], i, &mut t1);
                sub_to::<V>(&mut t1, a);
                sub_to::<V>(&mut t1, b);
                add_to::<V>(&mut t1, &prod);
                add_to::<V>(&mut t1, &prod);
                more::<V>(&mut acc, &by.w[5 + x], &t1);
                mul::<V>(&k.p[x], &k.p[x], &mut prod);
                sub_to::<V>(&mut prod, &k.p[x]);
                more::<V>(&mut bits, &by.w[x], &prod);
            }
            offsets[i] = dot::<V>(&acc, &by.places);
            parities[i] = dot::<V>(&bits, &by.places);
        }
        extend(&mut offsets, 3);
        extend(&mut parities, 3);
    }
    // A parity and twice its carry, at `i`.
    macro_rules! sum {
        ($x:expr, $i:expr) => {{
            at::<V>(&k.own[$x], $i, &mut t1);
            at::<V>(&k.own[10 + $x], $i, &mut t2);
            add_to::<V>(&mut t1, &t2);
            add_to::<V>(&mut t1, &t2);
        }};
    }
    if first_round {
        for i in 0..2 {
            acc = NONE;
            for x in 0..5 {
                sum!(x, i);
                for l in (x..25).step_by(5) {
                    at::<V>(&k.up1[l], i, &mut t2);
                    sub_to::<V>(&mut t1, &t2);
                }
                more::<V>(&mut acc, &by.w[x], &t1);
            }
            g[0][i] = dot::<V>(&acc, &by.places);
        }
        extend(&mut g[0], 2);
        (0..6).for_each(|i| g[0][i] = g[0][i] + offsets[i]);
    }
    if later {
        let chi = chi_of::<V>(rows, half, row - 1, chis);
        for i in 0..5 {
            acc = NONE;
            for x in 0..5 {
                sum!(x, i);
                if x == 0 {
                    at::<V>(&k.own[25], i, &mut t2);
                    sub_to::<V>(&mut t1, &t2);
                }
                for l in (x..25).step_by(5).filter(|l| *l > 0) {
                    sub_to::<V>(&mut t1, &chi.lanes[l][i]);
                }
                more::<V>(&mut acc, &by.w[x], &t1);
            }
            // (iota): lane 0 of the round's input is chi of lane 0 with the constant in it.
            at::<V>(&k.own[25], i, &mut t1);
            at::<V>(&k.own[27], i, &mut t2);
            mul::<V>(&chi.lanes[0][i], &t2, &mut prod);
            sub_to::<V>(&mut t1, &chi.lanes[0][i]);
            sub_to::<V>(&mut t1, &t2);
            add_to::<V>(&mut t1, &prod);
            add_to::<V>(&mut t1, &prod);
            more::<V>(&mut acc, &by.w[25], &t1);
            g[4][i] = dot::<V>(&acc, &by.places);
        }
        extend(&mut g[4], 5);
        (0..6).for_each(|i| g[4][i] = g[4][i] + offsets[i]);
    }
    if first_state {
        for i in 0..3 {
            acc = NONE;
            for b in 0..25 {
                at::<V>(&k.up2[b], i, &mut t2);
                at::<V>(&k.up1[5 + b % 5], i, &mut t3);
                mul::<V>(&t2, &t3, &mut prod);
                at::<V>(&k.own[b], i, &mut t1);
                sub_to::<V>(&mut t1, &t2);
                sub_to::<V>(&mut t1, &t3);
                add_to::<V>(&mut t1, &prod);
                add_to::<V>(&mut t1, &prod);
                more::<V>(&mut acc, &by.w[b], &t1);
            }
            g[1][i] = dot::<V>(&acc, &by.places);
        }
        extend(&mut g[1], 3);
    }
    if absorb || first {
        let (fin, ends, taken): ([E; 2], [[E; 2]; 17], [[E; 2]; 17]) =
            (flag(FIN), std::array::from_fn(|b| flag(PAD + b)), std::array::from_fn(|b| flag(TAKEN + b)));
        let mut byte = NONE;
        for i in 0..4 {
            // The domain byte's places of the constant word.
            at::<V>(&k.own[27], i, &mut byte);
            byte.iter_mut().for_each(|c| c[8..].fill(0));
            let (mut xored, mut padded) = (NONE, NONE);
            for b in 0..17 {
                let mut pad = NONE;
                more::<V>(&mut pad, &scalar::<V>(value(&ends[b], i)), &byte);
                if b == 16 {
                    let last = factor(value(&fin, i));
                    (0..6).for_each(|c| pad[c][63] = last.0[c]);
                }
                at::<V>(&k.own[b], i, &mut t1);
                let taken = value(&taken[b], i);
                if absorb {
                    // The state before with the block in it: `S - P - B (1 - 2 P)`.
                    let mut block = pad;
                    at::<V>(&k.up1[b], i, &mut t2);
                    more::<V>(&mut block, &scalar::<V>(taken), &t2);
                    at::<V>(&k.up2[b], i, &mut t2);
                    sign::<V>(&t2, &mut t3);
                    mul::<V>(&block, &t3, &mut prod);
                    t3 = t1;
                    sub_to::<V>(&mut t3, &t2);
                    sub_to::<V>(&mut t3, &prod);
                    more::<V>(&mut xored, &by.w[b], &t3);
                }
                if first {
                    sub_to::<V>(&mut t1, &pad);
                    more::<V>(&mut padded, &scalar::<V>(r.eqw[b] * (E::ONE - taken)), &t1);
                }
            }
            for b in 17..25 {
                at::<V>(&k.own[b], i, &mut t1);
                more::<V>(&mut padded, &by.w[b], &t1);
                if absorb {
                    at::<V>(&k.up2[b], i, &mut t2);
                    sub_to::<V>(&mut t1, &t2);
                    more::<V>(&mut xored, &by.w[b], &t1);
                }
            }
            g[2][i] = dot::<V>(&xored, &by.places);
            g[3][i] = dot::<V>(&padded, &by.places);
        }
        extend(&mut g[2], 4);
        extend(&mut g[3], 4);
        for i in 0..3 {
            let mut bits = NONE;
            for b in 0..25 {
                at::<V>(&k.own[b], i, &mut t1);
                mul::<V>(&t1, &t1, &mut prod);
                sub_to::<V>(&mut prod, &t1);
                more::<V>(&mut bits, &by.w[b], &prod);
            }
            states[i] = dot::<V>(&bits, &by.places);
        }
        extend(&mut states, 3);
    }
    if state || out {
        // The row's 25 words, each times its weight, as a line.
        let (mut lo, mut d) = (NONE, NONE);
        for b in 0..25 {
            more::<V>(&mut lo, &by.w[b], &k.own[b].lo);
            more::<V>(&mut d, &by.w[b], &k.own[b].d);
        }
        let own = Line { lo, d };
        if state {
            let chi = chi_of::<V>(rows, half, row - 2, chis);
            weigh(chi, by);
            for i in 0..5 {
                at::<V>(&own, i, &mut acc);
                for x in 0..5 {
                    at::<V>(&k.up1[5 + x], i, &mut t1);
                    less::<V>(&mut acc, &by.column[x], &t1);
                    sign::<V>(&t1, &mut t2);
                    mul::<V>(&chi.columns[x][i], &t2, &mut prod);
                    sub_to::<V>(&mut acc, &prod);
                    if x == 0 {
                        // Lane 0 of the round's input is the row above's word 25.
                        at::<V>(&k.up1[25], i, &mut t1);
                        mul::<V>(&t1, &t2, &mut prod);
                        less::<V>(&mut acc, &by.w[0], &prod);
                    }
                }
                g[5][i] = dot::<V>(&acc, &by.places);
            }
            extend(&mut g[5], 5);
        }
        if out {
            let chi = chi_of::<V>(rows, half, row - 1, chis);
            weigh(chi, by);
            for i in 0..5 {
                at::<V>(&own, i, &mut acc);
                for x in 0..5 {
                    sub_to::<V>(&mut acc, &chi.columns[x][i]);
                }
                at::<V>(&k.own[27], i, &mut t1);
                sign::<V>(&t1, &mut t2);
                mul::<V>(&chi.lanes[0][i], &t2, &mut prod);
                add_to::<V>(&mut t1, &prod);
                less::<V>(&mut acc, &by.w[0], &t1);
                g[6][i] = dot::<V>(&acc, &by.places);
            }
            extend(&mut g[6], 5);
        }
    }
    Some(std::array::from_fn(|i| {
        let s: [E; 7] = std::array::from_fn(|kind| value(&sel[kind], i));
        let both = (s[0] + s[4]) * parities[i] + (s[2] + s[3]) * states[i];
        (0..7).map(|kind| s[kind] * g[kind][i]).sum::<E>() + r.lam * both
    }))
}

/// The pairs from `from` up to `to`, each times `eq` of its rows.
fn pairs(rows: &dyn Rows, r: &Round, from: usize, to: usize, k: &mut Kept) -> [E; 6] {
    #[inline(always)]
    fn go<V: Eight>(rows: &dyn Rows, r: &Round, from: usize, to: usize, k: &mut Kept) -> [E; 6] {
        let w = |b: usize| scalar::<V>(r.eqw[b]);
        let mut by = Weights { w: [w(0); 26], column: [w(0); 5], places: [w(0); 8] };
        for b in 0..26 {
            by.w[b] = w(b);
        }
        for x in 0..5 {
            by.column[x] = scalar::<V>((x..25).step_by(5).map(|l| r.eqw[l]).sum());
        }
        for j in 0..8 {
            let mut e = NONE;
            for u in 0..8 {
                (0..6).for_each(|c| e[c][u] = r.eqp[8 * j + u].0[c]);
            }
            by.places[j] = lanes::by(ld::<V>(&e, 0));
        }
        k.chis.chi.iter_mut().for_each(|c| c.of = isize::MIN);
        let mut sum = [E::ZERO; 6];
        for t in from..to {
            if let Some(p) = pair::<V>(rows, r, &by, t, k) {
                (0..6).for_each(|i| sum[i] = sum[i] + r.eqr[t] * p[i]);
            }
        }
        sum
    }
    widest!(go::<_>(rows, r, from, to, k))
}

/// A round over the rows: the values at 0 to 5 of its polynomial, less `eq` of the round's variable.
fn round(rows: &dyn Rows, r: &Round) -> [E; 6] {
    const SOME: usize = 1 << 5;
    (0..r.half.div_ceil(SOME))
        .into_par_iter()
        .map_init(Kept::new, |k, part| pairs(rows, r, part * SOME, ((part + 1) * SOME).min(r.half), k))
        .reduce(|| [E::ZERO; 6], |a, b| std::array::from_fn(|i| a[i] + b[i]))
}

/// The 64 places of a word at a point of the first round, as whole numbers: the round's rows are digits, and a row at the point `x` is the
/// lower row and `x` times what the upper has more.
type Ints = [i32; 64];
/// A row of digits, a word's places side by side.
type Digits = [[i8; 64]; 32];

/// The rows of the table that the pairs of the first round read, kept while the pairs go up the table.
struct Near {
    rows: [(usize, Box<Digits>); 6],
}

impl Near {
    fn new() -> Near {
        Near { rows: std::array::from_fn(|_| (usize::MAX, Box::new([[0; 64]; 32]))) }
    }
    /// Row `row`, in one of three places of its half.
    fn row(&mut self, table: &[u8], row: usize, upper: bool) -> usize {
        let at = row % 3 + 3 * upper as usize;
        let (of, digits) = &mut self.rows[at];
        if *of != row {
            *of = row;
            let cells = &table[row << ROW..][..1 << ROW];
            for (b, word) in digits.iter_mut().enumerate() {
                for (u, d) in word.iter_mut().enumerate() {
                    *d = cells[b + 32 * u] as i8;
                }
            }
        }
        at
    }
}

/// `eq` of the words and the places of the 26 words that have equations, a coordinate of an element at a time.
struct ByCell {
    limbs: Vec<[[i64; 64]; 6]>,
}

impl ByCell {
    fn new(r: &Round) -> ByCell {
        ByCell { limbs: (0..26).map(|b| std::array::from_fn(|c| std::array::from_fn(|u| (r.eqw[b] * r.eqp[u]).0[c] as i64))).collect() }
    }
}

/// The sum of cells' whole numbers, each times its weight: the coordinates unreduced.
#[derive(Clone, Copy)]
struct Summed {
    limbs: [i64; 6],
}

impl Summed {
    const NONE: Summed = Summed { limbs: [0; 6] };
    /// A word's 64 values. Below `2^17` in size, 32 words of them stay within 63 bits; larger ones go in two halves of 16 bits. A sum takes
    /// a few hundred words.
    #[inline(always)]
    fn add(&mut self, f: &Ints, by: &ByCell, b: usize) {
        let most = f.iter().fold(0, |m, x| m | x.unsigned_abs());
        if most == 0 {
            return;
        }
        for (s, w) in self.limbs.iter_mut().zip(&by.limbs[b]) {
            if most < 1 << 17 {
                let mut sum = 0i64;
                for u in 0..64 {
                    sum += f[u] as i64 * w[u];
                }
                *s += sum;
            } else {
                let (mut low, mut high) = (0i64, 0i64);
                for u in 0..64 {
                    low += (f[u] & 0xffff) as i64 * w[u];
                    high += (f[u] >> 16) as i64 * w[u];
                }
                *s += low % P as i64 + ((high % P as i64) << 16);
            }
        }
    }
    fn value(&self) -> E {
        E(self.limbs.map(|x| x.rem_euclid(P as i64) as u32))
    }
}

#[inline(always)]
fn xor_to(x: &Ints, y: &Ints, out: &mut Ints) {
    for u in 0..64 {
        out[u] = x[u] + y[u] - 2 * x[u] * y[u];
    }
}

/// Chi of the state after theta whose 25 words are `words`, lane by lane.
#[inline(always)]
fn chi_ints(words: &[Ints], state: &mut [Ints; 25], out: &mut [Ints; 25]) {
    for (l, lane) in state.iter_mut().enumerate() {
        let s = PI_SRC[l];
        let by = RHO[s] as usize;
        lane[by..].copy_from_slice(&words[s][..64 - by]);
        lane[..by].copy_from_slice(&words[s][64 - by..]);
    }
    for l in 0..25 {
        let (l1, l2) = ((l + 1) % 5 + 5 * (l / 5), (l + 2) % 5 + 5 * (l / 5));
        for u in 0..64 {
            let n = state[l2][u] - state[l1][u] * state[l2][u];
            out[l][u] = state[l][u] + n - 2 * state[l][u] * n;
        }
    }
}

/// What a thread of the first round works on: the rows at a point, chi of the rows one and two up, and the cells' equations.
struct Whole {
    near: Near,
    own: [Ints; 32],
    up1: [Ints; 32],
    up2: [Ints; 32],
    state: [Ints; 25],
    chi1: [Ints; 25],
    chi2: [Ints; 25],
    first: [Ints; 26],
    second: [Ints; 25],
}

/// The first round's pairs from `from` up to `to`, as `pairs` has those of a later round: on the digits, where every product is of a few
/// small numbers. `eq` is put in once the cells of a pair are summed.
fn first_pairs(table: &[u8], r: &Round, by: &ByCell, from: usize, to: usize, w: &mut Whole) -> [E; 6] {
    #[inline(always)]
    fn go(table: &[u8], r: &Round, by: &ByCell, from: usize, to: usize, w: &mut Whole) -> [E; 6] {
        let mut sum = [E::ZERO; 6];
        let Whole { near, own, up1, up2, state, chi1, chi2, first, second } = w;
        for t in (from..to).filter(|t| KINDS.iter().any(|u| table[(*t << ROW) + 31 + 32 * u] | table[((*t + r.half) << ROW) + 31 + 32 * u] != 0)) {
            // The rows of the pair, and those one and two up: a row above the first is the first.
            let at: [[usize; 2]; 3] = std::array::from_fn(|up| [near.row(table, t.saturating_sub(up), false), near.row(table, t + r.half - up, true)]);
            let rows: [[&Digits; 2]; 3] = at.map(|p| p.map(|i| &*near.rows[i].1));
            for x in 0..6i32 {
                let line = |[lo, hi]: [&Digits; 2], b: usize, out: &mut Ints| {
                    for u in 0..64 {
                        out[u] = lo[b][u] as i32 + x * (hi[b][u] as i32 - lo[b][u] as i32);
                    }
                };
                let flag = |c: usize| rows[0][0][31][c] as i32 + x * (rows[0][1][31][c] as i32 - rows[0][0][31][c] as i32);
                let s = KINDS.map(flag);
                let [first_round, first_state, absorb, start, later, later_state, out] = s.map(|s| s != 0);
                (0..28).for_each(|b| line(rows[0], b, &mut own[b]));
                if first_round || first_state || absorb || later || later_state || out {
                    (0..26).for_each(|b| line(rows[1], b, &mut up1[b]));
                }
                if first_state || absorb || later_state {
                    (0..25).for_each(|b| line(rows[2], b, &mut up2[b]));
                }
                if later || out {
                    chi_ints(&up1[..25], state, chi1);
                }
                if later_state {
                    chi_ints(&up2[..25], state, chi2);
                }
                first.iter_mut().for_each(|f| *f = [0; 64]);
                second.iter_mut().for_each(|f| *f = [0; 64]);
                let mut v = [0i32; 64];
                if first_round || later {
                    let both = s[0] + s[4];
                    for c in 0..5 {
                        let (before, after) = (&own[(c + 4) % 5], &own[(c + 1) % 5]);
                        for u in 0..64 {
                            let (p, q) = (before[u], after[(u + 63) % 64]);
                            first[5 + c][u] += both * (own[5 + c][u] - (p + q - 2 * p * q));
                            second[c][u] += both * own[c][u] * (own[c][u] - 1);
                        }
                    }
                }
                for c in 0..5 {
                    if first_round {
                        for u in 0..64 {
                            let column: i32 = (c..25).step_by(5).map(|l| up1[l][u]).sum();
                            first[c][u] += s[0] * (own[c][u] + 2 * own[10 + c][u] - column);
                        }
                    }
                    if later {
                        for u in 0..64 {
                            let column: i32 = (c..25).step_by(5).map(|l| if l == 0 { own[25][u] } else { chi1[l][u] }).sum();
                            first[c][u] += s[4] * (own[c][u] + 2 * own[10 + c][u] - column);
                        }
                    }
                }
                if later || out {
                    // Lane 0 of a round's input, and of the last state: chi with the constant in it.
                    xor_to(&chi1[0], &own[27], &mut v);
                    for u in 0..64 {
                        first[25][u] += s[4] * (own[25][u] - v[u]);
                        first[0][u] += s[6] * (own[0][u] - v[u]);
                    }
                }
                if first_state {
                    for b in 0..25 {
                        xor_to(&up2[b], &up1[5 + b % 5], &mut v);
                        for u in 0..64 {
                            first[b][u] += s[1] * (own[b][u] - v[u]);
                        }
                    }
                }
                if absorb || start {
                    let fin = flag(FIN);
                    for b in 0..25 {
                        if b < RATE {
                            let (taken, ends) = (flag(TAKEN + b), flag(PAD + b));
                            let mut pad = [0i32; 64];
                            (0..8).for_each(|u| pad[u] = ends * own[27][u]);
                            if b == RATE - 1 {
                                pad[63] += fin;
                            }
                            for u in 0..64 {
                                let block = taken * up1[b][u] + pad[u];
                                let before = up2[b][u];
                                first[b][u] += s[2] * (own[b][u] - (before + block - 2 * before * block)) + s[3] * (1 - taken) * (own[b][u] - pad[u]);
                            }
                        } else {
                            for u in 0..64 {
                                first[b][u] += s[2] * (own[b][u] - up2[b][u]) + s[3] * own[b][u];
                            }
                        }
                        for u in 0..64 {
                            second[b][u] += (s[2] + s[3]) * own[b][u] * (own[b][u] - 1);
                        }
                    }
                }
                if later_state {
                    xor_to(&up1[25], &up1[5], &mut v);
                    for u in 0..64 {
                        first[0][u] += s[5] * (own[0][u] - v[u]);
                    }
                    for b in 1..25 {
                        xor_to(&chi2[b], &up1[5 + b % 5], &mut v);
                        for u in 0..64 {
                            first[b][u] += s[5] * (own[b][u] - v[u]);
                        }
                    }
                }
                if out {
                    for b in 1..25 {
                        for u in 0..64 {
                            first[b][u] += s[6] * (own[b][u] - chi1[b][u]);
                        }
                    }
                }
                let (mut a, mut b) = (Summed::NONE, Summed::NONE);
                first.iter().enumerate().for_each(|(word, f)| a.add(f, by, word));
                second.iter().enumerate().for_each(|(word, f)| b.add(f, by, word));
                sum[x as usize] = sum[x as usize] + r.eqr[t] * (a.value() + r.lam * b.value());
            }
        }
        sum
    }
    wide(
        #[inline(always)]
        || go(table, r, by, from, to, w),
    )
}

/// The first round, on a table of digits.
fn first_round(table: &[u8], r: &Round) -> [E; 6] {
    const SOME: usize = 1 << 6;
    let by = ByCell::new(r);
    let whole = || {
        let (rows, lanes) = ([[0; 64]; 32], [[0; 64]; 25]);
        Box::new(Whole { near: Near::new(), own: rows, up1: rows, up2: rows, state: lanes, chi1: lanes, chi2: lanes, first: [[0; 64]; 26], second: lanes })
    };
    (0..r.half.div_ceil(SOME))
        .into_par_iter()
        .map_init(
            whole,
            |w, part| first_pairs(table, r, &by, part * SOME, ((part + 1) * SOME).min(r.half), w),
        )
        .reduce(|| [E::ZERO; 6], |a, b| std::array::from_fn(|i| a[i] + b[i]))
}

/// What the check ends on.
pub(crate) struct Ended {
    /// Its point: the rows' coordinates, the word's, the place's.
    pub point: Vec<E>,
    /// The reads of the table there.
    pub values: [E; READS],
    /// By cell, the table's rows summed against `eq` of the point's rows at the row itself, at the row one below, and at the row two
    /// below, a first row standing for those above it: what a read zero, one and two rows up is a function of.
    pub rows: [Vec<E>; 3],
}

/// The check on a table of `2^k` rows: the coin of the two equations and the point are drawn, the rounds sent, and the 42 values. `digits`:
/// every cell is below five, so that the first round is made on whole numbers and the next few on the digits. `told` is given the seconds of its parts.
pub(crate) fn check(table: &[u8], k: usize, digits: bool, wire: &mut Wire, told: &mut dyn FnMut(&str, f64)) -> Ended {
    let n = ROW + k;
    assert_eq!(table.len(), 1 << n);
    let lam = wire.challenge();
    let tau: Vec<E> = (0..n).map(|_| wire.draw()).collect();
    let (eqw, eqp) = (eq_table(&tau[k..k + 5]), eq_table(&tau[k + 5..]));
    let mut rounds = EqRounds::new(&tau);
    let mut bound: Option<Bound> = None;
    // The variables bound when the table of elements is built.
    let cut = if digits { packed::CUT.min(k) } else { 1 };
    // Seconds: the first round, the second, the later ones, the table's folds.
    let mut spent = [0f64; 4];
    for m in 0..k {
        let clock = std::time::Instant::now();
        let half = 1 << (k - 1 - m);
        // Bit `j` of a pair's row is variable `k - 1 - j`.
        let rest: Vec<E> = tau[m + 1..k].iter().rev().copied().collect();
        let r = Round { half, eqr: &eq_table(&rest), eqw: &eqw, eqp: &eqp, lam };
        let values = match &bound {
            // The second round on the digits themselves, whatever the table is by then.
            _ if m == 1 && digits && half >= 2 => second::round(table, &r, rounds.at[0]),
            None if m > 0 => Packed::new(table, k, &rounds.at).round(&r),
            None if digits => first_round(table, &r),
            None => round(&Bytes { table, factors: std::array::from_fn(|d| factor(E::base(d as u32)).0[0]) }, &r),
            Some(rows) => round(rows, &r),
        };
        let x = rounds.round(&interpolate(&values), wire);
        spent[m.min(2)] += clock.elapsed().as_secs_f64();
        let clock = std::time::Instant::now();
        match &mut bound {
            None if m + 1 < cut => (),
            None if digits => bound = Some(Packed::new(table, k, &rounds.at).bound()),
            None => bound = Some(Bound::first(table, half, x)),
            Some(rows) => rows.fold(half, x),
        }
        spent[3] += clock.elapsed().as_secs_f64();
    }
    for (part, s) in [" the rows' first round", " their second", " their others", " the table bound to them"].iter().zip(spent) {
        told(part, s);
    }
    let rows = bound.expect("a table of two rows at least").ends();
    finish_cells(lam, &tau, k, rows, &mut rounds, wire)
}

/// Finish the eleven word-and-place rounds once the `k` row rounds have produced the three bound rows.
fn finish_cells(lam: E, tau: &[E], k: usize, rows: [Vec<E>; 3], rounds: &mut EqRounds<'_>, wire: &mut Wire) -> Ended {
    // The words and the places: every read and public table as a table of the cells of a row.
    let mut reads: Vec<Vec<E>> = (0..READS)
        .map(|j| {
            (0..1 << ROW)
                .map(|c| {
                    let (up, b, u) = read(j, c % 32, c / 32);
                    rows[up][b + 32 * u]
                })
                .collect()
        })
        .collect();
    let mut tables: Vec<Vec<E>> = (0..PUBLIC).map(|j| (0..1 << ROW).map(|c| E::base(public(j, c % 32, c / 32) as u32)).collect()).collect();
    for i in 0..ROW {
        // Of degree five in a word's variable and four in a place's.
        let points = if i < 5 { 6 } else { 5 };
        let e = eq_table(&tau[k + i + 1..]);
        let values = e
            .par_iter()
            .enumerate()
            .with_min_len(1 << 4)
            .map(|(c, e)| {
                let line = |t: &Vec<E>| (t[2 * c], t[2 * c + 1] - t[2 * c]);
                let (w, v): ([_; PUBLIC], [_; READS]) = (std::array::from_fn(|j| line(&tables[j])), std::array::from_fn(|j| line(&reads[j])));
                let mut out = [E::ZERO; 6];
                for (x, o) in out.iter_mut().enumerate().take(points) {
                    let at = |l: (E, E)| l.0 + l.1.scale(x as u32);
                    *o = *e * form(lam, &w.map(at), &v.map(at));
                }
                out
            })
            .reduce(|| [E::ZERO; 6], |a, b| std::array::from_fn(|i| a[i] + b[i]));
        let x = rounds.round(&interpolate(&values[..points]), wire);
        reads.iter_mut().chain(&mut tables).for_each(|t| fold(t, x));
    }
    let values: [E; READS] = std::array::from_fn(|j| reads[j][0]);
    wire.send_elements(&values);
    Ended { point: std::mem::take(&mut rounds.at), values, rows }
}

/// GPU version of [`check`]: runs all `k` row-variable rounds on the VRAM-resident table in `tree`,
/// computes the three bound rows via `along_rows`, and finishes the eleven tiny cell rounds on CPU.
#[cfg(feature = "vulkan")]
pub(crate) fn check_gpu(
    tree: &dsig_vulkan::lastproof::LastTree<'_>,
    k: usize,
    wire: &mut Wire,
    told: &mut dyn FnMut(&str, f64),
) -> Result<Ended, dsig_vulkan::Error> {
    check_gpu_with_cut(tree, k, None, wire, told)
}

#[cfg(feature = "vulkan")]
pub(crate) fn check_gpu_with_cut(
    tree: &dsig_vulkan::lastproof::LastTree<'_>,
    k: usize,
    cut: Option<usize>,
    wire: &mut Wire,
    told: &mut dyn FnMut(&str, f64),
) -> Result<Ended, dsig_vulkan::Error> {
    let n = ROW + k;
    let lam = wire.challenge();
    let tau: Vec<E> = (0..n).map(|_| wire.draw()).collect();
    let (eqw, eqp) = (eq_table(&tau[k..k + 5]), eq_table(&tau[k + 5..]));
    let mut rounds = EqRounds::new(&tau);
    let lam_mont: [u32; 6] = factor(lam).0;
    let mut eqw_plain = [0u32; 26 * 6];
    for (b, e) in eqw[..26].iter().enumerate() {
        eqw_plain[6 * b..6 * (b + 1)].copy_from_slice(&e.0);
    }
    let mut col_w_plain = [0u32; 5 * 6];
    for x in 0..5 {
        let s: E = (x..25).step_by(5).map(|l| eqw[l]).sum();
        col_w_plain[6 * x..6 * (x + 1)].copy_from_slice(&s.0);
    }
    let mut eqp_mont = [0u32; 64 * 6];
    for (u, e) in eqp.iter().enumerate() {
        eqp_mont[6 * u..6 * (u + 1)].copy_from_slice(&factor(*e).0);
    }
    let scaled_coords = |es: &[E]| -> Vec<u32> { es.iter().flat_map(|e| factor(*e).0).collect() };
    let mut spent = [0f64; 4];
    let row_eq = |bits: usize| {
        let rest: Vec<E> = tau[k - bits..k].iter().rev().copied().collect();
        let (lo, hi) = rest.split_at(bits / 2);
        (scaled_coords(&eq_table(lo)), scaled_coords(&eq_table(hi)))
    };
    let eq_bound = |at: &[[u32; 6]]| {
        let rev: Vec<E> = at.iter().rev().copied().map(E).collect();
        eq_table(&rev).into_iter().flat_map(|e| factor(factor(e)).0).collect()
    };
    let bind = |vals: &[u32; 36]| -> [u32; 6] {
        let terms = vals.as_chunks::<6>().0;
        let values: [E; 6] = std::array::from_fn(|i| E(terms[i]));
        rounds.round(&interpolate(&values), wire).0
    };
    let on_stage = |idx: usize, secs: f64| {
        spent[idx] += secs;
    };
    match cut {
        Some(c) => tree.reduce_hashed_with_cut(c, &lam_mont, &eqw_plain, &col_w_plain, &eqp_mont, row_eq, eq_bound, bind, on_stage)?,
        None => tree.reduce_hashed(&lam_mont, &eqw_plain, &col_w_plain, &eqp_mont, row_eq, eq_bound, bind, on_stage)?,
    }
    let t_ends = std::time::Instant::now();
    let at_rows = eq_table(&rounds.at[..k].iter().rev().copied().collect::<Vec<E>>());
    let mut rows_vec = Vec::with_capacity(3);
    for up in 0..3 {
        let mut by = at_rows[up..].to_vec();
        by[0] = at_rows[..=up].iter().copied().sum();
        by.resize(1 << k, E::ZERO);
        let coords: Vec<u32> = by.iter().flat_map(|e| e.0).collect();
        let sums = tree.along_rows(&coords)?;
        let row: Vec<E> = (0..1 << ROW).map(|i| E(std::array::from_fn(|j| sums[j * (1 << ROW) + i]))).collect();
        rows_vec.push(row);
    }
    spent[3] += t_ends.elapsed().as_secs_f64();
    for (part, s) in [" the rows' first round", " their second", " their others", " the table bound to them"].iter().zip(spent) {
        told(part, s);
    }
    let rows: [Vec<E>; 3] = rows_vec.try_into().unwrap();
    Ok(finish_cells(lam, &tau, k, rows, &mut rounds, wire))
}

/// GPU version of [`alone`], returning every `Ended` field (`rows`, `values`, `point`) alongside the
/// transcript output for bit-exact differential testing across arbitrary `cut` values.
#[cfg(feature = "vulkan")]
pub fn alone_gpu(
    dev: &dsig_vulkan::Device,
    table: &[u8],
    k: usize,
    cut: Option<usize>,
    name: [u8; 32],
) -> Result<(E, Vec<E>, Vec<E>, Vec<E>, [Vec<E>; 3], [E; READS]), dsig_vulkan::Error> {
    let mut wire = Wire { state: name, out: vec![] };
    let lam = wire.challenge();
    let mut drawn = Wire { state: name, out: vec![] };
    let tau = (0..ROW + k).map(|_| drawn.draw()).collect();
    let log = (ROW + k) - 6;
    let tree = dev.last_digits(table, log, 0)?;
    let ended = check_gpu_with_cut(&tree, k, cut, &mut wire, &mut |_, _| ())?;
    let sent = wire.out.as_chunks::<24>().0.iter().map(|b| E(std::array::from_fn(|i| u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap())))).collect();
    Ok((lam, tau, sent, ended.point, ended.rows, ended.values))
}

/// CPU [`alone`] returning `Ended`'s `rows` and `values` as well, for differential comparison.
pub fn alone_ended(table: &[u8], k: usize, digits: bool, name: [u8; 32]) -> (E, Vec<E>, Vec<E>, Vec<E>, [Vec<E>; 3], [E; READS]) {
    let mut wire = Wire { state: name, out: vec![] };
    let lam = wire.challenge();
    let mut drawn = Wire { state: name, out: vec![] };
    let tau = (0..ROW + k).map(|_| drawn.draw()).collect();
    let ended = check(table, k, digits, &mut wire, &mut |_, _| ());
    let sent = wire.out.as_chunks::<24>().0.iter().map(|b| E(std::array::from_fn(|i| u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap())))).collect();
    (lam, tau, sent, ended.point, ended.rows, ended.values)
}

/// The check alone, on a transcript of its own, for a test: the coin, the point `τ'`, the elements sent, the check's point. `digits`: the
/// first round on whole numbers, which a table of digits allows.
pub fn alone(table: &[u8], k: usize, digits: bool, name: [u8; 32]) -> (E, Vec<E>, Vec<E>, Vec<E>) {
    let (lam, tau, sent, point, ..) = alone_ended(table, k, digits, name);
    (lam, tau, sent, point)
}

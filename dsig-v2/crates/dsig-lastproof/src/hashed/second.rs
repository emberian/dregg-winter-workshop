// SPDX-License-Identifier: AGPL-3.0-or-later
//! The second round of the hashing's check over the rows, on the digits.
//!
//! With the first variable at the challenge `x`, row `t` of the table is row `t` of the digits and `x` times what row `t + h` has more,
//! `h` half the rows. The round pairs it with the row a quarter on. So at a whole point `y` a cell of the pair is `A + B x` with `A` and
//! `B` whole numbers of four digits, and a cell's equation is a polynomial in `x` of degree at most four with whole coefficients:
//! products of at most four cells. The coefficients are summed against the cells' weights, and only those sums are multiplied in the field.

use super::{ByCell, Digits, FIN, Ints, KINDS, PAD, Round, Summed, TAKEN};
use crate::circuit::ROW;
use crate::field::{E, P};
use crate::hashing::RATE;
use crate::lanes::{Eight, widest};
use dsig_field::keccak::{PI_SRC, RHO};
use rayon::prelude::*;

/// A polynomial in the first challenge, a word's 64 places side by side: the coefficient of `x^j` at `j`.
type Poly<const N: usize> = [Ints; N];

/// The coefficients a cell's equation has at most, before its row's kind.
const MOST: usize = 5;

/// `x y`.
#[inline(always)]
fn mul<V: Eight, const A: usize, const B: usize, const C: usize>(x: &Poly<A>, y: &Poly<B>) -> Poly<C> {
    const { assert!(C + 1 == A + B) };
    V::apart(
        #[inline(always)]
        || {
            let mut out = [[0i32; 64]; C];
            for i in 0..A {
                for j in 0..B {
                    for u in 0..64 {
                        out[i + j][u] += x[i][u] * y[j][u];
                    }
                }
            }
            out
        },
    )
}

/// `out += by x`.
#[inline(always)]
fn more<V: Eight, const A: usize, const C: usize>(out: &mut Poly<C>, x: &Poly<A>, by: i32) {
    const { assert!(A <= C) };
    V::apart(
        #[inline(always)]
        || {
            for i in 0..A {
                for u in 0..64 {
                    out[i][u] += by * x[i][u];
                }
            }
        },
    )
}

/// `x = -x`.
#[inline(always)]
fn negate<V: Eight, const A: usize>(x: &mut Poly<A>) {
    V::apart(
        #[inline(always)]
        || x.iter_mut().flatten().for_each(|c| *c = -*c),
    )
}

/// `x` in more coefficients.
#[inline(always)]
fn wider<V: Eight, const A: usize, const C: usize>(x: &Poly<A>) -> Poly<C> {
    let mut out = [[0i32; 64]; C];
    more::<V, _, _>(&mut out, x, 1);
    out
}

/// `x + y - 2 x y`: on bits, their sum modulo two.
#[inline(always)]
fn xor<V: Eight, const A: usize, const B: usize, const C: usize>(x: &Poly<A>, y: &Poly<B>) -> Poly<C> {
    V::apart(
        #[inline(always)]
        || {
            let mut out: Poly<C> = mul::<V, _, _, _>(x, y);
            out.iter_mut().flatten().for_each(|c| *c *= -2);
            more::<V, _, _>(&mut out, x, 1);
            more::<V, _, _>(&mut out, y, 1);
            out
        },
    )
}

/// `s x` for a number `s` that is a polynomial too.
#[inline(always)]
fn scaled<V: Eight, const A: usize, const C: usize>(s: [i32; 2], x: &Poly<A>) -> Poly<C> {
    const { assert!(C == A + 1) };
    V::apart(
        #[inline(always)]
        || {
            let mut out = [[0i32; 64]; C];
            for i in 0..A {
                for u in 0..64 {
                    out[i][u] += s[0] * x[i][u];
                    out[i + 1][u] += s[1] * x[i][u];
                }
            }
            out
        },
    )
}

/// `out[u] = a[u - by]`, around the word.
#[inline(never)]
fn turned<const A: usize>(a: &Poly<A>, by: usize) -> Poly<A> {
    let mut out = [[0i32; 64]; A];
    for (o, a) in out.iter_mut().zip(a) {
        o[by..].copy_from_slice(&a[..64 - by]);
        o[..by].copy_from_slice(&a[64 - by..]);
    }
    out
}

/// Chi of the state after theta whose 25 words are `words`, lane by lane: of degree three.
#[inline(always)]
fn chi<V: Eight>(words: &[Poly<2>], state: &mut [Poly<2>; 25], out: &mut [Poly<4>; 25]) {
    for (l, lane) in state.iter_mut().enumerate() {
        *lane = turned(&words[PI_SRC[l]], RHO[PI_SRC[l]] as usize);
    }
    for l in 0..25 {
        let (l1, l2) = ((l + 1) % 5 + 5 * (l / 5), (l + 2) % 5 + 5 * (l / 5));
        // `N = B2 - B1 B2`, and `B0 + N - 2 B0 N`.
        let mut n: Poly<3> = mul::<V, _, _, _>(&state[l1], &state[l2]);
        negate::<V, _>(&mut n);
        more::<V, _, _>(&mut n, &state[l2], 1);
        out[l] = xor::<V, _, _, _>(&state[l], &n);
    }
}

/// The sums of a group of equations that one number multiplies: of each coefficient, the cells' by their weights.
type Sums = [Summed; MOST];

#[inline(always)]
fn sum<V: Eight, const A: usize>(sums: &mut Sums, p: &Poly<A>, by: &ByCell, word: usize) {
    const { assert!(A <= MOST) };
    V::apart(
        #[inline(always)]
        || {
            for (s, c) in sums.iter_mut().zip(p) {
                s.add(c, by, word);
            }
        },
    )
}

fn element(x: i32) -> E {
    E::base(x.rem_euclid(P as i32) as u32)
}

/// The four rows of a pair's cells and those one and two rows up, as the pairs go up the table: of each of the four, three rows.
struct Near {
    rows: [(usize, Box<Digits>); 12],
}

impl Near {
    fn row(&mut self, table: &[u8], row: usize, of: usize) -> usize {
        let at = row % 3 + 3 * of;
        let (has, digits) = &mut self.rows[at];
        if *has != row {
            *has = row;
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

/// What a thread works on.
struct Kept {
    near: Near,
    own: [Poly<2>; 28],
    up1: [Poly<2>; 26],
    up2: [Poly<2>; 25],
    state: [Poly<2>; 25],
    chi1: [Poly<4>; 25],
    chi2: [Poly<4>; 25],
}

/// The pairs from `from` up to `to` of the second round, as `super::pairs` has those of a round: `x` is the first round's challenge.
fn pairs(table: &[u8], r: &Round, x: E, by: &ByCell, from: usize, to: usize, k: &mut Kept) -> [E; 6] {
    #[inline(always)]
    fn go<V: Eight>(table: &[u8], r: &Round, x: E, by: &ByCell, from: usize, to: usize, k: &mut Kept) -> [E; 6] {
        let (q, h) = (r.half, 2 * r.half);
        let powers: [E; MOST] = std::array::from_fn(|j| (0..j).fold(E::ONE, |p, _| p * x));
        let mut total = [E::ZERO; 6];
        let Kept { near, own, up1, up2, state, chi1, chi2 } = k;
        let kind = |row: usize| KINDS.iter().any(|u| table[(row << ROW) + 31 + 32 * u] != 0);
        for t in (from..to).filter(|t| kind(*t) || kind(*t + q) || kind(*t + h) || kind(*t + q + h)) {
            // Of the row itself and the rows one and two up: the lower row's two digits' rows, then the upper's. A row above the first
            // is the first.
            let at: [[usize; 4]; 3] = std::array::from_fn(|up| {
                let four = [t.saturating_sub(up), t + h - up, t + q - up, t + q + h - up];
                std::array::from_fn(|of| near.row(table, four[of], of))
            });
            let rows: [[&Digits; 4]; 3] = at.map(|p| p.map(|i| &*near.rows[i].1));
            for y in 0..6i32 {
                let cell = |[l0, h0, l1, h1]: [i32; 4]| {
                    let (lo, hi) = (l0 + y * (l1 - l0), h0 + y * (h1 - h0));
                    [lo, hi - lo]
                };
                let line = |rows: [&Digits; 4], b: usize, out: &mut Poly<2>| {
                    for u in 0..64 {
                        let [a, b] = cell(rows.map(|r| r[b][u] as i32));
                        out[0][u] = a;
                        out[1][u] = b;
                    }
                };
                let flag = |c: usize| cell(rows[0].map(|r| r[31][c] as i32));
                let s = KINDS.map(flag);
                let [first_round, first_state, absorb, start, later, later_state, out] = s.map(|s| s != [0; 2]);
                (0..28).for_each(|b| line(rows[0], b, &mut own[b]));
                (0..26).for_each(|b| line(rows[1], b, &mut up1[b]));
                if first_state || absorb || later_state {
                    (0..25).for_each(|b| line(rows[2], b, &mut up2[b]));
                }
                if later || out {
                    chi::<V>(&up1[..25], state, chi1);
                }
                if later_state {
                    chi::<V>(&up2[..25], state, chi2);
                }
                // The equations by the number that multiplies them: the first round's columns; both rounds' offsets; a later round's
                // columns and lane 0; the first state after theta; a state after another call; a chain's first; a later state after
                // theta; the last state. Then the bits: both rounds' parities, and both kinds of first state.
                let mut sums = [[Summed::NONE; MOST]; 10];
                let both = [s[0][0] + s[4][0], s[0][1] + s[4][1]];
                let firsts = [s[2][0] + s[3][0], s[2][1] + s[3][1]];
                let by_kind = [s[0], both, s[4], s[1], s[2], s[3], s[5], s[6], both, firsts];
                if first_round || later {
                    for c in 0..5 {
                        let after = turned(&own[(c + 1) % 5], 1);
                        let mut g: Poly<3> = xor::<V, _, _, _>(&own[(c + 4) % 5], &after);
                        negate::<V, _>(&mut g);
                        more::<V, _, _>(&mut g, &own[5 + c], 1);
                        sum::<V, _>(&mut sums[1], &g, by, 5 + c);
                        let mut bit: Poly<3> = mul::<V, _, _, _>(&own[c], &own[c]);
                        more::<V, _, _>(&mut bit, &own[c], -1);
                        sum::<V, _>(&mut sums[8], &bit, by, c);
                    }
                }
                for c in 0..5 {
                    // A parity and twice its carry.
                    let mut two = own[c];
                    more::<V, _, _>(&mut two, &own[10 + c], 2);
                    if first_round {
                        let mut g = two;
                        (c..25).step_by(5).for_each(|l| more::<V, _, _>(&mut g, &up1[l], -1));
                        sum::<V, _>(&mut sums[0], &g, by, c);
                    }
                    if later {
                        let mut g: Poly<4> = wider::<V, _, _>(&two);
                        for l in (c..25).step_by(5) {
                            if l == 0 { more::<V, _, _>(&mut g, &own[25], -1) } else { more::<V, _, _>(&mut g, &chi1[l], -1) }
                        }
                        sum::<V, _>(&mut sums[2], &g, by, c);
                    }
                }
                if later || out {
                    // Lane 0 of a round's input, and of the last state: chi with the constant in it.
                    let mut g: Poly<5> = xor::<V, _, _, _>(&chi1[0], &own[27]);
                    negate::<V, _>(&mut g);
                    if later {
                        let mut g = g;
                        more::<V, _, _>(&mut g, &own[25], 1);
                        sum::<V, _>(&mut sums[2], &g, by, 25);
                    }
                    if out {
                        more::<V, _, _>(&mut g, &own[0], 1);
                        sum::<V, _>(&mut sums[7], &g, by, 0);
                        for b in 1..25 {
                            let mut g: Poly<4> = wider::<V, _, _>(&own[b]);
                            more::<V, _, _>(&mut g, &chi1[b], -1);
                            sum::<V, _>(&mut sums[7], &g, by, b);
                        }
                    }
                }
                if first_state {
                    for b in 0..25 {
                        let mut g: Poly<3> = xor::<V, _, _, _>(&up2[b], &up1[5 + b % 5]);
                        negate::<V, _>(&mut g);
                        more::<V, _, _>(&mut g, &own[b], 1);
                        sum::<V, _>(&mut sums[3], &g, by, b);
                    }
                }
                if later_state {
                    let mut g: Poly<3> = xor::<V, _, _, _>(&up1[25], &up1[5]);
                    negate::<V, _>(&mut g);
                    more::<V, _, _>(&mut g, &own[0], 1);
                    sum::<V, _>(&mut sums[6], &g, by, 0);
                    for b in 1..25 {
                        let mut g: Poly<5> = xor::<V, _, _, _>(&chi2[b], &up1[5 + b % 5]);
                        negate::<V, _>(&mut g);
                        more::<V, _, _>(&mut g, &own[b], 1);
                        sum::<V, _>(&mut sums[6], &g, by, b);
                    }
                }
                if absorb || start {
                    let fin = flag(FIN);
                    // The domain byte's places of the constant word.
                    let mut byte = own[27];
                    byte.iter_mut().for_each(|c| c[8..].fill(0));
                    for b in 0..25 {
                        if b < RATE {
                            let (taken, ends) = (flag(TAKEN + b), flag(PAD + b));
                            let mut pad: Poly<3> = scaled::<V, _, _>(ends, &byte);
                            if b == RATE - 1 {
                                pad[0][63] += fin[0];
                                pad[1][63] += fin[1];
                            }
                            if absorb {
                                let mut block: Poly<3> = scaled::<V, _, _>(taken, &up1[b]);
                                more::<V, _, _>(&mut block, &pad, 1);
                                let mut g: Poly<4> = xor::<V, _, _, _>(&up2[b], &block);
                                negate::<V, _>(&mut g);
                                more::<V, _, _>(&mut g, &own[b], 1);
                                sum::<V, _>(&mut sums[4], &g, by, b);
                            }
                            if start {
                                // `(1 - taken) (own - pad)`
                                let mut d: Poly<3> = wider::<V, _, _>(&own[b]);
                                more::<V, _, _>(&mut d, &pad, -1);
                                let mut g: Poly<4> = scaled::<V, _, _>(taken, &d);
                                negate::<V, _>(&mut g);
                                more::<V, _, _>(&mut g, &d, 1);
                                sum::<V, _>(&mut sums[5], &g, by, b);
                            }
                        } else {
                            if absorb {
                                let mut g = own[b];
                                more::<V, _, _>(&mut g, &up2[b], -1);
                                sum::<V, _>(&mut sums[4], &g, by, b);
                            }
                            if start {
                                sum::<V, _>(&mut sums[5], &own[b], by, b);
                            }
                        }
                        let mut bit: Poly<3> = mul::<V, _, _, _>(&own[b], &own[b]);
                        more::<V, _, _>(&mut bit, &own[b], -1);
                        sum::<V, _>(&mut sums[9], &bit, by, b);
                    }
                }
                // Each group at the challenge, by its number there.
                let at_x = |sums: &Sums, s: [i32; 2]| {
                    let value: E = sums.iter().zip(powers).map(|(c, p)| c.value() * p).sum();
                    (element(s[0]) + element(s[1]) * x) * value
                };
                let first: E = (0..8).filter(|g| by_kind[*g] != [0; 2]).map(|g| at_x(&sums[g], by_kind[g])).sum();
                let second: E = (8..10).filter(|g| by_kind[*g] != [0; 2]).map(|g| at_x(&sums[g], by_kind[g])).sum();
                total[y as usize] = total[y as usize] + r.eqr[t] * (first + r.lam * second);
            }
        }
        total
    }
    widest!(go::<_>(table, r, x, by, from, to, k))
}

/// The second round on a table of digits: the values at 0 to 5 of its polynomial, less `eq` of the round's variable.
pub(super) fn round(table: &[u8], r: &Round, x: E) -> [E; 6] {
    const SOME: usize = 1 << 6;
    let by = ByCell::new(r);
    let kept = || {
        let (line, cube) = ([[0; 64]; 2], [[0; 64]; 4]);
        let near = Near { rows: std::array::from_fn(|_| (usize::MAX, Box::new([[0; 64]; 32]))) };
        Box::new(Kept { near, own: [line; 28], up1: [line; 26], up2: [line; 25], state: [line; 25], chi1: [cube; 25], chi2: [cube; 25] })
    };
    (0..r.half.div_ceil(SOME))
        .into_par_iter()
        .map_init(kept, |k, part| pairs(table, r, x, &by, part * SOME, ((part + 1) * SOME).min(r.half), k))
        .reduce(|| [E::ZERO; 6], |a, b| std::array::from_fn(|i| a[i] + b[i]))
}

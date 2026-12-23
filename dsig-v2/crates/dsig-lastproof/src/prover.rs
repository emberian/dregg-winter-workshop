// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a proof is made with: a plan, the transcript, committed codes, the cells' check and the opening, as `SolanaLift.LastProof.Verifier`
//! checks them. [`crate::wired`] puts the proof together.
//!
//! What takes the time is the size of the first two codes: `2^(n + 4)` words for the table and `6 * 2^(n - 6 + 6)` for the table after
//! the first folds. Everything else is arranged so that no pass is made over `2^n` elements of `E`: a cell is a digit below five, so a
//! sum over the cells is a sum of small multiples, kept unreduced, and the first three rounds of the cells' check sort the pairs, fours
//! and eights of digits into classes that share one polynomial.

use crate::circuit::{BASE, ROW};
use crate::field::{Coset, E, Fixed, P, Sum6, Transform, inverse, mul, pow, reversed, root, rows_of, sub, wide};
use rayon::prelude::*;
use sha2::{Digest, Sha256};

#[derive(Clone, Debug)]
pub struct Round {
    pub k: usize,
    pub d: usize,
    pub t: usize,
    pub cap: usize,
    /// The levels below the commitment that the rows read climb together.
    pub m: usize,
}

/// A plan's file, as `solana-lift-last-proof` writes it.
#[derive(Clone, Debug)]
pub struct Plan {
    pub k: usize,
    pub fin: usize,
    pub grind: usize,
    pub rounds: Vec<Round>,
    /// The depth of the commitment to the circuit's words, and the levels below it that the rows climb together.
    pub fixed: (usize, usize),
    pub bytes: usize,
    /// The transcript starts from the digest of this and the circuit's commitment.
    pub description: String,
}

impl Plan {
    pub fn read(text: &str) -> Option<Plan> {
        let mut lines = text.lines();
        let description = lines.next()?.to_string();
        let words: Vec<&str> = description.split_whitespace().collect();
        let num = |i: usize| words.get(i).and_then(|w| w.parse::<usize>().ok());
        let mut rounds = vec![];
        let fixed = words.get(7).filter(|w| **w == "fixed").and_then(|_| Some((num(8)?, num(9)?)))?;
        for r in words.get(10..)?.chunks(6) {
            let [_, k, d, t, cap, m] = r else { return None };
            rounds.push(Round { k: k.parse().ok()?, d: d.parse().ok()?, t: t.parse().ok()?, cap: cap.parse().ok()?, m: m.parse().ok()? });
        }
        let bytes = lines.next()?.strip_prefix("bytes ")?.parse().ok()?;
        let (k, fin, grind) = (num(2)?, num(4)?, num(6)?);
        Some(Plan { k, fin, grind, rounds, fixed, bytes, description })
    }
    /// The levels a row climbs alone, in the prover's tree of round `i` and, in the first round, in the circuit's.
    fn own(&self, i: usize) -> (usize, usize) {
        let r = &self.rounds[i];
        (r.d - r.cap - r.m, if i == 0 { r.d - self.fixed.0 - self.fixed.1 } else { 0 })
    }
    /// The bytes of a row read in round `i`, and of the siblings it climbs alone by.
    pub fn row(&self, i: usize) -> (usize, usize) {
        let (own, fixed) = self.own(i);
        ((if i == 0 { 4 } else { 24 }) << self.rounds[i].k, 32 * (own + fixed))
    }
    /// Pairs of bits of an address.
    pub fn nch(&self) -> usize {
        (self.k + 6) / 2
    }
    /// The bytes before the opening, by part: the commitment and the table's value at a random point; the cells' check; the rows'; the reads';
    /// the wires'.
    pub fn parts(&self) -> Vec<usize> {
        let (n, k, nch) = (ROW + self.k, self.k, self.nch());
        let checks = [6 * n + 1, 3 * k + 19, 2 * (k + 5) + 7, (nch + 1) * k + 4 * nch];
        [vec![(32 << self.rounds[0].cap) + 24], checks.map(|c| 24 * c).to_vec()].concat()
    }
    /// Where the rows read in round `i` begin in the proof, at the numbers of their draws: `SolanaLift.LastProof.Plan.roundAt i` and
    /// what the round sends before its rows.
    pub fn rows_at(&self, i: usize) -> usize {
        let mut at = self.parts().iter().sum();
        for (j, r) in self.rounds.iter().enumerate().take(i + 1) {
            at += 2 * 24 * r.k + self.rounds.get(j + 1).map_or(24 << self.fin, |s| (32 << s.cap) + 24) + 8;
            if j < i {
                let (row, path) = self.row(j);
                at += r.t * (1 + row + path);
            }
        }
        at
    }
}

/// The transcript's digest and the proof so far.
pub(crate) struct Wire {
    pub(crate) state: [u8; 32],
    pub(crate) out: Vec<u8>,
}

impl Wire {
    pub(crate) fn take(&mut self, bytes: &[u8]) {
        self.state = Sha256::new().chain_update(self.state).chain_update(bytes).finalize().into();
    }
    fn next(&mut self) {
        self.state = Sha256::digest(self.state).into();
    }
    pub(crate) fn challenge(&self) -> E {
        let mut s = [0u8; 40];
        s[..32].copy_from_slice(&self.state);
        E(std::array::from_fn(|i| ((u64::from_le_bytes(s[5 * i..5 * i + 8].try_into().unwrap()) & 0xff_ffff_ffff) % P as u64) as u32))
    }
    pub(crate) fn draw(&mut self) -> E {
        self.next();
        self.challenge()
    }
    pub(crate) fn send(&mut self, bytes: &[u8]) {
        self.take(bytes);
        self.out.extend(bytes);
    }
    pub(crate) fn send_elements(&mut self, es: &[E]) {
        self.send(&es.iter().flat_map(|e| e.bytes()).collect::<Vec<u8>>());
    }
}

/// `eq(point, ·)`, the first coordinate on the lowest bit.
pub(crate) fn eq_table(point: &[E]) -> Vec<E> {
    let mut t = vec![E::ONE];
    for r in point {
        let high: Vec<E> = t.par_iter().with_min_len(1 << 10).map(|v| *v * *r).collect();
        t.par_iter_mut().with_min_len(1 << 10).zip(&high).for_each(|(v, h)| *v = *v - *h);
        t.extend(high);
    }
    t
}

/// `eq` of the powers `y, y^2, y^4, …` of a word, over `vars` variables.
fn eq_powers(y: u32, vars: usize) -> Vec<u32> {
    let mut t = vec![1u32];
    let mut y = y;
    for _ in 0..vars {
        let high: Vec<u32> = t.iter().map(|v| mul(*v, y)).collect();
        t.iter_mut().zip(&high).for_each(|(v, h)| *v = sub(*v, *h));
        t.extend(high);
        y = mul(y, y);
    }
    t
}

pub(crate) fn powers(z: E, n: usize) -> Vec<E> {
    std::iter::successors(Some(z), |x| Some(*x * *x)).take(n).collect()
}

pub(crate) fn fold(t: &mut Vec<E>, r: E) {
    *t = t.par_chunks_exact(2).with_min_len(1 << 10).map(|p| p[0] + (p[1] - p[0]) * r).collect();
}

fn mle(t: &[E], point: &[E]) -> E {
    let mut t = t.to_vec();
    point.iter().for_each(|r| fold(&mut t, *r));
    t[0]
}

/// `a[i + half] -= a[i]` for each `i` whose bit `half` is clear, for the bits from `half` up to `len`.
#[inline(always)]
fn differences(a: &mut [u32], mut half: usize, len: usize) {
    while half < len {
        for b in a.chunks_exact_mut(2 * half) {
            let (lo, hi) = b.split_at_mut(half);
            for (h, l) in hi.iter_mut().zip(lo.iter()) {
                let d = h.wrapping_sub(*l);
                *h = d.min(d.wrapping_add(P));
            }
        }
        half *= 2;
    }
}

/// Values on the cube to the coefficients of its monomials: the low bits block by block, then the high ones.
fn coefficients(a: &mut [u32]) {
    wide(
        #[inline(always)]
        || {
            let block = a.len().min(1 << 16);
            a.chunks_exact_mut(block).for_each(|b| differences(b, 1, block));
            differences(a, block, a.len());
        },
    )
}

fn bytes_of(row: &[u32]) -> &[u8] {
    const { assert!(cfg!(target_endian = "little")) };
    // Words are their little-endian bytes.
    unsafe { std::slice::from_raw_parts(row.as_ptr().cast(), 4 * row.len()) }
}

/// Words of a table's code, committed row by row.
pub struct Committed {
    /// The code's point `j + cosets t` is the `t`-th of coset `j`. Symbol `w` of its row lies at `(j words + w) dim + t'`, for `t'` the
    /// `log` bits of `t` reversed: word by word, as the transforms give them.
    rows: Vec<u32>,
    /// Which words of the code they are, in the order a leaf has their symbols.
    which: Vec<usize>,
    log: usize,
    cosets: usize,
    /// The nodes of each depth, the leaves' digests first, each depth in the order `place` gives.
    tree: Vec<Vec<[u8; 32]>>,
    /// Seconds spent on the words' coefficients, the transforms, the rows with their digests, and the tree above them.
    spent: [f64; 4],
}

impl Committed {
    /// `table` has `coords` words an entry. Word `c + coords b` is the code word of coordinate `c` of the entries whose first `r.k`
    /// variables are `b`; a row has one symbol of each.
    pub(crate) fn new(table: impl Fn(usize, usize) -> u32 + Sync, vars: usize, coords: usize, r: &Round) -> Committed {
        Committed::of((0..coords << r.k).collect(), |w, j| table(w / coords + (j << r.k), w % coords), vars - r.k, r.d, r.cap)
    }
    /// The words `which` of a code of dimension `2^log` on `2^d` points, entry `j` of word `w` being `entry(w, j)`; the commitment is the
    /// tree's nodes at depth `cap`.
    pub(crate) fn of(which: Vec<usize>, entry: impl Fn(usize, usize) -> u32 + Sync, log: usize, d: usize, cap: usize) -> Committed {
        let (dim, words, cosets) = (1usize << log, which.len(), 1usize << (d - log));
        let mut spent = [0f64; 4];
        let mut clock = std::time::Instant::now();
        let mut lap = |part: usize| {
            spent[part] += clock.elapsed().as_secs_f64();
            clock = std::time::Instant::now();
        };
        // Eight words at a time, whose entries lie together.
        let mut coef = vec![vec![0u32; dim]; words];
        coef.par_chunks_mut(8).zip(which.par_chunks(8)).for_each(|(group, which)| {
            for j in 0..dim {
                for (a, w) in group.iter_mut().zip(which) {
                    a[j] = entry(*w, j);
                }
            }
            group.iter_mut().for_each(|a| coefficients(a));
        });
        let transform = Transform::new(log);
        let mut rows = vec![0u32; words << d];
        let mut leaves = vec![[0u8; 32]; 1 << d];
        lap(0);
        // The code's points are the cosets of the roots of order `dim`: the values on each are one transform of that size.
        const SPAN: usize = 64;
        for (j, (rows, leaves)) in rows.chunks_exact_mut(dim * words).zip(leaves.chunks_exact_mut(dim)).enumerate() {
            let coset = Coset::new(pow(root(d), j as u64), log);
            rows.par_chunks_exact_mut(dim).zip(&coef).for_each(|(v, c)| transform.run(c, &coset, v));
            lap(1);
            let rows = &*rows;
            leaves.par_chunks_mut(SPAN).enumerate().for_each_init(
                || vec![0u32; SPAN * words],
                |block, (s, leaves)| {
                    rows_of(rows, dim, s * SPAN, leaves.len(), block);
                    for (row, leaf) in block.chunks_exact(words).zip(leaves) {
                        *leaf = Sha256::digest(bytes_of(row)).into();
                    }
                },
            );
            lap(2);
        }
        // Two nodes under one differ in the coset's lowest bit while cosets are left, and then in the highest bit of their place.
        let mut tree = vec![leaves];
        while tree.last().unwrap().len() > 1 << cap {
            let below = tree.last().unwrap();
            let group = if below.len() > dim { 2 * dim } else { below.len() };
            let up = below
                .par_chunks_exact(group)
                .flat_map(|g| {
                    let (x, y) = g.split_at(group / 2);
                    x.par_iter().zip(y).with_min_len(1 << 8).map(|(x, y)| Sha256::new().chain_update(x).chain_update(y).finalize().into())
                })
                .collect();
            tree.push(up);
        }
        lap(3);
        Committed { rows, which, log, cosets, tree, spent }
    }
    /// Where node `i` of depth `l` from the leaves lies in `tree[l]`.
    fn place(&self, l: usize, i: usize) -> usize {
        let e = self.cosets.trailing_zeros() as usize;
        if l <= e {
            let c = self.cosets >> l;
            (i % c << self.log) + reversed(i / c, self.log)
        } else {
            reversed(i, self.log - (l - e))
        }
    }
    pub fn root(&self) -> Vec<u8> {
        let top = self.tree.len() - 1;
        (0..self.tree[top].len()).flat_map(|i| self.tree[top][self.place(top, i)]).collect()
    }
    /// The symbols of row `i`, each to its word's place in `row`.
    fn row(&self, i: usize, row: &mut [u32]) {
        let (dim, at) = (1usize << self.log, self.place(0, i));
        for (s, w) in self.which.iter().enumerate() {
            row[*w] = self.rows[((at >> self.log) * self.which.len() + s) * dim + at % dim];
        }
    }
    /// The siblings of the first `own` levels of the path of row `i`.
    fn path(&self, i: usize, own: usize, out: &mut Vec<u8>) {
        for (l, level) in self.tree[..own].iter().enumerate() {
            out.extend(level[self.place(l, (i >> l) ^ 1)]);
        }
    }
    /// The siblings read when the nodes `own` levels above the rows at `places` climb together to the commitment:
    /// `Dsig.LastProof.Multiproof.readAll`. A node at an even place followed by the node at the next place needs none.
    fn together(&self, places: &[usize], own: usize, pool: &mut Vec<u8>) {
        let mut nodes: Vec<usize> = places.iter().map(|i| i >> own).collect();
        for (l, level) in self.tree.iter().enumerate().take(self.tree.len() - 1).skip(own) {
            let mut above = vec![];
            let mut rest = &nodes[..];
            while let [i, after @ ..] = rest {
                rest = after;
                if i % 2 == 0 && rest.first() == Some(&(i + 1)) {
                    rest = &rest[1..];
                } else {
                    pool.extend(level[self.place(l, i ^ 1)]);
                }
                above.push(i / 2);
            }
            nodes = above;
        }
    }
}

/// The coefficients of `Π_c (u0 - c + X (u1 - u0))` over the digits `c`: what a cell's check is of on the line from `u0` to `u1`.
fn on_line(u0: E, u1: E) -> [E; 6] {
    let d = u1 - u0;
    let mut p = [E::ZERO; 6];
    p[0] = E::ONE;
    for c in 0..BASE as usize {
        let a = u0 - E::base(c as u32);
        for i in (0..=c + 1).rev() {
            let low = if i <= c { p[i] * a } else { E::ZERO };
            p[i] = if i > 0 { low + p[i - 1] * d } else { low };
        }
    }
    p
}

/// `t (t - 1) (t - 2) (t - 3) (t - 4)`.
#[inline(always)]
fn check(t: E) -> E {
    let y = t - E::base(2);
    let y2 = y * y;
    (y2 - E::ONE) * (y2 - E::base(4)) * y
}

/// The coefficients of the polynomial of degree five with the values `v` at `0, …, 5`.
fn interpolate(v: &[E; 6]) -> [E; 6] {
    let mut out = [E::ZERO; 6];
    for (j, vj) in v.iter().enumerate() {
        // `Π_{m ≠ j} (X - m) / (j - m)`
        let mut l = [0u32; 6];
        l[0] = 1;
        let mut den = 1;
        for m in (0..6).filter(|m| *m != j) {
            for i in (0..6).rev() {
                l[i] = sub(if i > 0 { l[i - 1] } else { 0 }, mul(l[i], m as u32));
            }
            den = mul(den, sub(j as u32, m as u32));
        }
        let inv = inverse(den);
        for i in 0..6 {
            out[i] = out[i] + vj.scale(mul(l[i], inv));
        }
    }
    out
}

/// For each class of `2^g` consecutive digits, read as a number in base five, the sum of `eq(point, ·)` over the places it stands in.
fn by_class(table: &[u8], g: usize, point: &[E]) -> Vec<E> {
    let classes = (BASE as usize).pow(1 << g);
    let class = |cells: &[u8]| cells.iter().rev().fold(0usize, |c, d| c * BASE as usize + *d as usize);
    let l = point.len().min(14);
    let (lo, hi) = (eq_table(&point[..l]), eq_table(&point[l..]));
    if classes <= 625 {
        // Few classes: the sums of the low part's weights a class takes in a block, then the block's weight.
        table
            .par_chunks_exact(1 << (g + l))
            .zip(&hi)
            .fold(
                || vec![E::ZERO; classes],
                |mut acc, (block, h)| {
                    let mut sums = vec![Sum6::default(); classes];
                    block.chunks_exact(1 << g).zip(&lo).for_each(|(cells, e)| sums[class(cells)].add(e, 1));
                    acc.iter_mut().zip(&sums).for_each(|(a, s)| *a = *a + s.value() * *h);
                    acc
                },
            )
            .reduce(|| vec![E::ZERO; classes], |mut a, b| {
                a.iter_mut().zip(&b).for_each(|(a, b)| *a = *a + *b);
                a
            })
    } else {
        // Many classes: each place's weight, summed by class in as many parts as there are threads.
        let part = (hi.len().div_ceil(rayon::current_num_threads())).max(1);
        let sums = table
            .par_chunks(part << (g + l))
            .zip(hi.par_chunks(part))
            .map(|(blocks, hs)| {
                let mut sums = vec![Sum6::default(); classes];
                for (block, h) in blocks.chunks_exact(1 << (g + l)).zip(hs) {
                    block.chunks_exact(1 << g).zip(&lo).for_each(|(cells, e)| sums[class(cells)].add(&(*e * *h), 1));
                }
                sums
            })
            .reduce(|| vec![Sum6::default(); classes], |mut a, b| {
                a.iter_mut().zip(&b).for_each(|(a, b)| a.join(b));
                a
            });
        sums.par_iter().map(|s| s.value()).collect()
    }
}

/// The cells' check: `Σ_x eq(tau, x) Z(T(x)) = 0`. Returns its point and the table's value there. The first `sorted` rounds are made by
/// classes, which a table of digits allows; a table with a cell that is no digit is given `sorted = 0`.
pub(crate) fn cells(table: &[u8], tau: &[E], sorted: usize, wire: &mut Wire) -> (Vec<E>, E) {
    let n = tau.len();
    let mut z: Vec<E> = vec![];
    // `eq` of the coordinates bound so far.
    let mut bound = E::ONE;
    // The round's polynomial is `eq(tau_j, X)` times `q`, of degree five; sent without its coefficient of `X`.
    let mut round = |q: [E; 6], j: usize, z: &mut Vec<E>, wire: &mut Wire| {
        let (l0, l1) = (bound * (E::ONE - tau[j]), bound * (tau[j] + tau[j] - E::ONE));
        let s: [E; 7] = std::array::from_fn(|i| (if i < 6 { l0 * q[i] } else { E::ZERO }) + (if i > 0 { l1 * q[i - 1] } else { E::ZERO }));
        wire.send_elements(&[s[0], s[2], s[3], s[4], s[5], s[6]]);
        let r = wire.challenge();
        bound = bound * (E::ONE - tau[j] - r + (tau[j] * r).scale(2));
        z.push(r);
    };
    // The first rounds by classes. `values[c]`: what a group of digits of class `c` has become under the challenges so far.
    let mut values: Vec<E> = (0..if sorted == 0 { 256 } else { BASE }).map(E::base).collect();
    for j in 0..sorted {
        let weights = by_class(table, j + 1, &tau[j + 1..]);
        let side = values.len();
        let q = weights
            .par_iter()
            .enumerate()
            .filter(|(_, w)| **w != E::ZERO)
            .map(|(c, w)| on_line(values[c % side], values[c / side]).map(|x| x * *w))
            .reduce(|| [E::ZERO; 6], |a, b| std::array::from_fn(|i| a[i] + b[i]));
        round(q, j, &mut z, wire);
        let r = z[j];
        values = (0..side * side).into_par_iter().map(|c| values[c % side] + (values[c / side] - values[c % side]) * r).collect();
    }
    let class = |cells: &[u8]| cells.iter().rev().fold(0usize, |c, d| c * BASE as usize + *d as usize);
    let mut t: Vec<E> = table.par_chunks_exact(1 << sorted).map(|cells| values[class(cells)]).collect();
    drop(values);
    // The rest on the table itself. `e` is `eq` of the coordinates after the round's.
    let mut e = eq_table(&tau[sorted + 1..]);
    for j in sorted..n {
        let v = t
            .par_chunks_exact(2)
            .zip(&e)
            .with_min_len(1 << 8)
            .fold(
                || [E::ZERO; 6],
                |mut acc, (p, e)| {
                    // Cells no equation reads are zero in an honest table, and so are their folds.
                    if p[0] == E::ZERO && p[1] == E::ZERO {
                        return acc;
                    }
                    let d = p[1] - p[0];
                    let mut x = p[0];
                    for a in acc.iter_mut() {
                        *a = *a + check(x) * *e;
                        x = x + d;
                    }
                    acc
                },
            )
            .reduce(|| [E::ZERO; 6], |a, b| std::array::from_fn(|i| a[i] + b[i]));
        round(interpolate(&v), j, &mut z, wire);
        fold(&mut t, z[j]);
        e = e.par_chunks(2).with_min_len(1 << 10).map(|p| p.iter().copied().sum()).collect();
    }
    wire.send_elements(&[t[0]]);
    (z, t[0])
}

pub(crate) struct Clock<'a> {
    pub(crate) told: &'a mut dyn FnMut(&str, f64),
    pub(crate) last: std::time::Instant,
}

impl Clock<'_> {
    pub(crate) fn part(&mut self, name: &str) {
        (self.told)(name, self.last.elapsed().as_secs_f64());
        self.last = std::time::Instant::now();
    }
    pub(crate) fn within(&mut self, c: &Committed) {
        for (part, s) in [" words to coefficients", " transforms", " rows and their digests", " tree"].iter().zip(c.spent) {
            (self.told)(part, s);
        }
    }
}

/// A round of the sum-check of `Σ_x f(x) w(x)`: its polynomial's coefficients of `1` and `X^2`.
pub(crate) fn round2(f: &[E], w: &[E]) -> [E; 2] {
    (0..f.len() / 2)
        .into_par_iter()
        .with_min_len(1 << 10)
        .map(|i| [f[2 * i] * w[2 * i], (f[2 * i + 1] - f[2 * i]) * (w[2 * i + 1] - w[2 * i])])
        .reduce(|| [E::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
}

/// The order the rows of a round are sent in, from the drawn `(place, number of the draw)`.
pub(crate) type Order<'a> = &'a dyn Fn(&mut Vec<(usize, usize)>);

/// The opening of one linear function of the table, and the end of the proof. `trees`: the prover's words of the table's code, and
/// the circuit's. The function is a sum of `terms`: each is the table summed against a function of its later variables, and the
/// function of its first variables that goes with it, over the first `rounds[0].k` variables or a few more. `weight` makes the function over
/// the rest from the second halves with those variables bound.
#[allow(clippy::too_many_arguments)]
pub(crate) fn opening(
    plan: &Plan,
    table: &[u8],
    (mut tree, fixed): (Committed, &Committed),
    mut terms: Vec<[Vec<E>; 2]>,
    weights: impl Fn(&[Vec<E>]) -> Vec<E>,
    mut wire: Wire,
    clock: &mut Clock,
    order: Order,
) -> Vec<u8> {
    let (n, k0) = (ROW + plan.k, plan.rounds[0].k);
    let (mut f, mut weight): (Vec<E>, Vec<E>) = (vec![], vec![]);
    let mut vars = n;
    // The siblings the rows of a round read together, which end the proof.
    let mut pool = vec![];
    for (i, rd) in plan.rounds.iter().enumerate() {
        let mut alpha = vec![];
        for _ in 0..rd.k {
            let c = if i == 0 {
                terms.iter().map(|[a, low]| round2(a, low)).fold([E::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
            } else {
                round2(&f, &weight)
            };
            wire.send_elements(&c);
            let x = wire.challenge();
            alpha.push(x);
            if i == 0 {
                terms.iter_mut().flatten().for_each(|t| fold(t, x));
            } else {
                fold(&mut f, x);
                fold(&mut weight, x);
            }
        }
        vars -= rd.k;
        if i == 0 {
            // The table and the weight under the first challenges.
            let eq = eq_table(&alpha);
            f = table
                .par_chunks_exact(1 << k0)
                .map(|cells| {
                    let mut s = Sum6::default();
                    cells.iter().zip(&eq).for_each(|(d, e)| s.add(e, *d as u64));
                    s.value()
                })
                .collect();
            weight = weights(&terms.drain(..).map(|[_, low]| low).collect::<Vec<_>>());
            clock.part("the first folds");
        }
        let next = plan.rounds.get(i + 1).map(|s| Committed::new(|x, c| f[x].0[c], vars, 6, s));
        let mut zeta = E::ZERO;
        match &next {
            Some(c) => {
                wire.send(&c.root());
                zeta = wire.challenge();
                wire.send_elements(&[mle(&f, &powers(zeta, vars))]);
            }
            None => {
                let mut sent = f.clone();
                for c in 0..6 {
                    let mut a: Vec<u32> = f.iter().map(|e| e.0[c]).collect();
                    coefficients(&mut a);
                    sent.iter_mut().zip(a).for_each(|(e, a)| e.0[c] = a);
                }
                wire.send_elements(&sent);
            }
        }
        if i == 0 {
            next.iter().for_each(|c| clock.within(c));
            clock.part("the second code and tree");
        }
        let start = wire.state;
        let good = |x: &u64| {
            let d = Sha256::new().chain_update(start).chain_update(x.to_le_bytes()).finalize();
            u64::from_le_bytes(d[..8].try_into().unwrap()) & ((1 << plan.grind) - 1) == 0
        };
        let nonce = (0u64..).find_map(|b| (b << 18..(b + 1) << 18).into_par_iter().find_first(good)).unwrap();
        wire.send(&nonce.to_le_bytes());
        let mut drawn = vec![];
        for q in 0..rd.t {
            if q % 8 == 0 {
                wire.next();
            }
            let at = q % 8 * 4;
            drawn.push((u32::from_le_bytes(wire.state[at..at + 4].try_into().unwrap()) as usize & ((1 << rd.d) - 1), q));
        }
        // The rows in the order of their places, and of their draws where two are of one place; before them, the number of each one's draw.
        order(&mut drawn);
        assert_eq!(wire.out.len(), plan.rows_at(i));
        wire.out.extend(drawn.iter().map(|(_, q)| *q as u8));
        let read: Vec<usize> = drawn.iter().map(|(index, _)| *index).collect();
        assert_eq!(tree.tree.len() - 1, rd.d - rd.cap);
        let (own, own_fixed) = plan.own(i);
        let fixed = (i == 0).then_some(fixed);
        let mut row = vec![0u32; tree.which.len() + fixed.map_or(0, |f| f.which.len())];
        for index in &read {
            tree.row(*index, &mut row);
            fixed.iter().for_each(|f| f.row(*index, &mut row));
            wire.out.extend(bytes_of(&row));
            tree.path(*index, own, &mut wire.out);
            fixed.iter().for_each(|f| f.path(*index, own_fixed, &mut wire.out));
        }
        tree.together(&read, own, &mut pool);
        fixed.iter().for_each(|f| f.together(&read, own_fixed, &mut pool));
        if let Some(c) = next {
            let g = wire.draw();
            // γ at the random point, γ^(q + 2) at row `q`: `eq` of the powers of the row's point, which is a word.
            let at_zeta = eq_table(&powers(zeta, vars));
            let l = vars / 2;
            let mut by = g;
            let rows: Vec<(E, Vec<u32>, Vec<u32>)> = read
                .iter()
                .map(|index| {
                    by = by * g;
                    let y = pow(root(rd.d), *index as u64);
                    (by, eq_powers(y, l), eq_powers(pow(y, 1 << l), vars - l))
                })
                .collect();
            // Each coordinate of a row's weight is a fixed residue times the words of `low`: summed unreduced over the rows.
            weight.par_chunks_exact_mut(1 << l).zip(at_zeta.par_chunks_exact(1 << l)).enumerate().for_each_init(
                || vec![vec![0u64; 1 << l]; 6],
                |sums, (x, (w, e))| {
                    sums.iter_mut().for_each(|s| s.fill(0));
                    for (by, low, high) in &rows {
                        for (s, by) in sums.iter_mut().zip(by.scale(high[x]).0) {
                            let by = Fixed::new(by);
                            wide(
                                #[inline(always)]
                                || s.iter_mut().zip(low).for_each(|(s, e)| *s += by.times(*e) as u64),
                            );
                        }
                    }
                    for (i, (w, e)) in w.iter_mut().zip(e).enumerate() {
                        *w = *w + g * *e + E(std::array::from_fn(|c| (sums[c][i] % P as u64) as u32));
                    }
                },
            );
            tree = c;
        } else {
            wire.next();
        }
        if i == 0 {
            clock.part("the first rows read");
        }
    }
    for _ in 0..plan.fin {
        wire.send_elements(&round2(&f, &weight));
        let x = wire.challenge();
        fold(&mut f, x);
        fold(&mut weight, x);
    }
    clock.part("the other rounds");
    assert_eq!(wire.out.len(), plan.bytes, "the proof's length and the plan's");
    wire.out.extend(pool);
    wire.out
}

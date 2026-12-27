// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a proof is made with: a plan, the transcript, committed codes, the cells' check and the opening, as `SolanaLift.LastProof.Verifier`
//! checks them. [`crate::wired`] puts the proof together.
//!
//! What takes the time is the size of the first two codes: `2^(n + 4)` words for the table and `6 * 2^(n - 6 + 6)` for the table after
//! the first folds. Everything else is arranged so that no pass is made over `2^n` elements of `E`: a cell is a digit below five, so a
//! sum over the cells is a sum of small multiples, kept unreduced, and the first three rounds of the cells' check sort the pairs, fours
//! and eights of digits into classes that share one polynomial.

use crate::circuit::{BASE, ROW};
use crate::code::{Shared, Words};
use crate::field::{E, P, Sum6, mul, pow, reversed, root, sub, wide};
use crate::{hash, lanes};
use dsig_field::arena::{self, Buf};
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
    /// The circuit has the opening's lanes by columns, and the proof their value.
    pub lanes: bool,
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
        Some(Plan { k, fin, grind, rounds, fixed, bytes, lanes: false, description })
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
    /// The bytes before the opening, by part: the commitment and the table's value at a random point; the cells' check; the rows'; the
    /// hashing's, with the columns' value; the reads'; the wires'.
    pub fn parts(&self) -> Vec<usize> {
        let (n, k, nch) = (ROW + self.k, self.k, self.nch());
        let hashing = 6 * (k + 5) + 5 * 6 + crate::hashed::READS + self.lanes as usize;
        let checks = [6 * n + 1, 4 * k + 20, hashing, 2 * (k + 5) + 7, (nch + 1) * k + 4 * nch];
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

/// Elements of `E` one thread takes at a time.
const LANE: usize = 1 << 10;

/// `eq(point, ·)`, the first coordinate on the lowest bit.
pub(crate) fn eq_table(point: &[E]) -> Vec<E> {
    let mut t = vec![E::ZERO; 1 << point.len()];
    t[0] = E::ONE;
    for (i, r) in point.iter().enumerate() {
        let (low, high) = t[..2 << i].split_at_mut(1 << i);
        low.par_chunks_mut(LANE).zip(high.par_chunks_mut(LANE)).for_each(|(l, h)| lanes::part(l, *r, h));
    }
    t
}

/// Write `eq` of the powers `y, y^2, y^4, …`, then return the next power
/// so the high half continues where the low half stopped.
fn eq_powers(mut y: u32, table: &mut [u32]) -> u32 {
    debug_assert!(table.len().is_power_of_two());
    table[0] = 1;
    let mut half = 1;
    while half < table.len() {
        let (lo, hi) = table[..2 * half].split_at_mut(half);
        for (v, h) in lo.iter_mut().zip(hi) {
            *h = mul(*v, y);
            *v = sub(*v, *h);
        }
        y = mul(y, y);
        half *= 2;
    }
    y
}

/// Add the opening weights in the order of the rows sent, including repeated positions.
fn add_opening_weights(weight: &mut [E], at_zeta: &[E], g: E, read: &[usize], d: usize) {
    let width = 1 << (weight.len().ilog2() / 2);
    let height = weight.len() / width;
    let mut low = vec![0; width * read.len()];
    let mut high = vec![0; height * read.len()];
    let mut factors = Vec::with_capacity(read.len());
    let generator = root(d);
    let mut by = g;
    for ((&index, lo), hi) in read.iter().zip(low.chunks_exact_mut(width)).zip(high.chunks_exact_mut(height)) {
        by = by * g;
        factors.push(lanes::factor(by));
        let next = eq_powers(pow(generator, index as u64), lo);
        eq_powers(next, hi);
    }
    weight.par_chunks_exact_mut(width).zip(at_zeta.par_chunks_exact(width)).enumerate().for_each_init(
        || Vec::with_capacity(read.len()),
        |by, (x, (w, e))| {
            by.clear();
            by.extend(factors.iter().zip(high.chunks_exact(height)).map(|(f, h)| f.scale(h[x])));
            lanes::weighted(w, e, g, by, &low);
        },
    );
}

#[test]
fn opening_weights_match_unsplit_equality() {
    let g = E([2, 3, 5, 7, 11, 13]);
    let read = [0, 3, 3, 57, 255];
    for vars in [0, 1, 5, 6, 9, 12, 13] {
        let at_zeta = eq_table(&powers(E([1, 4, 1, 4, 2, 1]), vars));
        let mut got = vec![E::ONE; 1 << vars];
        add_opening_weights(&mut got, &at_zeta, g, &read, 8);
        let mut expected: Vec<_> = at_zeta.iter().map(|&e| E::ONE + g * e).collect();
        let mut by = g;
        for index in read {
            by = by * g;
            let y = E::base(pow(root(8), index as u64));
            for (dst, eq) in expected.iter_mut().zip(eq_table(&powers(y, vars))) {
                *dst = *dst + by * eq;
            }
        }
        assert_eq!(got, expected);
    }
}

pub(crate) fn powers(z: E, n: usize) -> Vec<E> {
    std::iter::successors(Some(z), |x| Some(*x * *x)).take(n).collect()
}

fn folded(t: &[E], r: E) -> Vec<E> {
    let mut out = vec![E::ZERO; t.len() / 2];
    out.par_chunks_mut(LANE).zip(t.par_chunks(2 * LANE)).for_each(|(o, t)| lanes::fold(t, r, o));
    out
}

pub(crate) fn fold(t: &mut Vec<E>, r: E) {
    *t = folded(t, r);
}

fn mle(t: &[E], point: &[E]) -> E {
    let Some((&first, rest)) = point.split_first() else { return t[0] };
    let mut values = folded(t, first);
    for &r in rest {
        fold(&mut values, r);
    }
    values[0]
}

#[test]
fn mle_matches_scalar_interpolation() {
    for vars in [0, 1, 4, 12] {
        let table: Vec<E> = (0..1 << vars).map(|i| E([i, 2, i * i, 5, 7, 11])).collect();
        let point = powers(E([3, 1, 4, 1, 5, 9]), vars);
        let mut expected = table.clone();
        for &r in &point {
            expected = expected.chunks_exact(2).map(|p| p[0] + r * (p[1] - p[0])).collect();
        }
        assert_eq!(mle(&table, &point).bytes(), expected[0].bytes());
    }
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

/// Words of a table's code, committed row by row. The rows are not kept: those read are the words at their points.
pub struct Committed {
    words: Words,
    /// Which words of the code they are, in the order a leaf has their symbols.
    which: Vec<usize>,
    log: usize,
    cosets: usize,
    /// The nodes of each depth, the leaves' digests first, each depth in the order `place` gives.
    tree: Vec<Buf<[u8; 32]>>,
    /// Levels below this one are empty. Only the queried subtrees are rebuilt, from the same code.
    skipped: usize,
    /// Seconds spent on the words' coefficients, the first half of the transforms, the second with the rows' digests, and the tree above them.
    spent: [f64; 4],
}

/// `levels` more levels of a tree, or as many as are left to depth `most`, on the last there. The nodes lie in runs of `run`, and a node is
/// over one of run `2 k` and one of run `2 k + 1`; or, where `top` is not 0, of run `k` and run `k + top`, `top` half the runs. All levels are
/// made a part of the runs at a time, in the second cache.
fn climb(tree: &mut Vec<Buf<[u8; 32]>>, levels: usize, most: usize, run: usize, top: usize) {
    const PART: usize = 1 << 9;
    let from = tree.len() - 1;
    let levels = levels.min(most - from);
    let runs = tree[from].len() / run;
    for l in 1..=levels {
        // SAFETY: every node of these levels is written below before it is read.
        tree.push(unsafe { arena::uninit((runs >> l) * run) });
    }
    let nodes: Vec<Shared<[u8; 32]>> = tree[from..].iter_mut().map(|t| Shared(t.as_mut_ptr())).collect();
    (0..run.div_ceil(PART)).into_par_iter().for_each(|part| {
        let (at, n) = (part * PART, PART.min(run - part * PART));
        for l in 0..levels {
            for k in 0..runs >> (l + 1) {
                let (x, y) = if top == 0 { (2 * k, 2 * k + 1) } else { (k, k + (top >> l)) };
                // SAFETY: this part alone has these places of each run, and the level read was written by it or lay there before.
                let of = |k: usize| unsafe { std::slice::from_raw_parts(nodes[l].at(k * run + at), n) };
                let up = unsafe { std::slice::from_raw_parts_mut(nodes[l + 1].at(k * run + at), n) };
                hash::pairs(of(x), of(y), up);
            }
        }
    });
}

impl Committed {
    /// `table` has the six coordinates of an entry. Word `c + 6 b` is the code word of coordinate `c` of the entries whose first `r.k`
    /// variables are `b`; a row has one symbol of each.
    pub(crate) fn new(table: &[E], vars: usize, r: &Round) -> Committed {
        let row = |j: usize, out: &mut [u32]| {
            for (out, e) in out.chunks_exact_mut(6).zip(&table[j << r.k..]) {
                out.copy_from_slice(&e.0);
            }
        };
        Committed::of((0..6 << r.k).collect(), row, vars - r.k, r.d, r.cap)
    }
    /// The words `which` of a code of dimension `2^log` on `2^d` points, whose entries `j` are what `row(j, ·)` writes; the commitment is
    /// the tree's nodes at depth `cap`.
    pub(crate) fn of(which: Vec<usize>, row: impl Fn(usize, &mut [u32]) + Sync, log: usize, d: usize, cap: usize) -> Committed {
        // A 2^27-point tree alone holds 8 GiB of digests. Spend more evaluations on the
        // narrow fixed code (ten words per leaf) than on the witness (54 words).
        let skip = if d < 26 { 0 } else if which.len() <= 16 { 3 } else { 1 };
        Self::with_skip(which, row, log, d, cap, skip)
    }

    fn with_skip(which: Vec<usize>, row: impl Fn(usize, &mut [u32]) + Sync, log: usize, d: usize, cap: usize, skip: usize) -> Committed {
        let (dim, cosets) = (1usize << log, 1usize << (d - log));
        let skipped = skip.min(d - cap).min(d - log);
        let clock = std::time::Instant::now();
        let words = Words::new(which.len(), log, row);
        let first = clock.elapsed().as_secs_f64();
        let mut made = [0f64; 2];
        let leaves = words.leaves(d, &mut made);
        let clock = std::time::Instant::now();
        // Two nodes under one differ in the coset's lowest bit while cosets are left, and then in the highest bit of their place.
        let mut tree = vec![leaves];
        // Drop each large level as soon as its parent layer is complete. Keep level indices
        // unchanged for place(), including when the first retained level is the cap.
        for l in 0..skipped {
            climb(&mut tree, 1, d - cap, dim, 0);
            tree[l] = Buf::empty();
        }
        climb(&mut tree, d - log - skipped, d - cap, dim, 0);
        while tree.len() <= d - cap {
            let levels = (d - cap + 1 - tree.len()).min(4);
            let (below, top) = (tree.last().unwrap().len(), 1 << (levels - 1));
            climb(&mut tree, levels, d - cap, below >> levels, top);
        }
        let spent = [first, made[0], made[1], clock.elapsed().as_secs_f64()];
        Committed { words, which, log, cosets, tree, skipped, spent }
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
    /// Open each draw together with the other leaves below its first retained ancestor.
    /// The low bits of the point index are the path bits. Rebuilding in this order keeps
    /// the transmitted siblings independent of the bit-reversed layout of stored levels.
    fn open(&self, read: &[usize], rows: &mut [Vec<u32>], siblings: &[(usize, usize)]) -> Vec<[u8; 32]> {
        let width = 1usize << self.skipped;
        let x = root(self.log + self.cosets.trailing_zeros() as usize);
        let points: Vec<_> = read.iter().flat_map(|&i| {
            let start = i & !(width - 1);
            (start..start + width).map(move |j| pow(x, j as u64))
        }).collect();
        let made = self.words.at(&points);
        let mut paths = Vec::with_capacity(read.len() * self.skipped);
        for ((row, &i), group) in rows.iter_mut().zip(read).zip(made.chunks_exact(width)) {
            let mut at = i % width;
            for (&w, &value) in self.which.iter().zip(&group[at]) {
                row[w] = value;
            }
            if self.skipped == 0 {
                continue;
            }
            // Words::at pads to eights. Commit just the symbols of this tree.
            let mut nodes: Vec<[u8; 32]> = group.iter().map(|v| {
                Sha256::digest(bytes_of(&v[..self.which.len()])).into()
            }).collect();
            for l in 0..self.skipped {
                paths.push(nodes[at ^ 1]);
                at >>= 1;
                for j in 0..width >> (l + 1) {
                    nodes[j] = Sha256::new().chain_update(nodes[2 * j]).chain_update(nodes[2 * j + 1]).finalize().into();
                }
            }
            debug_assert_eq!(nodes[0], self.tree[self.skipped][self.place(self.skipped, i >> self.skipped)]);
        }
        siblings.iter().map(|&(q, l)| {
            if l < self.skipped {
                paths[q * self.skipped + l]
            } else {
                self.tree[l][self.place(l, (read[q] >> l) ^ 1)]
            }
        }).collect()
    }
}

/// The two implementations share the transcript, query order, and the
/// multiproof frontier. A device failure aborts the proof at its source.
pub(crate) trait Tree: Sized {
    type Error;
    fn root(&self) -> Vec<u8>;
    fn next(&self, table: &[E], vars: usize, r: &Round) -> Result<Self, Self::Error>;
    fn report(&self, clock: &mut Clock);
    fn along(&self, table: &[u8], by: &[E]) -> Result<Vec<E>, Self::Error>;
    fn blocks(&self, table: &[u8], betas: &[E]) -> Result<Vec<E>, Self::Error>;
    fn cell_table(&self, table: &[u8], values: &[E], tau: &[E], first: &[E], bind: impl FnMut([E; 5]) -> E) -> Result<Vec<E>, Self::Error>;
    fn hashed(&self, table: &[u8], k: usize, digits: bool, wire: &mut Wire, told: &mut dyn FnMut(&str, f64)) -> Result<crate::hashed::Ended, Self::Error>;
    fn reveal(&self, read: &[usize], rows: &mut [Vec<u32>], siblings: &[(usize, usize)]) -> Result<Vec<[u8; 32]>, Self::Error>;
}

impl Tree for Committed {
    type Error = std::convert::Infallible;
    fn root(&self) -> Vec<u8> { self.root() }
    fn next(&self, table: &[E], vars: usize, r: &Round) -> Result<Self, Self::Error> {
        Ok(Committed::new(table, vars, r))
    }
    fn report(&self, clock: &mut Clock) { clock.within(self); }
    fn along(&self, table: &[u8], by: &[E]) -> Result<Vec<E>, Self::Error> { Ok(crate::wired::along_rows(table, by)) }
    fn blocks(&self, table: &[u8], betas: &[E]) -> Result<Vec<E>, Self::Error> { Ok(crate::wired::blocks_at(table, betas)) }
    fn cell_table(&self, table: &[u8], values: &[E], _: &[E], _: &[E], _: impl FnMut([E; 5]) -> E) -> Result<Vec<E>, Self::Error> {
        Ok(table.par_chunks_exact(8).with_min_len(LANE).map(|cells| values[class(cells.try_into().unwrap())]).collect())
    }
    fn hashed(&self, table: &[u8], k: usize, digits: bool, wire: &mut Wire, told: &mut dyn FnMut(&str, f64)) -> Result<crate::hashed::Ended, Self::Error> {
        Ok(crate::hashed::check(table, k, digits, wire, told))
    }
    fn reveal(&self, read: &[usize], rows: &mut [Vec<u32>], siblings: &[(usize, usize)]) -> Result<Vec<[u8; 32]>, Self::Error> {
        Ok(self.open(read, rows, siblings))
    }
}

/// First the individual paths in row order, then Dsig.LastProof.Multiproof.readAll.
/// Keep a representative draw for each ancestor. Repeated nodes must remain
/// repeated, only an even node followed by its sibling is merged without a read.
fn siblings(read: &[usize], own: usize, together: usize) -> Vec<(usize, usize)> {
    let mut out: Vec<_> = (0..read.len()).flat_map(|q| (0..own).map(move |l| (q, l))).collect();
    let mut nodes: Vec<_> = (0..read.len()).collect();
    for l in own..own + together {
        let mut above = vec![];
        let mut rest = &nodes[..];
        while let [q, after @ ..] = rest {
            rest = after;
            let i = read[*q] >> l;
            if i % 2 == 0 && rest.first().is_some_and(|&next| read[next] >> l == i + 1) {
                rest = &rest[1..];
            } else {
                out.push((*q, l));
            }
            above.push(*q);
        }
        nodes = above;
    }
    out
}

#[test]
fn regenerated_branches_match_the_full_tree() {
    // Repeats, siblings, subtrees crossing cosets, an unaligned leaf width, and
    // merges starting below the first stored level. The other tree's words stay put.
    for (w, log, d, cap, skip) in [(10, 6, 10, 0, 3), (54, 6, 10, 2, 1), (10, 6, 8, 7, 3), (54, 8, 8, 1, 1)] {
        let tree = |levels| Committed::with_skip((0..2 * w).step_by(2).collect(), |j, out| {
            for (i, x) in out.iter_mut().enumerate() {
                *x = ((j + 3) * (i + 5) + (i ^ j)) as u32;
            }
        }, log, d, cap, levels);
        let (full, compact) = (tree(0), tree(skip));
        assert_eq!(full.root(), compact.root());
        assert_eq!(compact.skipped, skip.min(d - log).min(d - cap));
        assert!(compact.tree[..compact.skipped].iter().all(|xs| xs.is_empty()));
        let read = [0, 0, 1, 3, 7, 8, 17, 18, 19, (1 << d) - 1];
        for own in 0..=d - cap {
            let path = siblings(&read, own, d - cap - own);
            let mut rows = vec![vec![u32::MAX; 2 * w]; read.len()];
            let mut got = rows.clone();
            let want: Vec<_> = path.iter().map(|&(q, l)| full.tree[l][full.place(l, (read[q] >> l) ^ 1)]).collect();
            full.open(&read, &mut rows, &path);
            assert_eq!(compact.open(&read, &mut got, &path), want);
            assert_eq!(got, rows);
            assert!(got.iter().all(|r| r.iter().skip(1).step_by(2).all(|&v| v == u32::MAX)));
        }
    }
}

/// `t (t - 1) (t - 2) (t - 3) (t - 4)`.
#[inline(always)]
fn check(t: E) -> E {
    let y = t - E::base(2);
    let y2 = y * y;
    (y2 - E::ONE) * (y2 - E::base(4)) * y
}

/// For each class of eight consecutive digits, read as a number in base five, the sum of `eq(point, ·)` over the places it stands in.
fn by_class(table: &[u8], point: &[E]) -> Vec<E> {
    let classes = (BASE as usize).pow(8);
    let l = point.len().min(10);
    let (lo, hi) = (eq_table(&point[..l]), eq_table(&point[l..]));
    // Each place's weight, summed by class in as many parts as there are threads.
    let part = (hi.len().div_ceil(rayon::current_num_threads())).max(1);
    let sums = table
        .par_chunks(part << (3 + l))
        .zip(hi.par_chunks(part))
        .map(|(blocks, hs)| {
            let mut sums = vec![Sum6::default(); classes];
            let mut e = vec![E::ZERO; 1 << l];
            for (block, h) in blocks.chunks_exact(8 << l).zip(hs) {
                lanes::scaled(&lo, *h, &mut e);
                block.as_chunks().0.iter().zip(&e).for_each(|(cells, e)| sums[class(cells)].add(e, 1));
            }
            sums
        })
        .reduce_with(|mut a, b| {
            a.par_iter_mut().zip(&b).for_each(|(a, b)| a.join(b));
            a
        });
    sums.unwrap().par_iter().map(|s| s.value()).collect()
}

/// Eight digits as a number in base five, the first the lowest.
#[inline(always)]
fn class(cells: &[u8; 8]) -> usize {
    let x = u64::from_le_bytes(*cells);
    // Pairs of digits, then fours.
    let x = (x & 0x00ff_00ff_00ff_00ff) + 5 * (x >> 8 & 0x00ff_00ff_00ff_00ff);
    let x = (x & 0x0000_ffff_0000_ffff) + 25 * (x >> 16 & 0x0000_ffff_0000_ffff);
    ((x & 0xffff_ffff) + 625 * (x >> 32)) as usize
}

/// The cells' check: `Σ_x eq(tau, x) Z(T(x)) = 0`. Returns its point and the table's value there. The first `sorted` rounds are made by
/// classes, which a table of digits allows; a table with a cell that is no digit is given `sorted = 0`.
pub(crate) fn cells<T: Tree>(tree: &T, table: &[u8], tau: &[E], sorted: usize, wire: &mut Wire) -> Result<(Vec<E>, E), T::Error> {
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
    // `q` from its coefficients above the first. What is left of the sum is `q(0) + tau_j (q(1) - q(0))`.
    let mut left = E::ZERO;
    let mut round = |above: [E; 5], first: Option<E>, j: usize, z: &mut Vec<E>, wire: &mut Wire| {
        let q0 = first.unwrap_or_else(|| left - tau[j] * above.iter().copied().sum());
        let q = [q0, above[0], above[1], above[2], above[3], above[4]];
        round(q, j, z, wire);
        left = q.iter().rev().fold(E::ZERO, |s, c| s * z[j] + *c);
    };
    let join = |a: [E; 5], b: [E; 5]| std::array::from_fn(|i| a[i] + b[i]);
    let mut t: Vec<E> = if sorted == 0 {
        table.par_iter().map(|c| lanes::factor(E::base(*c as u32))).collect()
    } else {
        assert!(sorted == 3 && n >= 3);
        // The first three rounds by classes. `values[c]`: what a group of digits of class `c` has become under the challenges so far.
        let mut values: Vec<E> = (0..BASE).map(|c| lanes::factor(E::base(c))).collect();
        // The weights of the classes of eight digits; those of four and of two are sums of them, by which half is bound to which bit.
        let eights = by_class(table, &tau[3..]);
        let halves = |w: &[E], side: usize, r: E| -> Vec<E> {
            let mut out = vec![[E::ZERO; 2]; side];
            for (high, row) in w.chunks_exact(side).enumerate() {
                for (low, w) in row.iter().enumerate() {
                    out[low][0] = out[low][0] + *w;
                    out[high][1] = out[high][1] + *w;
                }
            }
            out.iter().map(|[l, h]| *l + (*h - *l) * r).collect()
        };
        let fours = halves(&eights, 625, tau[2]);
        let twos = halves(&fours, 25, tau[1]);
        for (j, weights) in [twos, fours, eights].iter().enumerate() {
            let above = weights.par_chunks(values.len()).zip(&values).map(|(e, v)| lanes::lines_to(&values, *v, e)).reduce(|| [E::ZERO; 5], join);
            round(above, None, j, &mut z, wire);
            let mut next = vec![E::ZERO; values.len() * values.len()];
            next.par_chunks_mut(values.len()).zip(&values).for_each(|(o, v)| lanes::between(&values, *v, z[j], o));
            values = next;
        }
        let first = z.clone();
        tree.cell_table(table, &values, tau, &first, |above| {
            let j = z.len();
            round(above, None, j, &mut z, wire);
            z[j]
        })?
    };
    let sorted = z.len();
    // The rest on the table itself, whose elements are factors. `e` is `eq` of the coordinates after the round's.
    let mut e = eq_table(&tau[sorted + 1..]);
    for j in sorted..n {
        let above = t.par_chunks(2 * LANE).zip(e.par_chunks(LANE)).map(|(t, e)| lanes::lines(t, e)).reduce(|| [E::ZERO; 5], join);
        // A table of digits sums to nothing; one with another cell does not.
        let first = (j == 0).then(|| t.par_chunks_exact(2).zip(&e).map(|(p, e)| check(lanes::plain(p[0])) * *e).sum());
        round(above, first, j, &mut z, wire);
        fold(&mut t, z[j]);
        e = e.par_chunks(2).with_min_len(1 << 10).map(|p| p.iter().copied().sum()).collect();
    }
    t[0] = lanes::plain(t[0]);
    wire.send_elements(&[t[0]]);
    Ok((z, t[0]))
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
        for (part, s) in [" words to coefficients", " transforms, first half", " second half, and rows' digests", " tree"].iter().zip(c.spent) {
            (self.told)(part, s);
        }
    }
}

/// A round of the sum-check of `Σ_x f(x) w(x)`: its polynomial's coefficients of `1` and `X^2`.
pub(crate) fn round2(f: &[E], w: &[E]) -> [E; 2] {
    f.par_chunks(2 * LANE)
        .zip(w.par_chunks(2 * LANE))
        .map(|(f, w)| lanes::round2(f, w))
        .reduce(|| [E::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
}

/// The order the rows of a round are sent in, from the drawn `(place, number of the draw)`.
pub(crate) type Order<'a> = &'a dyn Fn(&mut Vec<(usize, usize)>);

/// The opening of one linear function of the table, and the end of the proof. `trees`: the prover's words of the table's code, and
/// the circuit's. The function is a sum of `terms`: each is the table summed against a function of its later variables, and the
/// function of its first variables that goes with it, over the first `rounds[0].k` variables or a few more. `weight` makes the function over
/// the rest from the second halves with those variables bound.
#[allow(clippy::too_many_arguments)]
pub(crate) fn opening<T: Tree>(
    plan: &Plan,
    table: &[u8],
    (mut tree, fixed): (T, &Committed),
    mut terms: Vec<[Vec<E>; 2]>,
    weights: impl Fn(&[Vec<E>]) -> Vec<E>,
    mut wire: Wire,
    clock: &mut Clock,
    order: Order,
) -> Result<Vec<u8>, T::Error> {
    let (n, k0) = (ROW + plan.k, plan.rounds[0].k);
    let (mut f, mut weight): (Vec<E>, Vec<E>) = (vec![], vec![]);
    let mut vars = n;
    // The siblings the rows of a round read together, which end the proof.
    let mut pool: Vec<u8> = vec![];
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
            let eq: &[E; 64] = eq[..].try_into().expect("six variables in the first round");
            f = vec![E::ZERO; table.len() >> k0];
            f.par_chunks_mut(LANE).zip(table.par_chunks(LANE << k0)).for_each(|(f, cells)| lanes::of_digits(cells, eq, f));
            weight = weights(&terms.drain(..).map(|[_, low]| low).collect::<Vec<_>>());
            clock.part("the first folds");
        }
        let next = plan.rounds.get(i + 1).map(|s| tree.next(&f, vars, s)).transpose()?;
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
            next.iter().for_each(|c| c.report(clock));
            clock.part("the second code and tree");
        }
        let start = wire.state;
        // The first nonce that is good, 64 tried together.
        let good = |from: u64| {
            let (mut tried, mut digests) = ([0u8; 40 * 64], [[0u8; 32]; 64]);
            for (x, m) in (from..).zip(tried.as_chunks_mut::<40>().0) {
                m[..32].copy_from_slice(&start);
                m[32..].copy_from_slice(&x.to_le_bytes());
            }
            hash::digests(&tried, 40, &mut digests);
            let zeros = |d: &[u8; 32]| u64::from_le_bytes(d[..8].try_into().unwrap()) & ((1 << plan.grind) - 1) == 0;
            digests.iter().position(zeros).map(|i| from + i as u64)
        };
        let nonce = (0u64..).find_map(|b| (b << 12..(b + 1) << 12).into_par_iter().find_map_first(|g| good(64 * g))).unwrap();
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
        let (own, own_fixed) = plan.own(i);
        let mut rows = vec![vec![0u32; plan.row(i).0 / 4]; read.len()];
        let path = tree.reveal(&read, &mut rows, &siblings(&read, own, rd.m))?;
        let fixed_path = if i == 0 {
            fixed.reveal(&read, &mut rows, &siblings(&read, own_fixed, plan.fixed.1)).unwrap()
        } else {
            vec![]
        };
        for (q, row) in rows.iter().enumerate() {
            wire.out.extend(bytes_of(row));
            wire.out.extend(path[q * own..(q + 1) * own].as_flattened());
            wire.out.extend(fixed_path[q * own_fixed..(q + 1) * own_fixed].as_flattened());
        }
        pool.extend(path[read.len() * own..].as_flattened());
        pool.extend(fixed_path[read.len() * own_fixed..].as_flattened());
        if let Some(c) = next {
            let g = wire.draw();
            // γ at the random point, γ^(q + 2) at row `q`: `eq` of the powers of the row's point, which is a word.
            let at_zeta = eq_table(&powers(zeta, vars));
            add_opening_weights(&mut weight, &at_zeta, g, &read, rd.d);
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
    Ok(wire.out)
}

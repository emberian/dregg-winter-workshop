// SPDX-License-Identifier: AGPL-3.0-or-later
//! The proof, in the order `SolanaLift.LastProof.Verifier.mainG` checks it.
//!
//! What takes the time is the size of the first two codes: `2^(n + 4)` words for the table and `6 * 2^(n - 6 + 6)` for the table after
//! the first folds. Everything else is arranged so that no pass is made over `2^n` elements of `E`: a cell is a digit below five, so a
//! sum over the cells is a sum of small multiples, kept unreduced, and the first three rounds of the cells' check sort the pairs, fours
//! and eights of digits into classes that share one polynomial.

use crate::field::{E, Fixed, P, Sum6, Transform, inverse, mul, pow, reversed, root, sub};
use crate::run::{BASE, CARRIES, DIGITS, QUOTIENT, ROW, Run};
use rayon::prelude::*;
use sha2::{Digest, Sha256};

#[derive(Clone, Debug)]
pub struct Round {
    pub k: usize,
    pub d: usize,
    pub t: usize,
    pub cap: usize,
}

/// A plan's file, as `solana-lift-last-proof` writes it.
#[derive(Clone, Debug)]
pub struct Plan {
    pub k: usize,
    pub fin: usize,
    pub grind: usize,
    pub rounds: Vec<Round>,
    pub bytes: usize,
    pub name: [u64; 4],
}

impl Plan {
    pub fn read(text: &str) -> Option<Plan> {
        let mut lines = text.lines();
        let words: Vec<&str> = lines.next()?.split_whitespace().collect();
        let num = |i: usize| words.get(i).and_then(|w| w.parse::<usize>().ok());
        let mut rounds = vec![];
        for r in words.get(7..)?.chunks(5) {
            let [_, k, d, t, cap] = r else { return None };
            rounds.push(Round { k: k.parse().ok()?, d: d.parse().ok()?, t: t.parse().ok()?, cap: cap.parse().ok()? });
        }
        let bytes = lines.next()?.strip_prefix("bytes ")?.parse().ok()?;
        let name: Vec<u64> = lines.next()?.strip_prefix("name ")?.split_whitespace().filter_map(|w| w.parse().ok()).collect();
        Some(Plan { k: num(2)?, fin: num(4)?, grind: num(6)?, rounds, bytes, name: name.try_into().ok()? })
    }
}

/// The transcript's digest and the proof so far.
struct Wire {
    state: [u8; 32],
    out: Vec<u8>,
}

impl Wire {
    fn take(&mut self, bytes: &[u8]) {
        self.state = Sha256::new().chain_update(self.state).chain_update(bytes).finalize().into();
    }
    fn next(&mut self) {
        self.state = Sha256::digest(self.state).into();
    }
    fn challenge(&self) -> E {
        let mut s = [0u8; 40];
        s[..32].copy_from_slice(&self.state);
        E(std::array::from_fn(|i| ((u64::from_le_bytes(s[5 * i..5 * i + 8].try_into().unwrap()) & 0xff_ffff_ffff) % P as u64) as u32))
    }
    fn draw(&mut self) -> E {
        self.next();
        self.challenge()
    }
    fn send(&mut self, bytes: &[u8]) {
        self.take(bytes);
        self.out.extend(bytes);
    }
    fn send_elements(&mut self, es: &[E]) {
        self.send(&es.iter().flat_map(|e| e.bytes()).collect::<Vec<u8>>());
    }
}

/// `eq(point, ·)`, the first coordinate on the lowest bit.
fn eq_table(point: &[E]) -> Vec<E> {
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

fn powers(z: E, n: usize) -> Vec<E> {
    std::iter::successors(Some(z), |x| Some(*x * *x)).take(n).collect()
}

fn fold(t: &mut Vec<E>, r: E) {
    *t = t.par_chunks_exact(2).with_min_len(1 << 10).map(|p| p[0] + (p[1] - p[0]) * r).collect();
}

fn mle(t: &[E], point: &[E]) -> E {
    let mut t = t.to_vec();
    point.iter().for_each(|r| fold(&mut t, *r));
    t[0]
}

/// The multilinear extension of a table of digits at `point`.
fn mle_digits(table: &[u8], point: &[E]) -> E {
    let l = point.len().min(12);
    let (lo, hi) = (eq_table(&point[..l]), eq_table(&point[l..]));
    table
        .par_chunks_exact(1 << l)
        .zip(&hi)
        .map(|(cells, h)| {
            let mut s = Sum6::default();
            cells.iter().zip(&lo).for_each(|(d, e)| s.add(e, *d as u64));
            s.value() * *h
        })
        .sum()
}

/// Values on the cube to the coefficients of its monomials.
fn coefficients(a: &mut [u32]) {
    let mut half = 1;
    while half < a.len() {
        for b in a.chunks_exact_mut(2 * half) {
            let (lo, hi) = b.split_at_mut(half);
            hi.iter_mut().zip(lo).for_each(|(h, l)| *h = sub(*h, *l));
        }
        half *= 2;
    }
}

/// A place many threads write to, each its own part.
struct Shared<T>(*mut T);
unsafe impl<T> Sync for Shared<T> {}
impl<T> Shared<T> {
    /// The caller writes no index twice.
    unsafe fn at(&self, i: usize) -> *mut T {
        unsafe { self.0.add(i) }
    }
}

fn bytes_of(row: &[u32]) -> &[u8] {
    const { assert!(cfg!(target_endian = "little")) };
    // Words are their little-endian bytes.
    unsafe { std::slice::from_raw_parts(row.as_ptr().cast(), 4 * row.len()) }
}

/// A table committed row by row of its codewords.
struct Committed {
    /// Symbol `w` of row `i` is `rows[w + words i]`.
    rows: Vec<u32>,
    words: usize,
    /// The nodes of each depth, the leaves' digests first.
    tree: Vec<Vec<[u8; 32]>>,
}

impl Committed {
    /// `table` has `coords` words an entry. Word `c + coords b` is the code word of coordinate `c` of the entries whose first `r.k`
    /// variables are `b`; a row has one symbol of each.
    fn new(table: impl Fn(usize, usize) -> u32 + Sync, vars: usize, coords: usize, r: &Round) -> Committed {
        let log = vars - r.k;
        let (dim, words, cosets) = (1usize << log, coords << r.k, 1usize << (r.d - log));
        let coef: Vec<Vec<u32>> = (0..words)
            .into_par_iter()
            .map(|w| {
                let (b, c) = (w / coords, w % coords);
                let mut a: Vec<u32> = (0..dim).map(|j| table(b + (j << r.k), c)).collect();
                coefficients(&mut a);
                a
            })
            .collect();
        let transform = Transform::new(log);
        let mut rows = vec![0u32; words << r.d];
        let mut leaves = vec![[0u8; 32]; 1 << r.d];
        let (rows_at, leaves_at) = (Shared(rows.as_mut_ptr()), Shared(leaves.as_mut_ptr()));
        let mut values = vec![vec![0u32; dim]; words];
        // The code's points are the cosets of the roots of order `dim`: the values on each are one transform of that size.
        const SPAN: usize = 64;
        for j in 0..cosets {
            let shift = Fixed::new(pow(root(r.d), j as u64));
            values.par_iter_mut().zip(&coef).for_each(|(v, c)| {
                let mut x = 1;
                for (v, c) in v.iter_mut().zip(c) {
                    *v = mul(*c, x);
                    x = shift.times(x);
                }
                transform.run(v);
            });
            (0..dim.div_ceil(SPAN)).into_par_iter().for_each_init(
                || vec![0u32; SPAN * words],
                |block, s| {
                    let from = s * SPAN;
                    let to = dim.min(from + SPAN);
                    for (w, v) in values.iter().enumerate() {
                        for u in from..to {
                            block[(u - from) * words + w] = v[u];
                        }
                    }
                    for u in from..to {
                        // The value at the coset's `t`-th point lies at `t` reversed.
                        let i = j + cosets * reversed(u, log);
                        let row = &block[(u - from) * words..][..words];
                        let digest: [u8; 32] = Sha256::digest(bytes_of(row)).into();
                        unsafe {
                            std::ptr::copy_nonoverlapping(row.as_ptr(), rows_at.at(i * words), words);
                            *leaves_at.at(i) = digest;
                        }
                    }
                },
            );
        }
        let mut tree = vec![leaves];
        while tree.last().unwrap().len() > 1 << r.cap {
            let up = tree
                .last()
                .unwrap()
                .par_chunks_exact(2)
                .map(|p| Sha256::new().chain_update(p[0]).chain_update(p[1]).finalize().into())
                .collect();
            tree.push(up);
        }
        Committed { rows, words, tree }
    }
    fn root(&self) -> Vec<u8> {
        self.tree.last().unwrap().concat()
    }
    fn open(&self, i: usize, out: &mut Vec<u8>) {
        out.extend(bytes_of(&self.rows[i * self.words..][..self.words]));
        for (l, level) in self.tree[..self.tree.len() - 1].iter().enumerate() {
            out.extend(level[(i >> l) ^ 1]);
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
fn cells(table: &[u8], tau: &[E], sorted: usize, wire: &mut Wire) -> (Vec<E>, E) {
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

/// Which of a row's three sums cell `c` stands in (the value's, the quotient's, twice the carries'), by which power of `beta` and which
/// number.
fn column(c: usize) -> Option<(usize, usize, u32)> {
    if c < 192 {
        Some((0, c, 1))
    } else if (QUOTIENT..QUOTIENT + 192).contains(&c) {
        Some((1, c - QUOTIENT, 1))
    } else if c >= CARRIES && c % CARRIES < 384 {
        Some((2, c % CARRIES, 2 * BASE.pow((c / CARRIES - 1) as u32)))
    } else {
        None
    }
}

/// The run's proof under `plan`, for the program Lean wrote for the same plan.
pub fn prove(plan: &Plan, run: &Run) -> Vec<u8> {
    prove_timed(plan, run, &mut |_| ())
}

/// As `prove`; `at` is told each part as it ends.
pub fn prove_timed(plan: &Plan, run: &Run, at: &mut dyn FnMut(&str)) -> Vec<u8> {
    let (k, n) = (plan.k, ROW + plan.k);
    assert_eq!(run.table.len(), 1 << n);
    assert!(DIGITS == 3 && plan.rounds[0].k <= 6);
    let table = &run.table[..];
    let rows = 1usize << k;
    let mut wire = Wire { state: plan.name.map(u64::to_le_bytes).concat().try_into().unwrap(), out: vec![] };

    wire.take(&run.statement());
    let mut tree = Committed::new(|x, _| table[x] as u32, n, 1, &plan.rounds[0]);
    wire.send(&tree.root());
    at("the table's code and tree");
    let zeta0 = powers(wire.challenge(), n);
    let ood = mle_digits(table, &zeta0);
    wire.send_elements(&[ood]);
    let beta = wire.challenge();
    at("its value at a random point");

    // The cells.
    let tau: Vec<E> = (0..n).map(|_| wire.draw()).collect();
    let sorted = if table.iter().all(|d| (*d as u32) < BASE) { 3 } else { 0 };
    let (z, _) = cells(table, &tau, sorted, &mut wire);
    at("the cells' check");

    // The rows, at `beta`.
    let mut rho = vec![wire.challenge()];
    (1..k).for_each(|_| rho.push(wire.draw()));
    let pow: Vec<E> = std::iter::successors(Some(E::ONE), |x| Some(*x * beta)).take(512).collect();
    let word = |w: &[u64; 3]| (0..192).filter(|i| w[i / 64] >> (i % 64) & 1 == 1).map(|i| pow[i]).sum::<E>();
    let modulus = pow[192] + pow[7] + pow[2] + pow[1] + E::ONE;
    let parts: Vec<[E; 3]> = table
        .par_chunks_exact(1 << ROW)
        .map(|cells| {
            let mut sums = [Sum6::default(); 3];
            for (c, d) in cells.iter().enumerate().filter(|(_, d)| **d != 0) {
                if let Some((p, i, by)) = column(c) {
                    sums[p].add(&pow[i], *d as u64 * by as u64);
                }
            }
            sums.map(|s| s.value())
        })
        .collect();
    let value: Vec<E> = parts.iter().map(|p| p[0]).collect();
    let ahead = |s: usize| (0..rows).map(|r| if r + s < rows { value[r + s] } else { E::ZERO }).collect::<Vec<E>>();
    let mut r = vec![];
    let mut five = [ahead(1), value.clone(), ahead(2), parts.iter().map(|p| p[1]).collect(), parts.iter().map(|p| p[2]).collect()];
    let mut s: Vec<E> = eq_table(&rho).into_iter().enumerate().map(|(i, e)| if i + 2 < rows { e } else { E::ZERO }).collect();
    let constant = word(&run.constant);
    for _ in 0..k {
        let mut c = [E::ZERO; 3];
        for i in 0..s.len() / 2 {
            let at = |t: &[E]| (t[2 * i], t[2 * i + 1] - t[2 * i]);
            let (s0, ds) = at(&s);
            let [(a0, da), (b0, db), (w0, dw), (q0, dq), (h0, dh)] = std::array::from_fn(|j| at(&five[j]));
            let g0 = a0 * b0 + modulus * q0 + constant - w0 - h0;
            let g1 = a0 * db + da * b0 + modulus * dq - dw - dh;
            let g2 = da * db;
            c[0] = c[0] + s0 * g0;
            c[1] = c[1] + s0 * g2 + ds * g1;
            c[2] = c[2] + ds * g2;
        }
        wire.send_elements(&c);
        let x = wire.challenge();
        r.push(x);
        fold(&mut s, x);
        five.iter_mut().for_each(|t| fold(t, x));
    }
    wire.send_elements(&five.each_ref().map(|t| t[0]));
    let gamma = wire.challenge();
    at("the rows' check");

    // One linear function of the table for all its claims. It is a sum of three products of a function of a cell's first six bits and a
    // function of the rest: `eq` at the random point, `eq` at `z`, and the rows' sums, whose weight along a row is a power of `beta`.
    let g: Vec<E> = std::iter::successors(Some(E::ONE), |x| Some(*x * gamma)).take(10).collect();
    let er = eq_table(&r);
    // The weights of the value, the quotient and the carries, row by row.
    let across: [Vec<E>; 3] = {
        let v = (0..rows)
            .map(|x| {
                let mut w = g[2] * er[x];
                if x >= 1 {
                    w = w + g[3] * er[x - 1];
                }
                if x >= 2 {
                    w = w + g[4] * er[x - 2];
                }
                for (at, j) in [(0, 5), (1, 6), (rows - 1, 7)] {
                    if x == at {
                        w = w + g[j];
                    }
                }
                w
            })
            .collect();
        [v, er.iter().map(|e| g[8] * *e).collect(), er.iter().map(|e| g[9] * *e).collect()]
    };
    let k0 = plan.rounds[0].k;
    let mut lows: [Vec<E>; 3] = [eq_table(&zeta0[..k0]), eq_table(&z[..k0]), pow[..1 << k0].to_vec()];
    let highs: [Vec<E>; 3] = [
        eq_table(&zeta0[k0..]),
        eq_table(&z[k0..]).par_iter().map(|e| *e * g[1]).collect(),
        (0..1usize << (n - k0))
            .into_par_iter()
            .map(|x| match column(x % (1 << (ROW - k0)) << k0) {
                Some((p, i, by)) => (across[p][x >> (ROW - k0)] * pow[i]).scale(by),
                None => E::ZERO,
            })
            .collect(),
    ];
    // The table summed against each function of the rest, for each value of the first bits.
    let sums = table
        .par_chunks_exact(1 << k0)
        .enumerate()
        .with_min_len(1 << 8)
        .fold(
            || vec![[Sum6::default(); 3]; 1 << k0],
            |mut acc, (x, cells)| {
                for (a, d) in acc.iter_mut().zip(cells).filter(|(_, d)| **d != 0) {
                    (0..3).for_each(|t| a[t].add(&highs[t][x], *d as u64));
                }
                acc
            },
        )
        .reduce(|| vec![[Sum6::default(); 3]; 1 << k0], |mut a, b| {
            a.iter_mut().zip(&b).for_each(|(a, b)| (0..3).for_each(|t| a[t].join(&b[t])));
            a
        });
    let mut against: [Vec<E>; 3] = std::array::from_fn(|t| sums.iter().map(|s| s[t].value()).collect());
    at("the weights");

    // The opening.
    let round2 = |f: &[E], w: &[E]| {
        (0..f.len() / 2)
            .into_par_iter()
            .with_min_len(1 << 10)
            .map(|i| [f[2 * i] * w[2 * i], (f[2 * i + 1] - f[2 * i]) * (w[2 * i + 1] - w[2 * i])])
            .reduce(|| [E::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
    };
    let (mut f, mut weight): (Vec<E>, Vec<E>) = (vec![], vec![]);
    let mut vars = n;
    for (i, rd) in plan.rounds.iter().enumerate() {
        let mut alpha = vec![];
        for _ in 0..rd.k {
            let c = if i == 0 {
                (0..3).map(|t| round2(&against[t], &lows[t])).fold([E::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
            } else {
                round2(&f, &weight)
            };
            wire.send_elements(&c);
            let x = wire.challenge();
            alpha.push(x);
            if i == 0 {
                against.iter_mut().chain(lows.iter_mut()).for_each(|t| fold(t, x));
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
            weight = (0..1usize << vars).into_par_iter().map(|x| (0..3).map(|t| lows[t][0] * highs[t][x]).sum()).collect();
            at("the first folds");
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
            at("the second code and tree");
        }
        let start = wire.state;
        let good = |x: &u64| {
            let d = Sha256::new().chain_update(start).chain_update(x.to_le_bytes()).finalize();
            u64::from_le_bytes(d[..8].try_into().unwrap()) & ((1 << plan.grind) - 1) == 0
        };
        let nonce = (0u64..).find_map(|b| (b << 18..(b + 1) << 18).into_par_iter().find_first(good)).unwrap();
        wire.send(&nonce.to_le_bytes());
        let mut read = vec![];
        for q in 0..rd.t {
            if q % 8 == 0 {
                wire.next();
            }
            let at = q % 8 * 4;
            let index = u32::from_le_bytes(wire.state[at..at + 4].try_into().unwrap()) as usize & ((1 << rd.d) - 1);
            tree.open(index, &mut wire.out);
            read.push(index);
        }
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
                    let y = crate::field::pow(root(rd.d), *index as u64);
                    (by, eq_powers(y, l), eq_powers(crate::field::pow(y, 1 << l), vars - l))
                })
                .collect();
            weight.par_chunks_exact_mut(1 << l).zip(at_zeta.par_chunks_exact(1 << l)).enumerate().for_each(|(x, (w, e))| {
                w.iter_mut().zip(e).for_each(|(w, e)| *w = *w + g * *e);
                for (by, low, high) in &rows {
                    let by = by.scale(high[x]);
                    w.iter_mut().zip(low).for_each(|(w, e)| *w = *w + by.scale(*e));
                }
            });
            tree = c;
        } else {
            wire.next();
        }
        if i == 0 {
            at("the first rows read");
        }
    }
    for _ in 0..plan.fin {
        wire.send_elements(&round2(&f, &weight));
        let x = wire.challenge();
        fold(&mut f, x);
        fold(&mut weight, x);
    }
    at("the other rounds");
    assert_eq!(wire.out.len(), plan.bytes, "the proof's length and the plan's");
    wire.out
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The proof, in the order `SolanaLift.LastProof.Verifier.mainG` checks it.

use crate::field::{E, P, ntt, root, sub};
use crate::run::Run;
use rayon::prelude::*;
use sha3::{Digest, Keccak256};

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

struct Transcript([u8; 32]);

impl Transcript {
    fn take(&mut self, bytes: &[u8]) {
        self.0 = Keccak256::new().chain_update(self.0).chain_update(bytes).finalize().into();
    }
    fn next(&mut self) {
        self.0 = Keccak256::digest(self.0).into();
    }
    fn challenge(&self) -> E {
        let mut s = [0u8; 40];
        s[..32].copy_from_slice(&self.0);
        E(std::array::from_fn(|i| ((u64::from_le_bytes(s[5 * i..5 * i + 8].try_into().unwrap()) & 0xff_ffff_ffff) % P as u64) as u32))
    }
    fn draw(&mut self) -> E {
        self.next();
        self.challenge()
    }
}

/// `eq(point, ·)`, the first coordinate on the lowest bit.
fn eq_table(point: &[E]) -> Vec<E> {
    let mut t = vec![E::ONE];
    for r in point {
        let high: Vec<E> = t.par_iter().map(|v| *v * *r).collect();
        t.par_iter_mut().zip(&high).for_each(|(v, h)| *v = *v - *h);
        t.extend(high);
    }
    t
}

fn powers(z: E, n: usize) -> Vec<E> {
    std::iter::successors(Some(z), |x| Some(*x * *x)).take(n).collect()
}

fn fold(t: &mut Vec<E>, r: E) {
    *t = t.par_chunks_exact(2).map(|p| p[0] + (p[1] - p[0]) * r).collect();
}

fn mle(t: &[E], point: &[E]) -> E {
    let mut t = t.to_vec();
    point.iter().for_each(|r| fold(&mut t, *r));
    t[0]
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

/// A table committed row by row of its codewords.
struct Committed {
    /// Word `b` of coordinate `c` is `words[c + coords b]`.
    words: Vec<Vec<u32>>,
    coords: usize,
    /// The nodes of each depth, the leaves' digests first.
    tree: Vec<Vec<[u8; 32]>>,
    cap: usize,
}

impl Committed {
    /// `table` has `coords` words an entry.
    fn new(table: impl Fn(usize, usize) -> u32 + Sync, vars: usize, coords: usize, r: &Round) -> Committed {
        let dim = 1usize << (vars - r.k);
        let words: Vec<Vec<u32>> = (0..coords << r.k)
            .into_par_iter()
            .map(|w| {
                let (b, c) = (w / coords, w % coords);
                let mut a: Vec<u32> = (0..dim).map(|j| table(b + (j << r.k), c)).collect();
                coefficients(&mut a);
                a.resize(1 << r.d, 0);
                ntt(&mut a);
                a
            })
            .collect();
        let leaves: Vec<[u8; 32]> = (0..1usize << r.d).into_par_iter().map(|i| Keccak256::digest(Self::row_of(&words, i)).into()).collect();
        let mut tree = vec![leaves];
        while tree.last().unwrap().len() > 1 << r.cap {
            let up = tree.last().unwrap().par_chunks_exact(2).map(|p| Keccak256::digest(p.concat()).into()).collect();
            tree.push(up);
        }
        Committed { words, coords, tree, cap: r.cap }
    }
    fn row_of(words: &[Vec<u32>], i: usize) -> Vec<u8> {
        words.iter().flat_map(|w| w[i].to_le_bytes()).collect()
    }
    fn root(&self) -> Vec<u8> {
        debug_assert_eq!(self.tree.last().unwrap().len(), 1 << self.cap);
        self.tree.last().unwrap().concat()
    }
    fn open(&self, i: usize, out: &mut Vec<u8>) {
        out.extend(Self::row_of(&self.words, i));
        for (l, level) in self.tree[..self.tree.len() - 1].iter().enumerate() {
            out.extend(level[(i >> l) ^ 1]);
        }
    }
    fn combine(&self, i: usize, eq: &[E]) -> E {
        eq.iter().enumerate().map(|(b, e)| {
            let v = E(std::array::from_fn(|c| if c < self.coords { self.words[c + self.coords * b][i] } else { 0 }));
            v * *e
        }).sum()
    }
}

/// The run's proof under `plan`, for the program Lean wrote for the same plan.
pub fn prove(plan: &Plan, run: &Run) -> Vec<u8> {
    let (k, n) = (plan.k, 12 + plan.k);
    assert_eq!(run.table.len(), 1 << n);
    let mut out: Vec<u8> = vec![];
    let mut tr = Transcript(plan.name.map(u64::to_le_bytes).concat().try_into().unwrap());
    macro_rules! send {
        ($b:expr) => {{
            let b: Vec<u8> = $b;
            tr.take(&b);
            out.extend(b);
        }};
    }
    let elements = |es: &[E]| es.iter().flat_map(|e| e.bytes()).collect::<Vec<u8>>();

    tr.take(&run.statement());
    let mut tree = Committed::new(|x, _| run.table[x] as u32, n, 1, &plan.rounds[0]);
    send!(tree.root());
    let zeta0 = tr.challenge();
    let table: Vec<E> = run.table.iter().map(|b| E::base(*b as u32)).collect();
    send!(elements(&[mle(&table, &powers(zeta0, n))]));
    let beta = tr.challenge();

    // The cells.
    let tau: Vec<E> = (0..n).map(|_| tr.draw()).collect();
    let used = |x: usize| {
        let c = x % 4096;
        if c < 512 { c % 256 < 192 } else { c % 512 < 384 }
    };
    let mut z = vec![];
    {
        let mut e = eq_table(&tau);
        let mut t = table.clone();
        let mut w: Vec<E> = (0..1usize << n).into_par_iter().map(|x| table[x] - E::base(used(x) as u32)).collect();
        for _ in 0..n {
            let c = (0..e.len() / 2)
                .into_par_iter()
                .map(|i| {
                    let (e0, t0, w0) = (e[2 * i], t[2 * i], w[2 * i]);
                    let (de, dt, dw) = (e[2 * i + 1] - e0, t[2 * i + 1] - t0, w[2 * i + 1] - w0);
                    let (tw, dtdw) = (t0 * w0, dt * dw);
                    [e0 * tw, e0 * dtdw + de * (t0 * dw + dt * w0), de * dtdw]
                })
                .reduce(|| [E::ZERO; 3], |a, b| std::array::from_fn(|i| a[i] + b[i]));
            send!(elements(&c));
            let r = tr.challenge();
            z.push(r);
            [&mut e, &mut t, &mut w].into_iter().for_each(|t| fold(t, r));
        }
        send!(elements(&[t[0]]));
    }

    // The rows, at `beta`.
    let mut rho = vec![tr.challenge()];
    (1..k).for_each(|_| rho.push(tr.draw()));
    let pow: Vec<E> = std::iter::successors(Some(E::ONE), |x| Some(*x * beta)).take(512).collect();
    let word = |w: &[u64; 3]| (0..192).filter(|i| w[i / 64] >> (i % 64) & 1 == 1).map(|i| pow[i]).sum::<E>();
    let modulus = pow[192] + pow[7] + pow[2] + pow[1] + E::ONE;
    let rows = 1usize << k;
    // The weight of cell `c` in the value, the quotient and twice the carries.
    let column = |c: usize| match c {
        0..256 => (0, pow[c]),
        256..512 => (1, pow[c - 256]),
        _ => (2, pow[c % 512].scale(1 << (c / 512))),
    };
    let mut parts: [Vec<E>; 3] = std::array::from_fn(|_| vec![E::ZERO; rows]);
    for x in (0..1usize << n).filter(|x| run.table[*x]) {
        let (p, w) = column(x % 4096);
        parts[p][x / 4096] = parts[p][x / 4096] + w;
    }
    let [value, quotient, carries] = parts;
    let ahead = |s: usize| (0..rows).map(|r| if r + s < rows { value[r + s] } else { E::ZERO }).collect::<Vec<E>>();
    let mut r = vec![];
    let mut five = [ahead(1), value.clone(), ahead(2), quotient, carries];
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
        send!(elements(&c));
        let x = tr.challenge();
        r.push(x);
        fold(&mut s, x);
        five.iter_mut().for_each(|t| fold(t, x));
    }
    send!(elements(&five.each_ref().map(|t| t[0])));
    let gamma = tr.challenge();

    // One linear function of the table for all its claims.
    let g: Vec<E> = std::iter::successors(Some(E::ONE), |x| Some(*x * gamma)).take(10).collect();
    let mut weight = eq_table(&powers(zeta0, n));
    let ez = eq_table(&z);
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
    weight.par_iter_mut().enumerate().for_each(|(x, w)| {
        let (p, c) = column(x % 4096);
        *w = *w + g[1] * ez[x] + across[p][x / 4096] * c;
    });

    // The opening.
    let mut f = table;
    let mut vars = n;
    let round2 = |f: &[E], w: &[E]| {
        (0..f.len() / 2)
            .into_par_iter()
            .map(|i| [f[2 * i] * w[2 * i], (f[2 * i + 1] - f[2 * i]) * (w[2 * i + 1] - w[2 * i])])
            .reduce(|| [E::ZERO; 2], |a, b| [a[0] + b[0], a[1] + b[1]])
    };
    for (i, rd) in plan.rounds.iter().enumerate() {
        let mut alpha = vec![];
        for _ in 0..rd.k {
            send!(elements(&round2(&f, &weight)));
            let x = tr.challenge();
            alpha.push(x);
            fold(&mut f, x);
            fold(&mut weight, x);
        }
        vars -= rd.k;
        let eq = eq_table(&alpha);
        let next = plan.rounds.get(i + 1).map(|s| Committed::new(|x, c| f[x].0[c], vars, 6, s));
        let mut zeta = E::ZERO;
        match &next {
            Some(c) => {
                send!(c.root());
                zeta = tr.challenge();
                send!(elements(&[mle(&f, &powers(zeta, vars))]));
            }
            None => {
                let mut sent = f.clone();
                for c in 0..6 {
                    let mut a: Vec<u32> = f.iter().map(|e| e.0[c]).collect();
                    coefficients(&mut a);
                    sent.iter_mut().zip(a).for_each(|(e, a)| e.0[c] = a);
                }
                send!(elements(&sent));
            }
        }
        let start = tr.0;
        let good = |x: &u64| {
            let d = Keccak256::new().chain_update(start).chain_update(x.to_le_bytes()).finalize();
            u64::from_le_bytes(d[..8].try_into().unwrap()) & ((1 << plan.grind) - 1) == 0
        };
        let nonce = (0u64..).find_map(|b| (b << 18..(b + 1) << 18).into_par_iter().find_first(good)).unwrap();
        send!(nonce.to_le_bytes().to_vec());
        let mut read = vec![];
        for q in 0..rd.t {
            if q % 8 == 0 {
                tr.next();
            }
            let at = q % 8 * 4;
            let index = u32::from_le_bytes(tr.0[at..at + 4].try_into().unwrap()) as usize & ((1 << rd.d) - 1);
            tree.open(index, &mut out);
            read.push(index);
        }
        if let Some(c) = next {
            let g = tr.draw();
            // γ at the random point, γ^(q + 2) at row `q`.
            let add_eq = |weight: &mut Vec<E>, point: &[E], by: E| {
                let t = eq_table(point);
                weight.par_iter_mut().zip(t).for_each(|(w, e)| *w = *w + by * e);
            };
            add_eq(&mut weight, &powers(zeta, vars), g);
            let mut by = g;
            for index in &read {
                by = by * g;
                let y = E::base(crate::field::pow(root(rd.d), *index as u64));
                debug_assert_eq!(tree.combine(*index, &eq), mle(&f, &powers(y, vars)));
                add_eq(&mut weight, &powers(y, vars), by);
            }
            tree = c;
        } else {
            tr.next();
        }
    }
    for _ in 0..plan.fin {
        send!(elements(&round2(&f, &weight)));
        let x = tr.challenge();
        fold(&mut f, x);
        fold(&mut weight, x);
    }
    assert_eq!(out.len(), plan.bytes, "the proof's length and the plan's");
    out
}

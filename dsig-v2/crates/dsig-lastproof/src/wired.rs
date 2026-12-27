// SPDX-License-Identifier: AGPL-3.0-or-later
//! The proof that a circuit's rows hold on a table of digits, in the order `SolanaLift.LastProof.Wired.mainG` checks it: the cells' check,
//! the rows', the reads', the wires', and one opening.
//!
//! No pass is made over the cells in the extension field. Every function the table is opened against is a
//! function of a row's 2,048 cells times a function of the row, so the table is summed against it a row at a time, each row by one element.

use crate::circuit::{BASE, BLOCKS, Circuit, FIXED, PUBLIC, ROW, WORDS};
use crate::hashed::{self, READS};
use crate::hashing::RAW;
use crate::lanes;
use crate::field::{E, P, Sum6, inverse, mul, sub, wide};
use crate::prover::{Clock, Committed, Order, Plan, Round, Tree, Wire, cells, eq_table, fold, opening, powers, round2};
use rayon::prelude::*;
use sha2::{Digest, Sha256};

/// What a circuit's proofs are made with: its fixed words' code and tree, made once.
pub struct Key {
    pub plan: Plan,
    pub circuit: Circuit,
    fixed: Committed,
    /// What the transcript starts from: the digest of the plan's description and the commitment.
    pub name: [u8; 32],
}

/// Words of a row of the first code: a block, and the lowest bit of a place in it.
const CODE_WORDS: usize = 64;

impl Key {
    pub fn new(plan: Plan, circuit: Circuit) -> Result<Key, String> {
        circuit.check()?;
        let (cap, _) = plan.fixed;
        let mut plan = plan;
        if circuit.lanes.is_some() && !plan.lanes {
            // The columns' value.
            plan.lanes = true;
            plan.bytes += 24;
        }
        if plan.k != circuit.k {
            return Err(format!("a plan of 2^{} rows for a circuit of 2^{}", plan.k, circuit.k));
        }
        let which: Vec<usize> = (0..CODE_WORDS).filter(|w| w % 32 >= FIXED).collect();
        let words = circuit.fixed();
        let row = |j: usize, out: &mut [u32]| {
            out.iter_mut().zip(&which).for_each(|(o, w)| *o = (words[j >> 5][w % 32 - FIXED] >> (w / 32 + 2 * (j % 32)) & 1) as u32);
        };
        let fixed = Committed::of(which.clone(), row, ROW + plan.k - plan.rounds[0].k, plan.rounds[0].d, cap);
        let name = Sha256::new().chain_update(&plan.description).chain_update(fixed.root()).finalize().into();
        Ok(Key { plan, circuit, fixed, name })
    }
    /// The commitment to the circuit, which its program has.
    pub fn cap(&self) -> Vec<u8> {
        self.fixed.root()
    }
}

/// `Σ_r by[r] T(·, r)`, by cell of a row. `by` may be shorter than the table has rows.
pub(crate) fn along_rows(table: &[u8], by: &[E]) -> Vec<E> {
    const CELLS: usize = 1 << ROW;
    // A cell is a byte: the sums of `2^19` rows stay below `2^58`.
    let sums = table
        .par_chunks_exact(CELLS)
        .zip(by)
        .with_min_len(1 << 8)
        .fold(
            || vec![0u64; 6 * CELLS],
            |mut acc, (cells, by)| {
                wide(
                    #[inline(always)]
                    || {
                        for (acc, by) in acc.chunks_exact_mut(CELLS).zip(by.0) {
                            acc.iter_mut().zip(cells).for_each(|(a, d)| *a += *d as u64 * by as u64);
                        }
                    },
                );
                acc
            },
        )
        .reduce(|| vec![0u64; 6 * CELLS], |mut a, b| {
            a.iter_mut().zip(&b).for_each(|(a, b)| *a += b);
            a
        });
    (0..CELLS).map(|c| E(std::array::from_fn(|l| (sums[l * CELLS + c] % P as u64) as u32))).collect()
}

/// Every block of the table at `β`: `Σ_u β^u T(b, u, r)` at `b + 32 r`.
pub(crate) fn blocks_at(table: &[u8], betas: &[E]) -> Vec<E> {
    let mut out = vec![E::ZERO; table.len() >> 6];
    out.par_chunks_exact_mut(1 << BLOCKS).zip(table.par_chunks_exact(1 << ROW)).with_min_len(1 << 6).for_each(|(out, cells)| {
        let mut sums = [[0u64; 32]; 6];
        wide(
            #[inline(always)]
            || {
                for (cells, beta) in cells.chunks_exact(32).zip(betas) {
                    for (sums, by) in sums.iter_mut().zip(beta.0) {
                        sums.iter_mut().zip(cells).for_each(|(s, d)| *s += *d as u64 * by as u64);
                    }
                }
            },
        );
        out.iter_mut().enumerate().for_each(|(b, o)| *o = Sum6(std::array::from_fn(|l| sums[l][b])).value());
    });
    out
}

/// The coefficients of the polynomial of degree below `v.len()` with the values `v` at `0, 1, …`.
pub(crate) fn interpolate(v: &[E]) -> Vec<E> {
    let n = v.len();
    let mut out = vec![E::ZERO; n];
    for (j, vj) in v.iter().enumerate() {
        let mut l = vec![0u32; n];
        l[0] = 1;
        let mut den = 1;
        for m in (0..n).filter(|m| *m != j) {
            for i in (0..n).rev() {
                l[i] = sub(if i > 0 { l[i - 1] } else { 0 }, mul(l[i], m as u32));
            }
            den = mul(den, sub(j as u32, m as u32));
        }
        let inv = inverse(den);
        out.iter_mut().zip(l).for_each(|(o, l)| *o = *o + vj.scale(mul(l, inv)));
    }
    out
}

/// A sum-check of `Σ_x eq(point, x) q(x)` from its rounds' `q`: the factor `eq` of the round's variable is put in here, and the coefficient
/// of `X` left out of what is sent.
pub(crate) struct EqRounds<'a> {
    point: &'a [E],
    /// `eq` of the coordinates bound so far.
    bound: E,
    pub(crate) at: Vec<E>,
}

impl EqRounds<'_> {
    pub(crate) fn new(point: &[E]) -> EqRounds<'_> {
        EqRounds { point, bound: E::ONE, at: vec![] }
    }
    pub(crate) fn round(&mut self, q: &[E], wire: &mut Wire) -> E {
        let tau = self.point[self.at.len()];
        let (l0, l1) = (self.bound * (E::ONE - tau), self.bound * (tau + tau - E::ONE));
        let mut s = vec![E::ZERO; q.len() + 1];
        for (i, q) in q.iter().enumerate() {
            s[i] = s[i] + l0 * *q;
            s[i + 1] = s[i + 1] + l1 * *q;
        }
        s.remove(1);
        wire.send_elements(&s);
        let r = wire.challenge();
        self.bound = self.bound * (E::ONE - tau - r + (tau * r).scale(2));
        self.at.push(r);
        r
    }
}

/// `eq` of the coordinates after the first, from `eq` of all of them.
fn halved(e: &[E]) -> Vec<E> {
    e.par_chunks(2).with_min_len(1 << 10).map(|p| p.iter().copied().sum()).collect()
}

/// Values the rows' check ends on: the twelve words read, the value, the quotients, twice the carries, the constant, the three selectors, and
/// whether the row's equation is off.
const ENDS: usize = 20;

/// `β` as the rows' equation uses it.
struct AtBeta {
    b128: E,
    b256: E,
    modulus: E,
}

impl AtBeta {
    fn comb(&self, x0: E, x1: E, x2: E) -> E {
        x0 + self.b128 * x1 + self.b256 * x2
    }
    /// The part of degree two of `Dsig.LastProof.rowForm`, of the values in the order they are sent.
    fn square(&self, x: &[E; ENDS]) -> E {
        let [a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2, v, _, _, _, sv, cp, cm, _] = *x;
        let b02 = b0 + b2;
        a0 * self.comb(b0, b1, b2) + a1 * self.comb(b2, b02, b1) + a2 * self.comb(b1, b1 + b2, b02)
            - (cp + cm) * self.comb(c0 + d0, c1 + d1, c2 + d2)
            + cp * self.comb(b0, c0, d0)
            + cm * (c0 + d0)
            - sv * v
    }
    fn line(&self, x: &[E; ENDS]) -> E {
        self.modulus * x[13] + x[15] + self.comb(x[6] + x[9], x[7] + x[10], x[8] + x[11]) - x[14]
    }
}

/// The proof of `table` under `key`, for the program Lean wrote for its circuit.
pub fn prove(key: &Key, table: &[u8], statement: &[u64; WORDS]) -> Vec<u8> {
    prove_in(key, table, statement, &mut |_, _| (), &|drawn| drawn.sort())
}

/// The statement as the program reads it.
pub fn statement_bytes(statement: &[u64; WORDS]) -> Vec<u8> {
    statement.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// As `prove`. `told` is given each part as it ends, and the seconds it took; a part whose name starts with a space is within the part told
/// after it. The rows of each round are sent in the order `order` leaves them in; the program takes that of `sort`.
pub fn prove_in(key: &Key, table: &[u8], statement: &[u64; WORDS], told: &mut dyn FnMut(&str, f64), order: Order) -> Vec<u8> {
    prove_with(key, table, statement, told, order, |which, log, r| {
        let row = |j: usize, out: &mut [u32]| {
            let cells = &table[j << r.k..][..CODE_WORDS];
            out.iter_mut().zip(&which).for_each(|(o, w)| *o = cells[*w] as u32);
        };
        Ok(Committed::of(which.clone(), row, log, r.d, r.cap))
    }).unwrap()
}

fn prove_with<T: Tree>(
    key: &Key, table: &[u8], statement: &[u64; WORDS], told: &mut dyn FnMut(&str, f64), order: Order,
    commit: impl FnOnce(Vec<usize>, usize, &Round) -> Result<T, T::Error>,
) -> Result<Vec<u8>, T::Error> {
    let mut clock = Clock { told, last: std::time::Instant::now() };
    let (plan, nch) = (&key.plan, key.circuit.nch);
    let (k, n) = (plan.k, ROW + plan.k);
    let rows = 1usize << k;
    assert_eq!(table.len(), 1 << n);
    let gates: Vec<_> = (0..rows).map(|r| key.circuit.gate(r)).collect();
    let mut wire = Wire { state: key.name, out: vec![] };
    let k0 = plan.rounds[0].k;
    assert_eq!(1 << k0, CODE_WORDS);

    wire.take(&statement_bytes(statement));
    let which: Vec<usize> = (0..CODE_WORDS).filter(|w| w % 32 < FIXED).collect();
    let tree = commit(which, n - k0, &plan.rounds[0])?;
    wire.send(&tree.root());
    tree.report(&mut clock);
    clock.part("the table's code and tree");
    // `Σ_r eq(ζ, r) T(·, r)`, which the opening sums again.
    let zeta = powers(wire.challenge(), n);
    let (zeta_cells, zeta_rows) = (eq_table(&zeta[..ROW]), eq_table(&zeta[ROW..]));
    let zeta_sums = tree.along(table, &zeta_rows)?;
    wire.send_elements(&[zeta_sums.iter().zip(&zeta_cells).map(|(a, b)| *a * *b).sum()]);
    let beta = wire.challenge();
    clock.part("its value at a random point");

    // The cells.
    let tau: Vec<E> = (0..n).map(|_| wire.draw()).collect();
    let sorted = if table.par_iter().all(|d| (*d as u32) < BASE) { 3 } else { 0 };
    let (z, _) = cells(&tree, table, &tau, sorted, &mut wire)?;
    clock.part("the cells' check");

    // The rows, at `β`.
    let mut xi = vec![wire.challenge()];
    (1..4).for_each(|_| xi.push(wire.draw()));
    let rho: Vec<E> = (0..k).map(|_| wire.draw()).collect();
    let betas: Vec<E> = std::iter::successors(Some(E::ONE), |x| Some(*x * beta)).take(65).collect();
    let b64 = betas[64];
    let b128 = b64 * b64;
    let at_beta = AtBeta { b128, b256: b128 * b128, modulus: b64 + betas[4] + betas[3] + betas[1] + E::ONE };
    let comb = |x: [E; 3]| at_beta.comb(x[0], x[1], x[2]);
    // From the table in host memory on either prover: read back from the device they are 192 MiB at k = 18, which took longer
    // than making them here, and here they leave the words in cache for the rows' and the reads' checks.
    let words = blocks_at(table, &betas[..64]);
    clock.part(" the words at beta");
    // Twice the carries: the weight of each of a row's blocks 6 to 25.
    let mut carry = [E::ZERO; 32];
    for (e, by) in [E::ONE, b128, at_beta.b256].into_iter().enumerate() {
        for j in 0..3 {
            carry[6 + 6 * e + 2 * j] = by.scale(2 * BASE.pow(j as u32));
            carry[7 + 6 * e + 2 * j] = (by * b64).scale(2 * BASE.pow(j as u32));
        }
        if e > 0 {
            carry[23 + e] = (by * betas[32]).scale(2 * BASE.pow(3));
        }
    }
    let mut values: Vec<[E; ENDS]> = gates
        .par_iter()
        .enumerate()
        .map(|(r, g)| {
            let own = &words[32 * r..32 * r + 32];
            let flag = |u: usize| E::base(table[(r << ROW) + 31 + 32 * u] as u32);
            let mut x = [E::ZERO; ENDS];
            (0..12).for_each(|j| x[j] = words[g.addr[j / 3] as usize + j % 3]);
            x[12] = comb([own[0], own[1], own[2]]);
            x[13] = comb([own[3], own[4], own[5]]);
            x[14] = (6..26).map(|b| carry[b] * own[b]).sum();
            x[15] = own[FIXED];
            (0..3).for_each(|u| x[16 + u] = flag(u));
            x[19] = flag(RAW);
            x
        })
        .collect();
    let mut rounds = EqRounds::new(&rho);
    let mut e = halved(&eq_table(&rho));
    for _ in 0..k {
        // The equation, of degree two in the round's variable, times what is left of a row that is on.
        let q = values
            .par_chunks_exact(2)
            .zip(&e)
            .with_min_len(1 << 6)
            .map(|(x, e)| {
                let d: [E; ENDS] = std::array::from_fn(|i| x[1][i] - x[0][i]);
                let (on, by) = ((E::ONE - x[0][19]) * *e, d[19] * *e);
                if on == E::ZERO && by == E::ZERO {
                    return [E::ZERO; 4];
                }
                let (a0, a2) = (at_beta.square(&x[0]) + at_beta.line(&x[0]), at_beta.square(&d));
                let a1 = at_beta.square(&x[1]) + at_beta.line(&x[1]) - a0 - a2;
                [a0 * on, a1 * on - a0 * by, a2 * on - a1 * by, E::ZERO - a2 * by]
            })
            .reduce(|| [E::ZERO; 4], |a, b| std::array::from_fn(|i| a[i] + b[i]));
        let x = rounds.round(&q, &mut wire);
        values = values
            .par_chunks_exact(2)
            .with_min_len(1 << 6)
            .map(|p| std::array::from_fn(|i| p[0][i] + (p[1][i] - p[0][i]) * x))
            .collect();
        e = halved(&e);
    }
    let r = rounds.at;
    wire.send_elements(&values[0]);
    drop(values);
    clock.part("the rows' check");

    // The rows that hash.
    let hashed = tree.hashed(table, k, sorted != 0, &mut wire, clock.told)?;
    // The lanes' columns: the cells of words 0 to 2 of the 64 rows from `left` on are those of the rows from `right` on, row and place
    // exchanged. Both sides at one point: its first six coordinates the row of the one and the place of the other.
    let columns = key.circuit.lanes.map(|(_, right)| {
        let (left, right) = (key.circuit.hashing.base as usize, right as usize);
        let mut kappa = vec![wire.challenge()];
        (1..14).for_each(|_| kappa.push(wire.draw()));
        let (first, second, word) = (eq_table(&kappa[..6]), eq_table(&kappa[6..12]), eq_table(&kappa[12..]));
        let sums = [along_rows(&table[left << ROW..], &first), along_rows(&table[right << ROW..], &second)];
        let of = |by: &[E]| (0..1 << ROW).map(|c| if c % 32 < 3 { by[c / 32] * word[c % 32] } else { E::ZERO }).collect::<Vec<E>>();
        let cells = [of(&second), of(&first)];
        wire.send_elements(&[sums[0].iter().zip(&cells[0]).map(|(a, b)| *a * *b).sum()]);
        let rows = [[vec![E::ZERO; left], first].concat(), [vec![E::ZERO; right], second].concat()];
        (rows, cells, sums)
    });
    clock.part("the hashing's check");

    // The reads. Slot `t` and word `i` have the power `μ^(3 t + i)`, so the sum over addresses is of one product.
    let mu = wire.challenge();
    let mus: Vec<E> = std::iter::successors(Some(E::ONE), |x| Some(*x * mu)).take(12).collect();
    let er = eq_table(&r);
    let mut readers = vec![E::ZERO; 32 * rows];
    for (g, e) in gates.iter().zip(&er) {
        (0..4).for_each(|t| readers[g.addr[t] as usize] = readers[g.addr[t] as usize] + mus[3 * t] * *e);
    }
    let mut read: Vec<E> = (0..32 * rows)
        .into_par_iter()
        .with_min_len(1 << 10)
        .map(|s| (0..3).filter(|i| s % 32 + i < 32).map(|i| mus[i] * words[s + i]).sum())
        .collect();
    let mut s = vec![];
    for _ in 0..k + BLOCKS {
        wire.send_elements(&round2(&readers, &read));
        let x = wire.challenge();
        s.push(x);
        fold(&mut readers, x);
        fold(&mut read, x);
    }
    let (es_low, es) = (eq_table(&s[..BLOCKS]), eq_table(&s[BLOCKS..]));
    let slots = gates
        .par_iter()
        .zip(&er)
        .with_min_len(1 << 10)
        .map(|(g, e)| g.addr.map(|a| es_low[a as usize % 32] * es[a as usize / 32] * *e))
        .reduce(|| [E::ZERO; 4], |a, b| std::array::from_fn(|t| a[t] + b[t]));
    let by_block = words
        .par_chunks_exact(32)
        .zip(&es)
        .with_min_len(1 << 6)
        .fold(|| [E::ZERO; 32], |a, (w, e)| std::array::from_fn(|b| a[b] + w[b] * *e))
        .reduce(|| [E::ZERO; 32], |a, b| std::array::from_fn(|i| a[i] + b[i]));
    let three: [E; 3] = std::array::from_fn(|i| (0..32 - i).map(|b| es_low[b] * by_block[b + i]).sum());
    wire.send_elements(&[&slots[..], &three].concat());
    drop(words);
    clock.part("the reads' check");

    // The wires. `pairs[c][j]`: `eq` of pair `c` of the coordinates of `s` at `j`; a coordinate `s` does not have is zero.
    let nu = wire.challenge();
    let nus = [E::ONE, nu, nu * nu, nu * nu * nu];
    let pairs: Vec<[E; 4]> = (0..nch).map(|c| eq_table(&[s[2 * c], s.get(2 * c + 1).copied().unwrap_or(E::ZERO)]).try_into().unwrap()).collect();
    let digit = |a: u32, c: usize| (a >> (2 * c) & 3) as usize;
    // Slot by slot, a row's factors together, as `lanes` has a factor of a product.
    let as_factors: Vec<[E; 4]> = pairs.iter().map(|p| p.map(lanes::factor)).collect();
    let mut factors: Vec<Vec<E>> = (0..4)
        .map(|t| gates.par_iter().with_min_len(1 << 8).flat_map_iter(|g| (0..nch).map(|c| as_factors[c][digit(g.addr[t], c)]).collect::<Vec<_>>()).collect())
        .collect();
    let mut rounds = EqRounds::new(&r);
    let mut e = halved(&er);
    for _ in 0..k {
        const SOME: usize = 1 << 7;
        let mut q = vec![E::ZERO; nch + 1];
        for (factors, nu) in factors.iter().zip(&nus) {
            let sums = factors
                .par_chunks(2 * nch * SOME)
                .zip(e.par_chunks(SOME))
                .fold(|| vec![E::ZERO; nch + 1], |mut sums, (f, e)| {
                    lanes::products(f, nch, e, &mut sums);
                    sums
                })
                .reduce(|| vec![E::ZERO; nch + 1], |a, b| a.iter().zip(&b).map(|(a, b)| *a + *b).collect());
            q.iter_mut().zip(sums).for_each(|(q, s)| *q = *q + s * *nu);
        }
        let x = rounds.round(&interpolate(&q), &mut wire);
        for f in &mut factors {
            let mut next = vec![E::ZERO; f.len() / 2];
            next.par_chunks_mut(nch * SOME).zip(f.par_chunks(2 * nch * SOME)).for_each(|(o, f)| lanes::fold_rows(f, nch, x, o));
            *f = next;
        }
        e = halved(&e);
    }
    let r2 = rounds.at;
    wire.send_elements(&factors.concat().into_iter().map(lanes::plain).collect::<Vec<_>>());
    let gamma = wire.challenge();
    clock.part("the wires' check");

    // One linear function of the table for all the claims: a sum of functions of a row's cells, each times a function of the row.
    let g: Vec<E> = std::iter::successors(Some(E::ONE), |x| Some(*x * gamma)).take(16 + 4 * nch + READS).collect();
    let cell = |b: usize, u: usize| b + 32 * u;
    // The blocks' weights in the value and in the three words from an address, whose places weigh `β^u`.
    let value = |b: usize| [E::ONE, b128, at_beta.b256].get(b).copied().unwrap_or(E::ZERO);
    let places = |of: &dyn Fn(usize) -> E| {
        let blocks: Vec<E> = (0..32).map(of).collect();
        (0..1 << ROW).map(|c| blocks[c % 32] * betas[c / 32]).collect::<Vec<E>>()
    };
    let mut of_row = places(&|b| match b {
        0..3 => g[2] * value(b),
        3..6 => g[3] * value(b - 3),
        FIXED => g[5],
        _ => g[4] * carry[b],
    });
    (0..3).for_each(|u| of_row[cell(31, u)] = g[6 + u]);
    of_row[cell(31, RAW)] = g[13 + 4 * nch];
    let of_words = places(&|b| (0..3).filter(|i| b >= *i).map(|i| g[9 + i] * es_low[b - i]).sum());
    let mut of_wires = vec![E::ZERO; 1 << ROW];
    for (t, c, j) in (0..4).flat_map(|t| (0..nch).flat_map(move |c| (0..4).map(move |j| (t, c, j)))) {
        let at = 12 * t + c;
        of_wires[cell(28 + at / 16, 4 * (at % 16) + j)] = g[12 + nch * t + c] * pairs[c][j];
    }
    let of_public = places(&|b| g[12 + 4 * nch] * value(b));
    let public_rows: Vec<E> = [vec![E::ZERO; PUBLIC], eq_table(&xi)].concat();
    let z_cells: Vec<E> = eq_table(&z[..ROW]).iter().map(|e| *e * gamma).collect();
    let mut by_rows = vec![zeta_rows, eq_table(&z[ROW..]), er, es, eq_table(&r2), public_rows];
    let mut cells = vec![zeta_cells, z_cells, of_row, of_words, of_wires, of_public];
    let mut sums = vec![Some(zeta_sums), None, None, None, None, None];
    // The hashing's reads, after the others: each is a cell of a row at the check's point, or of the row one or two above it. The rows'
    // variables are a row's bits from the top.
    let reads = 14 + 4 * nch;
    let (words, places) = (eq_table(&hashed.point[k..k + 5]), eq_table(&hashed.point[k + 5..]));
    let mut of_reads = [(); 3].map(|_| vec![E::ZERO; 1 << ROW]);
    for j in 0..READS {
        for c in 0..1 << ROW {
            let (up, b, u) = hashed::read(j, c % 32, c / 32);
            of_reads[up][b + 32 * u] = of_reads[up][b + 32 * u] + g[reads + j] * words[c % 32] * places[c / 32];
        }
    }
    let at_rows = eq_table(&hashed.point[..k].iter().rev().copied().collect::<Vec<E>>());
    debug_assert_eq!(
        of_reads.iter().zip(&hashed.rows).flat_map(|(of, summed)| of.iter().zip(summed).map(|(a, b)| *a * *b)).sum::<E>(),
        (0..READS).map(|j| g[reads + j] * hashed.values[j]).sum::<E>(),
        "the reads' values are the table's by their weights"
    );
    for (up, (of, summed)) in of_reads.into_iter().zip(hashed.rows).enumerate() {
        // The first row is read by itself and by the rows that have it above them.
        let mut by = at_rows[up..].to_vec();
        by[0] = at_rows[..=up].iter().copied().sum();
        debug_assert!(along_rows(table, &by) == summed, "the table bound to a row is its rows by the point's weights");
        by_rows.push(by);
        cells.push(of);
        sums.push(Some(summed));
    }
    if let Some((rows, of, summed)) = columns {
        for (i, ((by, of), summed)) in rows.into_iter().zip(of).zip(summed).enumerate() {
            by_rows.push(by);
            cells.push(of.iter().map(|c| *c * g[reads + READS + i]).collect());
            sums.push(Some(summed));
        }
    }
    let mut terms = Vec::with_capacity(by_rows.len());
    for ((by, cells), sum) in by_rows.iter().zip(cells).zip(sums) {
        terms.push([match sum { Some(s) => s, None => tree.along(table, by)? }, cells]);
    }
    // With the first variables bound, a term's cells are the other places of each row.
    let weight = |cells: &[Vec<E>]| {
        let mut weight = vec![E::ZERO; 1 << (n - k0)];
        weight.par_chunks_exact_mut(1 << (ROW - k0)).enumerate().for_each(|(r, w)| {
            for (cells, by) in cells.iter().zip(&by_rows).filter(|(_, by)| r < by.len()) {
                w.iter_mut().zip(cells).for_each(|(w, c)| *w = *w + *c * by[r]);
            }
        });
        weight
    };
    clock.part("the weights");
    opening(plan, table, (tree, &key.fixed), terms, weight, wire, &mut clock, order)
}


#[cfg(feature = "vulkan")]
mod gpu;
#[cfg(feature = "vulkan")]
pub use gpu::{prove_gpu, prove_gpu_in};

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The hashing's check: its form is the equations of a cell, and its rounds are a sum-check of the form's sum over the cells.

use dsig_lastproof::circuit::{random, sample_hashed};
use dsig_lastproof::field::{E, P};
use dsig_lastproof::hashed::{PUBLIC, READS, alone, form, public, read};
use dsig_lastproof::hashing::{Kind, defect};

/// The reads of the table beside cell `u` of word `b` of row `r`, a row above the first being the first.
fn reads(table: &[u8], r: usize, b: usize, u: usize) -> [i128; READS] {
    std::array::from_fn(|j| {
        let (up, word, place) = read(j, b, u);
        table[(r.saturating_sub(up) << 11) + word + 32 * place] as i128
    })
}

/// The two equations of a cell, by the form.
fn equations(table: &[u8], r: usize, b: usize, u: usize) -> [i128; 2] {
    let w: [i128; PUBLIC] = std::array::from_fn(|j| public(j, b, u) as i128);
    let v = reads(table, r, b, u);
    let first = form(0, &w, &v);
    [first, form(1, &w, &v) - first]
}

fn element(x: i128) -> E {
    E::base(x.rem_euclid(P as i128) as u32)
}

fn eq_table(point: &[E]) -> Vec<E> {
    let mut t = vec![E::ONE];
    for r in point {
        let high: Vec<E> = t.iter().map(|x| *x * *r).collect();
        t.iter_mut().zip(&high).for_each(|(x, h)| *x = *x - *h);
        t.extend(high);
    }
    t
}

fn eq(a: &[E], b: &[E]) -> E {
    a.iter().zip(b).fold(E::ONE, |p, (x, y)| p * (E::ONE - *x - *y + (*x * *y).scale(2)))
}

/// The row of an index of the check: its low `k` bits, reversed.
fn row(k: usize, y: usize) -> usize {
    (0..k).fold(0, |r, i| r | (y >> i & 1) << (k - 1 - i))
}

/// The sum the check is of, from the cells' equations, and whether the rounds sent are a sum-check of it that ends on the form of the 42
/// values sent, each the table's read at the check's point.
fn checked(table: &[u8], k: usize) -> (E, bool) {
    let whole = checked_in(table, k, true);
    assert_eq!(whole, checked_in(table, k, false), "the first round on whole numbers, and in the field");
    whole
}

fn checked_in(table: &[u8], k: usize, digits: bool) -> (E, bool) {
    let n = 11 + k;
    let (lam, tau, sent, point) = alone(table, k, digits, [7; 32]);
    let weights = eq_table(&tau);
    let cell = |y: usize| (row(k, y & ((1 << k) - 1)), y >> k & 31, y >> (k + 5));
    let sum: E = (0..1usize << n)
        .map(|y| {
            let (r, b, u) = cell(y);
            let [first, second] = equations(table, r, b, u);
            weights[y] * (element(first) + lam * element(second))
        })
        .sum();
    let mut claim = sum;
    let mut sent = &sent[..];
    for (i, x) in point.iter().enumerate() {
        let degree = if i < k + 5 { 6 } else { 5 };
        let (c, rest) = sent.split_at(degree);
        sent = rest;
        // The coefficient of `X` is what makes the values at 0 and 1 sum to the claim.
        let linear = claim - c[0] - c.iter().copied().sum();
        let rest = c[1..].iter().rev().fold(E::ZERO, |s, c| s * *x + *c);
        claim = c[0] + *x * (linear + *x * rest);
    }
    assert_eq!(sent.len(), READS);
    // Each value sent is the read's extension at the point.
    let at_point = eq_table(&point);
    for (j, v) in sent.iter().enumerate() {
        let truth: E = (0..1usize << n)
            .map(|y| {
                let (r, b, u) = cell(y);
                at_point[y].scale(reads(table, r, b, u)[j] as u32)
            })
            .sum();
        assert_eq!(*v, truth, "read {j}");
    }
    let cells = eq_table(&point[k..]);
    let w: [E; PUBLIC] = std::array::from_fn(|j| (0..2048).filter(|c| public(j, c % 32, c / 32)).map(|c| cells[c]).sum());
    let v: [E; READS] = std::array::from_fn(|j| sent[j]);
    (sum, claim == eq(&tau, &point) * form(lam, &w, &v))
}

#[test]
fn the_form_is_the_equations() {
    let (c, streams) = sample_hashed(9, 200);
    let (table, _) = c.fill(&streams).unwrap();
    let mut next = random(5);
    let mut changed = table.clone();
    // Digits anywhere from the third row on, the fixed cells of the hashing among them.
    for _ in 0..1 << 14 {
        let at = (2 << 11) + next() as usize % (changed.len() - (2 << 11));
        changed[at] = (next() % 5) as u8;
    }
    for (t, holds) in [(&table, true), (&changed, false)] {
        let mut zero = true;
        for r in 2..1 << 9 {
            for x in 0..2048 {
                let d = defect(t, r, x % 32, x / 32);
                assert_eq!(equations(t, r, x % 32, x / 32), d.map(i128::from), "row {r}, word {}, place {}", x % 32, x / 32);
                zero &= d == [0; 2];
            }
        }
        assert_eq!(zero, holds);
    }
}

#[test]
fn the_rounds_are_of_the_cells_sum() {
    let k = 8;
    let (c, streams) = sample_hashed(k, 64);
    let (table, _) = c.fill(&streams).unwrap();
    let cell = |r: usize, b: usize, u: usize| (r << 11) + b + 32 * u;
    let base = c.hashing.base as usize;
    let schedule = c.hashing.schedule();
    let of = |kind: Kind| base + schedule.iter().position(|h| h.kind == kind).unwrap();
    assert_eq!(checked(&table, k), (E::ZERO, true), "the circuit's own table");
    // A cell of a state, a constant's bit, and a first state's cell that is no bit: its first equation holds and its second does not.
    let state = cell(of(Kind::Sigma), 7, 30);
    let constant = cell(of(Kind::Theta), 27, 0);
    let taken = (0..64).map(|u| cell(of(Kind::First), 2, u)).find(|at| table[*at] == 0).unwrap();
    for (at, to) in [(state, table[state] ^ 1), (constant, table[constant] ^ 1), (taken, 2)] {
        let mut t = table.clone();
        t[at] = to;
        let (sum, good) = checked(&t, k);
        assert!(sum != E::ZERO && good, "cell {at}");
    }
    let mut t = table.clone();
    t[taken] = 2;
    let d = defect(&t, of(Kind::First), 2, (taken >> 5) % 64);
    assert!(d[0] == 0 && d[1] != 0, "{d:?}");
}

/// Any table of digits, with rows of several kinds and of none, from the first row on.
#[test]
fn the_rounds_of_any_table() {
    let k = 6;
    let mut next = random(11);
    let mut table: Vec<u8> = (0..1 << (11 + k)).map(|_| (next() % 5) as u8).collect();
    // Most rows have one kind, as a circuit's have.
    for r in 0..1usize << k {
        if next() % 4 > 0 {
            [3, 4, 5, 6, 26, 27, 28].iter().for_each(|u| table[(r << 11) + 31 + 32 * u] = 0);
            if next() % 8 > 0 {
                table[(r << 11) + 31 + 32 * [3, 4, 5, 6, 26, 27, 28][next() as usize % 7]] = 1;
            }
        }
    }
    let (sum, good) = checked(&table, k);
    assert!(sum != E::ZERO && good);
}

/// `Σ_v eq(a, v) eq(b, v + amount)` over the `v` whose sum has no carry out of the coordinates, and over those whose sum has one: what
/// the program's `fShift` makes, a coordinate at a time.
fn shifted(a: &[E], b: &[E], amount: usize) -> [E; 2] {
    let mut f = [E::ONE, E::ZERO];
    for (i, (a, b)) in a.iter().zip(b).enumerate() {
        let ab = *a * *b;
        let (same, up, down) = (E::ONE - *a - *b + ab + ab, *b - ab, *a - ab);
        f = if amount >> i & 1 == 0 { [f[0] * same + f[1] * up, f[1] * down] } else { [f[0] * up, f[0] * down + f[1] * same] };
    }
    f
}

/// The weight of the 42 reads at the opening's point, read `j` by `γ^j`, in the closed form the program computes
/// (`SolanaLift.LastProof.hashWeightsG`), against its definition: each read's cell of the table, over all cells.
#[test]
fn the_reads_weight_in_closed_form() {
    use dsig_field::keccak::{PI_SRC, RHO};
    let k = 4;
    let n = 11 + k;
    let mut next = random(3);
    let mut element = || E(std::array::from_fn(|_| (next() % P as u64) as u32));
    let (zh, x): (Vec<E>, Vec<E>) = ((0..n).map(|_| element()).collect(), (0..n).map(|_| element()).collect());
    let gamma = element();
    let g: Vec<E> = std::iter::successors(Some(E::ONE), |p| Some(*p * gamma)).take(READS).collect();
    // By definition: the check's index `y` names a cell, a read moves it, and the opening's point has a cell's word, place and row in order.
    let (at_zh, at_x) = (eq_table(&zh), eq_table(&x));
    let mut truth = E::ZERO;
    for y in 0..1usize << n {
        let (r, b, u) = (row(k, y & ((1 << k) - 1)), y >> k & 31, y >> (k + 5));
        for j in 0..READS {
            let (up, word, place) = read(j, b, u);
            truth = truth + g[j] * at_zh[y] * at_x[word + 32 * place + 2048 * r.saturating_sub(up)];
        }
    }
    // In closed form. The rows: the point's coordinates in the order of a row's bits.
    let (xw, xp, xr) = (&x[..5], &x[5..11], &x[11..]);
    let (zw, zp) = (&zh[k..k + 5], &zh[k + 5..]);
    let c: Vec<E> = zh[..k].iter().rev().copied().collect();
    let first: E = xr.iter().map(|a| E::ONE - *a).fold(E::ONE, |p, a| p * a);
    let below: E = zh[..k - 1].iter().map(|a| E::ONE - *a).fold(E::ONE, |p, a| p * a);
    let rows = [eq(xr, &c), shifted(xr, &c, 1)[0] + first * below * (E::ONE - zh[k - 1]), shifted(xr, &c, 2)[0] + first * below];
    let (ew, ep) = (eq(zw, xw), eq(zp, xp));
    let (ezw, block) = (eq_table(zw), eq_table(xw));
    let columns: Vec<E> = (0..5).map(|c| (c..32).step_by(5).map(|b| ezw[b]).sum()).collect();
    let lanes: Vec<E> = (0..25).map(|l| ezw[l] + if l < 7 { ezw[25 + l] } else { E::ZERO }).collect();
    let plane = |y: usize| (0..5).map(|c| columns[c] * block[5 * y + c]).sum::<E>();
    let before: E = (0..5).map(|c| columns[c] * block[(c + 4) % 5]).sum();
    let after: E = (0..5).map(|c| columns[c] * block[(c + 1) % 5]).sum();
    let turned = |t: usize| {
        let f = shifted(xp, zp, t);
        f[0] + f[1]
    };
    let gs: Vec<E> = (0..25).map(|s| block[s] * turned(RHO[s] as usize)).collect();
    let hs: Vec<E> = (0..25).map(|l| (0..3).map(|i| g[i] * gs[PI_SRC[(l + i) % 5 + 5 * (l / 5)]]).sum()).collect();
    let chi: E = (0..25).map(|l| lanes[l] * hs[l]).sum();
    let chis = |y: usize| (0..5).map(|c| columns[c] * hs[5 * y + c]).sum::<E>();
    let (low, high) = (eq_table(&xp[..3]), eq_table(&xp[3..]));
    let padded: Vec<E> = zw.iter().copied().chain([E::ZERO]).collect();
    let flags = high[0] * (g[35] * low[3] + g[36] * low[4] + g[37] * low[5] + g[38] * low[6])
        + high[3] * (g[32] * low[1] + g[39] * low[2] + g[40] * low[3] + g[41] * low[4])
        + g[33] * shifted(&padded, xp, 8)[0]
        + g[34] * eq(zw, &xp[..5]) * xp[5];
    let own = ep * (g[0] * ew + g[7] * plane(2) + g[8] * before + g[26] * block[25] + g[27] * block[27]) + g[9] * after * turned(1) + flags * block[31];
    let up1 = ep * (g[1] * ew + (g[3] + g[10]) * plane(1) + g[4] * plane(2) + g[5] * plane(3) + g[6] * plane(4) + g[31] * block[25])
        + g[11] * chi
        + (1..5).map(|y| g[11 + 3 * y] * chis(y)).sum::<E>();
    let up2 = g[2] * ew * ep + g[28] * chi;
    assert_eq!(rows[0] * own + rows[1] * up1 + rows[2] * up2, truth);
}

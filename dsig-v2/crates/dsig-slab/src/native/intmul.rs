//! The multiplier's receiver: `Dsig.Verifier.IntMulC.receive` on unboxed field elements.
//!
//! The messages, draws, products and checks are the Lean definition's, in its order. The public
//! values are found otherwise where that is cheaper; each is the same field element:
//!
//! * a mask column's basis folds `sum_j eq(theta, j) basis(64 u + j)^(2^t)` are
//!   `Y^(u 2^t) prod_{b < 6} (1 + theta_b (1 + X^(2^(t + b))))`, since `basis(64 u + j) = Y^u X^j`
//!   (`IntMulC.basisTab` sums the 64 terms, each by `t` squarings);
//! * a weight of one set bit `2^k` has `g^(2^(k + s))` in the generator's table (`IntMulC.powTab`
//!   squares);
//! * a run word whose rows name the words of an arithmetic progression has the closed form of
//!   [`super::stride_sum`] in place of a sum over the rows (`IntMulC.gatherListed`).
use std::borrow::Cow;

use dsig_binfield::ext::mul_slice;
use dsig_binfield::poly::eq_table;
use dsig_binfield::{ChallengeField, GF2_64};
use dsig_field::par;

use super::{Eq, clog, eq_at, eq_points, quad_next, stride_closed, stride_sum};
use crate::hidden::Algebra;
use crate::intmul::{MulField, frobenius, pow_weight};
use crate::intmul_lean::Arena;

/// A run of a row: its bits, and its first word among the row's.
#[derive(Clone, Copy)]
struct Run {
    bits: usize,
    off: usize,
}

impl Run {
    fn words(&self) -> usize {
        self.bits.div_ceil(64)
    }
}

type Weight = [u64; 5];

struct Prod {
    weight: Weight,
    a: Run,
    b: Run,
}

struct Lin {
    weight: Weight,
    c: Run,
    /// The run's first leaf in the group's linear tree.
    leaf: usize,
}

/// Which words a group's rows name.
enum Rows<'a> {
    /// Row `x` names `words[x row_words ..]`.
    Listed(Cow<'a, [u64]>),
    /// Row `p 2^i + x` names `hi 2^(s + i) + x 2^s + template[p row_words ..]`.
    Strided { template: Cow<'a, [u64]>, s: usize, i: usize, hi: u64 },
}

struct Group<'a> {
    count: usize,
    prods: Vec<Prod>,
    lins: Vec<Lin>,
    rows: Rows<'a>,
    row_words: usize,
    /// The group's first product and first column among all groups'.
    prod0: usize,
    col0: usize,
    /// The columns, one per bit of every `b`.
    cols: usize,
    /// The depths of the variable-base and the linear tree.
    kb: usize,
    kc: usize,
}

/// A multiplier statement read from its words (`IntMulC`'s module doc, "The statement").
struct Plan<'a> {
    n: usize,
    m: usize,
    groups: Vec<Group<'a>>,
    prods: usize,
    cols: usize,
}

/// `max 1 (ceil(log2 x))` (`IntMulC.depth`).
fn depth(x: usize) -> usize {
    clog(x as u64).max(1) as usize
}

/// `words[at ..][.. len]`, zeros past the end; `None` when that is too long to lay out.
fn padded(words: &[u64], at: u64, len: u64) -> Option<Cow<'_, [u64]>> {
    let have = &words[words.len().min(at as usize)..];
    if len as usize <= have.len() {
        return Some(Cow::Borrowed(&have[..len as usize]));
    }
    (len < 1 << 24).then(|| {
        let mut out = have.to_vec();
        out.resize(len as usize, 0);
        Cow::Owned(out)
    })
}

impl<'a> Plan<'a> {
    /// The plan of `words`; `None` when `IntMulC.planOk` refuses them.
    fn new(words: &'a [u64]) -> Option<Self> {
        let rd = |i: u64| words.get(i as usize).copied().unwrap_or(0);
        let [n, m, gn, d] = [0, 1, 2, 3].map(rd);
        if n > 40 || m > 40 || !(1..1024).contains(&gn) || !(1..=5).contains(&d) {
            return None;
        }
        let weight = |at: u64| -> Weight { core::array::from_fn(|i| rd(at + i as u64)) };
        let mut groups = Vec::with_capacity(gn as usize);
        let (mut prod0, mut col0) = (0, 0);
        for g in 0..gn {
            let o = rd(4 + g);
            if o >= 1 << 40 {
                return None;
            }
            let [count, k, j, kind, at, s, i, hi, p] = core::array::from_fn(|u| rd(o + u as u64));
            if !(1..1024).contains(&k) || !(1..1024).contains(&j) || at >= 1 << 40 {
                return None;
            }
            let mut off = 0;
            let mut run = |bits: u64, most: u64| {
                (1..=most).contains(&bits).then(|| {
                    let r = Run { bits: bits as usize, off };
                    off += r.words();
                    r
                })
            };
            let mut prods = Vec::with_capacity(k as usize);
            for at in (0..k).map(|k| o + 9 + 7 * k) {
                prods.push(Prod { weight: weight(at), a: run(rd(at + 5), 64 * d)?, b: run(rd(at + 6), 64 * d)? });
            }
            let mut lins = Vec::with_capacity(j as usize);
            let mut leaf = 0;
            for at in (0..j).map(|j| o + 9 + 7 * k + 6 * j) {
                let c = run(rd(at + 5), 4096)?;
                lins.push(Lin { weight: weight(at), c, leaf });
                leaf += c.bits;
            }
            let row_words = off as u64;
            let rows = if kind == 0 {
                if count > 1 << n {
                    return None;
                }
                let rows = padded(words, at, count * row_words)?;
                if rows.iter().any(|&w| w >> m != 0) {
                    return None;
                }
                Rows::Listed(rows)
            } else {
                if kind != 1
                    || s > m
                    || i > n
                    || s + i > m
                    || p > 1 << (n - i)
                    || p >= 1 << 20
                    || count != p << i
                    || hi >> (m - s - i) != 0
                {
                    return None;
                }
                let template = padded(words, at, p * row_words)?;
                if template.iter().any(|&w| w >> s != 0) {
                    return None;
                }
                Rows::Strided { template, s: s as usize, i: i as usize, hi }
            };
            let cols = prods.iter().map(|p| p.b.bits).sum();
            groups.push(Group {
                count: count as usize,
                rows,
                row_words: off,
                prod0,
                col0,
                cols,
                kb: depth(cols),
                kc: depth(leaf),
                prods,
                lins,
            });
            prod0 += k as usize;
            col0 += cols;
        }
        Some(Self { n: n as usize, m: m as usize, groups, prods: prod0, cols: col0 })
    }
}

/// `IntMulC.planOk` of the statement `words`.
pub(crate) fn plan_ok(words: &[u64]) -> bool {
    Plan::new(words).is_some()
}

/// A finished batched tree reduction: every tree's leaf point (the row's coordinates, then its
/// leaf's) and claim.
struct Leaves<E, V> {
    points: Vec<Vec<E>>,
    claims: Vec<V>,
}

/// `IntMulC.cubicRounds`: `vars` rounds `[c0, c2, c3]` of message `tag` from `claim`, the linear
/// coefficient `claim + c2 + c3`.
fn cubic_rounds<E: MulField, A: Algebra<E>>(arena: &mut Arena<'_, A, E>, mut claim: A::V, vars: usize, tag: u64) -> (Vec<E>, A::V) {
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let [c0, c2, c3] = three(arena.take(tag, 3));
        let r = arena.challenge();
        claim = c0 + (claim + c2.clone() + c3.clone() + (c2 + c3 * r) * r) * r;
        point.push(r);
    }
    (point, claim)
}

/// `IntMulC.quadRounds`: `vars` rounds `[c0, c2]` of message `tag` from `claim`.
fn quad_rounds<E: MulField, A: Algebra<E>>(arena: &mut Arena<'_, A, E>, mut claim: A::V, vars: usize, tag: u64) -> (Vec<E>, A::V) {
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let msg = arena.take(tag, 2);
        let r = arena.challenge();
        claim = quad_next(claim, msg, r);
        point.push(r);
    }
    (point, claim)
}

fn three<V>(v: Vec<V>) -> [V; 3] {
    v.try_into().unwrap_or_else(|_| unreachable!("three values taken"))
}

fn one<V>(mut v: Vec<V>) -> V {
    v.pop().expect("one value taken")
}

/// `IntMulC.batch`: the trees of the depths `depths`, from the row point `point` and the roots
/// `claims`, reduced to their leaves; the rounds are message `tag`, the children `tag + 1`.
fn batch<E: MulField, A: Algebra<E>>(
    arena: &mut Arena<'_, A, E>,
    depths: &[usize],
    point: &[E],
    mut claims: Vec<A::V>,
    tag: u64,
) -> Leaves<E, A::V> {
    let mut point = point.to_vec();
    let mut points = vec![Vec::new(); depths.len()];
    for layer in 0..depths.iter().copied().max().unwrap_or(0) {
        let running: Vec<usize> = (0..depths.len()).filter(|&k| layer < depths[k]).collect();
        let pw = powers(arena.challenge(), depths.len());
        let zero = || A::V::from(E::ZERO);
        let claim = running.iter().fold(zero(), |v, &k| v + claims[k].clone() * pw[k]);
        let (mut next, claim) = cubic_rounds(arena, claim, point.len(), tag);
        let children = arena.take(tag + 1, 2 * running.len());
        let mut sum = zero();
        for (&k, ab) in running.iter().zip(children.chunks(2)) {
            sum = sum + arena.product(ab[0].clone(), ab[1].clone()) * pw[k];
        }
        arena.check(claim + sum * eq_points(&point, &next));
        let line = arena.challenge();
        next.push(line);
        point = next;
        for (&k, ab) in running.iter().zip(children.chunks(2)) {
            claims[k] = ab[0].clone() + (ab[1].clone() + ab[0].clone()) * line;
            if depths[k] == layer + 1 {
                points[k].clone_from(&point);
            }
        }
    }
    Leaves { points, claims }
}

/// `1, x, .., x^(n - 1)`.
fn powers<E: ChallengeField>(x: E, n: usize) -> Vec<E> {
    core::iter::successors(Some(E::ONE), |&p| Some(p * x)).take(n).collect()
}

/// `1 + g^(u 2^(shift + s))` for `s < count`, `u` the weight `w`.
fn leaves_plus_one<E: MulField>(w: &Weight, shift: usize, count: usize) -> Vec<E> {
    let limbs = &w[..E::WORDS];
    if limbs.iter().map(|x| x.count_ones()).sum::<u32>() == 1 {
        let k = limbs.iter().position(|&x| x != 0).map_or(0, |i| 64 * i + limbs[i].trailing_zeros() as usize);
        let g = E::g_pow2();
        return (0..count).map(|s| g[(k + shift + s) % E::BITS] ^ E::ONE).collect();
    }
    core::iter::successors(Some(frobenius::<E>(pow_weight(w), shift)), |x| Some(x.square())).take(count).map(|x| x ^ E::ONE).collect()
}

/// `IntMulC.runFold`: the weights at `theta` of the words of a run whose bit `s` has the
/// coefficient `eta coef[s]`, `eq_theta` the table of `theta`.
fn word_weights<E: MulField>(eq_theta: &[E], eta: E, coef: &[E]) -> Vec<E> {
    coef.chunks(64).map(|c| eta * E::dot(&eq_theta[..c.len()], c)).collect()
}

/// `IntMulC.runA`, `runC`: the word weights of a run whose bit `s` has the coefficient
/// `eta eq[s] (leaf_s + 1)`.
fn leaf_weights<E: MulField>(eq_theta: &[E], eta: E, eq: &[E], plus_one: &[E]) -> Vec<E> {
    let mut coef = vec![E::ZERO; plus_one.len()];
    mul_slice(&eq[..plus_one.len()], plus_one, &mut coef);
    word_weights(eq_theta, eta, &coef)
}

/// One run's part of the segment's gather: its rows' point, its first word in a row and its words'
/// weights.
struct Gather<'a, E> {
    point: &'a [E],
    off: usize,
    weights: Vec<E>,
}

/// Rows a worker sums at a time.
const ROWS: usize = 1 << 9;
/// Rows below which a progression is summed term by term.
const CLOSED_FROM: usize = 16;

impl Group<'_> {
    /// `IntMulC.gatherListed`, `gatherStrided` over the group's runs: the sum over the rows `x` and
    /// the runs' words of `weight eq(point, x) eq(rho, word)`.
    fn gather<E: MulField>(&self, rho: &[E], runs: &[Gather<'_, E>]) -> E {
        match &self.rows {
            Rows::Listed(rows) => self.gather_listed(rows, rho, runs),
            Rows::Strided { template, s, i, hi } => {
                let (lo, rest) = rho.split_at(*s);
                let (mid, high) = rest.split_at(*i);
                let lo = Eq::new(lo);
                let at: Vec<E> = template.iter().map(|&w| lo.at(w)).collect();
                let sum = runs.iter().fold(E::ZERO, |acc, run| {
                    let (inst, tmpl) = run.point.split_at(*i);
                    let tmpl = Eq::new(tmpl);
                    let rows = at.chunks(self.row_words).enumerate().fold(E::ZERO, |v, (p, row)| {
                        v ^ tmpl.at(p as u64) * E::dot(&run.weights, &row[run.off..run.off + run.weights.len()])
                    });
                    acc ^ eq_points(inst, mid) * rows
                });
                eq_at(high, *hi) * sum
            }
        }
    }

    fn gather_listed<E: MulField>(&self, rows: &[u64], rho: &[E], runs: &[Gather<'_, E>]) -> E {
        if self.count == 0 {
            return E::ZERO;
        }
        let mut acc = E::ZERO;
        // The words with no closed form: their run and place in a row.
        let mut open: Vec<(usize, usize, E)> = Vec::new();
        for (k, run) in runs.iter().enumerate() {
            for (u, &w) in run.weights.iter().enumerate() {
                let col = run.off + u;
                match self.progression(rows, col) {
                    Some((base, stride)) if stride_closed(run.point.len(), rho.len(), base, stride, self.count as u64) => {
                        acc ^= w * stride_sum(run.point, rho, base, stride, self.count as u64);
                    }
                    _ => open.push((k, col, w)),
                }
            }
        }
        if open.is_empty() {
            return acc;
        }
        // One table while that costs less than a product a word.
        let words = open.len() * self.count;
        let at = if rho.len() <= 16 && 1 << rho.len() <= words { Eq { parts: vec![(0, eq_table(rho))] } } else { Eq::new(rho) };
        // Runs of one point (every `b`) share its table.
        let mut points: Vec<(&[E], Vec<E>)> = Vec::new();
        let table: Vec<usize> = runs
            .iter()
            .enumerate()
            .map(|(k, run)| {
                if !open.iter().any(|o| o.0 == k) {
                    return usize::MAX;
                }
                points.iter().position(|p| core::ptr::eq(p.0, run.point)).unwrap_or_else(|| {
                    points.push((run.point, eq_table(run.point)));
                    points.len() - 1
                })
            })
            .collect();
        let chunks = self.count.div_ceil(ROWS);
        let parts = par::map_range(chunks * open.len(), 1, |task| {
            let (k, col, w) = open[task / chunks];
            let from = task % chunks * ROWS;
            let to = self.count.min(from + ROWS);
            let mut here = [E::ZERO; ROWS];
            let mut factor = [E::ZERO; ROWS];
            let mut product = [E::ZERO; ROWS];
            let len = to - from;
            let named = || rows[from * self.row_words + col..].iter().step_by(self.row_words).take(len);
            for (q, (shift, t)) in at.parts.iter().enumerate() {
                let out = if q == 0 { &mut here } else { &mut factor };
                out.iter_mut().zip(named()).for_each(|(o, &word)| *o = t[(word >> shift) as usize & (t.len() - 1)]);
                if q > 0 {
                    mul_slice(&here[..len], &factor[..len], &mut product[..len]);
                    core::mem::swap(&mut here, &mut product);
                }
            }
            if at.parts.is_empty() {
                here[..len].fill(E::ONE);
            }
            w * E::dot(&points[table[k]].1[from..to], &here[..len])
        });
        parts.into_iter().fold(acc, |v, x| v ^ x)
    }

    /// `(base, stride)` when word `col` of row `x` is `base + x stride` in every row, of rows enough
    /// for the closed form to pay.
    fn progression(&self, rows: &[u64], col: usize) -> Option<(u64, u64)> {
        if self.count < CLOSED_FROM {
            return None;
        }
        let (base, next) = (rows[col], rows[self.row_words + col]);
        let stride = next.checked_sub(base)?;
        let mut want = base;
        rows[col..]
            .iter()
            .step_by(self.row_words)
            .all(|&w| {
                let ok = w == want;
                want = want.wrapping_add(stride);
                ok
            })
            .then_some((base, stride))
    }
}

/// `IntMulC.receive` for the statement `words` on `arena`, from an empty scratch list and point:
/// the token after it. The scratch list holds what the Lean definition's ends with: the segment's
/// value, the mask's, `theta`, `rho_w`, `theta`, `rho_m`.
pub(crate) fn receive<E: MulField, A: Algebra<E>>(words: &[u64], arena: &mut Arena<'_, A, E>) -> u64 {
    let Some(plan) = Plan::new(words) else { return arena.fail() };
    let (n, m, gn, kn, lb) = (plan.n, plan.m, plan.groups.len(), plan.prods, plan.cols);
    let d = E::WORDS;
    let zero = || A::V::from(E::ZERO);

    // 1. The roots and the first batch: per group its variable-base tree, then its linear one.
    let r0 = draws(arena, n);
    let roots = arena.take(0, gn);
    let depths: Vec<usize> = plan.groups.iter().flat_map(|g| [g.kb, g.kc]).collect();
    let trees = batch(arena, &depths, &r0, roots.iter().flat_map(|y| [y.clone(), y.clone()]).collect(), 10);

    // 2. The columns, in the clear, and each group's mask claim `A_g`.
    let columns = arena.take_public(3, lb);
    let eq_v: Vec<Vec<E>> = (0..gn).map(|g| eq_table(&trees.points[2 * g][n..])).collect();
    let mask_claims: Vec<A::V> = plan
        .groups
        .iter()
        .enumerate()
        .map(|(g, grp)| {
            let eq = &eq_v[g][..grp.cols];
            let fold = eq.iter().fold(E::dot(eq, &columns[grp.col0..grp.col0 + grp.cols]), |v, &x| v ^ x);
            trees.claims[2 * g].clone() + A::V::from(E::ONE ^ fold)
        })
        .collect();

    // 3. The Frobenius step.
    let gamma = draws(arena, depth(lb));
    let mask_sum = one(arena.take(4, 1));
    let eq_gamma = eq_table(&gamma);
    let mut twisted = vec![E::ZERO; lb];
    for (grp, p) in plan.groups.iter().flat_map(|g| g.prods.iter().scan(g.col0, |at, p| Some((core::mem::replace(at, *at + p.b.bits), p)))) {
        for i in 0..p.b.bits {
            twisted[grp + i] = frobenius_by(columns[grp + i], p.b.bits - 1 - i);
        }
    }
    let claim = mask_sum.clone() + A::V::from(E::dot(&eq_gamma[..lb], &twisted));
    let (r2, claim) = cubic_rounds(arena, claim, n, 6);
    let finals = arena.take(5, 2 * kn);
    let (base_evals, b_sums) = finals.split_at(kn);
    // `W_c(r2) = eq(gamma, c) eq(r1_g^(2^twist_c), r2)`.
    let mut column_weights = eq_gamma[..lb].to_vec();
    for (g, grp) in plan.groups.iter().enumerate() {
        let most = grp.prods.iter().map(|p| p.b.bits).max().unwrap_or(0);
        let mut r1 = trees.points[2 * g][..n].to_vec();
        let twists: Vec<E> = (0..most)
            .map(|_| {
                let v = eq_points(&r1, &r2);
                r1.iter_mut().for_each(|x| *x = x.square());
                v
            })
            .collect();
        let mut at = grp.col0;
        for p in &grp.prods {
            column_weights[at..at + p.b.bits].iter_mut().zip(twists[..p.b.bits].iter().rev()).for_each(|(w, &t)| *w *= t);
            at += p.b.bits;
        }
    }
    let mut sum = A::V::from(column_weights.iter().fold(E::ZERO, |v, &w| v ^ w));
    for (abar, b) in base_evals.iter().zip(b_sums) {
        sum = sum + arena.product(b.clone(), abar.clone() + A::V::from(E::ONE));
    }
    arena.check(claim + sum);

    // 4. The second batch: the products' bases.
    let depths: Vec<usize> = plan.groups.iter().flat_map(|g| g.prods.iter().map(|p| depth(p.a.bits))).collect();
    let bases = batch(arena, &depths, &r2, base_evals.to_vec(), 12);

    // 5. The bit batching, the claims in the order of the powers of `eta`: the bases' leaves, the
    // linear trees', the `B_k`, the `A_g` and the mask's sum `Q`.
    let eta = powers(arena.challenge(), 2 * kn + 2 * gn + 1);
    let plus_one = |v: &A::V| v.clone() + A::V::from(E::ONE);
    let claims = (bases.claims.iter().map(plus_one))
        .chain((0..gn).map(|g| plus_one(&trees.claims[2 * g + 1])))
        .chain(b_sums.iter().cloned())
        .chain(mask_claims)
        .chain([mask_sum]);
    let target = claims.zip(&eta).fold(zero(), |v, (c, &e)| v + c * e);
    let (theta, claim) = quad_rounds(arena, target, 6, 16);

    // 6. The split and the segment's gather.
    let mask_part = one(arena.take(19, 1));
    let (rho_w, claim) = quad_rounds(arena, claim + mask_part.clone(), m, 17);
    let seg_val = one(arena.take(18, 1));
    let eq_theta = eq_table(&theta);
    let omega = if arena.failed() {
        E::ZERO
    } else {
        plan.groups.iter().enumerate().fold(E::ZERO, |acc, (g, grp)| {
            let mut runs = Vec::with_capacity(2 * grp.prods.len() + grp.lins.len());
            let mut col = grp.col0;
            for (k, p) in grp.prods.iter().enumerate() {
                let kg = grp.prod0 + k;
                let (row, leaf) = bases.points[kg].split_at(n);
                let g = leaves_plus_one(&p.weight, p.b.bits - 1, p.a.bits);
                runs.push(Gather { point: row, off: p.a.off, weights: leaf_weights(&eq_theta, eta[kg], &eq_table(leaf), &g) });
                let coef = &column_weights[col..col + p.b.bits];
                runs.push(Gather { point: &r2, off: p.b.off, weights: word_weights(&eq_theta, eta[kn + gn + kg], coef) });
                col += p.b.bits;
            }
            let (row, leaf) = trees.points[2 * g + 1].split_at(n);
            let eq = eq_table(leaf);
            for l in &grp.lins {
                let h = leaves_plus_one(&l.weight, 0, l.c.bits);
                runs.push(Gather { point: row, off: l.c.off, weights: leaf_weights(&eq_theta, eta[kn + g], &eq[l.leaf..], &h) });
            }
            acc ^ grp.gather(&rho_w, &runs)
        })
    };
    arena.check(claim + seg_val.clone() * omega);

    // 7. The mask's gather.
    let (rho_m, claim) = quad_rounds(arena, mask_part, depth(d * lb), 20);
    let mask_val = one(arena.take(21, 1));
    let omega = if arena.failed() { E::ZERO } else { mask_gather(&plan, &theta, &rho_m, &eta[2 * kn + gn..], &eq_v, &eq_gamma) };
    arena.check(claim + mask_val.clone() * omega);

    arena.push_carried(seg_val);
    let mut t = arena.push_carried(mask_val);
    for &x in theta.iter().chain(&rho_w).chain(&theta).chain(&rho_m) {
        t = arena.push_public(x);
    }
    t
}

fn draws<E: MulField, A: Algebra<E>>(arena: &mut Arena<'_, A, E>, n: usize) -> Vec<E> {
    (0..n).map(|_| arena.challenge()).collect()
}

/// `x^(2^j)`.
fn frobenius_by<E: MulField>(x: E, j: usize) -> E {
    frobenius(if j < 64 { x } else { x.frobenius(j / 64) }, j % 64)
}

/// `IntMulC.omegaMask`: the sum over the columns `c = c0 + i` of a product of `b` bits and over
/// `u < d` of `eq(rho_m, d c + u) (eta_g eq_v[i0 + i] fold(0, u) + eta_c eq(gamma, c) fold(b - 1 - i, u))`,
/// `fold(t, u)` the basis folds of the module doc; `eta` holds the `eta_g`, then `eta_c`.
fn mask_gather<E: MulField>(plan: &Plan<'_>, theta: &[E], rho_m: &[E], eta: &[E], eq_v: &[Vec<E>], eq_gamma: &[E]) -> E {
    let d = E::WORDS;
    let most = plan.groups.iter().flat_map(|g| &g.prods).map(|p| p.b.bits).max().unwrap_or(0);
    // `x[t] = X^(2^t)`.
    let x: Vec<GF2_64> = core::iter::successors(Some(GF2_64(2)), |&x| Some(x * x)).take(most + 6).collect();
    let mut y = E::Y;
    let mut folds = Vec::with_capacity(d * most);
    for t in 0..most {
        let mut v = theta.iter().zip(&x[t..]).fold(E::ONE, |v, (&th, &x)| v * (E::ONE ^ th.mul_gf64(GF2_64(x.0 ^ 1))));
        for _ in 0..d {
            folds.push(v);
            v *= y;
        }
        y = y.square();
    }
    let eq_m = eq_table(rho_m);
    let fold = |t: usize, c: usize| E::dot(&folds[d * t..d * (t + 1)], &eq_m[d * c..d * (c + 1)]);
    let at_zero: Vec<E> = (0..plan.cols).map(|c| fold(0, c)).collect();
    let mut twisted = Vec::with_capacity(plan.cols);
    for p in plan.groups.iter().flat_map(|g| &g.prods) {
        for i in 0..p.b.bits {
            twisted.push(fold(p.b.bits - 1 - i, twisted.len()));
        }
    }
    let of_groups = plan.groups.iter().enumerate().fold(E::ZERO, |v, (g, grp)| {
        v ^ eta[g] * E::dot(&eq_v[g][..grp.cols], &at_zero[grp.col0..grp.col0 + grp.cols])
    });
    of_groups ^ eta[plan.groups.len()] * E::dot(&eq_gamma[..plan.cols], &twisted)
}

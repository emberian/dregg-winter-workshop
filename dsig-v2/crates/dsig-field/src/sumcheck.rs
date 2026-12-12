//! Canonical univariate-evaluation sumcheck verifier and generic multilinear provers.
//!
//! Wire convention: a degree-`d` round polynomial `p` over [`Field`] `F` is sent as the `d`
//! evaluations `[p(node_0), p(node_2), ..., p(node_d)]` where `node_i = F::domain_node(i)`;
//! `p(node_1) = p(1) = claim - p(0)` is derived by the verifier from the running hypercube sum.
//! Variables bind little-endian (variable `0` first, folding adjacent pairs `(v[2j], v[2j+1])`).

use crate::field::{Field, FromXof};
#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use crate::par;
use crate::poly::{eq_table, fold, interpolate_at};
use crate::transcript::WordChannel;
#[cfg(test)]
use crate::transcript::Transcript;

/// Default transcript label for round messages.
pub const DEFAULT_ROUND_LABEL: &[u8] = b"sumcheck/round";

/// Largest product degree supported by the stack-allocated product kernel (`MAX_DEGREE - 1`).
pub const MAX_DEGREE: usize = 32;

/// Compress `[p(node_0), p(node_1), p(node_2), ..., p(node_d)]` to `[p(node_0), p(node_2), ..., p(node_d)]`.
pub fn encode_round_evals<F: Field>(full_evals: &[F]) -> Vec<F> {
    assert!(full_evals.len() >= 2);
    let mut msg = Vec::with_capacity(full_evals.len() - 1);
    msg.push(full_evals[0]);
    msg.extend_from_slice(&full_evals[2..]);
    msg
}

/// Expand `[p(0), p(node_2), ..., p(node_d)]` with `p(1) = claim - p(0)`.
pub fn decode_round_evals<F: Field>(claim: F, msg: &[F], degree: usize) -> Option<Vec<F>> {
    if msg.len() != degree || degree == 0 {
        return None;
    }
    let mut evals = Vec::with_capacity(degree + 1);
    evals.push(msg[0]);
    evals.push(claim - msg[0]);
    evals.extend_from_slice(&msg[1..]);
    Some(evals)
}

/// Absorb one prover round (`[p(0), p(node_2..=node_d)]`) under `label` and draw challenge `r`.
pub fn prover_round<F: Field + FromXof, T: WordChannel>(
    t: &mut T,
    label: &[u8],
    full_evals: &[F],
) -> (Vec<F>, F) {
    let msg = encode_round_evals(full_evals);
    t.absorb_field(label, &msg);
    let r = t.challenge();
    (msg, r)
}

/// Verify shape of one round `msg`, absorb under `label`, squeeze `r`, and evaluate `(p(r), r)`.
pub fn verifier_round<F: Field + FromXof, T: WordChannel>(
    t: &mut T,
    label: &[u8],
    claim: F,
    msg: &[F],
    degree: usize,
) -> Option<(F, F)> {
    if msg.len() != degree || degree == 0 {
        return None;
    }
    t.absorb_field(label, msg);
    let r = t.challenge();
    Some((reduce_round(claim, msg, degree, r)?, r))
}

/// Replay `vars` sumcheck rounds against `claim`; returns `(point, reduced_claim)`.
pub fn verify_rounds<F: Field + FromXof, T: WordChannel>(
    t: &mut T,
    label: &[u8],
    mut claim: F,
    msgs: &[Vec<F>],
    vars: usize,
    degree: usize,
) -> Option<(Vec<F>, F)> {
    if msgs.len() != vars {
        return None;
    }
    let mut point = Vec::with_capacity(vars);
    for msg in msgs {
        let (next, r) = verifier_round(t, label, claim, msg, degree)?;
        claim = next;
        point.push(r);
    }
    Some((point, claim))
}

/// The round message `[p(node_0), p(node_2), ..., p(node_degree)]` of
/// `p(X) = sum_{x'} f(T_0(X, x'), ..., T_{k-1}(X, x'))`, for `f` of total degree `<= degree`.
/// The node-1 evaluation is never computed; the verifier derives it from the claim.
pub fn multivariate_message<F: Field>(
    tables: &[Vec<F>],
    degree: usize,
    f: &(impl Fn(&[F]) -> F + Sync),
) -> Vec<F> {
    assert!(degree >= 1 && !tables.is_empty());
    let k = tables.len();
    crate::traffic::pass::<F>(tables[0].len(), k, 0);
    // `f` is a whole gate polynomial per point (a pointer link's row summand is dozens of
    // extension products): 64 pairs already outweigh a dispatch, and late rounds still split.
    par::fold_range(
        tables[0].len() / 2,
        64,
        || (vec![F::ZERO; degree], vec![F::ZERO; k], vec![F::ZERO; k], vec![F::ZERO; k]),
        |(mut acc, mut lo, mut diff, mut cur), j| {
            for (i, tab) in tables.iter().enumerate() {
                lo[i] = tab[2 * j];
                diff[i] = tab[2 * j + 1] - lo[i];
                cur[i] = tab[2 * j + 1];
            }
            acc[0] += f(&lo);
            for x in 2..=degree {
                for i in 0..k {
                    cur[i] = if F::INTEGER_NODES { cur[i] + diff[i] } else { lo[i] + diff[i].mul_node(x as u64) };
                }
                acc[x - 1] += f(&cur);
            }
            (acc, lo, diff, cur)
        },
        |(mut a, lo, diff, cur), (b, _, _, _)| {
            for (x, y) in a.iter_mut().zip(b) {
                *x += y;
            }
            (a, lo, diff, cur)
        },
    )
    .0
}

/// The round evaluations of `p(X) = sum_{x'} f(T_0(X, x'), ..., T_{k-1}(X, x'))` when the
/// caller evaluates `f` along a whole line at once (a batched gate polynomial shares work across
/// the nodes): `line(lo, step, out, work)` adds `f(lo + X step)` into `out[X]` for
/// `X = 0, 2, 3, ..., degree` and leaves `out[1]` alone; `work` is `work_len` scratch per worker.
/// Returns the `degree + 1` slots with slot 1 zero, for the caller to complete from its claim.
pub fn line_round_evals<F: Field>(
    tables: &[Vec<F>],
    degree: usize,
    work_len: usize,
    line: &(impl Fn(&[F], &[F], &mut [F], &mut [F]) + Sync),
) -> Vec<F> {
    assert!(!tables.is_empty());
    crate::traffic::pass::<F>(tables[0].len(), tables.len(), 0);
    line_round_evals_by(
        tables[0].len() / 2,
        tables.len(),
        degree,
        work_len,
        &|j, lo, step| {
            for (i, tab) in tables.iter().enumerate() {
                lo[i] = tab[2 * j];
                step[i] = tab[2 * j + 1] - lo[i];
            }
        },
        line,
    )
}

/// [`line_round_evals`] over `pairs` pairs of `k` tables that the caller reads itself:
/// `gather(j, lo, step)` writes `T_i[2j]` into `lo[i]` and `T_i[2j+1] - T_i[2j]` into `step[i]`.
/// The tables may then live in a smaller field, or be shared with other data, and are lifted pair
/// by pair instead of all at once.
pub fn line_round_evals_by<F: Field>(
    pairs: usize,
    k: usize,
    degree: usize,
    work_len: usize,
    gather: &(impl Fn(usize, &mut [F], &mut [F]) + Sync),
    line: &(impl Fn(&[F], &[F], &mut [F], &mut [F]) + Sync),
) -> Vec<F> {
    assert!(degree >= 1 && k > 0);
    par::fold_range(
        pairs,
        1,
        || (vec![F::ZERO; degree + 1], vec![F::ZERO; k], vec![F::ZERO; k], vec![F::ZERO; work_len]),
        |(mut acc, mut lo, mut step, mut work), j| {
            gather(j, &mut lo, &mut step);
            line(&lo, &step, &mut acc, &mut work);
            (acc, lo, step, work)
        },
        |(mut a, lo, step, work), (b, _, _, _)| {
            for (x, y) in a.iter_mut().zip(b) {
                *x += y;
            }
            (a, lo, step, work)
        },
    )
    .0
}

/// The round message `[p(node_0), p(node_2), ..., p(node_degree)]` of
/// `p(X) = sum_{x'} prod_i factors[i](X, x')`. `degree` may exceed `factors.len()` when the
/// caller adds a higher-degree term (a Libra mask) to the same message.
pub fn product_message<F: Field>(factors: &[Vec<F>], degree: usize) -> Vec<F> {
    assert!(!factors.is_empty() && degree >= factors.len().max(1));
    crate::traffic::pass::<F>(factors[0].len(), factors.len(), 0);
    assert!(degree < MAX_DEGREE, "product degree exceeds MAX_DEGREE");
    par::fold_range(
        factors[0].len() / 2,
        1 << 12,
        || vec![F::ZERO; degree],
        |mut acc, m| {
            let mut prods = [F::ONE; MAX_DEGREE];
            for f in factors {
                let (lo, hi) = (f[2 * m], f[2 * m + 1]);
                let diff = hi - lo;
                prods[0] *= lo;
                let mut cur = hi;
                for x in 2..=degree {
                    cur = if F::INTEGER_NODES { cur + diff } else { lo + diff.mul_node(x as u64) };
                    prods[x - 1] *= cur;
                }
            }
            for (a, p) in acc.iter_mut().zip(prods) {
                *a += p;
            }
            acc
        },
        |a, b| a.into_iter().zip(b).map(|(x, y)| x + y).collect(),
    )
}

/// The round message of the degree-2 product sumcheck `sum_x a(x) b(x)` in coefficient form:
/// `[c0, c2]` of `h(X) = c0 + c1 X + c2 X^2`, with `c1` left to the verifier
/// ([`quadratic_step`]). WHIR and the BitZ bridge send their rounds this way.
pub fn quadratic_message<F: Field>(a: &[F], b: &[F]) -> [F; 2] {
    const PAIRS: usize = 1 << 10;
    assert!(a.len() == b.len() && a.len().is_multiple_of(2));
    let n = a.len();
    crate::traffic::pass::<F>(n, 2, 0);
    par::fold_range(
        (n / 2).div_ceil(PAIRS),
        4,
        || [F::ZERO; 2],
        |mut acc, c| {
            let range = 2 * PAIRS * c..(2 * PAIRS * (c + 1)).min(n);
            let part = F::pair_products_c02(&a[range.clone()], &b[range]);
            acc[0] += part[0];
            acc[1] += part[1];
            acc
        },
        |x, y| [x[0] + y[0], x[1] + y[1]],
    )
}

/// [`Field::pair_products`] of two whole tables, split across the thread pool:
/// `[sum a_{2j} b_{2j}, sum a_{2j+1} b_{2j+1}, sum (a_{2j+1} - a_{2j}) (b_{2j+1} - b_{2j})]`.
pub fn pair_products<F: Field>(a: &[F], b: &[F]) -> [F; 3] {
    const PAIRS: usize = 1 << 10;
    assert!(a.len() == b.len() && a.len().is_multiple_of(2));
    let n = a.len();
    crate::traffic::pass::<F>(n, 2, 0);
    par::fold_range(
        (n / 2).div_ceil(PAIRS),
        4,
        || [F::ZERO; 3],
        |mut acc, c| {
            let range = 2 * PAIRS * c..(2 * PAIRS * (c + 1)).min(n);
            let part = F::pair_products(&a[range.clone()], &b[range]);
            for (x, y) in acc.iter_mut().zip(part) {
                *x += y;
            }
            acc
        },
        |mut x, y| {
            for (u, v) in x.iter_mut().zip(y) {
                *u += v;
            }
            x
        },
    )
}

/// The verifier's step for a [`quadratic_message`]: `c1 = claim - 2 c0 - c2` (so that
/// `h(0) + h(1) = claim`), and the next claim `h(r)`. In characteristic two `c1 = claim + c2`.
pub fn quadratic_step<F: Field>(claim: F, [c0, c2]: [F; 2], r: F) -> F {
    let c1 = claim - c0 - c0 - c2;
    c0 + r * (c1 + r * c2)
}

/// Bind the lowest variable of every table to `r`. The tables are folded side by side, one task
/// per run of tables (a table too short for [`fold`] to split is still one worker's job, not a
/// serial step).
pub fn bind<F: Field>(tables: &mut [Vec<F>], r: F) {
    par::for_each_chunk_mut(tables, 1, |_, part| {
        for tab in part {
            *tab = fold(tab, r);
        }
    });
}

/// The verifier's step for one round: given the running `claim`, a round `msg` of `degree`
/// (shape-checked) and its challenge `r`, the next claim `p(r)`.
pub fn reduce_round<F: Field>(claim: F, msg: &[F], degree: usize, r: F) -> Option<F> {
    Some(interpolate_at(&decode_round_evals(claim, msg, degree)?, r))
}

/// Prove `sum_{x in {0,1}^vars} f(T_0(x), ..., T_{k-1}(x))` with every round message handed
/// to `send`, which absorbs it into whatever transcript the caller keeps and returns the
/// round challenge. Returns `(challenge_point, final_table_values)`.
pub fn prove_multivariate_with<F: Field>(
    mut tables: Vec<Vec<F>>,
    degree: usize,
    f: impl Fn(&[F]) -> F + Sync,
    mut send: impl FnMut(&[F]) -> F,
) -> (Vec<F>, Vec<F>) {
    let vars = table_vars(&tables);
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let r = send(&multivariate_message(&tables, degree, &f));
        bind(&mut tables, r);
        point.push(r);
    }
    (point, tables.into_iter().map(|tab| tab[0]).collect())
}

/// Prove `sum_{x in {0,1}^vars} prod_i factors[i](x)` with every round message handed to
/// `send` (see [`prove_multivariate_with`]). Returns `(challenge_point, final_factor_values)`.
pub fn prove_product_with<F: Field>(mut factors: Vec<Vec<F>>, mut send: impl FnMut(&[F]) -> F) -> (Vec<F>, Vec<F>) {
    let vars = table_vars(&factors);
    let degree = factors.len();
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let r = send(&product_message(&factors, degree));
        bind(&mut factors, r);
        point.push(r);
    }
    (point, factors.into_iter().map(|f| f[0]).collect())
}

fn table_vars<F>(tables: &[Vec<F>]) -> usize {
    assert!(!tables.is_empty());
    let len = tables[0].len();
    assert!(len.is_power_of_two() && tables.iter().all(|tab| tab.len() == len));
    len.trailing_zeros() as usize
}

/// A `send` for [`prove_multivariate_with`]/[`prove_product_with`] on a transcript: absorb
/// under `label`, squeeze the challenge, and keep the message in `msgs`.
pub fn transcript_channel<'a, F: Field + FromXof, T: WordChannel>(
    t: &'a mut T,
    label: &'a [u8],
    msgs: &'a mut Vec<Vec<F>>,
) -> impl FnMut(&[F]) -> F + 'a {
    move |msg| {
        t.absorb_field(label, msg);
        msgs.push(msg.to_vec());
        t.challenge()
    }
}

/// Prove `sum_{x in {0,1}^vars} eval_fn(T_0(x), ..., T_{k-1}(x))` of degree `<= degree`.
/// Returns `(round_msgs, challenge_point, final_table_values)`.
pub fn prove_multivariate<F: Field + FromXof, T: WordChannel>(
    t: &mut T,
    label: &[u8],
    tables: Vec<Vec<F>>,
    degree: usize,
    eval_fn: impl Fn(&[F]) -> F + Sync,
) -> (Vec<Vec<F>>, Vec<F>, Vec<F>) {
    let mut msgs = Vec::new();
    let (point, finals) = prove_multivariate_with(tables, degree, eval_fn, transcript_channel(t, label, &mut msgs));
    (msgs, point, finals)
}

/// Prove `sum_{x in {0,1}^vars} [eq(eq_point, x) *] prod_i factors[i](x)`.
/// Returns `(round_msgs, challenge_point, final_factor_values)` (if `eq_point` is `Some`, its
/// folded value is NOT included in `final_factor_values`; callers evaluate `eq_eval` directly).
pub fn prove_product<F: Field + FromXof, T: WordChannel>(
    t: &mut T,
    label: &[u8],
    mut factors: Vec<Vec<F>>,
    eq_point: Option<&[F]>,
) -> (Vec<Vec<F>>, Vec<F>, Vec<F>) {
    let raw_k = factors.len();
    if let Some(ep) = eq_point {
        assert_eq!(1usize << ep.len(), factors[0].len());
        factors.push(eq_table(ep));
    }
    let mut msgs = Vec::new();
    let (point, mut finals) = prove_product_with(factors, transcript_channel(t, label, &mut msgs));
    finals.truncate(raw_k);
    (msgs, point, finals)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ext5::Ext5;
    use crate::fp::Fp;
    use crate::poly::{eq_eval, mle_eval};
    use crate::rng::SplitMix64;

    #[test]
    fn product_and_multivariate_sumcheck_round_trip() {
        let mut rng = SplitMix64::new(31);
        let tables: Vec<Vec<Ext5>> = (0..3).map(|_| (0..32).map(|_| rng.ext5()).collect()).collect();
        let eq_pt: Vec<Ext5> = (0..5).map(|_| rng.ext5()).collect();
        let eq_tab = eq_table(&eq_pt);
        let claim: Ext5 = (0..32)
            .map(|x| eq_tab[x] * tables[0][x] * tables[1][x] * tables[2][x])
            .sum();

        let (msgs, point, finals) =
            prove_product(&mut Transcript::new(b"sc"), DEFAULT_ROUND_LABEL, tables.clone(), Some(&eq_pt));
        let (vpoint, reduced) =
            verify_rounds(&mut Transcript::new(b"sc"), DEFAULT_ROUND_LABEL, claim, &msgs, 5, 4).unwrap();
        assert_eq!(point, vpoint);
        for (tab, fin) in tables.iter().zip(&finals) {
            assert_eq!(mle_eval(tab, &point), *fin);
        }
        assert_eq!(reduced, eq_eval(&eq_pt, &point) * finals.iter().copied().product::<Ext5>());

        // Wrong initial claim fails final oracle check.
        let (_, bad) =
            verify_rounds(&mut Transcript::new(b"sc"), DEFAULT_ROUND_LABEL, claim + Ext5::ONE, &msgs, 5, 4)
                .unwrap();
        assert_ne!(bad, reduced);

        // Multivariate degree-3 relation.
        let rel = |v: &[Ext5]| v[0] * v[1] * v[2] + v[1];
        let sum2: Ext5 = (0..32).map(|x| rel(&[tables[0][x], tables[1][x], tables[2][x]])).sum();
        let (msgs2, pt2, fin2) =
            prove_multivariate(&mut Transcript::new(b"mv"), b"mv/r", tables.clone(), 3, rel);
        let (vpt2, red2) = verify_rounds(&mut Transcript::new(b"mv"), b"mv/r", sum2, &msgs2, 5, 3).unwrap();
        assert_eq!(pt2, vpt2);
        assert_eq!(red2, rel(&fin2));
    }

    /// `p(node_x)` for the round polynomial of `sum_x' g(T(X, x'))`, summed term by term.
    fn brute_message<F: Field>(tables: &[Vec<F>], degree: usize, g: impl Fn(&[F]) -> F) -> Vec<F> {
        let half = tables[0].len() / 2;
        (0..=degree)
            .filter(|&x| x != 1)
            .map(|x| {
                let n = F::domain_node(x as u64);
                (0..half)
                    .map(|j| {
                        let v: Vec<F> = tables.iter().map(|t| t[2 * j] + n * (t[2 * j + 1] - t[2 * j])).collect();
                        g(&v)
                    })
                    .sum()
            })
            .collect()
    }

    #[test]
    fn integer_nodes_flag_matches_the_nodes() {
        for i in 0..256u64 {
            assert_eq!(Fp::domain_node(i + 1), Fp::domain_node(i) + Fp::ONE);
            assert_eq!(Ext5::domain_node(i + 1), Ext5::domain_node(i) + Ext5::ONE);
        }
        const { assert!(<Fp as Field>::INTEGER_NODES && <Ext5 as Field>::INTEGER_NODES); }
    }

    #[test]
    fn round_messages_match_the_round_polynomial() {
        let mut rng = SplitMix64::new(77);
        let tables: Vec<Vec<Ext5>> = (0..3).map(|_| (0..64).map(|_| rng.ext5()).collect()).collect();
        let prod = |v: &[Ext5]| v.iter().copied().product::<Ext5>();
        // `degree > k`: the extra nodes a Libra-masked caller asks for.
        for degree in 3..=7 {
            assert_eq!(product_message(&tables, degree), brute_message(&tables, degree, prod));
        }
        let rel = |v: &[Ext5]| v[0] * v[1] * v[2] + v[1].square() + Ext5::from_u64(5);
        assert_eq!(multivariate_message(&tables, 3, &rel), brute_message(&tables, 3, rel));
        let base: Vec<Vec<Fp>> = (0..2).map(|_| (0..64).map(|_| rng.fp()).collect()).collect();
        assert_eq!(product_message(&base, 4), brute_message(&base, 4, |v: &[Fp]| v[0] * v[1]));
    }

    #[test]
    fn a_round_from_the_wrong_polynomial_moves_the_reduced_claim() {
        let mut rng = SplitMix64::new(5);
        let tables: Vec<Vec<Ext5>> = (0..2).map(|_| (0..16).map(|_| rng.ext5()).collect()).collect();
        let claim: Ext5 = (0..16).map(|x| tables[0][x] * tables[1][x]).sum();
        let (mut msgs, point, finals) = prove_product(&mut Transcript::new(b"w"), DEFAULT_ROUND_LABEL, tables, None);
        let (_, ok) = verify_rounds(&mut Transcript::new(b"w"), DEFAULT_ROUND_LABEL, claim, &msgs, 4, 2).unwrap();
        assert_eq!(ok, finals[0] * finals[1]);
        // A message one node short is a shape error, not a silent truncation.
        assert!(verify_rounds(&mut Transcript::new(b"w"), DEFAULT_ROUND_LABEL, claim, &msgs[..3], 4, 2).is_none());
        let mut short = msgs.clone();
        short[0].pop();
        assert!(verify_rounds(&mut Transcript::new(b"w"), DEFAULT_ROUND_LABEL, claim, &short, 4, 2).is_none());
        msgs[2][1] += Ext5::ONE;
        let (vpoint, bad) = verify_rounds(&mut Transcript::new(b"w"), DEFAULT_ROUND_LABEL, claim, &msgs, 4, 2).unwrap();
        assert_ne!(vpoint, point);
        assert_ne!(bad, ok);
    }

    #[test]
    fn quadratic_rounds_match_the_round_polynomial() {
        let mut rng = SplitMix64::new(12);
        let a: Vec<Ext5> = (0..32).map(|_| rng.ext5()).collect();
        let b: Vec<Ext5> = (0..32).map(|_| rng.ext5()).collect();
        let claim: Ext5 = a.iter().zip(&b).map(|(x, y)| *x * *y).sum();
        let msg = quadratic_message(&a, &b);
        let h = |x: Ext5| -> Ext5 {
            (0..16).map(|j| (a[2 * j] + x * (a[2 * j + 1] - a[2 * j])) * (b[2 * j] + x * (b[2 * j + 1] - b[2 * j]))).sum()
        };
        let r = rng.ext5();
        assert_eq!(quadratic_step(claim, msg, r), h(r));
        assert_eq!(msg[0], h(Ext5::ZERO));
        // A wrong claim moves the reduced claim off the round polynomial.
        assert_ne!(quadratic_step(claim + Ext5::ONE, msg, r), h(r));
    }

    #[test]
    fn line_evaluator_rounds_match_the_pointwise_kernel() {
        let mut rng = SplitMix64::new(21);
        let tables: Vec<Vec<Ext5>> = (0..3).map(|_| (0..64).map(|_| rng.ext5()).collect()).collect();
        let rel = |v: &[Ext5]| v[0] * v[1] * v[2] + v[2];
        // A line evaluator that walks the nodes by addition, as the piop gate batcher does.
        let line = |lo: &[Ext5], step: &[Ext5], out: &mut [Ext5], work: &mut [Ext5]| {
            work.copy_from_slice(lo);
            for (x, o) in out.iter_mut().enumerate() {
                if x != 1 {
                    *o += rel(work);
                }
                for (w, s) in work.iter_mut().zip(step) {
                    *w += *s;
                }
            }
        };
        let full = line_round_evals(&tables, 3, 3, &line);
        assert_eq!(full[1], Ext5::ZERO);
        assert_eq!(encode_round_evals(&full), multivariate_message(&tables, 3, &rel));
    }
}

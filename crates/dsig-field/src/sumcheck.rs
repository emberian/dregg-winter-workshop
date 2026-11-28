//! Canonical univariate-evaluation sumcheck verifier and generic multilinear provers.
//!
//! Wire convention: a degree-`d` round polynomial `p` over [`Field`] `F` is sent as the `d`
//! evaluations `[p(node_0), p(node_2), ..., p(node_d)]` where `node_i = F::domain_node(i)`;
//! `p(node_1) = p(1) = claim - p(0)` is derived by the verifier from the running hypercube sum.
//! Variables bind little-endian (variable `0` first, folding adjacent pairs `(v[2j], v[2j+1])`).

use crate::field::{Field, FromXof};
use crate::par;
use crate::poly::{eq_table, fold, interpolate_at};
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
pub fn prover_round<F: Field + FromXof>(
    t: &mut Transcript,
    label: &[u8],
    full_evals: &[F],
) -> (Vec<F>, F) {
    let msg = encode_round_evals(full_evals);
    t.absorb_field(label, &msg);
    let r = t.challenge();
    (msg, r)
}

/// Verify shape of one round `msg`, absorb under `label`, squeeze `r`, and evaluate `(p(r), r)`.
pub fn verifier_round<F: Field + FromXof>(
    t: &mut Transcript,
    label: &[u8],
    claim: F,
    msg: &[F],
    degree: usize,
) -> Option<(F, F)> {
    let evals = decode_round_evals(claim, msg, degree)?;
    t.absorb_field(label, msg);
    let r = t.challenge();
    Some((interpolate_at(&evals, r), r))
}

/// Replay `vars` sumcheck rounds against `claim`; returns `(point, reduced_claim)`.
pub fn verify_rounds<F: Field + FromXof>(
    t: &mut Transcript,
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

/// Prove `sum_{x in {0,1}^vars} eval_fn(T_0(x), ..., T_{k-1}(x))` of degree `<= degree`.
/// Returns `(round_msgs, challenge_point, final_table_values)`.
pub fn prove_multivariate<F: Field + FromXof>(
    t: &mut Transcript,
    label: &[u8],
    mut tables: Vec<Vec<F>>,
    degree: usize,
    eval_fn: impl Fn(&[F]) -> F + Sync,
) -> (Vec<Vec<F>>, Vec<F>, Vec<F>) {
    assert!(degree >= 1 && !tables.is_empty());
    let k = tables.len();
    let len = tables[0].len();
    assert!(len.is_power_of_two() && tables.iter().all(|tab| tab.len() == len));
    let vars = len.trailing_zeros() as usize;
    let nodes: Vec<F> = (0..=degree).map(|x| F::domain_node(x as u64)).collect();
    let mut msgs = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);

    for _ in 0..vars {
        let half = tables[0].len() / 2;
        let tabs = &tables;
        let evals = par::fold_range(
            half,
            512,
            || (vec![F::ZERO; degree + 1], vec![F::ZERO; k], vec![F::ZERO; k], vec![F::ZERO; k]),
            |(mut acc, mut lo, mut diff, mut cur), j| {
                for (i, tab) in tabs.iter().enumerate() {
                    lo[i] = tab[2 * j];
                    diff[i] = tab[2 * j + 1] - tab[2 * j];
                }
                acc[0] += eval_fn(&lo);
                for x in 2..=degree {
                    let nx = nodes[x];
                    for i in 0..k {
                        cur[i] = lo[i] + nx * diff[i];
                    }
                    acc[x] += eval_fn(&cur);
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
        .0;
        let (msg, r) = prover_round(t, label, &evals);
        msgs.push(msg);
        point.push(r);
        for tab in &mut tables {
            *tab = fold(tab, r);
        }
    }
    let finals = tables.into_iter().map(|tab| tab[0]).collect();
    (msgs, point, finals)
}

/// Prove `sum_{x in {0,1}^vars} [eq(eq_point, x) *] prod_i factors[i](x)`.
/// Returns `(round_msgs, challenge_point, final_factor_values)` (if `eq_point` is `Some`, its
/// folded value is NOT included in `final_factor_values`; callers evaluate `eq_eval` directly).
pub fn prove_product<F: Field + FromXof>(
    t: &mut Transcript,
    label: &[u8],
    mut factors: Vec<Vec<F>>,
    eq_point: Option<&[F]>,
) -> (Vec<Vec<F>>, Vec<F>, Vec<F>) {
    assert!(!factors.is_empty());
    let len = factors[0].len();
    assert!(len.is_power_of_two() && factors.iter().all(|f| f.len() == len));
    let raw_k = factors.len();
    if let Some(ep) = eq_point {
        assert_eq!(1usize << ep.len(), len);
        factors.push(eq_table(ep));
    }
    let degree = factors.len();
    assert!(degree < MAX_DEGREE, "product degree exceeds MAX_DEGREE");
    let vars = len.trailing_zeros() as usize;
    let nodes: Vec<F> = (0..=degree).map(|x| F::domain_node(x as u64)).collect();
    let mut msgs = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);

    for _ in 0..vars {
        let half = factors[0].len() / 2;
        let evals = par::fold_range(
            half,
            1 << 12,
            || vec![F::ZERO; degree + 1],
            |mut acc, m| {
                let mut prods = [F::ONE; MAX_DEGREE];
                for f in &factors {
                    let lo = f[2 * m];
                    let diff = f[2 * m + 1] - lo;
                    prods[0] *= lo;
                    for x in 2..=degree {
                        prods[x] *= lo + nodes[x] * diff;
                    }
                }
                acc[0] += prods[0];
                for x in 2..=degree {
                    acc[x] += prods[x];
                }
                acc
            },
            |a, b| a.into_iter().zip(b).map(|(x, y)| x + y).collect(),
        );
        let (msg, r) = prover_round(t, label, &evals);
        msgs.push(msg);
        point.push(r);
        for f in &mut factors {
            *f = fold(f, r);
        }
    }
    let finals = factors.into_iter().take(raw_k).map(|f| f[0]).collect();
    (msgs, point, finals)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ext5::Ext5;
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
}

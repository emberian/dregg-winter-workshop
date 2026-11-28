//! A sumcheck over products of multilinear tables, with round polynomials sent as evaluations.
//!
//! A round polynomial of degree `D` is sent as `[h(0), h(2), h(3), ..., h(D)]`; `h(1)` follows
//! from the running claim. Variables bind little-endian (variable 0 first, pairs
//! `(v[2m], v[2m + 1])`), matching `dsig_field::poly`.

use dsig_field::poly::interpolate_at;
use dsig_field::{Ext5, Transcript, par};

/// Largest supported product degree, plus one.
pub const MAX_DEGREE: usize = 32;

/// Absorb one round (all evaluations except `h(1)`) and draw its challenge.
pub fn prover_round(t: &mut Transcript, full: &[Ext5]) -> (Vec<Ext5>, Ext5) {
    let mut msg = Vec::with_capacity(full.len() - 1);
    msg.push(full[0]);
    msg.extend_from_slice(&full[2..]);
    t.absorb_ext(b"sumcheck/round", &msg);
    (msg, t.challenge_ext())
}

/// Check the shape of one round, absorb it and return `(h(r), r)`.
pub fn verifier_round(t: &mut Transcript, claim: Ext5, msg: &[Ext5], degree: usize) -> Option<(Ext5, Ext5)> {
    if msg.len() != degree {
        return None;
    }
    t.absorb_ext(b"sumcheck/round", msg);
    let r = t.challenge_ext();
    let mut evals = Vec::with_capacity(degree + 1);
    evals.push(msg[0]);
    evals.push(claim - msg[0]);
    evals.extend_from_slice(&msg[1..]);
    Some((interpolate_at(&evals, r), r))
}

/// Prove `claim = sum_x prod_i factors[i](x)` over `log2(len)` variables. Returns the round
/// messages, the point and every factor's value at the point.
pub fn prove_product(t: &mut Transcript, mut factors: Vec<Vec<Ext5>>) -> (Vec<Vec<Ext5>>, Vec<Ext5>, Vec<Ext5>) {
    let len = factors[0].len();
    assert!(len.is_power_of_two() && factors.iter().all(|f| f.len() == len));
    let degree = factors.len();
    assert!(degree < MAX_DEGREE, "product degree");
    let vars = len.trailing_zeros() as usize;
    let mut msgs = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    for _ in 0..vars {
        let half = factors[0].len() / 2;
        let evals = par::fold_range(
            half,
            1 << 12,
            || vec![Ext5::ZERO; degree + 1],
            |mut acc, m| {
                let mut prods = [Ext5::ONE; MAX_DEGREE];
                for f in &factors {
                    let (lo, hi) = (f[2 * m], f[2 * m + 1]);
                    let step = hi - lo;
                    let mut v = lo;
                    for p in prods.iter_mut().take(degree + 1) {
                        *p *= v;
                        v += step;
                    }
                }
                for (a, p) in acc.iter_mut().zip(prods) {
                    *a += p;
                }
                acc
            },
            |a, b| a.into_iter().zip(b).map(|(x, y)| x + y).collect(),
        );
        let (msg, r) = prover_round(t, &evals);
        msgs.push(msg);
        point.push(r);
        for f in factors.iter_mut() {
            *f = f.chunks_exact(2).map(|p| p[0] + r * (p[1] - p[0])).collect();
        }
    }
    let finals = factors.iter().map(|f| f[0]).collect();
    (msgs, point, finals)
}

/// Replay [`prove_product`]: returns `(point, final claim)`, or `None` on a malformed round.
pub fn verify_product(t: &mut Transcript, mut claim: Ext5, msgs: &[Vec<Ext5>], vars: usize, degree: usize) -> Option<(Vec<Ext5>, Ext5)> {
    if msgs.len() != vars {
        return None;
    }
    let mut point = Vec::with_capacity(vars);
    for msg in msgs {
        let (c, r) = verifier_round(t, claim, msg, degree)?;
        claim = c;
        point.push(r);
    }
    Some((point, claim))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::poly::mle_eval;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn product_sumcheck_round_trips() {
        let mut rng = SplitMix64::new(3);
        let tables: Vec<Vec<Ext5>> = (0..3).map(|_| (0..32).map(|_| rng.ext5()).collect()).collect();
        let claim: Ext5 = (0..32).map(|x| tables.iter().map(|t| t[x]).product::<Ext5>()).sum();
        let (msgs, point, finals) = prove_product(&mut Transcript::new(b"t"), tables.clone());
        let (vpoint, fin) = verify_product(&mut Transcript::new(b"t"), claim, &msgs, 5, 3).unwrap();
        assert_eq!(point, vpoint);
        for (t, f) in tables.iter().zip(&finals) {
            assert_eq!(mle_eval(t, &point), *f);
        }
        assert_eq!(fin, finals.iter().copied().product());
        let (_, bad) = verify_product(&mut Transcript::new(b"t"), claim + Ext5::ONE, &msgs, 5, 3).unwrap();
        assert_ne!(bad, fin);
    }
}

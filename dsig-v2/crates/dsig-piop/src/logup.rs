//! LogUp-GKR: the fractional-sum GKR of Papini–Haböck, batched over every bus term on one table.
//!
//! Each term has leaves `p(x) / q(x)` over the table's hypercube. Layer `m` combines adjacent
//! pairs of layer `m + 1`: `(p, q)[j] = (p[2j] q[2j+1] + p[2j+1] q[2j], q[2j] q[2j+1])`, so the
//! root is the term's whole fractional sum as one fraction, with no inversion anywhere. The
//! prover sends layer 1 (two fractions per term); then for each layer `m = 1 .. n-1` one
//! degree-3 sumcheck reduces the claims on layer `m` at point `r` to claims on layer `m + 1` at
//! `(mu, s)`:
//!
//! `P_m(r) + lambda Q_m(r) = sum_y eq(r, y) [p(0,y) q(1,y) + p(1,y) q(0,y) + lambda q(0,y) q(1,y)]`
//!
//! batched over terms by powers of `lambda`. The verifier ends with a claim on every term's
//! leaves at one point, which the caller checks against the column evaluations.

use crate::proof::{Reader, Writer};
use crate::protocol::powers;
use crate::sumcheck;
use crate::verifier::VerifyError;
use dsig_field::{Ext5, WordChannel, poly};

const LABEL_TOP: &[u8] = b"dsig-piop/gkr/top";
const LABEL_LAYER: &[u8] = b"dsig-piop/gkr/layer";

fn combine(p: &[Ext5], q: &[Ext5]) -> (Vec<Ext5>, Vec<Ext5>) {
    let half = p.len() / 2;
    let np = (0..half).map(|j| p[2 * j] * q[2 * j + 1] + p[2 * j + 1] * q[2 * j]).collect();
    let nq = (0..half).map(|j| q[2 * j] * q[2 * j + 1]).collect();
    (np, nq)
}

/// `sum_t lambda^{2t} (a d + b c) + lambda^{2t+1} c d` over 4-tuples `(a, b, c, d)` =
/// `(p(0,.), p(1,.), q(0,.), q(1,.))`.
fn layer_sum(vals: &[Ext5], pows: &[Ext5]) -> Ext5 {
    vals.chunks_exact(4)
        .enumerate()
        .map(|(t, v)| pows[2 * t] * (v[0] * v[3] + v[1] * v[2]) + pows[2 * t + 1] * (v[2] * v[3]))
        .sum()
}

/// Prove the fractional sums of `leaves` (one `(p, q)` pair per term, equal power-of-two
/// lengths `>= 2`). Returns the leaf point.
pub(crate) fn prove<T: WordChannel>(leaves: Vec<(Vec<Ext5>, Vec<Ext5>)>, w: &mut Writer, t: &mut T) -> Vec<Ext5> {
    let n = leaves[0].0.len().trailing_zeros() as usize;
    assert!(n >= 1);
    // layers[i] holds layer n - i.
    let mut layers = vec![leaves];
    while layers.last().unwrap()[0].0.len() > 2 {
        let next = layers.last().unwrap().iter().map(|(p, q)| combine(p, q)).collect();
        layers.push(next);
    }
    let top: Vec<Ext5> = layers.last().unwrap().iter().flat_map(|(p, q)| [p[0], p[1], q[0], q[1]]).collect();
    w.exts(t, LABEL_TOP, &top);
    let mut point = vec![t.challenge::<Ext5>()];
    for m in 1..n {
        let child = &layers[n - m - 1];
        let pows = powers(t.challenge::<Ext5>(), 2 * child.len());
        let mut tables = vec![poly::eq_table(&point)];
        for (p, q) in child {
            let even = |v: &[Ext5]| v.iter().step_by(2).copied().collect::<Vec<_>>();
            let odd = |v: &[Ext5]| v.iter().skip(1).step_by(2).copied().collect::<Vec<_>>();
            tables.extend([even(p), odd(p), even(q), odd(q)]);
        }
        let (s, finals) = sumcheck::prove(tables, 3, |v| v[0] * layer_sum(&v[1..], &pows), w, t);
        w.exts(t, LABEL_LAYER, &finals[1..]);
        point = [vec![t.challenge::<Ext5>()], s].concat();
    }
    point
}

/// What the verifier learns from one table's GKR.
pub(crate) struct GkrClaims {
    /// Each term's whole fractional sum `(P, Q)`.
    pub(crate) roots: Vec<(Ext5, Ext5)>,
    /// The leaf point.
    pub(crate) point: Vec<Ext5>,
    /// Each term's claimed `(p~(point), q~(point))`.
    pub(crate) leaves: Vec<(Ext5, Ext5)>,
}

/// Verify the GKR for `terms` terms over `n` variables.
pub(crate) fn verify<T: WordChannel>(terms: usize, n: usize, table: &str, r: &mut Reader, t: &mut T) -> Result<GkrClaims, VerifyError> {
    let top = r.exts(t, LABEL_TOP, 4 * terms)?;
    let roots = top.chunks_exact(4).map(|v| (v[0] * v[3] + v[1] * v[2], v[2] * v[3])).collect();
    let line = |v: &[Ext5], mu: Ext5| -> Vec<(Ext5, Ext5)> {
        v.chunks_exact(4).map(|v| (v[0] + mu * (v[1] - v[0]), v[2] + mu * (v[3] - v[2]))).collect()
    };
    let mu = t.challenge::<Ext5>();
    let mut claims = line(&top, mu);
    let mut point = vec![mu];
    for m in 1..n {
        let pows = powers(t.challenge::<Ext5>(), 2 * terms);
        let claim: Ext5 = claims.iter().enumerate().map(|(k, (p, q))| pows[2 * k] * *p + pows[2 * k + 1] * *q).sum();
        let (s, reduced) = sumcheck::verify(m, 3, claim, r, t)?;
        let vals = r.exts(t, LABEL_LAYER, 4 * terms)?;
        if reduced != poly::eq_eval(&point, &s) * layer_sum(&vals, &pows) {
            return Err(VerifyError::GkrLayer { table: table.into(), layer: m });
        }
        let mu = t.challenge::<Ext5>();
        claims = line(&vals, mu);
        point = [vec![mu], s].concat();
    }
    Ok(GkrClaims { roots, point, leaves: claims })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::Transcript;
    use dsig_field::rng::SplitMix64;

    fn run(leaves: Vec<(Vec<Ext5>, Vec<Ext5>)>, tamper: Option<usize>) -> Result<GkrClaims, VerifyError> {
        let mut w = Writer::default();
        let mut tp = Transcript::new(b"gkr");
        let n = leaves[0].0.len().trailing_zeros() as usize;
        let k = leaves.len();
        prove(leaves, &mut w, &mut tp);
        let mut bytes = w.finish().into_bytes();
        if let Some(at) = tamper {
            bytes[at] ^= 1;
        }
        let proof = crate::Proof::from_bytes(bytes);
        let mut tv = Transcript::new(b"gkr");
        let mut rd = Reader::new(&proof);
        let out = verify(k, n, "t", &mut rd, &mut tv)?;
        rd.finish()?;
        Ok(out)
    }

    #[test]
    fn roots_and_leaves_are_correct() {
        let mut rng = SplitMix64::new(7);
        for n in 1..=5 {
            let leaves: Vec<(Vec<Ext5>, Vec<Ext5>)> = (0..3)
                .map(|_| ((0..1 << n).map(|_| rng.ext5()).collect(), (0..1 << n).map(|_| rng.ext5()).collect()))
                .collect();
            let out = run(leaves.clone(), None).unwrap();
            for ((p, q), (root, leaf)) in leaves.iter().zip(out.roots.iter().zip(&out.leaves)) {
                // P/Q = sum p_i / q_i, checked inverse-free against a direct sum.
                let direct: Ext5 = p.iter().zip(q).map(|(a, b)| *a * b.inverse()).sum();
                assert_eq!(root.0, direct * root.1);
                assert_eq!(root.1, q.iter().copied().product::<Ext5>());
                assert_eq!(leaf.0, poly::mle_eval(p, &out.point));
                assert_eq!(leaf.1, poly::mle_eval(q, &out.point));
            }
        }
    }

    #[test]
    fn tampered_layer_message_is_rejected() {
        let mut rng = SplitMix64::new(8);
        let leaves: Vec<(Vec<Ext5>, Vec<Ext5>)> =
            (0..2).map(|_| ((0..16).map(|_| rng.ext5()).collect(), (0..16).map(|_| rng.ext5()).collect())).collect();
        // Byte 2 sits in term 0's top layer; the first layer sumcheck no longer closes.
        assert!(matches!(run(leaves.clone(), Some(2)), Err(VerifyError::GkrLayer { layer: 1, .. })));
        // The first sumcheck round message starts right after the 8 top values.
        let at = 8 * 40 + 3;
        assert!(matches!(run(leaves, Some(at)), Err(VerifyError::GkrLayer { layer: 1, .. })));
        // With one variable there is no sumcheck: a tampered top survives the GKR itself, and
        // only the leaf claim, which the caller checks against the columns, exposes it.
        let tiny: Vec<(Vec<Ext5>, Vec<Ext5>)> = vec![(vec![rng.ext5(), rng.ext5()], vec![rng.ext5(), rng.ext5()])];
        let out = run(tiny.clone(), Some(2)).unwrap();
        let (p, q) = &tiny[0];
        assert_ne!(out.leaves[0], (poly::mle_eval(p, &out.point), poly::mle_eval(q, &out.point)));
    }
}

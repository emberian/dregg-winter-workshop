//! Batched grand-product GKR over `BinExt = GF(2^320)`.
//!
//! A leaf table `V_d` of `2^(b + d)` entries (index: `d` product variables low, `b` batch
//! variables high) defines the layers `V_{m-1}(y) = V_m(2y) * V_m(2y + 1)` down to the `2^b`
//! products `V_0`. Starting from the outputs `V_0` (which the verifier knows), each layer is one
//! degree-3 sumcheck of `V_{m-1}~(z) = sum_y eq(z, y) V_m~(0, y) V_m~(1, y)`; the prover then sends
//! `V_m~(0, y*)`, `V_m~(1, y*)` and a challenge `lambda` merges them into `V_m~(lambda, y*)`. The
//! protocol ends with one claim `V_d~(point) = value` on the leaves, which the caller reduces to
//! its committed data.
//!
//! Round polynomials `p(X) = c0 + c1 X + c2 X^2 + c3 X^3` are sent as `(c0, c2, c3)`; `c1` follows
//! from `p(0) + p(1) = claim` (characteristic 2: `c1 = claim + c2 + c3`).

use dsig_binfield::poly::{eq_eval, eq_table, mle_eval};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;

/// One GKR layer: its sumcheck rounds and the two child evaluations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GpLayer {
    pub rounds: Vec<[BinExt; 3]>,
    pub children: [BinExt; 2],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrandProductProof {
    pub layers: Vec<GpLayer>,
}

impl GrandProductProof {
    pub fn byte_len(&self) -> usize {
        dsig_binfield::BIN_EXT_BYTES * self.layers.iter().map(|l| 3 * l.rounds.len() + 2).sum::<usize>()
    }
}

#[inline]
fn next_claim(claim: BinExt, [c0, c2, c3]: [BinExt; 3], r: BinExt) -> BinExt {
    let c1 = claim ^ c2 ^ c3;
    c0 ^ (r * (c1 ^ (r * (c2 ^ (r * c3)))))
}

/// `V_{m-1}` from `V_m`.
fn halve(v: &[BinExt]) -> Vec<BinExt> {
    par::map_range(v.len() / 2, 1 << 12, |y| v[2 * y] * v[2 * y + 1])
}

fn fold(v: &[BinExt], r: BinExt) -> Vec<BinExt> {
    dsig_binfield::poly::fold(v, r)
}

/// Prove the products of `leaves` (`2^(batch_vars + prod_vars)` entries). Returns the outputs
/// `V_0` (in batch order), the proof, and the final leaf claim `(point, V_d~(point))`.
///
/// `published` are the outputs the prover asserts (`None`: the true products). The verifier
/// receives them out of band (e.g. recomputed from published integers); a false assertion makes
/// the first layer's final check fail with overwhelming probability.
pub fn prove(
    leaves: Vec<BinExt>,
    published: Option<Vec<BinExt>>,
    batch_vars: usize,
    prod_vars: usize,
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<BinExt>, GrandProductProof, (Vec<BinExt>, BinExt)) {
    assert_eq!(leaves.len(), 1 << (batch_vars + prod_vars));
    let mut layers_v = Vec::with_capacity(prod_vars + 1);
    layers_v.push(leaves);
    for _ in 0..prod_vars {
        let next = halve(layers_v.last().expect("layer"));
        layers_v.push(next);
    }
    let actual = layers_v.pop().expect("outputs");
    let outputs = published.unwrap_or(actual);
    assert_eq!(outputs.len(), 1 << batch_vars);
    t.absorb(label, &[batch_vars as u8, prod_vars as u8]);
    t.absorb_ext(b"bitz-gkr/outputs", &outputs);
    let mut point = t.challenge_exts(batch_vars);
    let mut claim = mle_eval(&outputs, &point);
    let mut layers = Vec::with_capacity(prod_vars);
    while let Some(v) = layers_v.pop() {
        // v = V_m with `point.len() + 1` variables; children tables A(y) = v[2y], B(y) = v[2y+1].
        let mut a: Vec<BinExt> = par::map_range(v.len() / 2, 1 << 12, |y| v[2 * y]);
        let mut b: Vec<BinExt> = par::map_range(v.len() / 2, 1 << 12, |y| v[2 * y + 1]);
        drop(v);
        let mut e = eq_table(&point);
        let mut rounds = Vec::with_capacity(point.len());
        let mut y_star = Vec::with_capacity(point.len());
        for _ in 0..point.len() {
            let (c0, c2, c3) = par::fold_range(
                e.len() / 2,
                1 << 11,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(mut c0, mut c2, mut c3), j| {
                    let (e0, a0, b0) = (e[2 * j], a[2 * j], b[2 * j]);
                    let (de, da, db) = (e0 ^ e[2 * j + 1], a0 ^ a[2 * j + 1], b0 ^ b[2 * j + 1]);
                    let ea = de * da;
                    c0 ^= e0 * a0 * b0;
                    c3 ^= ea * db;
                    c2 ^= (ea * b0) ^ (((de * a0) ^ (e0 * da)) * db);
                    (c0, c2, c3)
                },
                |p, q| (p.0 ^ q.0, p.1 ^ q.1, p.2 ^ q.2),
            );
            let msg = [c0, c2, c3];
            t.absorb_ext(b"bitz-gkr/round", &msg);
            let r = t.challenge_ext();
            claim = next_claim(claim, msg, r);
            rounds.push(msg);
            y_star.push(r);
            e = fold(&e, r);
            a = fold(&a, r);
            b = fold(&b, r);
        }
        let children = [a[0], b[0]];
        t.absorb_ext(b"bitz-gkr/children", &children);
        let lambda = t.challenge_ext();
        claim = children[0] ^ (lambda * (children[0] ^ children[1]));
        point = std::iter::once(lambda).chain(y_star).collect();
        layers.push(GpLayer { rounds, children });
    }
    (outputs, GrandProductProof { layers }, (point, claim))
}

/// Verify the products `outputs` (`2^batch_vars` entries) against `proof`; returns the leaf claim
/// `(point, value)` that the caller must discharge, or `None` on rejection.
pub fn verify(
    outputs: &[BinExt],
    batch_vars: usize,
    prod_vars: usize,
    label: &[u8],
    proof: &GrandProductProof,
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, BinExt)> {
    if outputs.len() != 1 << batch_vars || proof.layers.len() != prod_vars {
        return None;
    }
    t.absorb(label, &[batch_vars as u8, prod_vars as u8]);
    t.absorb_ext(b"bitz-gkr/outputs", outputs);
    let mut point = t.challenge_exts(batch_vars);
    let mut claim = mle_eval(outputs, &point);
    for layer in &proof.layers {
        if layer.rounds.len() != point.len() {
            return None;
        }
        let mut y_star = Vec::with_capacity(point.len());
        for &msg in &layer.rounds {
            t.absorb_ext(b"bitz-gkr/round", &msg);
            let r = t.challenge_ext();
            claim = next_claim(claim, msg, r);
            y_star.push(r);
        }
        let [a, b] = layer.children;
        if eq_eval(&point, &y_star) * a * b != claim {
            return None;
        }
        t.absorb_ext(b"bitz-gkr/children", &layer.children);
        let lambda = t.challenge_ext();
        claim = a ^ (lambda * (a ^ b));
        point = std::iter::once(lambda).chain(y_star).collect();
    }
    Some((point, claim))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::GF2_64;

    fn leaves(n: usize, seed: u64) -> Vec<BinExt> {
        let mut x = seed;
        (0..n)
            .map(|_| {
                let mut limb = || {
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    GF2_64(x)
                };
                BinExt([limb(), limb(), limb(), limb(), limb()])
            })
            .collect()
    }

    #[test]
    fn grand_product_roundtrip_and_leaf_claim() {
        for (bv, pv) in [(0usize, 1usize), (2, 3), (3, 5)] {
            let l = leaves(1 << (bv + pv), 7 + bv as u64);
            let expect: Vec<BinExt> =
                (0..1 << bv).map(|c| l[c << pv..(c + 1) << pv].iter().copied().product()).collect();
            let mut tp = BinTranscript::new(b"gp");
            let (out, proof, (pt, v)) = prove(l.clone(), None, bv, pv, b"t", &mut tp);
            assert_eq!(out, expect);
            assert_eq!(mle_eval(&l, &pt), v);
            let mut tv = BinTranscript::new(b"gp");
            assert_eq!(verify(&out, bv, pv, b"t", &proof, &mut tv), Some((pt, v)));
        }
    }

    #[test]
    fn grand_product_rejects_wrong_output_and_tampered_layer() {
        let l = leaves(1 << 6, 3);
        let mut tp = BinTranscript::new(b"gp");
        let (out, proof, _) = prove(l.clone(), None, 2, 4, b"t", &mut tp);
        // A prover asserting a false output runs the honest algorithm on its false claim.
        let mut lie = out.clone();
        lie[2] ^= BinExt::ONE;
        let (lout, lproof, _) = prove(l, Some(lie.clone()), 2, 4, b"t", &mut BinTranscript::new(b"gp"));
        assert_eq!(lout, lie);
        assert!(verify(&lie, 2, 4, b"t", &lproof, &mut BinTranscript::new(b"gp")).is_none());
        let mut bad = out.clone();
        bad[1] ^= BinExt::ONE;
        assert!(verify(&bad, 2, 4, b"t", &proof, &mut BinTranscript::new(b"gp")).is_none());
        let mut p2 = proof.clone();
        p2.layers[2].children[0] ^= BinExt::ONE;
        assert!(verify(&out, 2, 4, b"t", &p2, &mut BinTranscript::new(b"gp")).is_none());
        let mut p3 = proof;
        p3.layers[3].rounds[0][1] ^= BinExt::ONE;
        assert!(verify(&out, 2, 4, b"t", &p3, &mut BinTranscript::new(b"gp")).is_none());
    }
}

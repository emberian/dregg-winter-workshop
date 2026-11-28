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

/// Degree of a Libra round mask, and the least degree of a masked round message.
pub const MASK_DEGREE: usize = 3;

/// One Libra round mask: the univariate `g(Y) = sum_p w_p eq((Y, Y^2), p)` over `E`, of degree
/// at most `3`. The four products `{1 - Y, Y} x {1 - Y^2, Y^2}` are a basis of the polynomials
/// of degree `<= 3`, so `g` is uniform among them when the `w_p` are uniform. Written this way,
/// `g(r)` is the multilinear evaluation of the table `w` at the point `(r, r^2)`: a committed
/// mask is opened by an ordinary multilinear claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundMask(pub [Ext5; 4]);

impl RoundMask {
    pub fn eval(&self, y: Ext5) -> Ext5 {
        let y2 = y.square();
        let (a0, a1, b0, b1) = (Ext5::ONE - y, y, Ext5::ONE - y2, y2);
        let w = &self.0;
        w[0] * a0 * b0 + w[1] * a1 * b0 + w[2] * a0 * b1 + w[3] * a1 * b1
    }

    /// The mask with `g(0), g(1), g(2), g(3) = v`.
    pub fn from_values(v: [Ext5; 4]) -> Self {
        let k = |c: u64| Ext5::from_u64(c);
        let (w0, w3) = (v[0], v[1]);
        // g(2) = 3 w0 - 6 w1 - 4 w2 + 8 w3, g(3) = 16 w0 - 24 w1 - 18 w2 + 27 w3.
        let a = v[2] - k(3) * w0 - k(8) * w3;
        let b = v[3] - k(16) * w0 - k(27) * w3;
        let w2 = (k(4) * a - b) * k(2).inverse();
        let w1 = Ext5::ZERO - (a + k(4) * w2) * k(6).inverse();
        Self([w0, w1, w2, w3])
    }
}

/// A Libra-masked product sumcheck (Xie et al., Libra, CRYPTO 2019): the prover commits a mask
/// `G(X) = sum_i g_i(X_i)` beforehand, sends `S_G = sum_{x} G(x)`, the verifier draws `rho`, and
/// the sumcheck runs on `F + rho G` from the claim `H + rho S_G`. `mask_evals[i] = g_i(r_i)` are
/// the values the caller must open against the mask commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskedSumcheck {
    pub mask_sum: Ext5,
    pub rounds: Vec<Vec<Ext5>>,
    pub mask_evals: Vec<Ext5>,
}

impl MaskedSumcheck {
    pub fn ext_count(&self) -> usize {
        1 + self.rounds.iter().map(Vec::len).sum::<usize>() + self.mask_evals.len()
    }
}

fn pow2(k: usize) -> Ext5 {
    Ext5::from_base(dsig_field::Fp::TWO.pow(k as u64))
}

/// `S_G = 2^(m-1) sum_i (g_i(0) + g_i(1))`.
pub fn mask_sum(masks: &[RoundMask]) -> Ext5 {
    let m = masks.len();
    pow2(m - 1) * masks.iter().map(|g| g.eval(Ext5::ZERO) + g.eval(Ext5::ONE)).sum::<Ext5>()
}

/// Evaluations of the round polynomial `sum_m prod_f f(.., X, ..)` at `X = 0..points`.
fn product_round_evals(factors: &[Vec<Ext5>], points: usize) -> Vec<Ext5> {
    let half = factors[0].len() / 2;
    par::fold_range(
        half,
        1 << 12,
        || vec![Ext5::ZERO; points],
        |mut acc, m| {
            let mut prods = [Ext5::ONE; MAX_DEGREE];
            for f in factors {
                let (lo, hi) = (f[2 * m], f[2 * m + 1]);
                let step = hi - lo;
                let mut v = lo;
                for p in prods.iter_mut().take(points) {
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
    )
}

/// Prove `claim = sum_x prod_i factors[i](x)` with one [`RoundMask`] per variable. Round
/// messages have degree `max(factors.len(), MASK_DEGREE)`. Returns the proof, the point and
/// every factor's value at the point.
pub fn prove_product_masked(t: &mut Transcript, mut factors: Vec<Vec<Ext5>>, masks: &[RoundMask]) -> (MaskedSumcheck, Vec<Ext5>, Vec<Ext5>) {
    let len = factors[0].len();
    assert!(len.is_power_of_two() && len >= 2 && factors.iter().all(|f| f.len() == len));
    let vars = len.trailing_zeros() as usize;
    assert_eq!(masks.len(), vars, "one mask per round");
    let degree = factors.len().max(MASK_DEGREE);
    assert!(degree < MAX_DEGREE, "product degree");
    let s_g = mask_sum(masks);
    t.absorb_ext(b"sumcheck/libra-sum", &[s_g]);
    let rho = t.challenge_ext();
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    let mut mask_evals = Vec::with_capacity(vars);
    let mut prefix = Ext5::ZERO;
    for i in 0..vars {
        let mut evals = product_round_evals(&factors, degree + 1);
        // sum over x_{>i} of G(r_<i, X, x_>i).
        let rem = pow2(vars - 1 - i);
        let suffix = if i + 1 < vars {
            pow2(vars - 2 - i) * masks[i + 1..].iter().map(|g| g.eval(Ext5::ZERO) + g.eval(Ext5::ONE)).sum::<Ext5>()
        } else {
            Ext5::ZERO
        };
        for (x, e) in evals.iter_mut().enumerate() {
            *e += rho * (rem * (prefix + masks[i].eval(Ext5::from_u64(x as u64))) + suffix);
        }
        let (msg, r) = prover_round(t, &evals);
        rounds.push(msg);
        point.push(r);
        let gr = masks[i].eval(r);
        mask_evals.push(gr);
        prefix += gr;
        for f in factors.iter_mut() {
            *f = f.chunks_exact(2).map(|p| p[0] + r * (p[1] - p[0])).collect();
        }
    }
    t.absorb_ext(b"sumcheck/libra-evals", &mask_evals);
    let finals = factors.iter().map(|f| f[0]).collect();
    (MaskedSumcheck { mask_sum: s_g, rounds, mask_evals }, point, finals)
}

/// Replay [`prove_product_masked`] for a product of `factors` multilinear tables. Returns the
/// point and the claimed value of the *unmasked* product there (`final - rho sum g_i(r_i)`),
/// or `None` on a malformed proof. The caller checks that value and opens `mask_evals`.
pub fn verify_product_masked(t: &mut Transcript, claim: Ext5, proof: &MaskedSumcheck, vars: usize, factors: usize) -> Option<(Vec<Ext5>, Ext5)> {
    if vars == 0 || proof.mask_evals.len() != vars {
        return None;
    }
    let degree = factors.max(MASK_DEGREE);
    t.absorb_ext(b"sumcheck/libra-sum", &[proof.mask_sum]);
    let rho = t.challenge_ext();
    let (point, fin) = verify_product(t, claim + rho * proof.mask_sum, &proof.rounds, vars, degree)?;
    t.absorb_ext(b"sumcheck/libra-evals", &proof.mask_evals);
    Some((point, fin - rho * proof.mask_evals.iter().copied().sum::<Ext5>()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::poly::mle_eval;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn round_mask_interpolates_and_masked_sumcheck_round_trips() {
        let mut rng = SplitMix64::new(9);
        let v = [(); 4].map(|_| rng.ext5());
        let g = RoundMask::from_values(v);
        for (x, want) in v.iter().enumerate() {
            assert_eq!(g.eval(Ext5::from_u64(x as u64)), *want);
        }
        let tables: Vec<Vec<Ext5>> = (0..2).map(|_| (0..16).map(|_| rng.ext5()).collect()).collect();
        let claim: Ext5 = (0..16).map(|x| tables[0][x] * tables[1][x]).sum();
        let masks: Vec<RoundMask> = (0..4).map(|_| RoundMask([(); 4].map(|_| rng.ext5()))).collect();
        let (proof, point, finals) = prove_product_masked(&mut Transcript::new(b"m"), tables.clone(), &masks);
        let (vpoint, fin) = verify_product_masked(&mut Transcript::new(b"m"), claim, &proof, 4, 2).unwrap();
        assert_eq!(point, vpoint);
        assert_eq!(fin, finals[0] * finals[1]);
        for (g, (e, r)) in masks.iter().zip(proof.mask_evals.iter().zip(&point)) {
            assert_eq!(g.eval(*r), *e);
        }
        let (_, bad) = verify_product_masked(&mut Transcript::new(b"m"), claim + Ext5::ONE, &proof, 4, 2).unwrap();
        assert_ne!(bad, fin);
    }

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

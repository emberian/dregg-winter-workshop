//! Libra round masks over the product sumcheck of [`dsig_field::sumcheck`].
//!
//! Round polynomials, wire convention and variable order are the engine's: a degree-`D` round
//! is sent as `[h(0), h(2), ..., h(D)]` under [`DEFAULT_ROUND_LABEL`], variables bind
//! little-endian.

use dsig_field::sumcheck::{DEFAULT_ROUND_LABEL, MAX_DEGREE, bind, product_message, verify_rounds};
use dsig_field::{Ext5, Transcript};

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
        let mut msg = product_message(&factors, degree);
        // sum over x_{>i} of G(r_<i, X, x_>i).
        let rem = pow2(vars - 1 - i);
        let suffix = if i + 1 < vars {
            pow2(vars - 2 - i) * masks[i + 1..].iter().map(|g| g.eval(Ext5::ZERO) + g.eval(Ext5::ONE)).sum::<Ext5>()
        } else {
            Ext5::ZERO
        };
        for (e, x) in msg.iter_mut().zip((0..=degree as u64).filter(|&x| x != 1)) {
            *e += rho * (rem * (prefix + masks[i].eval(Ext5::from_u64(x))) + suffix);
        }
        t.absorb_ext(DEFAULT_ROUND_LABEL, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        let gr = masks[i].eval(r);
        mask_evals.push(gr);
        prefix += gr;
        bind(&mut factors, r);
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
    let (point, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, claim + rho * proof.mask_sum, &proof.rounds, vars, degree)?;
    t.absorb_ext(b"sumcheck/libra-evals", &proof.mask_evals);
    Some((point, fin - rho * proof.mask_evals.iter().copied().sum::<Ext5>()))
}

#[cfg(test)]
mod tests {
    use super::*;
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
}

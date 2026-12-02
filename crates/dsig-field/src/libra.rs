//! Libra round masking (Xie, Zhang, Zhang, Papamanthou, Song, CRYPTO 2019) for the sumchecks
//! of [`crate::sumcheck`].
//!
//! The prover commits a mask `G(X) = sum_i g_i(X_i)` before the sumcheck, sends
//! `S_G = sum_{x in {0,1}^m} G(x)`, the verifier draws `rho`, and the sumcheck runs on
//! `F + rho G` from the claim `H + rho S_G`. In round `i` the prover adds
//! `rho * sum_{x > i} G(r_<i, X, x_>i)` to its message; after the last round it reveals
//! `g_i(r_i)` for every `i`, which the caller opens against the mask commitment, and the
//! verifier subtracts `rho * sum_i g_i(r_i)` from the reduced claim.
//!
//! Every mask here represents `g_i` as the multilinear extension of a table of `2^ell` cells at
//! the power point `(y, y^2, y^4, ..., y^(2^(ell-1)))`, a polynomial of degree `2^ell - 1` whose
//! monomial coefficients are the cells' Moebius transform: uniform cells give a uniform `g_i`
//! of that degree, and `g_i(r)` is an ordinary multilinear claim on the committed cells.
//! [`RoundMask`] is the `ell = 2` case with `E` cells; [`LimbMaskBank`] packs many rounds of
//! `ell <= LIMB_SLOT_VARS` masks as five base-field limb columns.

#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use crate::ext5::{Ext5, dot_base, limb_kronecker_point};
use crate::field::Field;
use crate::fp::Fp;
use crate::poly::eq_table;
use crate::rng::XofRng;
use crate::sumcheck::{DEFAULT_ROUND_LABEL, bind, product_message, verify_rounds};
use crate::transcript::Transcript;

/// The per-round univariates `g_0, ..., g_{m-1}` of a Libra mask `G(X) = sum_i g_i(X_i)`.
pub trait LibraMask<F: Field> {
    /// `m`, the number of sumcheck rounds the mask covers.
    fn rounds(&self) -> usize;
    /// `g_round(y)`.
    fn eval(&self, round: usize, y: F) -> F;
}

/// Libra's hypercube sums scale by powers of two, which vanish in characteristic two: there
/// `S_G` and every round term would be zero whatever the mask, and the mask would hide nothing.
fn assert_odd_characteristic<F: Field>() {
    assert!(F::ONE + F::ONE != F::ZERO, "Libra masking needs a field of odd characteristic");
}

/// `2^k` in `F`.
fn pow2<F: Field>(k: usize) -> F {
    let two = F::ONE + F::ONE;
    (0..k).fold(F::ONE, |acc, _| acc * two)
}

/// `S_G = sum_{x in {0,1}^m} G(x) = 2^(m-1) sum_i (g_i(0) + g_i(1))`.
pub fn mask_sum<F: Field>(g: &(impl LibraMask<F> + ?Sized)) -> F {
    let m = g.rounds();
    assert!(m >= 1, "a Libra mask covers at least one round");
    assert_odd_characteristic::<F>();
    pow2::<F>(m - 1) * (0..m).map(|i| g.eval(i, F::ZERO) + g.eval(i, F::ONE)).sum::<F>()
}

/// The prover's state across the rounds of a masked sumcheck: the running prefix
/// `sum_{j < i} g_j(r_j)` and the suffix sums `sum_{j > i} (g_j(0) + g_j(1))`.
pub struct LibraRounds<F> {
    suffix: Vec<F>,
    prefix: F,
    round: usize,
}

impl<F: Field> LibraRounds<F> {
    pub fn new(g: &(impl LibraMask<F> + ?Sized)) -> Self {
        let m = g.rounds();
        assert!(m >= 1, "a Libra mask covers at least one round");
        assert_odd_characteristic::<F>();
        let mut suffix = vec![F::ZERO; m];
        for i in (0..m - 1).rev() {
            suffix[i] = suffix[i + 1] + g.eval(i + 1, F::ZERO) + g.eval(i + 1, F::ONE);
        }
        Self { suffix, prefix: F::ZERO, round: 0 }
    }

    /// The current round's polynomial of `G`, `sum_{x > i} G(r_<i, X, x_>i)`, at `x`.
    pub fn round_value(&self, g: &(impl LibraMask<F> + ?Sized), x: F) -> F {
        let (m, i) = (g.rounds(), self.round);
        assert!(i < m, "every round of the mask is already bound");
        let tail = if i + 1 < m { pow2::<F>(m - 2 - i) * self.suffix[i] } else { F::ZERO };
        pow2::<F>(m - 1 - i) * (self.prefix + g.eval(i, x)) + tail
    }

    /// Add `rho` times the current round's polynomial of `G` to a round message in the encoded
    /// form `[p(node_0), p(node_2), ..., p(node_d)]` (node 1 omitted), whose degree is therefore
    /// `d = msg.len()`. A full evaluation vector would be masked at shifted nodes.
    pub fn mask_message(&self, g: &(impl LibraMask<F> + ?Sized), rho: F, msg: &mut [F]) {
        let degree = msg.len() as u64;
        for (e, x) in msg.iter_mut().zip((0..=degree).filter(|&x| x != 1)) {
            *e += rho * self.round_value(g, F::domain_node(x));
        }
    }

    /// Bind the current round to its challenge `r`; returns `g_i(r)`, the value the prover
    /// reveals for this round.
    pub fn bind(&mut self, g: &(impl LibraMask<F> + ?Sized), r: F) -> F {
        let gr = g.eval(self.round, r);
        self.prefix += gr;
        self.round += 1;
        gr
    }
}

/// The verifier's reduction: the masked sumcheck's reduced claim minus `rho sum_i g_i(r_i)`,
/// the claimed value of the unmasked summand at the point.
pub fn unmask<F: Field>(reduced: F, rho: F, mask_evals: &[F]) -> F {
    reduced - rho * mask_evals.iter().copied().sum::<F>()
}

/// `(ell, 2^ell - 1)`: the cell-table width and degree of the least power mask whose degree
/// covers a round polynomial of degree `raw_deg`.
pub fn power_mask_degree(raw_deg: usize) -> (usize, usize) {
    let ell = (raw_deg + 1).next_power_of_two().trailing_zeros() as usize;
    (ell, (1usize << ell) - 1)
}

/// `(y, y^2, y^4, ..., y^(2^(ell-1)))`, zero-padded to `width`.
pub fn power_point<F: Field>(y: F, ell: usize, width: usize) -> Vec<F> {
    assert!(ell <= width);
    let mut p = Vec::with_capacity(width);
    let mut cur = y;
    for _ in 0..ell {
        p.push(cur);
        cur = cur.square();
    }
    p.resize(width, F::ZERO);
    p
}

/// Degree of [`RoundMask`], and the least degree of a round message masked by it.
pub const MASK_DEGREE: usize = 3;

/// One `ell = 2` round mask over `E`: `g(Y) = sum_p w_p eq((Y, Y^2), p)`. The four products
/// `{1 - Y, Y} x {1 - Y^2, Y^2}` are a basis of the polynomials of degree `<= 3`, so `g` is
/// uniform among them when the `w_p` are uniform.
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

impl LibraMask<Ext5> for [RoundMask] {
    fn rounds(&self) -> usize {
        self.len()
    }

    fn eval(&self, round: usize, y: Ext5) -> Ext5 {
        self[round].eval(y)
    }
}

/// A Libra-masked product sumcheck under [`DEFAULT_ROUND_LABEL`]. `mask_evals[i] = g_i(r_i)`
/// are the values the caller must open against the mask commitment.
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

/// Prove `claim = sum_x prod_i factors[i](x)` with one [`RoundMask`] per variable. Round
/// messages have degree `max(factors.len(), MASK_DEGREE)`. Returns the proof, the point and
/// every factor's value at the point.
pub fn prove_product_masked(
    t: &mut Transcript,
    mut factors: Vec<Vec<Ext5>>,
    masks: &[RoundMask],
) -> (MaskedSumcheck, Vec<Ext5>, Vec<Ext5>) {
    let len = factors[0].len();
    assert!(len.is_power_of_two() && len >= 2 && factors.iter().all(|f| f.len() == len));
    let vars = len.trailing_zeros() as usize;
    assert_eq!(masks.len(), vars, "one mask per round");
    let degree = factors.len().max(MASK_DEGREE);
    let s_g = mask_sum(masks);
    t.absorb_ext(b"sumcheck/libra-sum", &[s_g]);
    let rho = t.challenge_ext();
    let mut libra = LibraRounds::new(masks);
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    let mut mask_evals = Vec::with_capacity(vars);
    for _ in 0..vars {
        let mut msg = product_message(&factors, degree);
        libra.mask_message(masks, rho, &mut msg);
        t.absorb_ext(DEFAULT_ROUND_LABEL, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        mask_evals.push(libra.bind(masks, r));
        bind(&mut factors, r);
    }
    t.absorb_ext(b"sumcheck/libra-evals", &mask_evals);
    let finals = factors.iter().map(|f| f[0]).collect();
    (MaskedSumcheck { mask_sum: s_g, rounds, mask_evals }, point, finals)
}

/// Replay [`prove_product_masked`] for a product of `factors` multilinear tables. Returns the
/// point and the claimed value of the *unmasked* product there, or `None` on a malformed
/// proof. The caller checks that value and opens `mask_evals`.
pub fn verify_product_masked(
    t: &mut Transcript,
    claim: Ext5,
    proof: &MaskedSumcheck,
    vars: usize,
    factors: usize,
) -> Option<(Vec<Ext5>, Ext5)> {
    if vars == 0 || proof.mask_evals.len() != vars {
        return None;
    }
    let degree = factors.max(MASK_DEGREE);
    t.absorb_ext(b"sumcheck/libra-sum", &[proof.mask_sum]);
    let rho = t.challenge_ext();
    let (point, fin) = verify_rounds(t, DEFAULT_ROUND_LABEL, claim + rho * proof.mask_sum, &proof.rounds, vars, degree)?;
    t.absorb_ext(b"sumcheck/libra-evals", &proof.mask_evals);
    Some((point, unmask(fin, rho, &proof.mask_evals)))
}

/// Cells per slot of a [`LimbMaskBank`] are `2^LIMB_SLOT_VARS`: masks up to degree 15.
pub const LIMB_SLOT_VARS: usize = 4;

/// A bank of power masks over `E` stored as five base-field limb columns, one slot of
/// `2^LIMB_SLOT_VARS` cells per sumcheck round. A cell is `sum_l X^l L_l[cell]`, so a mask
/// value `g(r)` is opened by one multilinear claim on the stacked limbs at
/// [`Self::opening_point`] (see [`limb_kronecker_point`]).
pub struct LimbMaskBank {
    pub limbs: [Vec<Fp>; 5],
    pub slot_vars: usize,
}

impl LimbMaskBank {
    /// Uniform cells for at least `total_rounds` slots (rounded up to a power of two).
    pub fn sample(total_rounds: usize, rng: &mut XofRng) -> Self {
        let slot_vars = total_rounds.max(1).next_power_of_two().trailing_zeros() as usize;
        let len = 1usize << (LIMB_SLOT_VARS + slot_vars);
        Self { limbs: core::array::from_fn(|_| (0..len).map(|_| rng.fp()).collect()), slot_vars }
    }

    /// `g_slot(x)` for a mask of width `ell` (the slot's cells past `2^ell` sit at power-point
    /// coordinates fixed to zero and do not contribute).
    pub fn eval(&self, slot: usize, x: Ext5, ell: usize) -> Ext5 {
        assert!(ell <= LIMB_SLOT_VARS && slot < 1 << self.slot_vars);
        let weights = eq_table(&power_point(x, ell, LIMB_SLOT_VARS));
        let start = slot << LIMB_SLOT_VARS;
        let cells = start..start + (1 << LIMB_SLOT_VARS);
        let mut out = Ext5::ZERO;
        for (l, limb) in self.limbs.iter().enumerate() {
            let mut basis = [Fp::ZERO; 5];
            basis[l] = Fp::ONE;
            out += dot_base(&weights, &limb[cells.clone()]) * Ext5(basis);
        }
        out
    }

    /// [`limb_mask_opening_point`] for this bank.
    pub fn opening_point(&self, slot: usize, r: Ext5, ell: usize) -> (Vec<Ext5>, Ext5) {
        limb_mask_opening_point(self.slot_vars, slot, r, ell)
    }

    /// The `rounds` consecutive slots from `start`, read as width-`ell` masks.
    pub fn view(&self, start: usize, rounds: usize, ell: usize) -> LimbMaskView<'_> {
        assert!(start + rounds <= 1 << self.slot_vars);
        LimbMaskView { bank: self, start, rounds, ell }
    }
}

/// The point, in the variables of a [`LimbMaskBank`] with `slot_vars` slot bits (power point,
/// slot bits, limb index), at which its stacked limb columns evaluate to `c * g_slot(r)`, and
/// the scale `c`. The verifier, which holds no bank, derives its opening claims from this.
pub fn limb_mask_opening_point(slot_vars: usize, slot: usize, r: Ext5, ell: usize) -> (Vec<Ext5>, Ext5) {
    assert!(ell <= LIMB_SLOT_VARS && slot < 1 << slot_vars);
    let (z, c) = limb_kronecker_point();
    let mut pt = power_point(r, ell, LIMB_SLOT_VARS);
    pt.extend((0..slot_vars).map(|b| Ext5::from_u64(((slot >> b) & 1) as u64)));
    pt.extend_from_slice(z);
    (pt, *c)
}

/// A run of [`LimbMaskBank`] slots as the [`LibraMask`] of one sumcheck.
pub struct LimbMaskView<'a> {
    pub bank: &'a LimbMaskBank,
    pub start: usize,
    pub rounds: usize,
    pub ell: usize,
}

impl LibraMask<Ext5> for LimbMaskView<'_> {
    fn rounds(&self) -> usize {
        self.rounds
    }

    fn eval(&self, round: usize, y: Ext5) -> Ext5 {
        assert!(round < self.rounds);
        self.bank.eval(self.start + round, y, self.ell)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::{mle_eval, mle_eval_base};
    use crate::rng::SplitMix64;

    /// `G` summed over the hypercube, and the round polynomial, by enumeration.
    fn brute(g: &(impl LibraMask<Ext5> + ?Sized), prefix_r: &[Ext5], x: Ext5) -> Ext5 {
        let (m, i) = (g.rounds(), prefix_r.len());
        let fixed: Ext5 = prefix_r.iter().enumerate().map(|(j, &r)| g.eval(j, r)).sum();
        (0..1usize << (m - 1 - i))
            .map(|bits| {
                let rest: Ext5 = (i + 1..m)
                    .map(|j| g.eval(j, Ext5::from_u64(((bits >> (j - i - 1)) & 1) as u64)))
                    .sum();
                fixed + g.eval(i, x) + rest
            })
            .sum()
    }

    #[test]
    fn mask_sum_and_round_values_match_enumeration() {
        let mut rng = SplitMix64::new(4);
        for m in [1usize, 2, 5, 9] {
            let masks: Vec<RoundMask> = (0..m).map(|_| RoundMask([(); 4].map(|_| rng.ext5()))).collect();
            let g = masks.as_slice();
            let total: Ext5 = (0..1usize << m)
                .map(|x| (0..m).map(|i| g.eval(i, Ext5::from_u64(((x >> i) & 1) as u64))).sum::<Ext5>())
                .sum();
            assert_eq!(mask_sum(g), total);
            let mut libra = LibraRounds::new(g);
            let mut rs = Vec::new();
            for _ in 0..m {
                for x in 0..5 {
                    let x = Ext5::from_u64(x);
                    assert_eq!(libra.round_value(g, x), brute(g, &rs, x));
                }
                let r = rng.ext5();
                assert_eq!(libra.bind(g, r), g.eval(rs.len(), r));
                rs.push(r);
            }
        }
    }

    #[test]
    fn power_masks_are_the_cell_extension_at_the_power_point() {
        let mut rng = SplitMix64::new(8);
        let mut xof = XofRng::from_seed([3; 32]);
        let bank = LimbMaskBank::sample(5, &mut xof);
        assert_eq!(bank.slot_vars, 3);
        let y = rng.ext5();
        for ell in 1..=LIMB_SLOT_VARS {
            for slot in [0, 4, 7] {
                let start = slot << LIMB_SLOT_VARS;
                let pt = power_point(y, ell, LIMB_SLOT_VARS);
                let want: Ext5 = (0..5)
                    .map(|l| {
                        let mut basis = [Fp::ZERO; 5];
                        basis[l] = Fp::ONE;
                        mle_eval_base(&bank.limbs[l][start..start + 16], &pt) * Ext5(basis)
                    })
                    .sum();
                assert_eq!(bank.eval(slot, y, ell), want);
            }
        }
        // `RoundMask` is the `ell = 2` power mask with `E` cells.
        let m = RoundMask([(); 4].map(|_| rng.ext5()));
        assert_eq!(m.eval(y), mle_eval(&m.0, &power_point(y, 2, 2)));
        assert_eq!(power_mask_degree(3), (2, 3));
        assert_eq!(power_mask_degree(4), (3, 7));
        assert_eq!(power_mask_degree(15), (4, 15));
    }

    #[test]
    fn opening_point_opens_the_scaled_mask_value() {
        let mut xof = XofRng::from_seed([9; 32]);
        let bank = LimbMaskBank::sample(3, &mut xof);
        let mut stacked: Vec<Fp> = bank.limbs.iter().flatten().copied().collect();
        stacked.resize(8 << (LIMB_SLOT_VARS + bank.slot_vars), Fp::ZERO);
        let r = SplitMix64::new(2).ext5();
        for slot in 0..3 {
            let (pt, c) = bank.opening_point(slot, r, 3);
            assert_eq!(mle_eval_base(&stacked, &pt), c * bank.eval(slot, r, 3));
        }
    }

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
        // A revealed mask value that is not `g_i(r_i)` shifts the unmasked claim by `rho`
        // times the error, so it is caught by the caller's check of the product.
        let mut forged = proof.clone();
        forged.mask_evals[2] += Ext5::ONE;
        let (_, moved) = verify_product_masked(&mut Transcript::new(b"m"), claim, &forged, 4, 2).unwrap();
        assert_ne!(moved, fin);
    }
}

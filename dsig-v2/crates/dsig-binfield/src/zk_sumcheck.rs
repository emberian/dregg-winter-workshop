//! Zero-knowledge sumcheck over `BinExt` with a characteristic-2 mask.
//!
//! # The mask
//!
//! Libra's mask `sum_k g_k(x_k)` \[XZZPS19, §4.1\] contributes `2^(n-k-1) g_k(X)` to round `k`,
//! which is zero in characteristic 2 for every round but the last (the reason
//! `dsig_field::libra` refuses binary fields). This module masks with
//!
//! ```text
//! g(x) = sum_k g_k(x_k) * prod_{j != k} x_j,     deg g_k = d_k (the degree of round k),
//! ```
//!
//! whose hypercube sum is `G = sum_k (g_k(0) + g_k(1))` and whose round-`k` polynomial is
//! `P_k g_k(X) + X c_k` with `P_k = prod_{j < k} r_j` and
//! `c_k = sum_{i < k} g_i(r_i) prod_{j < k, j != i} r_j + P_k sum_{i > k} (g_i(0) + g_i(1))`
//! ([`MaskedProver`] keeps `P_k`, the first sum `A_k`, and the suffix sums).
//!
//! # Protocol
//!
//! For a claim `sum_{x in {0,1}^n} f(x) = H` with round degrees `d_k`:
//!
//! 1. the prover has committed the mask coefficients (the caller's job: a hiding commitment
//!    opened by linear queries) and sends `G`; the verifier draws `rho`;
//! 2. the parties run the sumcheck of `f + rho g` on `H + rho G`; round messages use the shared
//!    wire format of `dsig_field::sumcheck` (evaluations at nodes `0, 2, ..., d_k`);
//! 3. the prover sends `e_k = g_k(r_k)` for every round; [`verify`] returns them as
//!    [`MaskQueries`] together with `f(r) = s_(n-1)(r_(n-1)) - rho sum_k e_k prod_{j != k} r_j`.
//!
//! The `e_k` are bound only by the caller's opening of the mask commitment: [`verify`] alone is
//! not sound, since a prover that chooses `e_k` (or the mask) after the rounds can reach any final
//! value (`regression_adaptive_cheater_is_caught_only_by_the_mask_opening`). The caller must absorb the mask commitment into the transcript before calling [`prove`]
//! / [`verify`] (so before `rho` is drawn) and discharge the returned [`MaskQueries`] as linear
//! queries on it. `G` needs no opening: a wrong `G` only makes the checked claim `H + rho G` false.
//!
//! The closed forms of `G` and of the mask's round polynomials that [`MaskedProver`] computes are
//! proved against `g` itself in Lean (`ZkSumcheckChar2.maskPoly_cube_sum`, `maskPoly_round`,
//! `roundCoeff_eval_is_cube_sum`, over any commutative ring) and checked by brute force here.
//!
//! # Zero knowledge
//!
//! `Dsig.Crypto.ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection` (Lean): for
//! `rho != 0` and `r_0, ..., r_(n-2)` nonzero, the map `g -> g + delta` with
//! `delta_k(X) = D_k(X) / P_k + X D_k(r_k) / P_(k+1)` (last round without the second term),
//! `D_k = (W_k - W'_k) / rho`, is a bijection of the mask space that turns the transcript
//! `(G, s_0, ..., s_(n-1), e_0, ..., e_(n-1))` of witness round polynomials `W` into that of `W'`,
//! whenever both are honest round polynomials for the same claim `H` and the same final value
//! `f(r)`. Under a uniform mask the transcript therefore depends on the witness only through
//! `(H, f(r))`, and [`simulate`] (the honest prover on a dummy witness with the same `(H, f(r))`)
//! has the real distribution exactly; the statistical distance is the probability of `rho = 0`
//! or a zero challenge among `r_0, ..., r_(n-2)`, at most `n / 2^320`. That is a statement about
//! the interactive protocol with uniform verifier coins; the Fiat–Shamir transcript inherits it in
//! the random-oracle model.
//!
//! \[XZZPS19\] Xie, Zhang, Zhang, Papamanthou, Song. Libra. CRYPTO 2019.

use dsig_field::Field;
use dsig_field::poly::{horner, interpolate_at};
use dsig_field::sumcheck::{decode_round_evals, encode_round_evals};

use crate::ext::BinExt;
use crate::transcript::BinTranscript;

/// The mask `g = sum_k g_k(x_k) prod_{j != k} x_j`; `polys[k]` are the coefficients of `g_k`
/// (`polys[k][c]` multiplies `X^c`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Char2Mask {
    pub polys: Vec<Vec<BinExt>>,
}

impl Char2Mask {
    /// A mask with `g_k` of degree `degrees[k]`, coefficients from `sample`.
    pub fn random(degrees: &[usize], mut sample: impl FnMut() -> BinExt) -> Self {
        Self { polys: degrees.iter().map(|&d| (0..=d).map(|_| sample()).collect()).collect() }
    }

    pub fn vars(&self) -> usize {
        self.polys.len()
    }

    /// `g_k(0) + g_k(1)`.
    fn sum01(&self, k: usize) -> BinExt {
        let p = &self.polys[k];
        p[0] + horner(p, BinExt::ONE)
    }

    /// `G = sum_x g(x) = sum_k (g_k(0) + g_k(1))`.
    pub fn hypercube_sum(&self) -> BinExt {
        (0..self.vars()).fold(BinExt::ZERO, |a, k| a + self.sum01(k))
    }

    /// `g_k(x)`.
    pub fn eval_univariate(&self, k: usize, x: BinExt) -> BinExt {
        horner(&self.polys[k], x)
    }

    /// `g(point)`.
    pub fn value(&self, point: &[BinExt]) -> BinExt {
        assert_eq!(point.len(), self.vars());
        let evals: Vec<BinExt> = point.iter().enumerate().map(|(k, &r)| self.eval_univariate(k, r)).collect();
        mask_value(point, &evals)
    }
}

/// `g(r) = sum_k e_k prod_{j != k} r_j` from the per-round values `e_k = g_k(r_k)`.
pub fn mask_value(point: &[BinExt], evals: &[BinExt]) -> BinExt {
    assert_eq!(point.len(), evals.len());
    let n = point.len();
    // suffix[k] = prod_{j >= k} r_j
    let mut suffix = vec![BinExt::ONE; n + 1];
    for k in (0..n).rev() {
        suffix[k] = suffix[k + 1] * point[k];
    }
    let mut prefix = BinExt::ONE;
    let mut acc = BinExt::ZERO;
    for k in 0..n {
        acc += evals[k] * prefix * suffix[k + 1];
        prefix *= point[k];
    }
    acc
}

/// Round state of the mask: `P_k`, `A_k = sum_{i < k} g_i(r_i) prod_{j < k, j != i} r_j`, and the
/// suffix sums `S_k = sum_{i > k} (g_i(0) + g_i(1))`.
pub struct MaskedProver<'a> {
    mask: &'a Char2Mask,
    rho: BinExt,
    round: usize,
    prefix: BinExt,
    acc: BinExt,
    suffix: Vec<BinExt>,
    evals: Vec<BinExt>,
}

impl<'a> MaskedProver<'a> {
    pub fn new(mask: &'a Char2Mask, rho: BinExt) -> Self {
        let n = mask.vars();
        let mut suffix = vec![BinExt::ZERO; n];
        for k in (0..n.saturating_sub(1)).rev() {
            suffix[k] = suffix[k + 1] + mask.sum01(k + 1);
        }
        Self { mask, rho, round: 0, prefix: BinExt::ONE, acc: BinExt::ZERO, suffix, evals: Vec::with_capacity(n) }
    }

    /// `rho s^g_k(node_x)` for `x = 0, ..., d_k` (all nodes, node 1 included).
    pub fn round_evals(&self) -> Vec<BinExt> {
        let k = self.round;
        let c = self.acc + self.prefix * self.suffix[k];
        (0..self.mask.polys[k].len())
            .map(|x| {
                let node = BinExt::domain_node(x as u64);
                self.rho * (self.prefix * self.mask.eval_univariate(k, node) + node * c)
            })
            .collect()
    }

    /// Bind round `k` to `r`.
    pub fn bind(&mut self, r: BinExt) {
        let e = self.mask.eval_univariate(self.round, r);
        self.acc = self.acc * r + self.prefix * e;
        self.prefix *= r;
        self.evals.push(e);
        self.round += 1;
    }

    /// The opened values `e_k = g_k(r_k)`.
    pub fn into_evals(self) -> Vec<BinExt> {
        assert_eq!(self.round, self.mask.vars(), "every round bound");
        self.evals
    }
}

/// The witness side of a sumcheck: all `d + 1` node evaluations of the current round
/// polynomial, then binding the round's variable.
pub trait RoundOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt>;
    fn bind(&mut self, r: BinExt);
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkSumcheckProof {
    /// `G`, sent before `rho`.
    pub mask_sum: BinExt,
    /// Round messages `[s_k(0), s_k(node_2), ..., s_k(node_d)]` of `f + rho g`.
    pub rounds: Vec<Vec<BinExt>>,
    /// `e_k = g_k(r_k)`.
    pub mask_evals: Vec<BinExt>,
}

impl ZkSumcheckProof {
    /// Bytes of field elements when an enclosing protocol supplies the round shape.
    pub fn scalar_bytes(&self) -> usize {
        crate::BIN_EXT_BYTES * (1 + self.rounds.iter().map(Vec::len).sum::<usize>() + self.mask_evals.len())
    }

    /// Size of the self-delimiting standalone encoding.
    pub fn byte_len(&self) -> usize {
        self.scalar_bytes() + 4 + 8 * (2 + self.rounds.len())
    }
}

/// The linear queries `g_k(r_k) = e_k` on the mask commitment that [`verify`] leaves to its
/// caller.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskQueries {
    pub point: Vec<BinExt>,
    pub evals: Vec<BinExt>,
}

/// Prove `sum_x f(x) = claim` (the honest claim, absorbed before `rho`) with the mask `mask` (degrees `degrees`, which must equal the
/// mask's). Returns the proof and the point `r`.
pub fn prove(
    claim: BinExt,
    witness: &mut impl RoundOracle,
    degrees: &[usize],
    mask: &Char2Mask,
    label: &[u8],
    t: &mut BinTranscript,
) -> (ZkSumcheckProof, Vec<BinExt>) {
    assert!(!degrees.is_empty(), "at least one round");
    assert!(mask.polys.iter().map(|p| p.len() - 1).eq(degrees.iter().copied()), "mask degrees");
    let mask_sum = mask.hypercube_sum();
    t.absorb_ext(b"zk-sumcheck/claim", &[claim]);
    t.absorb_ext(b"zk-sumcheck/mask-sum", &[mask_sum]);
    let rho = t.challenge_ext();
    let mut mp = MaskedProver::new(mask, rho);
    let mut rounds = Vec::with_capacity(degrees.len());
    let mut point = Vec::with_capacity(degrees.len());
    for &d in degrees {
        let w = witness.round_evals(d);
        assert_eq!(w.len(), d + 1);
        let full: Vec<BinExt> = w.iter().zip(mp.round_evals()).map(|(&a, b)| a + b).collect();
        let msg = encode_round_evals(&full);
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        witness.bind(r);
        mp.bind(r);
        rounds.push(msg);
        point.push(r);
    }
    let mask_evals = mp.into_evals();
    t.absorb_ext(b"zk-sumcheck/mask-evals", &mask_evals);
    (ZkSumcheckProof { mask_sum, rounds, mask_evals }, point)
}

/// Replay a [`prove`] transcript for `claim`. Returns the point `r`, the reduced witness claim
/// `f(r)`, and the mask queries the caller must discharge.
pub fn verify(
    claim: BinExt,
    proof: &ZkSumcheckProof,
    degrees: &[usize],
    label: &[u8],
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, BinExt, MaskQueries)> {
    if degrees.is_empty() || proof.rounds.len() != degrees.len() || proof.mask_evals.len() != degrees.len() {
        return None;
    }
    t.absorb_ext(b"zk-sumcheck/claim", &[claim]);
    t.absorb_ext(b"zk-sumcheck/mask-sum", &[proof.mask_sum]);
    let rho = t.challenge_ext();
    let mut running = claim + rho * proof.mask_sum;
    let mut point = Vec::with_capacity(degrees.len());
    for (msg, &d) in proof.rounds.iter().zip(degrees) {
        if msg.len() != d {
            return None;
        }
        let evals = decode_round_evals(running, msg, d)?;
        t.absorb_ext(label, msg);
        let r = t.challenge_ext();
        running = interpolate_at(&evals, r);
        point.push(r);
    }
    t.absorb_ext(b"zk-sumcheck/mask-evals", &proof.mask_evals);
    let f_final = running + rho * mask_value(&point, &proof.mask_evals);
    Some((point.clone(), f_final, MaskQueries { point, evals: proof.mask_evals.clone() }))
}

/// A witness given by its round polynomials alone (all node evaluations per round).
pub struct ScriptedWitness {
    rounds: Vec<Vec<BinExt>>,
    k: usize,
}

impl RoundOracle for ScriptedWitness {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        assert_eq!(self.rounds[self.k].len(), degree + 1);
        self.rounds[self.k].clone()
    }
    fn bind(&mut self, _r: BinExt) {
        self.k += 1;
    }
}

/// The interactive simulator for fixed verifier coins: the honest masked prover on the dummy
/// witness `W_k(X) = w_k X` (`w_0 = claim`, `w_k = W_(k-1)(r_(k-1))`) with the last round shifted
/// by a constant so that `W_(n-1)(r_(n-1)) = final_value`. Returns `(G, round polynomials as all
/// node evaluations, e_k)`. Requires `degrees[k] >= 1`.
pub fn simulate(
    claim: BinExt,
    final_value: BinExt,
    degrees: &[usize],
    rho: BinExt,
    point: &[BinExt],
    mask: &Char2Mask,
) -> (BinExt, Vec<Vec<BinExt>>, Vec<BinExt>) {
    let dummy = dummy_rounds(claim, final_value, degrees, point);
    transcript_with_coins(&dummy, rho, point, mask)
}

/// Round polynomials (all node evaluations) of the dummy witness of [`simulate`].
pub fn dummy_rounds(claim: BinExt, final_value: BinExt, degrees: &[usize], point: &[BinExt]) -> Vec<Vec<BinExt>> {
    let n = degrees.len();
    let mut w = claim;
    let mut out = Vec::with_capacity(n);
    for k in 0..n {
        assert!(degrees[k] >= 1);
        let shift = if k + 1 == n { final_value + w * point[k] } else { BinExt::ZERO };
        out.push((0..=degrees[k]).map(|x| shift + w * BinExt::domain_node(x as u64)).collect());
        w *= point[k];
    }
    out
}

/// The masked transcript `(G, s_k, e_k)` of witness round polynomials `rounds` (all node
/// evaluations) under fixed coins `(rho, point)`.
pub fn transcript_with_coins(
    rounds: &[Vec<BinExt>],
    rho: BinExt,
    point: &[BinExt],
    mask: &Char2Mask,
) -> (BinExt, Vec<Vec<BinExt>>, Vec<BinExt>) {
    let mut mp = MaskedProver::new(mask, rho);
    let mut out = Vec::with_capacity(rounds.len());
    for (w, &r) in rounds.iter().zip(point) {
        out.push(w.iter().zip(mp.round_evals()).map(|(&a, b)| a + b).collect());
        mp.bind(r);
    }
    (mask.hypercube_sum(), out, mp.into_evals())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::fold;
    use dsig_field::rng::XofRng;
    use dsig_field::sumcheck::product_message;

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| crate::GF2_64(rng.next_u64())))
    }

    /// `f = a * b * c` over multilinear tables, degree 3.
    struct Product3(Vec<Vec<BinExt>>);

    impl RoundOracle for Product3 {
        fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
            let msg = product_message(&self.0, degree);
            let full_sum: BinExt = (0..self.0[0].len()).map(|x| self.0.iter().map(|t| t[x]).product::<BinExt>()).sum();
            let mut full = vec![msg[0], full_sum + msg[0]];
            full.extend_from_slice(&msg[1..]);
            full
        }
        fn bind(&mut self, r: BinExt) {
            for t in &mut self.0 {
                *t = fold(t, r);
            }
        }
    }

    fn tables(n: usize, rng: &mut XofRng) -> Vec<Vec<BinExt>> {
        (0..3).map(|_| (0..1 << n).map(|_| rand_ext(rng)).collect()).collect()
    }

    fn hypercube(f: &[Vec<BinExt>]) -> BinExt {
        (0..f[0].len()).map(|x| f.iter().map(|t| t[x]).product::<BinExt>()).sum()
    }

    /// Brute-force `sum_x g(x)` and the round polynomials of `g` against the closed forms.
    #[test]
    fn mask_closed_forms_match_brute_force() {
        let mut rng = XofRng::from_seed([1; 32]);
        let n = 4;
        let degrees = [2, 3, 1, 5];
        let mask = Char2Mask::random(&degrees, || rand_ext(&mut rng));
        let g = |x: &[BinExt]| -> BinExt {
            (0..n)
                .map(|k| mask.eval_univariate(k, x[k]) * (0..n).filter(|&j| j != k).map(|j| x[j]).product::<BinExt>())
                .sum()
        };
        let bit = |v: usize, i: usize| BinExt::from_bit((v >> i) & 1 == 1);
        let total: BinExt = (0..1 << n).map(|v| g(&(0..n).map(|i| bit(v, i)).collect::<Vec<_>>())).sum();
        assert_eq!(total, mask.hypercube_sum());
        let point: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        assert_eq!(mask.value(&point), g(&point));
        let rho = BinExt::ONE;
        let mut mp = MaskedProver::new(&mask, rho);
        for k in 0..n {
            let ev = mp.round_evals();
            for (x, &e) in ev.iter().enumerate() {
                let xn = BinExt::domain_node(x as u64);
                let brute: BinExt = (0..1 << (n - k - 1))
                    .map(|v| {
                        let mut pt: Vec<BinExt> = point[..k].to_vec();
                        pt.push(xn);
                        pt.extend((0..n - k - 1).map(|i| bit(v, i)));
                        g(&pt)
                    })
                    .sum();
                assert_eq!(e, brute, "round {k} node {x}");
            }
            mp.bind(point[k]);
        }
    }

    #[test]
    fn zk_sumcheck_roundtrip_and_final_value() {
        let mut rng = XofRng::from_seed([2; 32]);
        let n = 6;
        let f = tables(n, &mut rng);
        let claim = hypercube(&f);
        let degrees = vec![3; n];
        let mask = Char2Mask::random(&degrees, || rand_ext(&mut rng));
        let mut w = Product3(f.clone());
        let mut tp = BinTranscript::new(b"zk");
        let (proof, point) = prove(claim, &mut w, &degrees, &mask, b"r", &mut tp);
        let mut tv = BinTranscript::new(b"zk");
        let (vpoint, f_final, q) = verify(claim, &proof, &degrees, b"r", &mut tv).unwrap();
        assert_eq!(vpoint, point);
        let expect: BinExt = f.iter().map(|t| crate::poly::mle_eval(t, &point)).product();
        assert_eq!(f_final, expect);
        // The mask queries agree with the committed mask.
        for (k, &e) in q.evals.iter().enumerate() {
            assert_eq!(e, mask.eval_univariate(k, q.point[k]));
        }
        // Soundness falsifiers: a wrong claim, a tampered round, and a tampered mask opening all move
        // the reduced claim away from the true `f(r)` (or the mask queries away from the mask).
        let (bpt, bad, _) = verify(claim + BinExt::ONE, &proof, &degrees, b"r", &mut BinTranscript::new(b"zk")).unwrap();
        let bexpect: BinExt = f.iter().map(|t| crate::poly::mle_eval(t, &bpt)).product();
        assert_ne!(bad, bexpect);
        let mut p2 = proof.clone();
        p2.rounds[2][1] += BinExt::ONE;
        let (pt2, bad, _) = verify(claim, &p2, &degrees, b"r", &mut BinTranscript::new(b"zk")).unwrap();
        let expect2: BinExt = f.iter().map(|t| crate::poly::mle_eval(t, &pt2)).product();
        assert_ne!(bad, expect2);
        let mut p3 = proof.clone();
        p3.mask_evals[1] += BinExt::ONE;
        let (pt3, _, q3) = verify(claim, &p3, &degrees, b"r", &mut BinTranscript::new(b"zk")).unwrap();
        assert_ne!(q3.evals[1], mask.eval_univariate(1, pt3[1]), "the caller's mask opening rejects");
        // Shape.
        let mut p4 = proof;
        p4.rounds[0].pop();
        assert!(verify(claim, &p4, &degrees, b"r", &mut BinTranscript::new(b"zk")).is_none());
    }

    /// The Lean bijection in Rust: two witnesses with the same claim and final value, the
    /// translated mask `g + delta` maps one transcript onto the other.
    /// An adaptive cheater claims `H + delta`, shifts round `k` by `delta_k X` (which moves its
    /// sum by `delta_k`, and `delta_(k+1) = delta_k r_k`), and after the last challenge moves
    /// the last mask value so that the reduced claim is the true `f(r)`. [`verify`] accepts and
    /// returns the true `f(r)`. Only the opening of the committed mask rejects.
    #[test]
    fn regression_adaptive_cheater_is_caught_only_by_the_mask_opening() {
        use crate::{zk_masks, zk_pcs};
        let mut rng = XofRng::from_seed([9; 32]);
        let n = 6;
        let f = tables(n, &mut rng);
        let claim = hypercube(&f);
        let false_claim = claim + BinExt::ONE;
        let degrees = vec![3; n];
        let mask = Char2Mask::random(&degrees, || rand_ext(&mut rng));
        let mut bank = zk_masks::MaskBank::new();
        let layout = bank.push_mask(&mask);
        let pcs = zk_pcs::ZkPcsParams::qrom_128(12).unwrap();
        let (com, state) = zk_pcs::commit(&pcs, &bank.message(12), || rand_ext(&mut rng));

        // The cheater follows the transcript of `prove`.
        let mut tp = BinTranscript::new(b"zk");
        tp.absorb_digest(b"masks", &com.root);
        tp.absorb_ext(b"zk-sumcheck/claim", &[false_claim]);
        tp.absorb_ext(b"zk-sumcheck/mask-sum", &[mask.hypercube_sum()]);
        let rho = tp.challenge_ext();
        let mut w = Product3(f.clone());
        let mut mp = MaskedProver::new(&mask, rho);
        let mut delta = false_claim + claim;
        let (mut rounds, mut point) = (Vec::new(), Vec::new());
        for &d in &degrees {
            let full: Vec<BinExt> = w
                .round_evals(d)
                .iter()
                .zip(mp.round_evals())
                .enumerate()
                .map(|(x, (&a, b))| a + b + delta * BinExt::domain_node(x as u64))
                .collect();
            let msg = encode_round_evals(&full);
            tp.absorb_ext(b"r", &msg);
            let r = tp.challenge_ext();
            w.bind(r);
            mp.bind(r);
            delta *= r;
            rounds.push(msg);
            point.push(r);
        }
        let mut evals = mp.into_evals();
        let pre: BinExt = point[..n - 1].iter().copied().product();
        evals[n - 1] += delta * (rho * pre).inverse();
        tp.absorb_ext(b"zk-sumcheck/mask-evals", &evals);
        let proof = ZkSumcheckProof { mask_sum: mask.hypercube_sum(), rounds, mask_evals: evals };

        let mut tv = BinTranscript::new(b"zk");
        tv.absorb_digest(b"masks", &com.root);
        let (vpoint, f_final, q) = verify(false_claim, &proof, &degrees, b"r", &mut tv).expect("the sumcheck alone accepts");
        assert_eq!(vpoint, point);
        let expect: BinExt = f.iter().map(|t| crate::poly::mle_eval(t, &point)).product();
        assert_eq!(f_final, expect, "the false claim is reduced to the true f(r)");
        let dense = zk_masks::dense_queries(&zk_masks::sumcheck_queries(&layout, &q), 12).unwrap();
        let pproof = zk_pcs::open(state, &dense, &mut tp).unwrap();
        assert!(zk_pcs::verify(&pcs, &com, &dense, &pproof, &mut tv).is_err(), "the mask opening rejects");

        // Control: the same flow with the honest prover on the true claim is accepted.
        let (com, state) = zk_pcs::commit(&pcs, &bank.message(12), || rand_ext(&mut rng));
        let mut tp = BinTranscript::new(b"zk");
        tp.absorb_digest(b"masks", &com.root);
        let (proof, _) = prove(claim, &mut Product3(f.clone()), &degrees, &mask, b"r", &mut tp);
        let mut tv = BinTranscript::new(b"zk");
        tv.absorb_digest(b"masks", &com.root);
        let (_, _, q) = verify(claim, &proof, &degrees, b"r", &mut tv).unwrap();
        let dense = zk_masks::dense_queries(&zk_masks::sumcheck_queries(&layout, &q), 12).unwrap();
        let pproof = zk_pcs::open(state, &dense, &mut tp).unwrap();
        assert_eq!(zk_pcs::verify(&pcs, &com, &dense, &pproof, &mut tv), Ok(()));
    }

    #[test]
    fn mask_translation_maps_transcripts() {
        let mut rng = XofRng::from_seed([3; 32]);
        let n = 5;
        let degrees = vec![3; n];
        let point: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        let rho = rand_ext(&mut rng);
        let f = tables(n, &mut rng);
        let claim = hypercube(&f);
        let real_rounds = {
            let mut w = Product3(f.clone());
            let mut out = Vec::new();
            for &r in &point {
                out.push(w.round_evals(3));
                w.bind(r);
            }
            out
        };
        let final_value: BinExt = f.iter().map(|t| crate::poly::mle_eval(t, &point)).product();
        let dummy = dummy_rounds(claim, final_value, &degrees, &point);
        let mask = Char2Mask::random(&degrees, || rand_ext(&mut rng));
        let delta = translation(&real_rounds, &dummy, rho, &point);
        let shifted = Char2Mask {
            polys: mask.polys.iter().zip(&delta.polys).map(|(a, b)| a.iter().zip(b).map(|(&x, &y)| x + y).collect()).collect(),
        };
        assert_eq!(transcript_with_coins(&real_rounds, rho, &point, &mask), transcript_with_coins(&dummy, rho, &point, &shifted));
        // A witness with a different final value is not reachable: the last mask opening moves.
        let other = dummy_rounds(claim, final_value + BinExt::ONE, &degrees, &point);
        let d2 = translation(&real_rounds, &other, rho, &point);
        let sh2 = Char2Mask {
            polys: mask.polys.iter().zip(&d2.polys).map(|(a, b)| a.iter().zip(b).map(|(&x, &y)| x + y).collect()).collect(),
        };
        assert_ne!(transcript_with_coins(&real_rounds, rho, &point, &mask), transcript_with_coins(&other, rho, &point, &sh2));
    }

    /// `delta_k(X) = D_k(X) / P_k + X D_k(r_k) / P_(k+1)` in coefficient form, `D_k = (W_k - W'_k) / rho`.
    fn translation(w: &[Vec<BinExt>], w2: &[Vec<BinExt>], rho: BinExt, point: &[BinExt]) -> Char2Mask {
        let n = point.len();
        let rho_inv = rho.inverse();
        let mut prefix = BinExt::ONE;
        let mut polys = Vec::with_capacity(n);
        for k in 0..n {
            let diff: Vec<BinExt> = w[k].iter().zip(&w2[k]).map(|(&a, &b)| (a + b) * rho_inv).collect();
            let mut coeffs = dsig_field::poly::interpolate_coeffs(&diff);
            let pinv = prefix.inverse();
            coeffs.iter_mut().for_each(|c| *c *= pinv);
            if k + 1 < n {
                coeffs[1] += interpolate_at(&diff, point[k]) * (prefix * point[k]).inverse();
            }
            polys.push(coeffs);
            prefix *= point[k];
        }
        Char2Mask { polys }
    }

    /// regression: Libra's additive mask `sum_k g_k(x_k)` in characteristic 2 leaves the first round's
    /// polynomial equal to the witness's (its contribution `2^(n-1) g_0(X) + const` is a constant
    /// times a power of two that vanishes), so two witnesses with the same claim and final value
    /// are told apart by the first message for every mask; the product mask hides it.
    #[test]
    fn regression_additive_mask_leaks_in_characteristic_two() {
        let mut rng = XofRng::from_seed([4; 32]);
        let n = 4;
        let degrees = vec![3; n];
        let point: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        let f = tables(n, &mut rng);
        let claim = hypercube(&f);
        let mut w = Product3(f.clone());
        let first = w.round_evals(3);
        let final_value: BinExt = {
            let mut w = Product3(f.clone());
            for &r in &point {
                w.bind(r);
            }
            w.0.iter().map(|t| t[0]).product()
        };
        let dummy = dummy_rounds(claim, final_value, &degrees, &point);
        assert_ne!(first, dummy[0], "the witnesses differ in round 0");
        // Additive mask: the round-0 polynomial of g = sum_k g_k(x_k) is
        // sum_{x_1..x_{n-1}} (g_0(X) + sum_{k>0} g_k(x_k)) = 2^(n-1) g_0(X) + 2^(n-2) sum_k (g_k(0)+g_k(1)) = 0.
        let add_mask: Vec<Vec<BinExt>> = (0..n).map(|_| (0..4).map(|_| rand_ext(&mut rng)).collect()).collect();
        let bit = |v: usize, i: usize| BinExt::from_bit((v >> i) & 1 == 1);
        let round0_additive: Vec<BinExt> = (0..4)
            .map(|x| {
                let xn = BinExt::domain_node(x);
                (0..1usize << (n - 1))
                    .map(|v| horner(&add_mask[0], xn) + (1..n).map(|k| horner(&add_mask[k], bit(v, k - 1))).sum::<BinExt>())
                    .sum()
            })
            .collect();
        assert!(round0_additive.iter().all(|&e| e == BinExt::ZERO), "the additive mask is invisible in round 0");
        // The product mask moves round 0 by rho g_0(X) + rho X S_0, which is uniform.
        let mask = Char2Mask::random(&degrees, || rand_ext(&mut rng));
        let mp = MaskedProver::new(&mask, BinExt::ONE);
        assert_ne!(mp.round_evals(), vec![BinExt::ZERO; 4]);
    }
}

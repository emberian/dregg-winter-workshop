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
//!
//! [`prove_zk`] / [`verify_zk`] are a zero-knowledge mode (randomized layer extensions and
//! characteristic-2 masked sumchecks, `crate::bitz_zk` section 2). They take the prover's masks
//! explicitly and return the mask openings the caller must discharge on a hiding commitment;
//! [`prove`] / [`verify`] are unchanged.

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
#[must_use = "returned leaf claim (point, value) must be discharged against the committed leaves"]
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

// ------------------------------------------------------------------------------------------------
// Zero-knowledge mode
// ------------------------------------------------------------------------------------------------
//
// Layer `m` (variables `(x_0, y)`, `y = (y_0, ..., y_{n-1})`) is replaced by the randomized
// extension `V'_m(x_0, y) = V_m~(x_0, y) + y_{n-1} (1 + y_{n-1}) R_m(x_0, y_0)` with
// `R_m(x_0, w) = a_m + b_m x_0 + c_m w` (design: `crate::bitz_zk`, section 2). Layer `m`'s
// sumcheck proves `V'_{m-1}(z) = sum_y eq(z, y) [V'_m(0, y) V'_m(1, y) + kappa_{m-1} R_{m-1}(y_0, y_1)]`
// with `kappa_{m-1} = z_last (1 + z_last)`, masked by `dsig_binfield::zk_sumcheck`. Before the
// last round `y_{n-1}` is summed over `{0, 1}`, where the vanishing factor is zero, so those
// rounds see the multilinear `V_m~`; the last round has degree 5.

use dsig_binfield::zk_masks::{self, MaskBank, MaskLayout, SparseQuery};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};

/// The prover's fresh masks: per layer `m = 1..=prod_vars`, the sumcheck mask and `(a_m, b_m, c_m)`.
#[derive(Clone, Debug)]
pub struct ZkGkrMasks {
    pub sumcheck: Vec<Char2Mask>,
    pub lde: Vec<[BinExt; 3]>,
}

/// Round degrees of layer `m`'s sumcheck (`batch_vars + m - 1` rounds).
pub fn zk_layer_degrees(batch_vars: usize, m: usize) -> Vec<usize> {
    let n = batch_vars + m - 1;
    (0..n).map(|k| if k + 1 == n { 5 } else { 3 }).collect()
}

impl ZkGkrMasks {
    pub fn random(batch_vars: usize, prod_vars: usize, mut sample: impl FnMut() -> BinExt) -> Self {
        let sumcheck = (1..=prod_vars).map(|m| Char2Mask::random(&zk_layer_degrees(batch_vars, m), &mut sample)).collect();
        let lde = (0..prod_vars).map(|_| [sample(), sample(), sample()]).collect();
        Self { sumcheck, lde }
    }
}

/// Where [`ZkGkrMasks`] live in a [`MaskBank`]: per layer the sumcheck mask, then `(a, b, c)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkGkrLayout {
    pub sumcheck: Vec<MaskLayout>,
    pub lde: Vec<usize>,
}

/// The layout both parties derive from the shape, starting at bank slot `start`; returns it and
/// the next free slot.
pub fn zk_gkr_layout(start: usize, batch_vars: usize, prod_vars: usize) -> (ZkGkrLayout, usize) {
    let mut next = start;
    let (mut sumcheck, mut lde) = (Vec::with_capacity(prod_vars), Vec::with_capacity(prod_vars));
    for m in 1..=prod_vars {
        let (layout, after) = MaskLayout::at(next, &zk_layer_degrees(batch_vars, m));
        sumcheck.push(layout);
        lde.push(after);
        next = after + 3;
    }
    (ZkGkrLayout { sumcheck, lde }, next)
}

impl ZkGkrMasks {
    /// Store the masks in `bank` in the order of [`zk_gkr_layout`].
    pub fn push_into(&self, bank: &mut MaskBank) -> ZkGkrLayout {
        let mut sumcheck = Vec::with_capacity(self.lde.len());
        let mut lde = Vec::with_capacity(self.lde.len());
        for (mask, r) in self.sumcheck.iter().zip(&self.lde) {
            sumcheck.push(bank.push_mask(mask));
            lde.push(bank.push(r));
        }
        ZkGkrLayout { sumcheck, lde }
    }
}

/// `R_m(u, v) = value` as a query on the bank.
pub fn lde_query(layout: &ZkGkrLayout, m: usize, u: BinExt, v: BinExt, value: BinExt) -> SparseQuery {
    let at = layout.lde[m];
    SparseQuery { terms: vec![(at, BinExt::ONE), (at + 1, u), (at + 2, v)], value }
}

/// Every mask opening of a [`verify_zk`] run as queries on the bank.
pub fn zk_gkr_queries(layout: &ZkGkrLayout, q: &ZkGkrQueries) -> Vec<SparseQuery> {
    let mut out: Vec<SparseQuery> =
        layout.sumcheck.iter().zip(&q.sumcheck).flat_map(|(l, mq)| zk_masks::sumcheck_queries(l, mq)).collect();
    out.extend(q.lde.iter().map(|&(m, u, v, val)| lde_query(layout, m, u, v, val)));
    out
}

/// `R(x_0, w) = a + b x_0 + c w`.
#[inline]
pub fn lde_mask_eval([a, b, c]: [BinExt; 3], x0: BinExt, w: BinExt) -> BinExt {
    a ^ (b * x0) ^ (c * w)
}

#[inline]
fn vanish(x: BinExt) -> BinExt {
    x * (x ^ BinExt::ONE)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkGpLayer {
    pub sumcheck: ZkSumcheckProof,
    /// `(V'_m(0, y*), V'_m(1, y*))`.
    pub children: [BinExt; 2],
    /// `R_{m-1}(y*_0, y*_1)` (absent on the first layer, whose claim is on the public outputs).
    pub prev_lde: Option<BinExt>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkGrandProductProof {
    pub layers: Vec<ZkGpLayer>,
}

impl ZkGrandProductProof {
    pub fn byte_len(&self) -> usize {
        self.layers
            .iter()
            .map(|l| l.sumcheck.byte_len() + dsig_binfield::BIN_EXT_BYTES * (2 + usize::from(l.prev_lde.is_some())))
            .sum()
    }
}

/// The leaf claim of the zero-knowledge GKR: `V'_d(point) = value`, i.e.
/// `V_d~(point) + kappa R_d(point_0, point_1) = value`. The caller's leaf reduction proves it with
/// the summand `eq(point, x) [leaf(x) + kappa R_d(x_0, x_1)]` and opens `R_d` at its final point,
/// whose coordinate `x*_1` must differ from `point_1` (`BitzZkGkr.tooth_equal_coordinates_leak`:
/// opening `R_d` at `(point_0, point_1)` reveals `V_d~(point)`).
#[must_use = "leaf claim must be discharged against the committed leaf table and R_d mask"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLeafClaim {
    pub point: Vec<BinExt>,
    pub value: BinExt,
    pub kappa: BinExt,
}

/// Mask openings the verifier leaves to the caller: every layer's sumcheck mask values and every
/// `R_m(u, v) = value` with `(m, u, v, value)`, `m` 0-based (`lde[m]`).
#[must_use = "mask queries must be discharged against the hiding mask commitment"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkGkrQueries {
    pub sumcheck: Vec<MaskQueries>,
    /// The `eq` point `z_m` of every layer's sumcheck (the output point, then `(lambda, y*)`).
    pub points: Vec<Vec<BinExt>>,
    pub lde: Vec<(usize, BinExt, BinExt, BinExt)>,
}

/// Witness side of layer `m`'s sumcheck.
struct LayerOracle {
    e: Vec<BinExt>,
    a0: Vec<BinExt>,
    a1: Vec<BinExt>,
    /// `kappa_{m-1} R_{m-1}(y_0, y_1)` as a multilinear table (zero on the first layer).
    rt: Vec<BinExt>,
    lde: [BinExt; 3],
    vars: usize,
    k: usize,
    r0: BinExt,
}

impl RoundOracle for LayerOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let node = |x: usize| <BinExt as dsig_field::Field>::domain_node(x as u64);
        if self.k + 1 < self.vars {
            debug_assert_eq!(degree, 3);
            let nodes: [BinExt; 4] = core::array::from_fn(node);
            let acc = par::fold_range(
                self.e.len() / 2,
                1 << 11,
                || [BinExt::ZERO; 4],
                |mut acc, j| {
                    let (e0, de) = (self.e[2 * j], self.e[2 * j] ^ self.e[2 * j + 1]);
                    let (p0, dp) = (self.a0[2 * j], self.a0[2 * j] ^ self.a0[2 * j + 1]);
                    let (q0, dq) = (self.a1[2 * j], self.a1[2 * j] ^ self.a1[2 * j + 1]);
                    let (t0, dt) = (self.rt[2 * j], self.rt[2 * j] ^ self.rt[2 * j + 1]);
                    for (slot, &x) in acc.iter_mut().zip(&nodes) {
                        let ex = e0 ^ (x * de);
                        *slot ^= ex * (((p0 ^ (x * dp)) * (q0 ^ (x * dq))) ^ t0 ^ (x * dt));
                    }
                    acc
                },
                |a, b| core::array::from_fn(|i| a[i] ^ b[i]),
            );
            acc.to_vec()
        } else {
            debug_assert_eq!(degree, 5);
            debug_assert_eq!(self.e.len(), 2);
            let lin = |t: &[BinExt], x: BinExt| t[0] ^ (x * (t[0] ^ t[1]));
            let [a, b, c] = self.lde;
            let rho0 = a ^ (c * self.r0);
            let rho1 = rho0 ^ b;
            (0..=5)
                .map(|i| {
                    let x = node(i);
                    let z = vanish(x);
                    lin(&self.e, x) * (((lin(&self.a0, x) ^ (z * rho0)) * (lin(&self.a1, x) ^ (z * rho1))) ^ lin(&self.rt, x))
                })
                .collect()
        }
    }

    fn bind(&mut self, r: BinExt) {
        if self.k == 0 {
            self.r0 = r;
        }
        self.e = fold(&self.e, r);
        self.a0 = fold(&self.a0, r);
        self.a1 = fold(&self.a1, r);
        self.rt = fold(&self.rt, r);
        self.k += 1;
    }
}

/// `kappa R(y_0, y_1)` on the cube of `vars >= 2` variables.
fn lde_table(kappa: BinExt, lde: [BinExt; 3], vars: usize) -> Vec<BinExt> {
    par::map_range(1 << vars, 1 << 12, |y| {
        kappa * lde_mask_eval(lde, BinExt::from_bit(y & 1 == 1), BinExt::from_bit(y & 2 == 2))
    })
}

/// Zero-knowledge [`prove`]: the same products with masked layers. `batch_vars >= 2`.
pub fn prove_zk(
    leaves: Vec<BinExt>,
    published: Option<Vec<BinExt>>,
    batch_vars: usize,
    prod_vars: usize,
    masks: &ZkGkrMasks,
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<BinExt>, ZkGrandProductProof, ZkLeafClaim) {
    assert!(batch_vars >= 2, "the layer masks need two y variables");
    assert_eq!(leaves.len(), 1 << (batch_vars + prod_vars));
    assert_eq!((masks.sumcheck.len(), masks.lde.len()), (prod_vars, prod_vars));
    let mut layers_v = Vec::with_capacity(prod_vars + 1);
    layers_v.push(leaves);
    for _ in 0..prod_vars {
        let next = halve(layers_v.last().expect("layer"));
        layers_v.push(next);
    }
    let actual = layers_v.pop().expect("outputs");
    let outputs = published.unwrap_or(actual);
    assert_eq!(outputs.len(), 1 << batch_vars);
    t.absorb(b"bitz-gkr-zk", label);
    t.absorb(label, &[batch_vars as u8, prod_vars as u8]);
    t.absorb_ext(b"bitz-gkr/outputs", &outputs);
    let mut point = t.challenge_exts(batch_vars);
    let mut claim = mle_eval(&outputs, &point);
    let mut kappa_prev = BinExt::ZERO;
    let mut layers = Vec::with_capacity(prod_vars);
    let mut m = 0usize;
    while let Some(v) = layers_v.pop() {
        let vars = point.len();
        let a0: Vec<BinExt> = par::map_range(v.len() / 2, 1 << 12, |y| v[2 * y]);
        let a1: Vec<BinExt> = par::map_range(v.len() / 2, 1 << 12, |y| v[2 * y + 1]);
        drop(v);
        let rt = if m == 0 { vec![BinExt::ZERO; 1 << vars] } else { lde_table(kappa_prev, masks.lde[m - 1], vars) };
        let mut oracle = LayerOracle { e: eq_table(&point), a0, a1, rt, lde: masks.lde[m], vars, k: 0, r0: BinExt::ZERO };
        let degrees = zk_layer_degrees(batch_vars, m + 1);
        let (sumcheck, y_star) = zk_sumcheck::prove(claim, &mut oracle, &degrees, &masks.sumcheck[m], b"bitz-gkr-zk/round", t);
        let kappa = vanish(y_star[vars - 1]);
        let [a, b, c] = masks.lde[m];
        let child0 = oracle.a0[0] ^ (kappa * (a ^ (c * y_star[0])));
        let child1 = oracle.a1[0] ^ (kappa * (a ^ b ^ (c * y_star[0])));
        let children = [child0, child1];
        let prev_lde = (m > 0).then(|| lde_mask_eval(masks.lde[m - 1], y_star[0], y_star[1]));
        t.absorb_ext(b"bitz-gkr/children", &children);
        if let Some(c) = prev_lde {
            t.absorb_ext(b"bitz-gkr-zk/prev-lde", &[c]);
        }
        let lambda = t.challenge_ext();
        claim = child0 ^ (lambda * (child0 ^ child1));
        point = std::iter::once(lambda).chain(y_star).collect();
        kappa_prev = kappa;
        layers.push(ZkGpLayer { sumcheck, children, prev_lde });
        m += 1;
    }
    (outputs, ZkGrandProductProof { layers }, ZkLeafClaim { point, value: claim, kappa: kappa_prev })
}

/// The witness side of every layer of [`prove_zk`] at fixed coins, for simulator tests: per layer
/// the honest round polynomials (all node evaluations) of its sumcheck at the `eq` point `z[m]`
/// and challenges `ystar[m]`, and the true children `(V_m~(0, y*), V_m~(1, y*))`.
#[cfg(test)]
pub(crate) fn zk_layer_witness(
    leaves: Vec<BinExt>,
    batch_vars: usize,
    prod_vars: usize,
    masks: &ZkGkrMasks,
    z: &[Vec<BinExt>],
    ystar: &[Vec<BinExt>],
) -> Vec<(Vec<Vec<BinExt>>, [BinExt; 2])> {
    let mut layers_v = vec![leaves];
    for _ in 0..prod_vars {
        let next = halve(layers_v.last().expect("layer"));
        layers_v.push(next);
    }
    layers_v.pop();
    let mut out = Vec::with_capacity(prod_vars);
    let mut kappa_prev = BinExt::ZERO;
    let mut m = 0usize;
    while let Some(v) = layers_v.pop() {
        let vars = z[m].len();
        let a0: Vec<BinExt> = (0..v.len() / 2).map(|y| v[2 * y]).collect();
        let a1: Vec<BinExt> = (0..v.len() / 2).map(|y| v[2 * y + 1]).collect();
        let rt = if m == 0 { vec![BinExt::ZERO; 1 << vars] } else { lde_table(kappa_prev, masks.lde[m - 1], vars) };
        let mut oracle = LayerOracle { e: eq_table(&z[m]), a0, a1, rt, lde: masks.lde[m], vars, k: 0, r0: BinExt::ZERO };
        let rounds = zk_layer_degrees(batch_vars, m + 1)
            .iter()
            .zip(&ystar[m])
            .map(|(&d, &r)| {
                let e = oracle.round_evals(d);
                oracle.bind(r);
                e
            })
            .collect();
        out.push((rounds, [oracle.a0[0], oracle.a1[0]]));
        kappa_prev = vanish(ystar[m][vars - 1]);
        m += 1;
    }
    out
}

/// Verify [`prove_zk`]. Returns the leaf claim and the mask openings the caller must discharge
/// (without them the protocol is not sound: the mask values are otherwise unconstrained).
#[must_use = "returned leaf claim and mask queries must be discharged against the hiding commitments"]
pub fn verify_zk(
    outputs: &[BinExt],
    batch_vars: usize,
    prod_vars: usize,
    label: &[u8],
    proof: &ZkGrandProductProof,
    t: &mut BinTranscript,
) -> Option<(ZkLeafClaim, ZkGkrQueries)> {
    if batch_vars < 2 || outputs.len() != 1 << batch_vars || proof.layers.len() != prod_vars {
        return None;
    }
    t.absorb(b"bitz-gkr-zk", label);
    t.absorb(label, &[batch_vars as u8, prod_vars as u8]);
    t.absorb_ext(b"bitz-gkr/outputs", outputs);
    let mut point = t.challenge_exts(batch_vars);
    let mut claim = mle_eval(outputs, &point);
    let mut kappa_prev = BinExt::ZERO;
    let mut queries = ZkGkrQueries { sumcheck: Vec::with_capacity(prod_vars), points: Vec::with_capacity(prod_vars), lde: Vec::new() };
    for (m, layer) in proof.layers.iter().enumerate() {
        let degrees = zk_layer_degrees(batch_vars, m + 1);
        queries.points.push(point.clone());
        let (y_star, f_final, mq) = zk_sumcheck::verify(claim, &layer.sumcheck, &degrees, b"bitz-gkr-zk/round", t)?;
        let [a, b] = layer.children;
        let prev = match (m, layer.prev_lde) {
            (0, None) => BinExt::ZERO,
            (m, Some(c)) if m > 0 => {
                queries.lde.push((m - 1, y_star[0], y_star[1], c));
                kappa_prev * c
            }
            _ => return None,
        };
        if eq_eval(&point, &y_star) * ((a * b) ^ prev) != f_final {
            return None;
        }
        queries.sumcheck.push(mq);
        t.absorb_ext(b"bitz-gkr/children", &layer.children);
        if let Some(c) = layer.prev_lde {
            t.absorb_ext(b"bitz-gkr-zk/prev-lde", &[c]);
        }
        let lambda = t.challenge_ext();
        claim = a ^ (lambda * (a ^ b));
        kappa_prev = vanish(y_star[y_star.len() - 1]);
        point = std::iter::once(lambda).chain(y_star).collect();
    }
    Some((ZkLeafClaim { point, value: claim, kappa: kappa_prev }, queries))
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

    fn ext_rng(seed: u8) -> impl FnMut() -> BinExt {
        let mut rng = dsig_field::rng::XofRng::from_seed([seed; 32]);
        move || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    fn check_queries(masks: &ZkGkrMasks, q: &ZkGkrQueries) {
        for (m, mq) in q.sumcheck.iter().enumerate() {
            for (k, &e) in mq.evals.iter().enumerate() {
                assert_eq!(e, masks.sumcheck[m].eval_univariate(k, mq.point[k]));
            }
        }
        for &(m, u, v, val) in &q.lde {
            assert_eq!(val, lde_mask_eval(masks.lde[m], u, v));
        }
    }

    #[test]
    fn zk_grand_product_roundtrip_and_leaf_relation() {
        for (bv, pv) in [(2usize, 1usize), (2, 3), (3, 5)] {
            let l = leaves(1 << (bv + pv), 11 + bv as u64);
            let masks = ZkGkrMasks::random(bv, pv, ext_rng(bv as u8));
            let (out, proof, leaf) = prove_zk(l.clone(), None, bv, pv, &masks, b"t", &mut BinTranscript::new(b"gp"));
            let expect: Vec<BinExt> = (0..1 << bv).map(|c| l[c << pv..(c + 1) << pv].iter().copied().product()).collect();
            assert_eq!(out, expect);
            // V'_d(point) = V_d~(point) + kappa R_d(point_0, point_1).
            let rd = lde_mask_eval(masks.lde[pv - 1], leaf.point[0], leaf.point[1]);
            assert_eq!(leaf.value, mle_eval(&l, &leaf.point) ^ (leaf.kappa * rd));
            let (vleaf, q) = verify_zk(&out, bv, pv, b"t", &proof, &mut BinTranscript::new(b"gp")).expect("accepts");
            assert_eq!(vleaf, leaf);
            check_queries(&masks, &q);
            assert_eq!(q.lde.len(), pv - 1);
        }
    }

    #[test]
    fn zk_grand_product_rejects_lies_and_tampering() {
        let (bv, pv) = (3, 4);
        let l = leaves(1 << (bv + pv), 5);
        let masks = ZkGkrMasks::random(bv, pv, ext_rng(9));
        let (out, proof, _) = prove_zk(l.clone(), None, bv, pv, &masks, b"t", &mut BinTranscript::new(b"gp"));
        let mut lie = out.clone();
        lie[2] ^= BinExt::ONE;
        let (_, lproof, _) = prove_zk(l, Some(lie.clone()), bv, pv, &masks, b"t", &mut BinTranscript::new(b"gp"));
        assert!(verify_zk(&lie, bv, pv, b"t", &lproof, &mut BinTranscript::new(b"gp")).is_none(), "false output");
        let v = |p: &ZkGrandProductProof| verify_zk(&out, bv, pv, b"t", p, &mut BinTranscript::new(b"gp"));
        let mut p = proof.clone();
        p.layers[1].children[1] ^= BinExt::ONE;
        assert!(v(&p).is_none(), "children");
        let mut p = proof.clone();
        p.layers[2].prev_lde = p.layers[2].prev_lde.map(|c| c ^ BinExt::ONE);
        assert!(v(&p).is_none(), "previous layer mask value");
        let mut p = proof.clone();
        p.layers[0].prev_lde = Some(BinExt::ONE);
        assert!(v(&p).is_none(), "first layer has no previous mask");
        let mut p = proof.clone();
        p.layers[3].sumcheck.mask_evals[0] ^= BinExt::ONE;
        assert!(v(&p).is_none(), "sumcheck mask opening");
        let mut p = proof.clone();
        p.layers[3].sumcheck.rounds[1][0] ^= BinExt::ONE;
        assert!(v(&p).is_none(), "round message");
        let mut p = proof;
        p.layers[3].sumcheck.rounds.last_mut().unwrap().pop();
        assert!(v(&p).is_none(), "degree-5 round shape");
    }

    /// Two leaf tables with the same products (a permutation inside one product block).
    fn twin_leaves(bv: usize, pv: usize) -> (Vec<BinExt>, Vec<BinExt>) {
        let a = leaves(1 << (bv + pv), 21);
        let mut b = a.clone();
        b.swap(0, 1);
        b.swap(2, 5);
        (a, b)
    }

    /// #tooth: the last layer's children of the plain GKR are `V_d~(0, y*)`, `V_d~(1, y*)`, so the
    /// test "children equal those of candidate leaves `L1`" accepts every transcript of `L1` and
    /// none of `L2` (same products). The zero-knowledge children are masked by `R_d` and the same
    /// test accepts neither.
    #[test]
    fn tooth_plain_children_identify_the_witness() {
        let (bv, pv) = (2, 3);
        let (l1, l2) = twin_leaves(bv, pv);
        let even = |l: &[BinExt]| -> Vec<BinExt> { l.iter().step_by(2).copied().collect() };
        let odd = |l: &[BinExt]| -> Vec<BinExt> { l.iter().skip(1).step_by(2).copied().collect() };
        let test = |cand: &[BinExt], children: [BinExt; 2], y: &[BinExt]| {
            children == [mle_eval(&even(cand), y), mle_eval(&odd(cand), y)]
        };
        for (seed, real) in [(1u8, &l1), (2, &l2)] {
            let mut t = BinTranscript::new(b"gp");
            t.absorb(b"seed", &[seed]);
            let (_, proof, (pt, _)) = prove(real.clone(), None, bv, pv, b"t", &mut t);
            let ch = proof.layers.last().unwrap().children;
            assert_eq!(test(&l1, ch, &pt[1..]), std::ptr::eq(real, &l1), "plain GKR");
            let masks = ZkGkrMasks::random(bv, pv, ext_rng(seed));
            let mut t = BinTranscript::new(b"gp");
            t.absorb(b"seed", &[seed]);
            let (_, zproof, leaf) = prove_zk(real.clone(), None, bv, pv, &masks, b"t", &mut t);
            let ch = zproof.layers.last().unwrap().children;
            assert!(!test(&l1, ch, &leaf.point[1..]), "zero-knowledge GKR");
            assert!(!test(&l2, ch, &leaf.point[1..]), "zero-knowledge GKR");
        }
    }

    /// Sanity check, not a tooth: low-bit bucket statistics of four kinds of revealed values
    /// (children, previous-layer mask values, round evaluations, mask openings) agree for two
    /// witnesses with the same products. The plain GKR would pass this too; the separating test
    /// is `tooth_plain_children_identify_the_witness`.
    #[test]
    fn zk_transcripts_of_twin_witnesses_agree_in_distribution() {
        let (bv, pv) = (2, 3);
        let (l1, l2) = twin_leaves(bv, pv);
        let trials = 1500;
        let mut hist = [[[0u32; 16]; 4]; 2];
        let mut sample = ext_rng(77);
        for trial in 0..2 * trials {
            let w = trial % 2;
            let real = if w == 0 { &l1 } else { &l2 };
            let masks = ZkGkrMasks::random(bv, pv, &mut sample);
            let mut t = BinTranscript::new(b"gp");
            t.absorb(b"trial", &(trial as u64).to_le_bytes());
            let (_, p, _) = prove_zk(real.clone(), None, bv, pv, &masks, b"t", &mut t);
            let nib = |x: BinExt| (x.0[0].0 & 0xF) as usize;
            let last = p.layers.last().unwrap();
            hist[w][0][nib(last.children[0])] += 1;
            hist[w][1][nib(last.prev_lde.unwrap())] += 1;
            hist[w][2][nib(last.sumcheck.rounds.last().unwrap()[2])] += 1;
            hist[w][3][nib(p.layers[1].sumcheck.mask_evals[0])] += 1;
        }
        let chi = |a: &[u32; 16], b: &[u32; 16]| -> f64 {
            a.iter().zip(b).map(|(&x, &y)| {
                let (x, y) = (x as f64, y as f64);
                if x + y == 0.0 { 0.0 } else { (x - y).powi(2) / (x + y) }
            }).sum()
        };
        for k in 0..4 {
            assert!(chi(&hist[0][k], &hist[1][k]) < 37.7, "statistic {k} differs");
        }
    }

    /// The full binding: masks committed in one hiding commitment before the GKR, every mask
    /// opening (plus the leaf mask `R_d` at a caller point) discharged by one zero-knowledge
    /// opening. A prover that runs the GKR with masks other than the committed ones passes
    /// `verify_zk` and is rejected by the opening.
    #[test]
    fn zk_gkr_with_committed_masks() {
        use dsig_binfield::zk_pcs;
        let (bv, pv) = (3, 4);
        let l = leaves(1 << (bv + pv), 31);
        let run = |committed: &ZkGkrMasks, used: &ZkGkrMasks| {
            let mut bank = MaskBank::new();
            let layout = committed.push_into(&mut bank);
            let (vlayout, used_slots) = zk_gkr_layout(0, bv, pv);
            assert_eq!(layout, vlayout);
            assert_eq!(used_slots, bank.values.len());
            let pcs = zk_pcs::ZkPcsParams::qrom_128(12).unwrap();
            let (com, state) = zk_pcs::commit(&pcs, &bank.message(12), ext_rng(3));
            let mut tp = BinTranscript::new(b"gp");
            tp.absorb_digest(b"masks", &com.root);
            let (out, proof, leaf) = prove_zk(l.clone(), None, bv, pv, used, b"t", &mut tp);
            // The caller's leaf reduction opens R_d at its own final point, fresh coins after the
            // GKR (opening it at (point_0, point_1) would reveal V_d~(point)); two challenges stand in.
            let (u, v) = (tp.challenge_ext(), tp.challenge_ext());
            let rd = lde_mask_eval(used.lde[pv - 1], u, v);
            let mut tv = BinTranscript::new(b"gp");
            tv.absorb_digest(b"masks", &com.root);
            let (vleaf, q) = verify_zk(&out, bv, pv, b"t", &proof, &mut tv).expect("the GKR itself accepts");
            assert_eq!(vleaf, leaf);
            assert_eq!((tv.challenge_ext(), tv.challenge_ext()), (u, v));
            let mut sparse = zk_gkr_queries(&vlayout, &q);
            sparse.push(lde_query(&vlayout, pv - 1, u, v, rd));
            let dense = zk_masks::dense_queries(&sparse, 12).unwrap();
            let pproof = zk_pcs::open(state, &dense, &mut tp).unwrap();
            zk_pcs::verify(&pcs, &com, &dense, &pproof, &mut tv)
        };
        let honest = ZkGkrMasks::random(bv, pv, ext_rng(40));
        assert_eq!(run(&honest, &honest), Ok(()));
        let other = ZkGkrMasks::random(bv, pv, ext_rng(41));
        assert!(run(&honest, &other).is_err(), "masks other than the committed ones");
    }

    /// Cost of the zero-knowledge GKR against the plain one at the bridge's two shapes for
    /// `log_n = 13` (hat products: batch 6, product 11; correction products: batch 3, product 14),
    /// including the mask commitment and its opening. Run with `--ignored --nocapture`.
    #[test]
    #[ignore]
    fn zk_gkr_cost_at_bridge_shapes() {
        use dsig_binfield::zk_pcs;
        use std::time::Instant;
        for (bv, pv) in [(6usize, 11usize), (3, 14)] {
            let l = leaves(1 << (bv + pv), 50);
            let t0 = Instant::now();
            let (out, plain, _) = prove(l.clone(), None, bv, pv, b"t", &mut BinTranscript::new(b"gp"));
            let p_plain = t0.elapsed();
            let t0 = Instant::now();
            verify(&out, bv, pv, b"t", &plain, &mut BinTranscript::new(b"gp")).unwrap();
            let v_plain = t0.elapsed();

            let t0 = Instant::now();
            let masks = ZkGkrMasks::random(bv, pv, ext_rng(1));
            let mut bank = MaskBank::new();
            let layout = masks.push_into(&mut bank);
            let vars = (bank.values.len().next_power_of_two().trailing_zeros() as usize).max(12);
            let pcs = zk_pcs::ZkPcsParams::qrom_128(vars).unwrap();
            let (com, state) = zk_pcs::commit(&pcs, &bank.message(vars), ext_rng(2));
            let mut tp = BinTranscript::new(b"gp");
            tp.absorb_digest(b"masks", &com.root);
            let (out, zk, leaf) = prove_zk(l, None, bv, pv, &masks, b"t", &mut tp);
            let _ = leaf;
            let mut sparse = {
                let mut tv = BinTranscript::new(b"gp");
                tv.absorb_digest(b"masks", &com.root);
                let (_, q) = verify_zk(&out, bv, pv, b"t", &zk, &mut tv).unwrap();
                zk_gkr_queries(&layout, &q)
            };
            // R_d at fresh coins (the leaf reduction's point), never at (point_0, point_1).
            let (u, v) = (tp.challenge_ext(), tp.challenge_ext());
            sparse.push(lde_query(&layout, pv - 1, u, v, lde_mask_eval(masks.lde[pv - 1], u, v)));
            let dense = zk_masks::dense_queries(&sparse, vars).unwrap();
            let pproof = zk_pcs::open(state, &dense, &mut tp).unwrap();
            let p_zk = t0.elapsed();
            let t0 = Instant::now();
            let mut tv = BinTranscript::new(b"gp");
            tv.absorb_digest(b"masks", &com.root);
            let (_, q) = verify_zk(&out, bv, pv, b"t", &zk, &mut tv).unwrap();
            let (u, v) = (tv.challenge_ext(), tv.challenge_ext());
            let mut sparse = zk_gkr_queries(&layout, &q);
            sparse.push(lde_query(&layout, pv - 1, u, v, lde_mask_eval(masks.lde[pv - 1], u, v)));
            zk_pcs::verify(&pcs, &com, &zk_masks::dense_queries(&sparse, vars).unwrap(), &pproof, &mut tv).unwrap();
            let v_zk = t0.elapsed();
            println!(
                "batch {bv} prod {pv}: plain {} B prove {:?} verify {:?} | zk {} B + mask opening {} B ({} slots, l = {vars}) prove {:?} verify {:?}",
                plain.byte_len(), p_plain, v_plain, zk.byte_len(), pproof.byte_len(), bank.values.len(), p_zk, v_zk
            );
        }
    }
}

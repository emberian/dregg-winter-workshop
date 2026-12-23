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
//! characteristic-2 masked sumchecks; see *Zero-knowledge mode* below). They take the prover's masks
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

/// Constant-time bitmask: `u64::MAX` when `bit & 1 == 1`, `0` otherwise.
#[inline(always)]
pub(crate) fn ct_bit_mask(bit: u64) -> u64 {
    0u64.wrapping_sub(bit & 1)
}

/// Constant-time equality mask: `u64::MAX` when `a == b`, `0` otherwise.
#[inline(always)]
pub(crate) fn ct_eq_mask(a: usize, b: usize) -> u64 {
    let d = (a ^ b) as u64;
    let nz = (d | d.wrapping_neg()) >> 63;
    nz.wrapping_sub(1)
}

/// Constant-time select: returns `if_one` when `bit & 1 == 1`, `if_zero` otherwise.
#[inline(always)]
pub(crate) fn ct_select(bit: u64, if_one: BinExt, if_zero: BinExt) -> BinExt {
    let m = ct_bit_mask(bit);
    BinExt(core::array::from_fn(|k| {
        let z = if_zero.0[k].0;
        dsig_binfield::GF2_64(z ^ ((if_one.0[k].0 ^ z) & m))
    }))
}

/// Constant-time conditional XOR: returns `acc ^ val` when `bit & 1 == 1`, `acc` otherwise.
#[inline(always)]
pub(crate) fn ct_xor_if(bit: u64, acc: BinExt, val: BinExt) -> BinExt {
    let m = ct_bit_mask(bit);
    BinExt(core::array::from_fn(|k| dsig_binfield::GF2_64(acc.0[k].0 ^ (val.0[k].0 & m))))
}

/// Constant-time lookup into a small fixed-size table (scans every entry with bitwise masks).
#[inline(always)]
pub(crate) fn ct_lookup<const N: usize>(tab: &[BinExt; N], idx: usize) -> BinExt {
    let mut out = [0u64; 5];
    for (i, entry) in tab.iter().enumerate() {
        let m = ct_eq_mask(i, idx);
        for k in 0..5 {
            out[k] |= entry.0[k].0 & m;
        }
    }
    BinExt(out.map(dsig_binfield::GF2_64))
}

/// Multiply two `BinExt` elements, skipping multiplication when either operand is `BinExt::ONE`.
///
/// Only for transparent (non-ZK) provers; ZK provers must execute `a * b` unconditionally.
#[inline(always)]
pub(crate) fn mul_skip_one(a: BinExt, b: BinExt) -> BinExt {
    if a == BinExt::ONE {
        b
    } else if b == BinExt::ONE {
        a
    } else {
        a * b
    }
}

/// `V_{m-1}` from `V_m` (transparent non-ZK mode).
fn halve_plain(v: &[BinExt]) -> Vec<BinExt> {
    par::map_range(v.len() / 2, 1 << 12, |y| mul_skip_one(v[2 * y], v[2 * y + 1]))
}

/// Constant-time `V_{m-1}` from `V_m` for ZK provers: executes every `BinExt` multiply
/// unconditionally without branching on secret `BinExt::ONE` entries.
fn halve_ct(v: &[BinExt]) -> Vec<BinExt> {
    par::map_range(v.len() / 2, 1 << 12, |y| v[2 * y] * v[2 * y + 1])
}

/// Fold `v` in-place (for small buffers) or into a half-sized buffer (for large parallel buffers),
/// avoiding allocating a full-sized copy alongside the original and skipping `lo == hi` multiplies.
///
/// Only for transparent (non-ZK) provers and public tables; ZK secret witness/mask buffers must
/// use [`fold_in_place_ct`].
pub(crate) fn fold_in_place(v: &mut Vec<BinExt>, r: BinExt) {
    let half = v.len() / 2;
    if half <= (1 << 13) {
        for j in 0..half {
            let lo = v[2 * j];
            let diff = lo ^ v[2 * j + 1];
            v[j] = if diff == BinExt::ZERO { lo } else { lo ^ (r * diff) };
        }
        v.truncate(half);
    } else {
        let next = par::map_range(half, 1 << 12, |j| {
            let lo = v[2 * j];
            let diff = lo ^ v[2 * j + 1];
            if diff == BinExt::ZERO { lo } else { lo ^ (r * diff) }
        });
        *v = next;
    }
}

/// Constant-time in-place fold for ZK provers: executes `lo ^ (r * (lo ^ hi))` unconditionally
/// without branching on `lo == hi`.
pub fn fold_in_place_ct(v: &mut Vec<BinExt>, r: BinExt) {
    let half = v.len() / 2;
    if half <= (1 << 13) {
        for j in 0..half {
            let lo = v[2 * j];
            v[j] = lo ^ (r * (lo ^ v[2 * j + 1]));
        }
        v.truncate(half);
    } else {
        let next = par::map_range(half, 1 << 12, |j| {
            let lo = v[2 * j];
            lo ^ (r * (lo ^ v[2 * j + 1]))
        });
        *v = next;
    }
}

/// Split `v` into even (`a[y] = v[2y]`) and odd (`b[y] = v[2y+1]`), reusing `v`'s allocation for
/// `a` so peak memory is `1.5 * |v|` instead of `2 * |v|`.
fn split_even_odd(mut v: Vec<BinExt>) -> (Vec<BinExt>, Vec<BinExt>) {
    let half = v.len() / 2;
    let b = par::map_range(half, 1 << 12, |y| v[2 * y + 1]);
    for y in 0..half {
        v[y] = v[2 * y];
    }
    v.truncate(half);
    v.shrink_to_fit();
    (v, b)
}

/// Characteristic-2 single-variable equality polynomial `eq(z, x) = (1 + z)(1 + x) + z x = 1 + z + x`.
#[inline(always)]
pub fn eq1(z: BinExt, x: BinExt) -> BinExt {
    BinExt::ONE ^ z ^ x
}

/// Product sumcheck oracle for one GKR layer: computes the cubic round polynomial of
/// `sum_{y in {0,1}^vars} eq(point, y) A(y) B(y)`.
pub trait LayerProdOracle {
    fn vars(&self) -> usize;
    /// `[P(0), P(1), c2, c3]` of `P(X) = c0 + c1 X + c2 X^2 + c3 X^3` for the current round.
    fn round_cubic(&mut self) -> [BinExt; 4];
    fn bind(&mut self, r: BinExt);
    /// Available only on the final round (`remaining_vars == 1`): `(e[0..2], a[0..2], b[0..2])`.
    fn last_round_pairs(&self) -> ([BinExt; 2], [BinExt; 2], [BinExt; 2]);
    /// Available after all `vars` rounds are bound: `[a[0], b[0]]`.
    fn final_children(&self) -> [BinExt; 2];
}

/// Dense in-memory [`LayerProdOracle`] over `(e, a, b)` with in-place folding.
pub struct DenseOracle {
    pub(crate) e: Vec<BinExt>,
    pub(crate) a: Vec<BinExt>,
    pub(crate) b: Vec<BinExt>,
    vars: usize,
    constant_time: bool,
}

impl DenseOracle {
    pub(crate) fn new(e: Vec<BinExt>, a: Vec<BinExt>, b: Vec<BinExt>) -> Self {
        let len = e.len();
        debug_assert!(len.is_power_of_two() && a.len() == len && b.len() == len);
        let vars = len.trailing_zeros() as usize;
        Self { e, a, b, vars, constant_time: false }
    }

    pub fn new_ct(e: Vec<BinExt>, a: Vec<BinExt>, b: Vec<BinExt>) -> Self {
        let len = e.len();
        debug_assert!(len.is_power_of_two() && a.len() == len && b.len() == len);
        let vars = len.trailing_zeros() as usize;
        Self { e, a, b, vars, constant_time: true }
    }
}

/// Combine one pair `(e0, e1, a0, a1, b0, b1)` into `[c0, eval1, c2, c3]` using 8 multiplications
/// (using `c2 = e1 * (da * db) ^ de * (a0*b0 ^ a1*b1)` in characteristic 2).
#[inline(always)]
pub fn pair_cubic(
    e0: BinExt,
    e1: BinExt,
    a0: BinExt,
    a1: BinExt,
    b0: BinExt,
    b1: BinExt,
) -> [BinExt; 4] {
    let (de, da, db) = (e0 ^ e1, a0 ^ a1, b0 ^ b1);
    let ab0 = a0 * b0;
    let ab1 = a1 * b1;
    let c0 = e0 * ab0;
    let eval1 = e1 * ab1;
    let dadb = da * db;
    let c3 = de * dadb;
    let c2 = (e1 * dadb) ^ (de * (ab0 ^ ab1));
    [c0, eval1, c2, c3]
}

/// Specialized [`pair_cubic`] when `a1 == ONE && b1 == ONE` (transparent non-ZK mode), using
/// 4 multiplications (or 0 when `a0 == ONE && b0 == ONE`): `c2 = c0 ^ e0 ^ e1 * (a0 ^ b0)`,
/// `c3 = de * (ab0 ^ a0 ^ b0 ^ 1)`.
#[inline(always)]
pub(crate) fn pair_cubic_right_one(e0: BinExt, e1: BinExt, a0: BinExt, b0: BinExt) -> [BinExt; 4] {
    if a0 == BinExt::ONE && b0 == BinExt::ONE {
        return [e0, e1, BinExt::ZERO, BinExt::ZERO];
    }
    let ab0 = mul_skip_one(a0, b0);
    let c0 = e0 * ab0;
    let s = a0 ^ b0;
    let c3 = (e0 ^ e1) * (ab0 ^ s ^ BinExt::ONE);
    let c2 = c0 ^ e0 ^ (e1 * s);
    [c0, e1, c2, c3]
}

/// Constant-time [`pair_cubic`] when the right operand `(a1, b1)` is publicly known structural
/// `ONE` padding: executes 4 multiplications unconditionally without branching on secret `(a0, b0)`.
#[inline(always)]
pub fn pair_cubic_right_one_ct(e0: BinExt, e1: BinExt, a0: BinExt, b0: BinExt) -> [BinExt; 4] {
    let ab0 = a0 * b0;
    let c0 = e0 * ab0;
    let s = a0 ^ b0;
    let c3 = (e0 ^ e1) * (ab0 ^ s ^ BinExt::ONE);
    let c2 = c0 ^ e0 ^ (e1 * s);
    [c0, e1, c2, c3]
}

/// [`pair_cubic`] with fast-paths for `ONE`-padded sparse layers (`0` muls when all four are
/// `ONE`, `4` muls when `a1 == b1 == ONE`, `8` muls otherwise).
///
/// Only for transparent (non-ZK) provers; ZK provers must use [`pair_cubic`] unconditionally
/// (or [`pair_cubic_right_one_ct`] when the right operand is publicly known structural padding).
#[inline(always)]
pub(crate) fn pair_cubic_sparse(
    e0: BinExt,
    e1: BinExt,
    a0: BinExt,
    a1: BinExt,
    b0: BinExt,
    b1: BinExt,
) -> [BinExt; 4] {
    if a1 == BinExt::ONE && b1 == BinExt::ONE {
        return pair_cubic_right_one(e0, e1, a0, b0);
    }
    if a0 == BinExt::ONE && b0 == BinExt::ONE {
        let [c1, c0, c2, c3] = pair_cubic_right_one(e1, e0, a1, b1);
        // Substituting `X -> 1 + X`: `P(0)=c0, P(1)=c1, c3'=c3, c2'=c2 ^ c3`.
        return [c0, c1, c2 ^ c3, c3];
    }
    pair_cubic(e0, e1, a0, a1, b0, b1)
}

impl LayerProdOracle for DenseOracle {
    fn vars(&self) -> usize {
        self.vars
    }

    fn round_cubic(&mut self) -> [BinExt; 4] {
        par::fold_range(
            self.e.len() / 2,
            1 << 11,
            || [BinExt::ZERO; 4],
            |acc, j| {
                let p = pair_cubic(
                    self.e[2 * j],
                    self.e[2 * j + 1],
                    self.a[2 * j],
                    self.a[2 * j + 1],
                    self.b[2 * j],
                    self.b[2 * j + 1],
                );
                [acc[0] ^ p[0], acc[1] ^ p[1], acc[2] ^ p[2], acc[3] ^ p[3]]
            },
            |p, q| [p[0] ^ q[0], p[1] ^ q[1], p[2] ^ q[2], p[3] ^ q[3]],
        )
    }

    fn bind(&mut self, r: BinExt) {
        if self.constant_time {
            fold_in_place_ct(&mut self.e, r);
            fold_in_place_ct(&mut self.a, r);
            fold_in_place_ct(&mut self.b, r);
        } else {
            fold_in_place(&mut self.e, r);
            fold_in_place(&mut self.a, r);
            fold_in_place(&mut self.b, r);
        }
    }

    fn last_round_pairs(&self) -> ([BinExt; 2], [BinExt; 2], [BinExt; 2]) {
        debug_assert_eq!(self.e.len(), 2);
        ([self.e[0], self.e[1]], [self.a[0], self.a[1]], [self.b[0], self.b[1]])
    }

    fn final_children(&self) -> [BinExt; 2] {
        debug_assert_eq!(self.a.len(), 1);
        [self.a[0], self.b[0]]
    }
}

/// Drive plain GKR across layers `m = 1..=prod_vars` using caller-supplied layer oracles.
pub(crate) fn prove_plain_from_layers<O: LayerProdOracle>(
    outputs: Vec<BinExt>,
    batch_vars: usize,
    prod_vars: usize,
    label: &[u8],
    t: &mut BinTranscript,
    mut make_layer: impl FnMut(usize, &[BinExt]) -> O,
) -> (Vec<BinExt>, GrandProductProof, (Vec<BinExt>, BinExt)) {
    assert_eq!(outputs.len(), 1 << batch_vars);
    t.absorb_small(label, &[batch_vars as u8, prod_vars as u8]);
    t.absorb_ext(b"bitz-gkr/outputs", &outputs);
    let mut point = t.challenge_exts(batch_vars);
    let mut claim = mle_eval(&outputs, &point);
    let mut layers = Vec::with_capacity(prod_vars);
    for m in 1..=prod_vars {
        let mut oracle = make_layer(m, &point);
        let n = point.len();
        debug_assert_eq!(oracle.vars(), n);
        let mut rounds = Vec::with_capacity(n);
        let mut y_star = Vec::with_capacity(n);
        for _ in 0..n {
            let [c0, _eval1, c2, c3] = oracle.round_cubic();
            let msg = [c0, c2, c3];
            t.absorb_ext(b"bitz-gkr/round", &msg);
            let r = t.challenge_ext();
            claim = next_claim(claim, msg, r);
            rounds.push(msg);
            y_star.push(r);
            oracle.bind(r);
        }
        let children = oracle.final_children();
        t.absorb_ext(b"bitz-gkr/children", &children);
        let lambda = t.challenge_ext();
        claim = children[0] ^ (lambda * (children[0] ^ children[1]));
        point = std::iter::once(lambda).chain(y_star).collect();
        layers.push(GpLayer { rounds, children });
    }
    (outputs, GrandProductProof { layers }, (point, claim))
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
        let next = halve_plain(layers_v.last().expect("layer"));
        layers_v.push(next);
    }
    let actual = layers_v.pop().expect("outputs");
    let outputs = published.unwrap_or(actual);
    prove_plain_from_layers(outputs, batch_vars, prod_vars, label, t, |_m, point| {
        let v = layers_v.pop().expect("layer");
        let (a, b) = split_even_odd(v);
        DenseOracle::new(eq_table(point), a, b)
    })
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
    t.absorb_small(label, &[batch_vars as u8, prod_vars as u8]);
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
// `R_m(x_0, w) = a_m + b_m x_0 + c_m w`, after Libra's randomized low-degree extension
// [XZZPS19, §4.1] with the vanishing factor `x (1 + x)` of `{0, 1}` in characteristic 2. `V'_m`
// equals `V_m` on the cube, so every layer relation is unchanged, and it is still linear in `x_0`,
// so the child pair still determines the merged claim. Layer `m`'s
// sumcheck proves `V'_{m-1}(z) = sum_y eq(z, y) [V'_m(0, y) V'_m(1, y) + kappa_{m-1} R_{m-1}(y_0, y_1)]`
// with `kappa_{m-1} = z_last (1 + z_last)`, masked by `dsig_binfield::zk_sumcheck`. Before the
// last round `y_{n-1}` is summed over `{0, 1}`, where the vanishing factor is zero, so those
// rounds see the multilinear `V_m~`; the last round has degree 5.
//
// What a layer reveals of the witness is the triple `(A, B, C)`. Write `w` for the coordinate
// `R_m` reads beside `x_0` (the first of `y`). The children are
// `A = V_m~(0, y*) + kappa (a + c y*_w)` and `B = V_m~(1, y*) + kappa (a + b + c y*_w)`, and the
// next sumcheck opens `C = R_m(x*_0, x*_w) = a + b x*_0 + c x*_w` at its own point `x*`. The matrix
// of `(a, b, c)` has determinant `kappa^2 (x*_w + y*_w)`, so the triple is uniform for every
// witness when `kappa != 0` and `x*_w != y*_w` (Lean `Dsig.Crypto.BitzZkGkr.layer_triple_bijective`;
// all layers together in `Dsig.Crypto.BitzZkGkrCompose.gkr_zk_composition`). Each sumcheck is then
// simulated from its claim and final value, both functions of the uniform triples and public
// values. The last layer's mask is opened by the caller's leaf reduction, which must do so at a
// point whose `w` coordinate differs from the leaf point's.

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
/// whose coordinate `x*_1` must differ from `point_1` (equal coordinates leak:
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

/// Witness side of layer `m`'s zero-knowledge sumcheck over any [`LayerProdOracle`].
///
/// The previous-layer mask term `kappa_{m-1} R_{m-1}(y_0, y_1)` depends only on `(y_0, y_1)`, so
/// its contribution to every round is computed analytically in `O(1)` without allocating a
/// `2^vars` table.
struct ZkLayerOracle<'a, O: LayerProdOracle> {
    prod: O,
    point: &'a [BinExt],
    prev_kappa: BinExt,
    prev_lde: Option<[BinExt; 3]>,
    lde: [BinExt; 3],
    vars: usize,
    k: usize,
    eq_prefix: BinExt,
    r0: BinExt,
    r1: BinExt,
}

impl<'a, O: LayerProdOracle> ZkLayerOracle<'a, O> {
    fn new(
        prod: O,
        point: &'a [BinExt],
        prev_kappa: BinExt,
        prev_lde: Option<[BinExt; 3]>,
        lde: [BinExt; 3],
    ) -> Self {
        let vars = point.len();
        debug_assert_eq!(prod.vars(), vars);
        Self {
            prod,
            point,
            prev_kappa,
            prev_lde,
            lde,
            vars,
            k: 0,
            eq_prefix: BinExt::ONE,
            r0: BinExt::ZERO,
            r1: BinExt::ZERO,
        }
    }

    #[inline]
    fn prev_term(&self, x: BinExt) -> BinExt {
        let Some(prev) = self.prev_lde else {
            return BinExt::ZERO;
        };
        let t_at = |u: BinExt, v: BinExt| self.prev_kappa * lde_mask_eval(prev, u, v);
        if self.k == 0 {
            let z1 = self.point[1];
            let s1 = ((BinExt::ONE ^ z1) * t_at(x, BinExt::ZERO)) ^ (z1 * t_at(x, BinExt::ONE));
            eq1(self.point[0], x) * s1
        } else if self.k == 1 {
            self.eq_prefix * eq1(self.point[1], x) * t_at(self.r0, x)
        } else {
            self.eq_prefix * eq1(self.point[self.k], x) * t_at(self.r0, self.r1)
        }
    }

    #[inline]
    fn prev_rt_at_last(&self, x: BinExt) -> BinExt {
        let Some(prev) = self.prev_lde else {
            return BinExt::ZERO;
        };
        if self.vars == 2 {
            // `k == 1` is the last round: `y_1 = x`.
            self.prev_kappa * lde_mask_eval(prev, self.r0, x)
        } else {
            self.prev_kappa * lde_mask_eval(prev, self.r0, self.r1)
        }
    }
}

impl<O: LayerProdOracle> RoundOracle for ZkLayerOracle<'_, O> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let node = |x: usize| <BinExt as dsig_field::Field>::domain_node(x as u64);
        if self.k + 1 < self.vars {
            debug_assert_eq!(degree, 3);
            let [c0, eval1, c2, c3] = self.prod.round_cubic();
            let c1 = c0 ^ eval1 ^ c2 ^ c3;
            let eval_prod = |x: BinExt| c0 ^ (x * (c1 ^ (x * (c2 ^ (x * c3)))));
            vec![
                c0 ^ self.prev_term(BinExt::ZERO),
                eval1 ^ self.prev_term(BinExt::ONE),
                eval_prod(node(2)) ^ self.prev_term(node(2)),
                eval_prod(node(3)) ^ self.prev_term(node(3)),
            ]
        } else {
            debug_assert_eq!(degree, 5);
            let (e, a0, a1) = self.prod.last_round_pairs();
            let lin = |t: [BinExt; 2], x: BinExt| t[0] ^ (x * (t[0] ^ t[1]));
            let [a, b, c] = self.lde;
            let rho0 = a ^ (c * self.r0);
            let rho1 = rho0 ^ b;
            (0..=5)
                .map(|i| {
                    let x = node(i);
                    let z = vanish(x);
                    lin(e, x) * (((lin(a0, x) ^ (z * rho0)) * (lin(a1, x) ^ (z * rho1))) ^ self.prev_rt_at_last(x))
                })
                .collect()
        }
    }

    fn bind(&mut self, r: BinExt) {
        if self.k == 0 {
            self.r0 = r;
        } else if self.k == 1 {
            self.r1 = r;
        }
        self.eq_prefix *= eq1(self.point[self.k], r);
        self.prod.bind(r);
        self.k += 1;
    }
}

/// Drive zero-knowledge GKR across layers `m = 1..=prod_vars` using caller-supplied layer oracles.
#[allow(clippy::too_many_arguments)]
pub fn prove_zk_from_layers<O: LayerProdOracle>(
    outputs: Vec<BinExt>,
    batch_vars: usize,
    prod_vars: usize,
    masks: &ZkGkrMasks,
    label: &[u8],
    t: &mut BinTranscript,
    mut make_layer: impl FnMut(usize, &[BinExt]) -> O,
) -> (Vec<BinExt>, ZkGrandProductProof, ZkLeafClaim) {
    assert!(batch_vars >= 2, "the layer masks need two y variables");
    assert_eq!(outputs.len(), 1 << batch_vars);
    assert_eq!((masks.sumcheck.len(), masks.lde.len()), (prod_vars, prod_vars));
    t.absorb_header(b"bitz-gkr-zk", label);
    t.absorb_small(label, &[batch_vars as u8, prod_vars as u8]);
    t.absorb_ext(b"bitz-gkr/outputs", &outputs);
    let mut point = t.challenge_exts(batch_vars);
    let mut claim = mle_eval(&outputs, &point);
    let mut kappa_prev = BinExt::ZERO;
    let mut layers = Vec::with_capacity(prod_vars);
    for m in 0..prod_vars {
        let vars = point.len();
        let prod = make_layer(m + 1, &point);
        let prev_lde_coefs = (m > 0).then(|| masks.lde[m - 1]);
        let mut oracle = ZkLayerOracle::new(prod, &point, kappa_prev, prev_lde_coefs, masks.lde[m]);
        let degrees = zk_layer_degrees(batch_vars, m + 1);
        let (sumcheck, y_star) = zk_sumcheck::prove(claim, &mut oracle, &degrees, &masks.sumcheck[m], b"bitz-gkr-zk/round", t);
        let kappa = vanish(y_star[vars - 1]);
        let [a, b, c] = masks.lde[m];
        let [raw0, raw1] = oracle.prod.final_children();
        let child0 = raw0 ^ (kappa * (a ^ (c * y_star[0])));
        let child1 = raw1 ^ (kappa * (a ^ b ^ (c * y_star[0])));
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
    }
    (outputs, ZkGrandProductProof { layers }, ZkLeafClaim { point, value: claim, kappa: kappa_prev })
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
        let next = halve_ct(layers_v.last().expect("layer"));
        layers_v.push(next);
    }
    let actual = layers_v.pop().expect("outputs");
    let outputs = published.unwrap_or(actual);
    prove_zk_from_layers(outputs, batch_vars, prod_vars, masks, label, t, |_m, point| {
        let v = layers_v.pop().expect("layer");
        let (a, b) = split_even_odd(v);
        DenseOracle::new_ct(eq_table(point), a, b)
    })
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
        let next = halve_ct(layers_v.last().expect("layer"));
        layers_v.push(next);
    }
    layers_v.pop();
    let mut out = Vec::with_capacity(prod_vars);
    let mut kappa_prev = BinExt::ZERO;
    let mut m = 0usize;
    while let Some(v) = layers_v.pop() {
        let vars = z[m].len();
        let (a0, a1) = split_even_odd(v);
        let prod = DenseOracle::new_ct(eq_table(&z[m]), a0, a1);
        let prev_lde_coefs = (m > 0).then(|| masks.lde[m - 1]);
        let mut oracle = ZkLayerOracle::new(prod, &z[m], kappa_prev, prev_lde_coefs, masks.lde[m]);
        let rounds = zk_layer_degrees(batch_vars, m + 1)
            .iter()
            .zip(&ystar[m])
            .map(|(&d, &r)| {
                let e = oracle.round_evals(d);
                oracle.bind(r);
                e
            })
            .collect();
        out.push((rounds, oracle.prod.final_children()));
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
    t.absorb_header(b"bitz-gkr-zk", label);
    t.absorb_small(label, &[batch_vars as u8, prod_vars as u8]);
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
    fn ct_helpers_match_plain_equivalents() {
        let mut rng = ext_rng(123);
        let tab: [BinExt; 16] = core::array::from_fn(|_| rng());
        for idx in 0..16 {
            assert_eq!(ct_lookup(&tab, idx), tab[idx]);
        }
        for _ in 0..32 {
            let (e0, e1, a0, b0) = (rng(), rng(), rng(), rng());
            assert_eq!(ct_select(0, a0, b0), b0);
            assert_eq!(ct_select(1, a0, b0), a0);
            assert_eq!(ct_xor_if(0, a0, b0), a0);
            assert_eq!(ct_xor_if(1, a0, b0), a0 ^ b0);
            assert_eq!(pair_cubic_right_one_ct(e0, e1, a0, b0), pair_cubic(e0, e1, a0, BinExt::ONE, b0, BinExt::ONE));
            assert_eq!(
                pair_cubic_right_one_ct(e0, e1, BinExt::ONE, BinExt::ONE),
                pair_cubic_right_one(e0, e1, BinExt::ONE, BinExt::ONE)
            );
            assert_eq!(
                pair_cubic_right_one_ct(e0, e1, BinExt::ONE, b0),
                pair_cubic_right_one(e0, e1, BinExt::ONE, b0)
            );
            assert_eq!(
                pair_cubic_right_one_ct(e0, e1, a0, BinExt::ONE),
                pair_cubic_right_one(e0, e1, a0, BinExt::ONE)
            );
        }
        let mut v1 = leaves(64, 91);
        v1[1] = v1[0];
        v1[11] = v1[10];
        let mut v2 = v1.clone();
        let r = rng();
        fold_in_place(&mut v1, r);
        fold_in_place_ct(&mut v2, r);
        assert_eq!(v1, v2);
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

    /// Regression: the last layer's children of the plain GKR are `V_d~(0, y*)`, `V_d~(1, y*)`, so the
    /// test "children equal those of candidate leaves `L1`" accepts every transcript of `L1` and
    /// none of `L2` (same products). The zero-knowledge children are masked by `R_d` and the same
    /// test accepts neither.
    #[test]
    fn regression_plain_children_identify_the_witness() {
        let (bv, pv) = (2, 3);
        let (l1, l2) = twin_leaves(bv, pv);
        let even = |l: &[BinExt]| -> Vec<BinExt> { l.iter().step_by(2).copied().collect() };
        let odd = |l: &[BinExt]| -> Vec<BinExt> { l.iter().skip(1).step_by(2).copied().collect() };
        let test = |cand: &[BinExt], children: [BinExt; 2], y: &[BinExt]| {
            children == [mle_eval(&even(cand), y), mle_eval(&odd(cand), y)]
        };
        for (seed, real) in [(1u8, &l1), (2, &l2)] {
            let mut t = BinTranscript::new(b"gp");
            t.absorb_small(b"seed", &[seed]);
            let (_, proof, (pt, _)) = prove(real.clone(), None, bv, pv, b"t", &mut t);
            let ch = proof.layers.last().unwrap().children;
            assert_eq!(test(&l1, ch, &pt[1..]), std::ptr::eq(real, &l1), "plain GKR");
            let masks = ZkGkrMasks::random(bv, pv, ext_rng(seed));
            let mut t = BinTranscript::new(b"gp");
            t.absorb_small(b"seed", &[seed]);
            let (_, zproof, leaf) = prove_zk(real.clone(), None, bv, pv, &masks, b"t", &mut t);
            let ch = zproof.layers.last().unwrap().children;
            assert!(!test(&l1, ch, &leaf.point[1..]), "zero-knowledge GKR");
            assert!(!test(&l2, ch, &leaf.point[1..]), "zero-knowledge GKR");
        }
    }

    /// Sanity check, not a falsifier: low-bit bucket statistics of four kinds of revealed values
    /// (children, previous-layer mask values, round evaluations, mask openings) agree for two
    /// witnesses with the same products. The plain GKR would pass this too; the separating test
    /// is `regression_plain_children_identify_the_witness`.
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
            t.absorb_word(b"trial", trial as u64);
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

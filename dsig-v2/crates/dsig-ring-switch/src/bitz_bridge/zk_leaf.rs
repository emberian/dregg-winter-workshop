//! The leaf reduction of the zero-knowledge BitZ bridge ([`super::zk`]): one masked
//! sumcheck that takes the leaf claims of both zero-knowledge GKRs to one claim on the blinded
//! data table, one on the blinded mask table, and one value of each GKR's last layer mask.
//!
//! # The claim
//!
//! A leaf is `1 + bit (w + 1)`, so `V~(rho) + 1 = sum_x eq(rho, x) (w(x) + 1) bit(x)`. The GKR
//! leaf claims are `lambda_a = V_a~(rho_a) + kappa_a R_a(rho_a0, rho_a1)` and
//! `lambda_c = V_c~(rho_c) + kappa_c R_c(rho_c0, rho_c1)` (`bitz_gkr::ZkLeafClaim`). As in the
//! plain bridge, `V_a~(rho_a) + 1 = (1 + rho_c) S_D + rho_c S_M` with `S_D = sum_i h(i) D_rho(i)`
//! (`j` folded against `eq(rho_j, .)` by the prover) and `S_M = sum_m bw(m) M(m)`, and
//! `V_c~(rho_c) + 1 = sum_m wb(m) M(m)`. With `alpha` drawn after both GKRs, the sumcheck proves
//!
//! `(lambda_a + 1) + alpha (lambda_c + 1) = sum_{x, b} F(x, b)`, where
//!
//! `F = (1 + b) [ (1 + rho_c) h(x_lo) P_l1(x) D'_rho(x, b) + (rho_c bw + alpha wb)(x_m) P_mvars(x) M'(x, b)
//!   + (kappa_a eq(rho_a01, x01) R_a(x0, x1) + alpha kappa_c eq(rho_c01, x01) R_c(x0, x1)) P_2(x) ]`
//!
//! over `n = max(mvars, MIN_TABLE_VARS - 1)` variables `x` and the blinding variable `b` (last). Here
//! `P_s(x) = prod_{s <= j < n} (1 + x_j)`. `D'` and `M'` are the committed tables: the real
//! table, a padding region, and a uniform blinding half at `b = 1`. Every variable a term does not
//! read carries the weight `1 + x`, and in characteristic 2 summing such a variable keeps its zero
//! slice (`Dsig.Crypto.BitzZkLeaf.weighted_coordinate_keeps_zero_slice`). So neither the padding
//! nor the blinding half changes the claim, and the `R` terms sum to `kappa R(rho_0, rho_1)`. Every
//! summand is a product of two multilinear tables: degree 2 in every variable.
//!
//! # What it reveals
//!
//! The masked sumcheck's transcript (simulated from the claim and the final value by
//! `Dsig.Crypto.ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection`), and the four values
//! the verifier needs for the final value: `D'~(z_D)`, `M'~(z_M)`, `R_a(r_0, r_1)` and
//! `R_c(r_0, r_1)`. The two table values are blinded through the uniform top coordinate `r_b`
//! (the lanes `zk_bitpcs` reveals, `Dsig.Crypto.ZkBitPcs.lanes_blinding_bijection`). The `R`
//! values are the third coordinate of each last layer's triple, uniform with the revealed children
//! when `r_1 != rho_1` (`Dsig.Crypto.BitzZkGkr.layer_triple_bijective`). Prover and verifier
//! refuse `r_1 = rho_a1`, `r_1 = rho_c1`, and `r_b` in `{0, 1}` (probability `4 / 2^320`).
//!
//! `Dsig.Crypto.BitzZkLeaf.leaf_zk_simulator` composes the lanes and the transcript at fixed
//! coins. It assumes the honest prover (`hcons`: the round polynomials are consistent with the
//! public claim and with a final value that is a function of the lanes), and it holds the two
//! `R` values fixed. Joining it with the GKR triples' theorem is part of the end-to-end statement,
//! not of this one.
//!
//! Both GKR leaf claims go through this one sumcheck because a blinded table hides one claim: a
//! second claim on the same table would expose its blinding half a second time
//! (`dsig_binfield::zk_bitpcs`, one claim per commitment).
//!
//! The caller must discharge three things: the two table claims (hiding openings, one per table),
//! the two `R` values and the mask queries (the mask bank). Without them the leaf is not sound.

use dsig_binfield::poly::{eq_eval, eq_table, mle_eval, mle_eval_bits};
use dsig_binfield::zk_bitpcs::{LANE_VARS, MIN_SPAN_VARS};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;
use dsig_field::rng::XofRng;

#[cfg(test)]
use super::sparse_gkr;
#[cfg(test)]
use super::{g_pow_u64, sigma_powers};
use super::{
    BitzParams, COORDS, K_VARS, Public, T_VARS, blind_factors, correction_weight_eval, correction_weight_from_roots,
    data_weight, split_corr_point, split_hat_point,
};
use crate::bitz_gkr::{self, ZkLeafClaim, lde_mask_eval};
#[cfg(test)]
use dsig_field::fp::P;

/// Smallest committed table: 6 lane variables, 10 span variables, and the blinding variable.
/// `zk_bitpcs` accepts 9 span variables (`MIN_SPAN_VARS`); with 10, the honest prover's refusal
/// probability is below `2^-127` (Lemma S of `dsig_binfield::zk_bitpcs`). Hiding does not depend on it:
/// the opening checks the span at the actual point. A table opened by `zk_bitpcs` on its own
/// oracle needs 18 variables (room for that oracle's pads). In a shared oracle 17 suffice.
pub const MIN_TABLE_VARS: usize = LANE_VARS + MIN_SPAN_VARS + 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZkLeafError {
    Shape,
    /// The final point's coordinate 1 equals a GKR leaf point's coordinate 1, or its blinding
    /// coordinate `r_b` is 0 or 1 (at 0 the tables are not blinded, at 1 the final value does not
    /// read the opened values).
    Coincident,
    Sumcheck,
    /// The final value does not match the four opened values.
    Final,
}

/// Variable layout of the leaf sumcheck and the two blinded tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeafShape {
    pub log_n: usize,
    pub l1: usize,
    pub l2: usize,
    pub mvars: usize,
    /// Padding variables of the data table, between `j` and `b`.
    pub data_pad: usize,
    /// Padding variables of the mask table, between `m` and `b`.
    pub mask_pad: usize,
    /// Variables `x` of the sumcheck (`b` comes after them).
    pub n: usize,
}

impl LeafShape {
    /// `Shape` when the data variables do not fit in the mask variables (a split with a large
    /// `l1` and a small `l2`).
    pub fn new(params: &BitzParams) -> Result<Self, ZkLeafError> {
        let (log_n, l1, l2, mvars) = (params.log_n, params.l1_vars, params.l2_vars, params.mask_vars());
        let data_pad = MIN_TABLE_VARS.saturating_sub(log_n + 1);
        let mask_pad = MIN_TABLE_VARS.saturating_sub(mvars + 1);
        let n = mvars + mask_pad;
        if l1 + data_pad > n {
            return Err(ZkLeafError::Shape);
        }
        Ok(Self { log_n, l1, l2, mvars, data_pad, mask_pad, n })
    }

    /// Variables of the blinded data table `(i, j, pad, b)`.
    pub fn data_vars(&self) -> usize {
        self.log_n + self.data_pad + 1
    }

    /// Variables of the blinded mask table `(m, pad, b)`.
    pub fn mask_vars(&self) -> usize {
        self.n + 1
    }

    pub fn degrees(&self) -> Vec<usize> {
        vec![2; self.n + 1]
    }
}

/// A committed table: `words` (`2^real_vars` bits) in the zero slice, zeros in the padding
/// region, and uniform bits in the blinding half. `rng` must be a cryptographic generator seeded
/// with fresh secret entropy: the blinding half is what hides the table's evaluations.
pub fn blinded_table(words: &[u64], real_vars: usize, pad: usize, rng: &mut XofRng) -> Vec<u64> {
    let half = 1usize << (real_vars + pad - 6);
    let blind: Vec<u64> = (0..half).map(|_| rng.next_u64()).collect();
    blinded_table_with(words, real_vars, pad, &blind)
}

/// [`blinded_table`] with the blinding half given: `blind` has `2^(real_vars + pad - 6)` words.
pub fn blinded_table_with(words: &[u64], real_vars: usize, pad: usize, blind: &[u64]) -> Vec<u64> {
    assert_eq!(words.len() * 64, 1 << real_vars);
    let half = 1usize << (real_vars + pad - 6);
    assert_eq!(blind.len(), half, "one blinding word per word of the zero slice");
    let mut out = words.to_vec();
    out.resize(half, 0);
    out.extend_from_slice(blind);
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLeafProof {
    pub sumcheck: ZkSumcheckProof,
    /// `[D'~(z_D), M'~(z_M), R_a(r_0, r_1), R_c(r_0, r_1)]`.
    pub values: [BinExt; 4],
}

impl ZkLeafProof {
    pub fn byte_len(&self) -> usize {
        self.sumcheck.byte_len() + 4 * dsig_binfield::BIN_EXT_BYTES
    }
}

/// What the caller must discharge.
#[must_use = "returned table and mask claims must be discharged against the hiding commitments"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafClaims {
    /// `D'~(z_D) = v_D` on the blinded data table.
    pub data: (Vec<BinExt>, BinExt),
    /// `M'~(z_M) = v_M` on the blinded mask table.
    pub mask: (Vec<BinExt>, BinExt),
    /// `(r_0, r_1)`, where both last layer masks are opened.
    pub r01: (BinExt, BinExt),
    pub r_a: BinExt,
    pub r_c: BinExt,
    /// The sumcheck mask's queries.
    pub mask_queries: MaskQueries,
    /// The public weights of `R_a(r_0, r_1)` and `R_c(r_0, r_1)` in the final value, up to the
    /// common factor `(1 + r_b) prod_(j >= 2) (1 + r_j)`: `kappa_a eq(rho_a01, r_01)` and
    /// `alpha kappa_c eq(rho_c01, r_01)`.
    pub r_weights: (BinExt, BinExt),
}

/// Bind the shape and both GKR leaf claims before `alpha`, so the batched claim is fixed by
/// what the GKRs proved and not chosen after `alpha`.
fn absorb_claims(shape: &LeafShape, hat: &ZkLeafClaim, corr: &ZkLeafClaim, t: &mut BinTranscript) {
    let d = [shape.log_n, shape.l1, shape.mvars, shape.data_pad, shape.mask_pad].map(|x| x as u8);
    t.absorb_small(b"bitz-zk-leaf/shape", &d);
    for c in [hat, corr] {
        t.absorb_ext(b"bitz-zk-leaf/point", &c.point);
        t.absorb_ext(b"bitz-zk-leaf/value-kappa", &[c.value, c.kappa]);
    }
}

fn shape_ok(params: &BitzParams, shape: &LeafShape, hat: &ZkLeafClaim, corr: &ZkLeafClaim) -> bool {
    hat.point.len() == params.l1_vars + 1 + K_VARS + params.l2_vars && corr.point.len() == shape.mvars + K_VARS
}

fn claim_of(alpha: BinExt, hat: &ZkLeafClaim, corr: &ZkLeafClaim) -> BinExt {
    (hat.value ^ BinExt::ONE) ^ (alpha * (corr.value ^ BinExt::ONE))
}

/// `prod_{s <= j < n} (1 + r_j)`.
fn tail(r: &[BinExt], s: usize) -> BinExt {
    r[s..].iter().fold(BinExt::ONE, |a, &x| a * (BinExt::ONE ^ x))
}

/// Sparse 2-variable LDE mask term `(scale * eq(point[0..2], x[0..2]) * P_2(x)) * R(x_0, x_1)`
/// requiring `O(1)` memory instead of `2^(n + 1)` elements.
struct LdePair {
    /// Active weight on `x < 4` (`len` starts at 4, folds to 2, then 1).
    wr: Vec<BinExt>,
    /// Active values of `R(x_0, x_1)` (`len` starts at 4, folds to 2, then 1).
    rt: Vec<BinExt>,
}

impl LdePair {
    fn new(point: &[BinExt], scale: BinExt, abc: [BinExt; 3]) -> Self {
        let e = eq_table(&point[..2]);
        let wr = e.into_iter().map(|v| scale * v).collect();
        let rt = (0..4)
            .map(|x| lde_mask_eval(abc, BinExt::from_bit(x & 1 == 1), BinExt::from_bit(x & 2 == 2)))
            .collect();
        Self { wr, rt }
    }

    fn round_evals(&self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 2);
        let x2 = <BinExt as dsig_field::Field>::domain_node(2);
        if self.wr.len() > 1 {
            // Rounds 0 and 1: `wr` is nonzero only on `x < self.wr.len()`.
            let mut full = vec![BinExt::ZERO; 3];
            for j in 0..self.wr.len() / 2 {
                let (w0, w1) = (self.wr[2 * j], self.wr[2 * j + 1]);
                let (r0, r1) = (self.rt[2 * j], self.rt[2 * j + 1]);
                full[0] ^= w0 * r0;
                full[1] ^= w1 * r1;
                full[2] ^= (w0 ^ (x2 * (w0 ^ w1))) * (r0 ^ (x2 * (r0 ^ r1)));
            }
            full
        } else {
            // Rounds >= 2: `wr(X) = wr[0] * (1 + X)`, `rt(X) = rt[0]` (constant).
            let p0 = self.wr[0] * self.rt[0];
            vec![p0, BinExt::ZERO, p0 * (BinExt::ONE ^ x2)]
        }
    }

    fn bind(&mut self, r: BinExt) {
        if self.wr.len() > 1 {
            bitz_gkr::fold_in_place_ct(&mut self.wr, r);
            bitz_gkr::fold_in_place_ct(&mut self.rt, r);
        } else {
            self.wr[0] *= BinExt::ONE ^ r;
        }
    }
}

/// Fused single-pass degree-2 round evaluations `[P(0), P(1), P(x2)]` of `sum_x w(x) t(x)` in
/// characteristic 2 using 3 multiplications per pair (vs. 5 across two passes).
fn degree2_pair_evals(w: &[BinExt], t: &[BinExt]) -> [BinExt; 3] {
    let half = w.len() / 2;
    let x2 = <BinExt as dsig_field::Field>::domain_node(2);
    let (p0, p1, c2) = par::fold_range(
        half,
        1 << 11,
        || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
        |(a0, a1, a2), j| {
            let (w0, w1) = (w[2 * j], w[2 * j + 1]);
            let (t0, t1) = (t[2 * j], t[2 * j + 1]);
            (a0 ^ (w0 * t0), a1 ^ (w1 * t1), a2 ^ ((w0 ^ w1) * (t0 ^ t1)))
        },
        |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
    );
    let c1 = p0 ^ p1 ^ c2;
    let p2 = p0 ^ (x2 * (c1 ^ (x2 * c2)));
    [p0, p1, p2]
}

/// Sparse data-table term `((1 + rho_c) h(x_lo) P_l1(x) (1 + b)) * D'_rho(x, b)` storing only
/// `2^l1` entries (instead of `2^(n + 1)`): during rounds `0..l1` only slice `s = 0` contributes,
/// and after round `l1 - 1` the remaining `2^(pd + 1) - 1` slices fold against the scalar `w`.
struct DataPair<'a> {
    data: &'a [u64],
    log_n: usize,
    l1: usize,
    pd: usize,
    n: usize,
    round: usize,
    /// `eq(hp.j, .)` (`len = 2^l2`), dropped once round `l1` materializes `t_s`.
    eq_j: Vec<BinExt>,
    /// Active `w` on `x < 2^l1` (during `round < l1`); becomes `[w_scalar]` afterward.
    w: Vec<BinExt>,
    /// Active `t` on `x < 2^l1, s = 0` (during `round < l1`), then `t_s[0..2^(pd+1)]` afterward.
    t: Vec<BinExt>,
    r_i: Vec<BinExt>,
}

impl<'a> DataPair<'a> {
    fn new(data: &'a [u64], shape: &LeafShape, rho_c: BinExt, h: Vec<BinExt>, eq_j: Vec<BinExt>) -> Self {
        let l1_len = 1usize << shape.l1;
        let l1_words = l1_len / 64;
        let scale = BinExt::ONE ^ rho_c;
        let w = par::map_range(l1_len, 1 << 12, |i| scale * h[i]);
        let mut t = vec![BinExt::ZERO; l1_len];
        for (j, &e) in eq_j.iter().enumerate() {
            let slice = &data[j * l1_words..(j + 1) * l1_words];
            for (word_idx, &word) in slice.iter().enumerate() {
                let dst = &mut t[64 * word_idx..64 * (word_idx + 1)];
                for bit in 0..64 {
                    dst[bit] = bitz_gkr::ct_xor_if(word >> bit, dst[bit], e);
                }
            }
        }
        Self {
            data,
            log_n: shape.log_n,
            l1: shape.l1,
            pd: shape.data_pad,
            n: shape.n,
            round: 0,
            eq_j,
            w,
            t,
            r_i: Vec::with_capacity(shape.l1),
        }
    }

    fn round_evals(&self) -> [BinExt; 3] {
        if self.round < self.l1 {
            degree2_pair_evals(&self.w, &self.t)
        } else {
            let x2 = <BinExt as dsig_field::Field>::domain_node(2);
            let w0 = self.w[0];
            let t0 = self.t[0];
            let p0 = w0 * t0;
            if self.round < self.l1 + self.pd || self.round == self.n {
                // `wd(X) = w0 * (1 + X)`, `td(X) = t0 ^ X * (t0 ^ t1)`.
                let t1 = self.t[1];
                let p2 = (w0 * (BinExt::ONE ^ x2)) * (t0 ^ (x2 * (t0 ^ t1)));
                [p0, BinExt::ZERO, p2]
            } else {
                // Dummy coordinate `l1 + pd <= round < n`: `td` is constant `t0`.
                [p0, BinExt::ZERO, p0 * (BinExt::ONE ^ x2)]
            }
        }
    }

    fn bind(&mut self, r: BinExt) {
        if self.round < self.l1 {
            bitz_gkr::fold_in_place_ct(&mut self.w, r);
            bitz_gkr::fold_in_place_ct(&mut self.t, r);
            self.r_i.push(r);
            self.round += 1;
            if self.round == self.l1 {
                // Build tiny `t_s[0..2^(pd + 1)]` directly from packed bits of `self.data` in constant time.
                let n_slices = 1usize << (self.pd + 1);
                let slice_words = 1usize << (self.log_n - 6);
                let l1_words = 1usize << (self.l1 - 6);
                let eq_ri = eq_table(&self.r_i);
                let mut ts = vec![BinExt::ZERO; n_slices];
                ts[0] = self.t[0];
                for (s, slot) in ts.iter_mut().enumerate().skip(1) {
                    let s_words = &self.data[s * slice_words..(s + 1) * slice_words];
                    *slot = par::fold_range(
                        self.eq_j.len(),
                        4,
                        || BinExt::ZERO,
                        |acc, j| {
                            let mut inner = BinExt::ZERO;
                            let j_words = &s_words[j * l1_words..(j + 1) * l1_words];
                            for (wi, &word) in j_words.iter().enumerate() {
                                let eq_slice = &eq_ri[64 * wi..64 * (wi + 1)];
                                for bit in 0..64 {
                                    inner = bitz_gkr::ct_xor_if(word >> bit, inner, eq_slice[bit]);
                                }
                            }
                            acc ^ (self.eq_j[j] * inner)
                        },
                        |a, b| a ^ b,
                    );
                }
                self.t = ts;
                self.eq_j = Vec::new();
            }
        } else {
            self.w[0] *= BinExt::ONE ^ r;
            if self.round < self.l1 + self.pd || self.round == self.n {
                bitz_gkr::fold_in_place_ct(&mut self.t, r);
            }
            self.round += 1;
        }
    }
}

/// Sparse bit-packed mask-table term `((rho_c bw + alpha wb)(x_m) P_mvars(x) (1 + b)) * M'(x, b)`
/// storing only `2^mvars` weight entries (fused in-place, never allocating `2^(n+1)` `wm` or `tm`)
/// and running Round 0 directly over packed bits `w.mask` with zero `BinExt` multiplications.
struct MaskPair<'a> {
    mask: &'a [u64],
    mvars: usize,
    mask_pad: usize,
    round: usize,
    w: Vec<BinExt>,
    /// Empty during Round 0 (bit-packed), `2^(mvars - round)` during rounds `1..mvars`, then
    /// `2^(mask_pad + 1)` tail slices during rounds `mvars..=n`.
    t: Vec<BinExt>,
    r_m: Vec<BinExt>,
}

impl<'a> MaskPair<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        params: &BitzParams,
        shape: &LeafShape,
        g_m: &[BinExt],
        sigma_gp: &[BinExt],
        cp: &super::CorrPoint<'_>,
        rho_c: BinExt,
        alpha: BinExt,
        fa: &[BinExt],
        fb: &[BinExt],
        fc: &[BinExt],
        mask: &'a [u64],
    ) -> Self {
        let mut w = correction_weight_from_roots(params, g_m, sigma_gp, cp);
        // Fuse `alpha * wb ^ rho_c * bw` directly in-place into `w` (`2^mvars` entries).
        super::for_each_rows_mut(&mut w, 1 << T_VARS, 8, |first_blk, part| {
            for (db, block) in part.chunks_exact_mut(1 << T_VARS).enumerate() {
                let blk = first_blk + db;
                let (k, j) = (blk & 7, blk >> K_VARS);
                for slot in block.iter_mut() {
                    *slot *= alpha;
                }
                if k < COORDS {
                    let scale = rho_c * fb[k] * fc[j];
                    for (tt, &at) in fa.iter().enumerate().take(params.kb) {
                        block[tt] ^= scale * at;
                    }
                }
            }
        });
        Self {
            mask,
            mvars: shape.mvars,
            mask_pad: shape.mask_pad,
            round: 0,
            w,
            t: Vec::new(),
            r_m: Vec::with_capacity(shape.mvars),
        }
    }

    fn round_evals(&self) -> [BinExt; 3] {
        let x2 = <BinExt as dsig_field::Field>::domain_node(2);
        if self.round == 0 {
            // Round 0 directly over packed bits of `self.mask[0..2^mvars]` (ZERO BinExt muls!).
            let half = self.w.len() / 2;
            let (p0, p1, c2) = par::fold_range(
                half,
                1 << 12,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(a0, a1, a2), j| {
                    let b0 = (self.mask[(2 * j) / 64] >> ((2 * j) % 64)) & 1;
                    let b1 = (self.mask[(2 * j + 1) / 64] >> ((2 * j + 1) % 64)) & 1;
                    let w0 = self.w[2 * j];
                    let w1 = self.w[2 * j + 1];
                    (
                        bitz_gkr::ct_xor_if(b0, a0, w0),
                        bitz_gkr::ct_xor_if(b1, a1, w1),
                        bitz_gkr::ct_xor_if(b0 ^ b1, a2, w0 ^ w1),
                    )
                },
                |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
            );
            let c1 = p0 ^ p1 ^ c2;
            let p2 = p0 ^ (x2 * (c1 ^ (x2 * c2)));
            [p0, p1, p2]
        } else if self.round < self.mvars {
            degree2_pair_evals(&self.w, &self.t)
        } else {
            let w0 = self.w[0];
            let (t0, t1) = (self.t[0], self.t[1]);
            let p0 = w0 * t0;
            let p2 = (w0 * (BinExt::ONE ^ x2)) * (t0 ^ (x2 * (t0 ^ t1)));
            [p0, BinExt::ZERO, p2]
        }
    }

    fn bind(&mut self, r: BinExt) {
        if self.round == 0 {
            let half = self.w.len() / 2;
            let one_plus_r = BinExt::ONE ^ r;
            self.t = par::map_range(half, 1 << 12, |j| {
                let b0 = (self.mask[(2 * j) / 64] >> ((2 * j) % 64)) & 1;
                let b1 = (self.mask[(2 * j + 1) / 64] >> ((2 * j + 1) % 64)) & 1;
                bitz_gkr::ct_xor_if(b1, bitz_gkr::ct_xor_if(b0, BinExt::ZERO, one_plus_r), r)
            });
            bitz_gkr::fold_in_place_ct(&mut self.w, r);
            self.r_m.push(r);
            self.round = 1;
        } else if self.round < self.mvars {
            bitz_gkr::fold_in_place_ct(&mut self.w, r);
            bitz_gkr::fold_in_place_ct(&mut self.t, r);
            self.r_m.push(r);
            self.round += 1;
            if self.round == self.mvars {
                let n_slices = 1usize << (self.mask_pad + 1);
                let slice_words = 1usize << (self.mvars - 6);
                let eq_rm = eq_table(&self.r_m);
                let mut ts = vec![BinExt::ZERO; n_slices];
                ts[0] = self.t[0];
                for (s, slot) in ts.iter_mut().enumerate().skip(1) {
                    let s_words = &self.mask[s * slice_words..(s + 1) * slice_words];
                    *slot = par::fold_range(
                        slice_words,
                        64,
                        || BinExt::ZERO,
                        |mut acc, wi| {
                            let word = s_words[wi];
                            let eq_slice = &eq_rm[64 * wi..64 * (wi + 1)];
                            for bit in 0..64 {
                                acc = bitz_gkr::ct_xor_if(word >> bit, acc, eq_slice[bit]);
                            }
                            acc
                        },
                        |a, b| a ^ b,
                    );
                }
                self.t = ts;
            }
        } else {
            self.w[0] *= BinExt::ONE ^ r;
            bitz_gkr::fold_in_place_ct(&mut self.t, r);
            self.round += 1;
        }
    }
}

/// Factored zero-allocation-padding oracle for the leaf sumcheck: sparse [`DataPair`],
/// bit-packed [`MaskPair`], and the two `O(1)` [`LdePair`] terms.
struct LeafOracle<'a> {
    data: DataPair<'a>,
    mask: MaskPair<'a>,
    ldes: [LdePair; 2],
}

impl RoundOracle for LeafOracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 2);
        let d = self.data.round_evals();
        let m = self.mask.round_evals();
        let mut full = vec![d[0] ^ m[0], d[1] ^ m[1], d[2] ^ m[2]];
        for lde in &self.ldes {
            for (f, v) in full.iter_mut().zip(lde.round_evals(degree)) {
                *f ^= v;
            }
        }
        full
    }

    fn bind(&mut self, r: BinExt) {
        self.data.bind(r);
        self.mask.bind(r);
        for lde in &mut self.ldes {
            lde.bind(r);
        }
    }
}

/// Prover inputs that are not public.
pub struct LeafWitness<'a> {
    /// Blinded data table, `shape.data_vars()` variables.
    pub data: &'a [u64],
    /// Blinded mask table, `shape.mask_vars()` variables.
    pub mask: &'a [u64],
    /// Last layer masks `[a, b, c]` of the hat and correction GKRs.
    pub r_a: [BinExt; 3],
    pub r_c: [BinExt; 3],
    pub sumcheck_mask: &'a Char2Mask,
}

/// Build the sparse factored leaf oracle without materializing any `2^(n + 1)` tables.
#[allow(clippy::too_many_arguments)]
fn oracle_of<'a>(
    params: &BitzParams,
    public: &Public,
    g_m: &[BinExt],
    sigma_gp: &[BinExt],
    shape: &LeafShape,
    hat: &ZkLeafClaim,
    corr: &ZkLeafClaim,
    alpha: BinExt,
    w: &'a LeafWitness<'a>,
) -> LeafOracle<'a> {
    let hp = split_hat_point(params, &hat.point);
    let cp = split_corr_point(params, &corr.point);
    let rho_c = hp.c;

    let h = data_weight(public, &hp);
    let eq_j = eq_table(hp.j);
    let data = DataPair::new(w.data, shape, rho_c, h, eq_j);

    let (fa, fb, fc) = blind_factors(params, public, &hp);
    let mask = MaskPair::new(params, shape, g_m, sigma_gp, &cp, rho_c, alpha, &fa, &fb, &fc, w.mask);

    let ra = LdePair::new(hp.i, hat.kappa, w.r_a);
    let rc = LdePair::new(cp.t, alpha * corr.kappa, w.r_c);
    LeafOracle { data, mask, ldes: [ra, rc] }
}

/// Split the sumcheck point into the table claim points.
fn points(params: &BitzParams, shape: &LeafShape, hat: &ZkLeafClaim, r: &[BinExt]) -> (Vec<BinExt>, Vec<BinExt>) {
    let hp = split_hat_point(params, &hat.point);
    let (x, rb) = (&r[..shape.n], r[shape.n]);
    let z_d: Vec<BinExt> = x[..shape.l1]
        .iter()
        .chain(hp.j)
        .chain(&x[shape.l1..shape.l1 + shape.data_pad])
        .copied()
        .chain(std::iter::once(rb))
        .collect();
    (z_d, r.to_vec())
}

fn coincident(params: &BitzParams, hat: &ZkLeafClaim, corr: &ZkLeafClaim, r: &[BinExt]) -> bool {
    let (hp, cp) = (split_hat_point(params, &hat.point), split_corr_point(params, &corr.point));
    let rb = r[r.len() - 1];
    r[1] == hp.i[1] || r[1] == cp.t[1] || rb == BinExt::ZERO || rb == BinExt::ONE
}

/// Prove the leaf claims of the two zero-knowledge GKRs reusing precomputed `(g_m, sigma_gp)`.
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_leaf_with_roots(
    params: &BitzParams,
    public: &Public,
    g_m: &[BinExt],
    sigma_gp: &[BinExt],
    hat: &ZkLeafClaim,
    corr: &ZkLeafClaim,
    w: &LeafWitness,
    t: &mut BinTranscript,
) -> Result<(ZkLeafProof, LeafClaims), ZkLeafError> {
    let shape = LeafShape::new(params)?;
    if !shape_ok(params, &shape, hat, corr)
        || w.data.len() * 64 != 1 << shape.data_vars()
        || w.mask.len() * 64 != 1 << shape.mask_vars()
    {
        return Err(ZkLeafError::Shape);
    }
    absorb_claims(&shape, hat, corr, t);
    let alpha = t.challenge_ext();
    let claim = claim_of(alpha, hat, corr);
    let mut oracle = oracle_of(params, public, g_m, sigma_gp, &shape, hat, corr, alpha, w);
    let (sumcheck, r) = zk_sumcheck::prove(claim, &mut oracle, &shape.degrees(), w.sumcheck_mask, b"bitz-zk-leaf/round", t);
    if coincident(params, hat, corr, &r) {
        return Err(ZkLeafError::Coincident);
    }
    let (z_d, z_m) = points(params, &shape, hat, &r);
    let v_d = oracle.data.t[0];
    let v_m = oracle.mask.t[0];
    debug_assert_eq!(v_d, mle_eval_bits(w.data, &z_d));
    debug_assert_eq!(v_m, mle_eval_bits(w.mask, &z_m));
    let (r0, r1) = (r[0], r[1]);
    let values = [v_d, v_m, lde_mask_eval(w.r_a, r0, r1), lde_mask_eval(w.r_c, r0, r1)];
    t.absorb_ext(b"bitz-zk-leaf/values", &values);
    let mask_queries = MaskQueries { point: r.clone(), evals: sumcheck.mask_evals.clone() };
    let (hp, cp) = (split_hat_point(params, &hat.point), split_corr_point(params, &corr.point));
    let r_weights = (hat.kappa * eq_eval(&hp.i[..2], &r[..2]), alpha * corr.kappa * eq_eval(&cp.t[..2], &r[..2]));
    let claims =
        LeafClaims { data: (z_d, v_d), mask: (z_m, v_m), r01: (r0, r1), r_a: values[2], r_c: values[3], mask_queries, r_weights };
    Ok((ZkLeafProof { sumcheck, values }, claims))
}

/// Prove the leaf claims of the two zero-knowledge GKRs. The transcript must already hold both
/// GKR transcripts (and, before them, the commitments to the tables and the mask bank).
#[cfg(test)]
pub(super) fn prove_leaf(
    params: &BitzParams,
    public: &Public,
    hat: &ZkLeafClaim,
    corr: &ZkLeafClaim,
    w: &LeafWitness,
    t: &mut BinTranscript,
) -> Result<(ZkLeafProof, LeafClaims), ZkLeafError> {
    let g_m = sparse_gkr::corr_base_roots(public);
    let sigma_gp = sigma_powers(g_pow_u64(P), 1 << T_VARS);
    prove_leaf_with_roots(params, public, &g_m, &sigma_gp, hat, corr, w, t)
}

/// The honest leaf sumcheck's round polynomials (all node evaluations) at the fixed coins
/// `alpha` and `r`, for simulator tests.
#[cfg(test)]
pub(super) fn honest_rounds(
    params: &BitzParams,
    public: &Public,
    hat: &ZkLeafClaim,
    corr: &ZkLeafClaim,
    alpha: BinExt,
    w: &LeafWitness,
    r: &[BinExt],
) -> Vec<Vec<BinExt>> {
    let shape = LeafShape::new(params).expect("shape");
    let g_m = sparse_gkr::corr_base_roots(public);
    let sigma_gp = sigma_powers(g_pow_u64(P), 1 << T_VARS);
    let mut oracle = oracle_of(params, public, &g_m, &sigma_gp, &shape, hat, corr, alpha, w);
    shape
        .degrees()
        .iter()
        .zip(r)
        .map(|(&d, &x)| {
            let e = oracle.round_evals(d);
            oracle.bind(x);
            e
        })
        .collect()
}

/// The leaf's `alpha`, as the verifier draws it from `t` (the transcript after both GKRs), for
/// simulator tests.
#[cfg(test)]
pub(super) fn leaf_alpha(params: &BitzParams, hat: &ZkLeafClaim, corr: &ZkLeafClaim, t: &BinTranscript) -> BinExt {
    let mut t = t.clone();
    absorb_claims(&LeafShape::new(params).expect("shape"), hat, corr, &mut t);
    t.challenge_ext()
}

/// Verify [`prove_leaf`]. Returns what the caller must discharge.
#[must_use = "returned table and mask claims must be discharged against the hiding commitments"]
pub(super) fn verify_leaf(
    params: &BitzParams,
    public: &Public,
    hat: &ZkLeafClaim,
    corr: &ZkLeafClaim,
    proof: &ZkLeafProof,
    t: &mut BinTranscript,
) -> Result<LeafClaims, ZkLeafError> {
    let shape = LeafShape::new(params)?;
    if !shape_ok(params, &shape, hat, corr) {
        return Err(ZkLeafError::Shape);
    }
    absorb_claims(&shape, hat, corr, t);
    let alpha = t.challenge_ext();
    let claim = claim_of(alpha, hat, corr);
    let (r, f_final, mask_queries) =
        zk_sumcheck::verify(claim, &proof.sumcheck, &shape.degrees(), b"bitz-zk-leaf/round", t).ok_or(ZkLeafError::Sumcheck)?;
    let claims = check_final(params, public, &shape, hat, corr, alpha, &r, f_final, mask_queries, &proof.values)?;
    t.absorb_ext(b"bitz-zk-leaf/values", &proof.values);
    Ok(claims)
}

/// The verifier's checks after the leaf sumcheck, at its point `r` and reduced value `f_final`:
/// the refusal of coincident coordinates, then the final equation in the four opened values.
#[allow(clippy::too_many_arguments)]
fn check_final(
    params: &BitzParams,
    public: &Public,
    shape: &LeafShape,
    hat: &ZkLeafClaim,
    corr: &ZkLeafClaim,
    alpha: BinExt,
    r: &[BinExt],
    f_final: BinExt,
    mask_queries: MaskQueries,
    values: &[BinExt; 4],
) -> Result<LeafClaims, ZkLeafError> {
    if coincident(params, hat, corr, r) {
        return Err(ZkLeafError::Coincident);
    }
    let (expected, r_weights) = final_value(params, public, shape, hat, corr, alpha, r, values);
    if expected != f_final {
        return Err(ZkLeafError::Final);
    }
    let [v_d, v_m, ra, rc] = *values;
    let (z_d, z_m) = points(params, shape, hat, r);
    Ok(LeafClaims { data: (z_d, v_d), mask: (z_m, v_m), r01: (r[0], r[1]), r_a: ra, r_c: rc, mask_queries, r_weights })
}

/// The reduced value the four opened values imply at `r`, and the public weights of the two `R`
/// values in it.
#[allow(clippy::too_many_arguments)]
fn final_value(
    params: &BitzParams,
    public: &Public,
    shape: &LeafShape,
    hat: &ZkLeafClaim,
    corr: &ZkLeafClaim,
    alpha: BinExt,
    r: &[BinExt],
    values: &[BinExt; 4],
) -> (BinExt, (BinExt, BinExt)) {
    let [v_d, v_m, ra, rc] = *values;
    let hp = split_hat_point(params, &hat.point);
    let cp = split_corr_point(params, &corr.point);
    let (x, rb) = (&r[..shape.n], r[shape.n]);
    let rho_c = hp.c;

    let data = (BinExt::ONE ^ rho_c) * mle_eval(&data_weight(public, &hp), &x[..shape.l1]) * tail(x, shape.l1) * v_d;
    let (fa, fb, fc) = blind_factors(params, public, &hp);
    let m = &x[..shape.mvars];
    let bw = mle_eval(&fa, &m[..T_VARS]) * mle_eval(&fb, &m[T_VARS..T_VARS + K_VARS]) * mle_eval(&fc, &m[T_VARS + K_VARS..]);
    let wb = correction_weight_eval(params, public, &cp, m);
    let mask = ((rho_c * bw) ^ (alpha * wb)) * tail(x, shape.mvars) * v_m;
    let r_weights = (hat.kappa * eq_eval(&hp.i[..2], &x[..2]), alpha * corr.kappa * eq_eval(&cp.t[..2], &x[..2]));
    let lde = ((r_weights.0 * ra) ^ (r_weights.1 * rc)) * tail(x, 2);
    ((BinExt::ONE ^ rb) * (data ^ mask ^ lde), r_weights)
}

#[cfg(test)]
mod tests {
    use super::super::{COORDS, U256, correction_leaves, hat_leaves, mask_words, masked_round_with};
    use super::*;
    use crate::bitz_gkr::{self, ZkGkrMasks};
    use dsig_field::Ext5;

    fn ext(rng: &mut XofRng) -> BinExt {
        BinExt([(); 5].map(|_| dsig_binfield::GF2_64(rng.next_u64())))
    }

    struct Setup {
        params: BitzParams,
        public: Public,
        data: Vec<u64>,
        mask: Vec<u64>,
        hat_masks: ZkGkrMasks,
        corr_masks: ZkGkrMasks,
        leaf_mask: Char2Mask,
        hat_claim: ZkLeafClaim,
        corr_claim: ZkLeafClaim,
        /// Transcript after both GKRs.
        t: BinTranscript,
    }

    /// The masked round, both zero-knowledge GKRs on the real leaves, and the blinded tables.
    fn setup(log_n: usize, seed: u8, flip_data_bit: Option<usize>) -> Setup {
        let params = BitzParams::new(log_n).unwrap();
        let shape = LeafShape::new(&params).unwrap();
        let mut rng = XofRng::from_seed([seed; 32]);
        let words: Vec<u64> = (0..(1usize << log_n) / 64).map(|_| rng.next_u64()).collect();
        let r_p: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
        let public = Public::new(&params, &r_p);
        let masks = (0..COORDS * params.l2()).map(|_| U256::random(&mut rng, params.kb)).collect();
        let eps = core::array::from_fn(|_| U256::random(&mut rng, params.ke));
        let round = masked_round_with(&params, &public, &words, masks, eps);
        let mwords = mask_words(&params, &round.masks, &round.eps);

        let hat_vars = (K_VARS + params.l2_vars, params.l1_vars + 1);
        let corr_vars = (K_VARS, params.mask_vars());
        let hat_masks = ZkGkrMasks::random(hat_vars.0, hat_vars.1, || ext(&mut rng));
        let corr_masks = ZkGkrMasks::random(corr_vars.0, corr_vars.1, || ext(&mut rng));
        let leaf_mask = Char2Mask::random(&shape.degrees(), || ext(&mut rng));

        let mut t = BinTranscript::new(b"leaf-test");
        let (_, _, hat_claim) =
            bitz_gkr::prove_zk(hat_leaves(&params, &public, &words, &mwords), None, hat_vars.0, hat_vars.1, &hat_masks, b"h", &mut t);
        let bases = public.correction_bases(&params);
        let sigma_gp = sigma_powers(g_pow_u64(P), 1 << T_VARS);
        let cleaves = correction_leaves(&params, &bases, &sigma_gp, &mwords);
        let (_, _, corr_claim) = bitz_gkr::prove_zk(cleaves, None, corr_vars.0, corr_vars.1, &corr_masks, b"c", &mut t);

        let mut data_words = words.clone();
        if let Some(i) = flip_data_bit {
            data_words[i / 64] ^= 1 << (i % 64);
        }
        let data = blinded_table(&data_words, log_n, shape.data_pad, &mut rng);
        let mask = blinded_table(&mwords, params.mask_vars(), shape.mask_pad, &mut rng);
        Setup { params, public, data, mask, hat_masks, corr_masks, leaf_mask, hat_claim, corr_claim, t }
    }

    fn witness(s: &Setup) -> LeafWitness<'_> {
        LeafWitness {
            data: &s.data,
            mask: &s.mask,
            r_a: *s.hat_masks.lde.last().unwrap(),
            r_c: *s.corr_masks.lde.last().unwrap(),
            sumcheck_mask: &s.leaf_mask,
        }
    }

    fn run(s: &Setup, tamper: impl FnOnce(&mut ZkLeafProof)) -> Result<(LeafClaims, LeafClaims), ZkLeafError> {
        let mut tp = s.t.clone();
        let (mut proof, claims) = prove_leaf(&s.params, &s.public, &s.hat_claim, &s.corr_claim, &witness(s), &mut tp)?;
        tamper(&mut proof);
        let mut tv = s.t.clone();
        let vclaims = verify_leaf(&s.params, &s.public, &s.hat_claim, &s.corr_claim, &proof, &mut tv)?;
        Ok((claims, vclaims))
    }

    #[test]
    fn leaf_roundtrip_and_claims() {
        for log_n in [13, 14] {
            let s = setup(log_n, 3, None);
            let shape = LeafShape::new(&s.params).unwrap();
            let (p, v) = run(&s, |_| ()).unwrap();
            assert_eq!(p, v);
            assert_eq!(v.data.0.len(), shape.data_vars());
            assert_eq!(v.mask.0.len(), shape.mask_vars());
            assert!(shape.data_vars() >= MIN_TABLE_VARS && shape.mask_vars() >= MIN_TABLE_VARS);
            assert_eq!(dsig_binfield::poly::mle_eval_bits(&s.data, &v.data.0), v.data.1);
            assert_eq!(dsig_binfield::poly::mle_eval_bits(&s.mask, &v.mask.0), v.mask.1);
            let (r0, r1) = v.r01;
            assert_eq!(lde_mask_eval(*s.hat_masks.lde.last().unwrap(), r0, r1), v.r_a);
            assert_eq!(lde_mask_eval(*s.corr_masks.lde.last().unwrap(), r0, r1), v.r_c);
        }
    }

    /// The blinding half and the padding region are read by no relation: any contents pass.
    #[test]
    fn blinding_and_padding_contents_are_free() {
        let mut s = setup(13, 5, None);
        let shape = LeafShape::new(&s.params).unwrap();
        let real = 1usize << (shape.log_n - 6);
        let half = s.data.len() / 2;
        for w in &mut s.data[real..half] {
            *w = !*w;
        }
        for w in &mut s.data[half..] {
            *w = w.rotate_left(7) ^ 0x9e37_79b9_7f4a_7c15;
        }
        let mhalf = s.mask.len() / 2;
        let mreal = 1usize << (s.params.mask_vars() - 6);
        assert!(mreal < mhalf, "the mask table has a padding region at log_n 13");
        for w in &mut s.mask[mreal..] {
            *w = !*w;
        }
        let (p, v) = run(&s, |_| ()).unwrap();
        assert_eq!(p, v);
    }

    #[test]
    fn regression_one_flipped_data_bit_fails_the_leaf() {
        let s = setup(13, 7, Some(1234));
        assert_eq!(run(&s, |_| ()).unwrap_err(), ZkLeafError::Final);
    }

    #[test]
    fn regression_tampered_leaf_proofs_are_rejected() {
        let s = setup(13, 9, None);
        for k in 0..4 {
            let e = run(&s, |p| p.values[k] ^= BinExt::ONE).unwrap_err();
            assert_eq!(e, ZkLeafError::Final, "value {k}");
        }
        let e = run(&s, |p| p.sumcheck.rounds[2][0] ^= BinExt::ONE).unwrap_err();
        assert!(matches!(e, ZkLeafError::Sumcheck | ZkLeafError::Final), "{e:?}");
        let e = run(&s, |p| p.sumcheck.mask_sum ^= BinExt::ONE).unwrap_err();
        assert!(matches!(e, ZkLeafError::Sumcheck | ZkLeafError::Final), "{e:?}");
    }

    /// The verifier's checks after the leaf sumcheck (`check_final`, the code `verify_leaf` runs
    /// on the sumcheck's point and reduced value), at an honest run's point with `r_b` replaced.
    /// At `r_b = 1` the final equation reads `0 = f_final` for any four values (`final_value` is
    /// 0), so the opened values would be unconstrained; at `r_b = 0` the tables are opened without
    /// their blinding halves. Both are refused with `Coincident`. The prover refuses through the
    /// same predicate (`coincident`, called by `prove_leaf`). Control: the honest point passes.
    #[test]
    fn verifier_refuses_r_b_in_0_1_after_the_sumcheck() {
        let s = setup(13, 19, None);
        let shape = LeafShape::new(&s.params).unwrap();
        let (proof, claims) =
            prove_leaf(&s.params, &s.public, &s.hat_claim, &s.corr_claim, &witness(&s), &mut s.t.clone()).unwrap();
        assert!(verify_leaf(&s.params, &s.public, &s.hat_claim, &s.corr_claim, &proof, &mut s.t.clone()).is_ok());
        let mut tv = s.t.clone();
        absorb_claims(&shape, &s.hat_claim, &s.corr_claim, &mut tv);
        let alpha = tv.challenge_ext();
        let at = |r: &[BinExt], values: &[BinExt; 4]| final_value(&s.params, &s.public, &shape, &s.hat_claim, &s.corr_claim, alpha, r, values).0;
        let check = |r: &[BinExt], f: BinExt, values: &[BinExt; 4]| {
            check_final(&s.params, &s.public, &shape, &s.hat_claim, &s.corr_claim, alpha, r, f, claims.mask_queries.clone(), values)
        };
        let r = claims.mask_queries.point.clone();
        assert!(check(&r, at(&r, &proof.values), &proof.values).is_ok());
        let junk = [BinExt::ONE, BinExt::ZERO, BinExt::ONE, BinExt::ONE];
        for (rb, values) in [(BinExt::ONE, &junk), (BinExt::ZERO, &proof.values)] {
            let mut rr = r.clone();
            *rr.last_mut().unwrap() = rb;
            let f = at(&rr, values);
            if rb == BinExt::ONE {
                assert_eq!(f, BinExt::ZERO, "at r_b = 1 the final equation does not read the values");
            }
            assert_eq!(check(&rr, f, values).unwrap_err(), ZkLeafError::Coincident);
        }
    }

    #[test]
    fn coincident_coordinates_are_refused() {
        let s = setup(13, 11, None);
        let hp = split_hat_point(&s.params, &s.hat_claim.point);
        let cp = split_corr_point(&s.params, &s.corr_claim.point);
        let n = LeafShape::new(&s.params).unwrap().n + 1;
        let mut r = vec![BinExt::ONE + BinExt::ONE.mul_gf64(dsig_binfield::GF2_64(2)); n];
        assert!(!coincident(&s.params, &s.hat_claim, &s.corr_claim, &r));
        r[n - 1] = BinExt::ONE;
        assert!(coincident(&s.params, &s.hat_claim, &s.corr_claim, &r));
        r[n - 1] = BinExt::ZERO;
        assert!(coincident(&s.params, &s.hat_claim, &s.corr_claim, &r));
        r[n - 1] = r[0];
        r[1] = hp.i[1];
        assert!(coincident(&s.params, &s.hat_claim, &s.corr_claim, &r));
        r[1] = cp.t[1];
        assert!(coincident(&s.params, &s.hat_claim, &s.corr_claim, &r));
    }

    /// An adaptive prover that picks both GKR leaf values after `alpha`, keeping their batched
    /// combination under that `alpha`, would pass a leaf that did not bind them. Binding them
    /// before `alpha` changes `alpha`, and the proof fails.
    #[test]
    fn regression_leaf_claims_chosen_after_alpha_are_rejected() {
        let s = setup(13, 15, None);
        let shape = LeafShape::new(&s.params).unwrap();
        let mut tp = s.t.clone();
        let (proof, _) = prove_leaf(&s.params, &s.public, &s.hat_claim, &s.corr_claim, &witness(&s), &mut tp).unwrap();
        // The alpha of a verifier that absorbs only the shape.
        let mut t_old = s.t.clone();
        let d = [shape.log_n, shape.l1, shape.mvars, shape.data_pad, shape.mask_pad].map(|x| x as u8);
        t_old.absorb_small(b"bitz-zk-leaf/shape", &d);
        let alpha_old = t_old.challenge_ext();
        let delta = BinExt::ONE + BinExt::ONE.mul_gf64(dsig_binfield::GF2_64(7));
        let mut hat = s.hat_claim.clone();
        let mut corr = s.corr_claim.clone();
        hat.value += delta;
        corr.value += delta * alpha_old.inverse();
        assert_eq!(claim_of(alpha_old, &hat, &corr), claim_of(alpha_old, &s.hat_claim, &s.corr_claim));
        let r = verify_leaf(&s.params, &s.public, &hat, &corr, &proof, &mut s.t.clone());
        assert_eq!(r.unwrap_err(), ZkLeafError::Final);
    }

    #[test]
    fn short_gkr_points_are_refused_by_both_sides() {
        let s = setup(13, 17, None);
        let mut hat = s.hat_claim.clone();
        hat.point.pop();
        let mut tp = s.t.clone();
        let e = prove_leaf(&s.params, &s.public, &hat, &s.corr_claim, &witness(&s), &mut tp).unwrap_err();
        assert_eq!(e, ZkLeafError::Shape);
        let mut tp = s.t.clone();
        let (proof, _) = prove_leaf(&s.params, &s.public, &s.hat_claim, &s.corr_claim, &witness(&s), &mut tp).unwrap();
        let mut corr = s.corr_claim.clone();
        corr.point.pop();
        let e = verify_leaf(&s.params, &s.public, &s.hat_claim, &corr, &proof, &mut s.t.clone()).unwrap_err();
        assert_eq!(e, ZkLeafError::Shape);
    }

    /// Prover and verifier time of the structured leaf sumcheck. Run with
    /// `--ignored --nocapture leaf_cost`.
    #[test]
    #[ignore]
    fn leaf_cost() {
        for log_n in [13, 16, 18] {
            let s = setup(log_n, 13, None);
            let t0 = std::time::Instant::now();
            let mut tp = s.t.clone();
            let (proof, pclaims) = prove_leaf(&s.params, &s.public, &s.hat_claim, &s.corr_claim, &witness(&s), &mut tp).unwrap();
            let p = t0.elapsed();
            let t0 = std::time::Instant::now();
            let mut tv = s.t.clone();
            let vclaims = verify_leaf(&s.params, &s.public, &s.hat_claim, &s.corr_claim, &proof, &mut tv).unwrap();
            assert_eq!(pclaims, vclaims);
            println!(
                "log_n {log_n}: leaf sumcheck {} rounds, {} B, prove {p:?}, verify {:?}",
                LeafShape::new(&s.params).unwrap().n + 1,
                proof.byte_len(),
                t0.elapsed()
            );
        }
    }
}

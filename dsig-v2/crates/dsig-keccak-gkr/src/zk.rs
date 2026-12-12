//! Characteristic-2 Libra-masked HVZK mode for `Keccak-p[1600]` GKR (`Keccak24`, `TurboShake12`).
//!
//! Every sumcheck round polynomial is masked via [`dsig_binfield::zk_sumcheck`] (`Char2Mask`
//! committed in a [`MaskBank`]), and every intermediate evaluation (`top`, `finals`, `below`) is
//! hidden by a vanishing-on-hypercube linear mask `R(u_0) = a + b u_0` (or `R_top(u_0, u_1) = a + b u_0 + c u_1`
//! at the top boundary, since `R_top` is queried both at layer `rounds` and in the caller's final
//! batch opening). All mask checks are emitted as [`SparseQuery`] obligations on the caller's
//! [`MaskBank`] so a single `ZkPcs` opening discharges the entire proof.

use dsig_binfield::poly::{eq_eval, eq_table, fold, mle_eval, mle_eval_bits};
use dsig_binfield::zk_bitpcs::{self, ZkBitCommitment, ZkBitParams, ZkBitProof};
use dsig_binfield::zk_masks::{MaskBank, MaskLayout, SparseQuery, dense_queries, sumcheck_queries};
use dsig_binfield::zk_pcs::{self, ZkCommitment, ZkPcsParams, ZkPcsProof};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::keccak::State;
use dsig_field::keccak::bitsliced::chi_inputs;
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::layers::ChiGate;
use crate::layout::{ROW_VARS, ROWS, STATE_BITS, Trace, Variant, stacked_boundary_words};
use crate::prover::bind_params;
use crate::sumcheck::fold_instances_bitsliced;
use crate::verifier::GkrError;

const MAX_LOG_INSTANCES: u8 = 40;
/// Minimum bit-table variables accepted by `ZkBitParams::qrom_128` (`2^18` bits, `2^12` words).
const MIN_ZK_TABLE_VARS: usize = 18;

/// Characteristic-2 single-variable equality polynomial: `(1 + r)(1 + x) + r x = 1 + r + x`.
#[inline(always)]
fn eq_1(r: BinExt, x: BinExt) -> BinExt {
    BinExt::ONE ^ r ^ x
}

/// Round degrees of a layer's main `chi` sumcheck (`ROW_VARS + log_instances` rounds):
/// degree 3 on all rounds before the last row variable `u_{10}`, degree 5 on the last round
/// where `w'_j(X) = w_j(X) + X(1 + X) D_{l,j}(rho_x0)` carries the vanishing LDE mask.
pub fn zk_main_degrees(log_instances: usize) -> Vec<usize> {
    let n = ROW_VARS + log_instances;
    (0..n).map(|k| if k + 1 == n { 5 } else { 3 }).collect()
}

/// Round degrees of a layer's 11-variable wiring sumcheck: degree 2 on `u_0..u_9`, degree 3 on
/// `u_{10}` where `V'_{l-1}(X) = V_{l-1}(X) + X(1 + X) R_{l-1}(ru_0)`.
pub fn zk_wiring_degrees() -> Vec<usize> {
    (0..ROW_VARS).map(|k| if k + 1 == ROW_VARS { 3 } else { 2 }).collect()
}

/// Fresh masks for one GKR layer.
#[derive(Clone, Debug)]
pub struct ZkKeccakLayerMasks {
    pub main: Char2Mask,
    /// `D_{l,j}(u_0) = a_j + b_j u_0` for `j in 0..3`.
    pub finals: [[BinExt; 2]; 3],
    pub wiring: Char2Mask,
    /// `R_{l-1}(u_0) = a + b u_0` blinding `V_{l-1}` at `(ru, rho_b)`.
    pub below: [BinExt; 2],
}

/// Fresh masks for an entire `Keccak-GKR` proof (`top` + `rounds` layers).
#[derive(Clone, Debug)]
pub struct ZkKeccakMasks {
    /// `R_top(u_0, u_1) = a + b u_0 + c u_1` (3 coefficients for 3-point independence:
    /// hidden at `r0`, queried in layer `rounds` main sumcheck, and queried in final batch).
    pub top: [BinExt; 3],
    pub layers: Vec<ZkKeccakLayerMasks>,
}

impl ZkKeccakMasks {
    pub fn random(variant: Variant, log_instances: usize, mut sample: impl FnMut() -> BinExt) -> Self {
        assert!(!variant.mixed(), "ZK Keccak-GKR supports midpoint-free variants");
        let rounds = variant.gkr_rounds();
        let mdeg = zk_main_degrees(log_instances);
        let wdeg = zk_wiring_degrees();
        let top = [sample(), sample(), sample()];
        let layers = (0..rounds)
            .map(|_| ZkKeccakLayerMasks {
                main: Char2Mask::random(&mdeg, &mut sample),
                finals: [[sample(), sample()], [sample(), sample()], [sample(), sample()]],
                wiring: Char2Mask::random(&wdeg, &mut sample),
                below: [sample(), sample()],
            })
            .collect();
        Self { top, layers }
    }

    pub fn push_into(&self, bank: &mut MaskBank) -> ZkKeccakLayout {
        let top_slot = bank.push(&self.top);
        let layers = self
            .layers
            .iter()
            .map(|l| {
                let main = bank.push_mask(&l.main);
                let flat_finals = [l.finals[0][0], l.finals[0][1], l.finals[1][0], l.finals[1][1], l.finals[2][0], l.finals[2][1]];
                let finals_slot = bank.push(&flat_finals);
                let wiring = bank.push_mask(&l.wiring);
                let below_slot = bank.push(&l.below);
                ZkKeccakLayerLayout { main, finals_slot, wiring, below_slot }
            })
            .collect();
        ZkKeccakLayout { top_slot, layers }
    }
}

/// `MaskBank` slot layout of one GKR layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkKeccakLayerLayout {
    pub main: MaskLayout,
    /// 6 consecutive slots: `[a0, b0, a1, b1, a2, b2]`.
    pub finals_slot: usize,
    pub wiring: MaskLayout,
    /// 2 consecutive slots: `[a, b]`.
    pub below_slot: usize,
}

/// `MaskBank` slot layout of an entire ZK `Keccak-GKR` proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkKeccakLayout {
    /// 3 consecutive slots: `[a, b, c]`.
    pub top_slot: usize,
    pub layers: Vec<ZkKeccakLayerLayout>,
}

/// Deterministic `MaskBank` layout starting at `start`; returns `(layout, next_free_slot)`.
pub fn zk_keccak_layout(start: usize, variant: Variant, log_instances: usize) -> (ZkKeccakLayout, usize) {
    assert!(!variant.mixed(), "ZK Keccak-GKR supports midpoint-free variants");
    let rounds = variant.gkr_rounds();
    let mdeg = zk_main_degrees(log_instances);
    let wdeg = zk_wiring_degrees();
    let top_slot = start;
    let mut next = start + 3;
    let mut layers = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let (main, a1) = MaskLayout::at(next, &mdeg);
        let finals_slot = a1;
        let (wiring, a2) = MaskLayout::at(finals_slot + 6, &wdeg);
        let below_slot = a2;
        next = below_slot + 2;
        layers.push(ZkKeccakLayerLayout { main, finals_slot, wiring, below_slot });
    }
    (ZkKeccakLayout { top_slot, layers }, next)
}

/// One masked GKR layer proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkKeccakLayerProof {
    pub main: ZkSumcheckProof,
    pub finals: [BinExt; 3],
    pub wiring: ZkSumcheckProof,
    pub below: BinExt,
}

impl ZkKeccakLayerProof {
    pub fn byte_len(&self) -> usize {
        self.main.scalar_bytes() + self.wiring.scalar_bytes() + 4 * BIN_EXT_BYTES
    }
}

/// Complete masked `Keccak-GKR` proof (midpoint-free variants).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkKeccakProof {
    pub variant: Variant,
    pub log_instances: u8,
    pub top_masked: BinExt,
    pub layers: Vec<ZkKeccakLayerProof>,
}

impl ZkKeccakProof {
    pub fn byte_len(&self) -> usize {
        2 + BIN_EXT_BYTES + self.layers.iter().map(ZkKeccakLayerProof::byte_len).sum::<usize>()
    }

    /// Encode this masked GKR proof into its fixed-shape canonical byte representation.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        out.push(self.variant.tag());
        out.push(self.log_instances);
        out.extend_from_slice(&self.top_masked.to_bytes());
        let put_sc = |out: &mut Vec<u8>, sc: &ZkSumcheckProof| {
            out.extend_from_slice(&sc.mask_sum.to_bytes());
            for r in &sc.rounds {
                for e in r {
                    out.extend_from_slice(&e.to_bytes());
                }
            }
            for e in &sc.mask_evals {
                out.extend_from_slice(&e.to_bytes());
            }
        };
        for l in &self.layers {
            put_sc(&mut out, &l.main);
            for f in &l.finals {
                out.extend_from_slice(&f.to_bytes());
            }
            put_sc(&mut out, &l.wiring);
            out.extend_from_slice(&l.below.to_bytes());
        }
        debug_assert_eq!(out.len(), self.byte_len());
        out
    }

    /// Decode a canonical [`ZkKeccakProof`], rejecting wrong lengths, mixed variants, or unknown tags.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (&tag, rest) = bytes.split_first()?;
        let (&log_instances, mut rest) = rest.split_first()?;
        let variant = Variant::from_tag(tag)?;
        if variant.mixed() || log_instances > MAX_LOG_INSTANCES {
            return None;
        }
        let log = log_instances as usize;
        let rounds = variant.gkr_rounds();
        let mdeg = zk_main_degrees(log);
        let wdeg = zk_wiring_degrees();
        let sc_elems = |degs: &[usize]| -> usize { 1 + degs.iter().sum::<usize>() + degs.len() };
        let layer_elems = sc_elems(&mdeg) + 3 + sc_elems(&wdeg) + 1;
        let total_elems = 1usize.checked_add(rounds.checked_mul(layer_elems)?)?;
        if rest.len() != total_elems.checked_mul(BIN_EXT_BYTES)? {
            return None;
        }
        let take_ext = |rest: &mut &[u8]| -> Option<BinExt> {
            let (head, tail) = rest.split_at_checked(BIN_EXT_BYTES)?;
            *rest = tail;
            Some(BinExt::from_bytes(head.try_into().unwrap()))
        };
        let take_sc = |rest: &mut &[u8], degs: &[usize]| -> Option<ZkSumcheckProof> {
            let mask_sum = take_ext(rest)?;
            let mut sc_rounds = Vec::with_capacity(degs.len());
            for &d in degs {
                let mut r = Vec::with_capacity(d);
                for _ in 0..d {
                    r.push(take_ext(rest)?);
                }
                sc_rounds.push(r);
            }
            let mut mask_evals = Vec::with_capacity(degs.len());
            for _ in 0..degs.len() {
                mask_evals.push(take_ext(rest)?);
            }
            Some(ZkSumcheckProof { mask_sum, rounds: sc_rounds, mask_evals })
        };
        let top_masked = take_ext(&mut rest)?;
        let mut layers = Vec::with_capacity(rounds);
        for _ in 0..rounds {
            let main = take_sc(&mut rest, &mdeg)?;
            let finals = [take_ext(&mut rest)?, take_ext(&mut rest)?, take_ext(&mut rest)?];
            let wiring = take_sc(&mut rest, &wdeg)?;
            let below = take_ext(&mut rest)?;
            layers.push(ZkKeccakLayerProof { main, finals, wiring, below });
        }
        debug_assert!(rest.is_empty());
        Some(Self { variant, log_instances, top_masked, layers })
    }
}

/// Boundary claims and `MaskBank` obligations returned by [`prove_zk`] and [`verify_zk`].
#[must_use = "boundary claims and mask queries must be discharged against the hiding commitments"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkKeccakObligations {
    /// Evaluation point at the `Output` boundary (`ROW_VARS + log_instances` vars: `rx || rb`).
    pub top_point: Vec<BinExt>,
    /// Masked output value `Output~(top_point) + R_top(top_point[0], top_point[1])`.
    pub top_masked: BinExt,
    /// 3-slot `MaskBank` offset of `R_top(u_0, u_1) = a + b u_0 + c u_1`.
    pub top_slot: usize,
    /// `(rho_x0, rho_x1)` from layer `rounds` main sumcheck (for checking 3-point independence
    /// against the caller's final batch point).
    pub top_main_u01: (BinExt, BinExt),
    /// Evaluation point at the `Input` boundary (`ROW_VARS + log_instances` vars: `rx || rb`).
    pub bottom_point: Vec<BinExt>,
    /// Masked input value `Input~(bottom_point) + bottom_kappa * R_bot(bottom_point[0])`.
    pub bottom_masked: BinExt,
    /// Nonzero vanishing factor `bottom_point[10] * (1 + bottom_point[10])`.
    pub bottom_kappa: BinExt,
    /// 2-slot `MaskBank` offset of `R_bot(u_0) = a + b u_0`.
    pub bottom_slot: usize,
    /// All `MaskBank` linear queries (sumcheck masks + LDE masks) to open with `ZkPcs`.
    pub mask_queries: Vec<SparseQuery>,
}

/// Additive multilinear mask term carried into a sumcheck from the previous boundary/layer.
#[derive(Clone, Copy)]
enum PrevTerm {
    /// `eq(point, x) * (a + b u_0 + c u_1)`, where `u_0` is at round `u0_round` and `u_1` at `u0_round + 1`.
    Top { coeffs: [BinExt; 3], u0_round: usize, target_u0: BinExt, target_u1: BinExt },
    /// `eq(point, x) * kappa * (a + b u_0)`, where `u_0` is at round `u0_round`.
    Linear { coeffs: [BinExt; 2], kappa: BinExt, u0_round: usize, target_u0: BinExt },
}

impl PrevTerm {
    fn round_eval(&self, round: usize, eq_prefix: BinExt, target_k: BinExt, bound_u0: BinExt, bound_u1: BinExt, x: BinExt) -> BinExt {
        let e = eq_prefix * eq_1(target_k, x);
        match *self {
            PrevTerm::Top { coeffs: [a, b, c], u0_round, target_u0, target_u1 } => {
                let r = if round < u0_round {
                    a ^ (b * target_u0) ^ (c * target_u1)
                } else if round == u0_round {
                    a ^ (b * x) ^ (c * target_u1)
                } else if round == u0_round + 1 {
                    a ^ (b * bound_u0) ^ (c * x)
                } else {
                    a ^ (b * bound_u0) ^ (c * bound_u1)
                };
                e * r
            }
            PrevTerm::Linear { coeffs: [a, b], kappa, u0_round, target_u0 } => {
                let r = if round < u0_round {
                    a ^ (b * target_u0)
                } else if round == u0_round {
                    a ^ (b * x)
                } else {
                    a ^ (b * bound_u0)
                };
                e * (kappa * r)
            }
        }
    }
}

/// Evaluate `chi(w0(X), w1(X), w2(X))` at degree-3 nodes from the 3 hypercube sums `(s0, s_at_1, s2)`
/// multiplied by `eq_1(r, X)` and `eq_prefix`.
fn chi_deg3_evals(eq_prefix: BinExt, r: BinExt, s0: BinExt, s_at_1: BinExt, s2: BinExt) -> [BinExt; 4] {
    let s1 = s0 ^ s_at_1 ^ s2;
    core::array::from_fn(|idx| {
        let x = BinExt::domain_node(idx as u64);
        let chi_x = s0 ^ (x * (s1 ^ (x * s2)));
        eq_prefix * eq_1(r, x) * chi_x
    })
}

/// Round oracle for one layer's main `chi` sumcheck (`b_0..b_{m-1}` then `u_0..u_{10}`).
struct MainOracle {
    /// Target point in binding order: `rb || rx`.
    target: Vec<BinExt>,
    m: usize,
    round: usize,
    eq_prefix: BinExt,
    /// `eq_x` over `u_0..u_{10}` (used during `b` rounds, then shrunk during `u` rounds).
    eq_x: Vec<BinExt>,
    /// `eq_b` over remaining `b` variables (shrunk during `b` rounds).
    eq_b: Vec<BinExt>,
    /// Folded `w0, w1, w2`, indexed as `b * u_len + u` (`u_len` = `ROWS` during `b` rounds, then halves).
    w0: Vec<BinExt>,
    w1: Vec<BinExt>,
    w2: Vec<BinExt>,
    u_len: usize,
    b_len: usize,
    prev: PrevTerm,
    finals_mask: [[BinExt; 2]; 3],
    bound_u0: BinExt,
    bound_u1: BinExt,
    /// Populated after binding the final round `u_{10}`: `[w'_0(rho), w'_1(rho), w'_2(rho)]`.
    finals: [BinExt; 3],
}

impl MainOracle {
    fn new(
        trace: &Trace,
        layer: usize,
        rx: &[BinExt],
        rb: &[BinExt],
        prev: PrevTerm,
        finals_mask: [[BinExt; 2]; 3],
    ) -> Self {
        let m = rb.len();
        let count = 1usize << m;
        let mut target = Vec::with_capacity(m + ROW_VARS);
        target.extend_from_slice(rb);
        target.extend_from_slice(rx);
        let eq_x = eq_table(rx);
        let eq_b = eq_table(rb);
        // Materialize `(w0, w1, w2)` from bitsliced blocks for this layer (1 bit -> 0/1 in BinExt).
        let mut w0 = vec![BinExt::ZERO; count * ROWS];
        let mut w1 = vec![BinExt::ZERO; count * ROWS];
        let mut w2 = vec![BinExt::ZERO; count * ROWS];
        for (blk_idx, layers) in trace.blocks.iter().enumerate() {
            let take = (count - blk_idx * 64).min(64);
            let (b0, b1, b2) = chi_inputs(&layers[layer - 1]);
            for j in 0..STATE_BITS {
                let (m0, m1, m2) = (b0[j], b1[j], b2[j]);
                for lane in 0..take {
                    let idx = (blk_idx * 64 + lane) * ROWS + j;
                    if (m0 >> lane) & 1 != 0 {
                        w0[idx] = BinExt::ONE;
                    }
                    if (m1 >> lane) & 1 != 0 {
                        w1[idx] = BinExt::ONE;
                    }
                    if (m2 >> lane) & 1 != 0 {
                        w2[idx] = BinExt::ONE;
                    }
                }
            }
        }
        Self {
            target,
            m,
            round: 0,
            eq_prefix: BinExt::ONE,
            eq_x,
            eq_b,
            w0,
            w1,
            w2,
            u_len: ROWS,
            b_len: count,
            prev,
            finals_mask,
            bound_u0: BinExt::ZERO,
            bound_u1: BinExt::ZERO,
            finals: [BinExt::ZERO; 3],
        }
    }
}

impl RoundOracle for MainOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let k = self.round;
        let r_k = self.target[k];
        if k < self.m {
            debug_assert_eq!(degree, 3);
            let half_b = self.b_len / 2;
            let u_len = self.u_len;
            let active_u = u_len.min(STATE_BITS);
            let (s0, s1, s2) = par::fold_range(
                half_b,
                8,
                || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                |(mut a0, mut a1, mut a2), h| {
                    let eb = self.eq_b[2 * h] ^ self.eq_b[2 * h + 1];
                    let off0 = (2 * h) * u_len;
                    let off1 = (2 * h + 1) * u_len;
                    let (mut l0, mut l1, mut l2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                    for u in 0..active_u {
                        let ex = self.eq_x[u];
                        let (x0, x1, x2) = (self.w0[off0 + u], self.w1[off0 + u], self.w2[off0 + u]);
                        let (y0, y1, y2) = (self.w0[off1 + u], self.w1[off1 + u], self.w2[off1 + u]);
                        l0 ^= ex * ChiGate::eval(x0, x1, x2);
                        l1 ^= ex * ChiGate::eval(y0, y1, y2);
                        l2 ^= ex * ((x1 ^ y1) * (x2 ^ y2));
                    }
                    a0 ^= eb * l0;
                    a1 ^= eb * l1;
                    a2 ^= eb * l2;
                    (a0, a1, a2)
                },
                |p, q| (p.0 ^ q.0, p.1 ^ q.1, p.2 ^ q.2),
            );
            let base = chi_deg3_evals(self.eq_prefix, r_k, s0, s1, s2);
            (0..=3)
                .map(|idx| {
                    let x = BinExt::domain_node(idx as u64);
                    base[idx] ^ self.prev.round_eval(k, self.eq_prefix, r_k, self.bound_u0, self.bound_u1, x)
                })
                .collect()
        } else if k + 1 < self.m + ROW_VARS {
            debug_assert_eq!(degree, 3);
            debug_assert_eq!(self.b_len, 1);
            let half_u = self.u_len / 2;
            let (mut s0, mut s1, mut s2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
            for h in 0..half_u {
                let er = self.eq_x[2 * h] ^ self.eq_x[2 * h + 1];
                let (x0, x1, x2) = (self.w0[2 * h], self.w1[2 * h], self.w2[2 * h]);
                let (y0, y1, y2) = (self.w0[2 * h + 1], self.w1[2 * h + 1], self.w2[2 * h + 1]);
                s0 ^= er * ChiGate::eval(x0, x1, x2);
                s1 ^= er * ChiGate::eval(y0, y1, y2);
                s2 ^= er * ((x1 ^ y1) * (x2 ^ y2));
            }
            let base = chi_deg3_evals(self.eq_prefix, r_k, s0, s1, s2);
            (0..=3)
                .map(|idx| {
                    let x = BinExt::domain_node(idx as u64);
                    base[idx] ^ self.prev.round_eval(k, self.eq_prefix, r_k, self.bound_u0, self.bound_u1, x)
                })
                .collect()
        } else {
            debug_assert_eq!(degree, 5);
            debug_assert_eq!(self.u_len, 2);
            let d: [BinExt; 3] = core::array::from_fn(|j| self.finals_mask[j][0] ^ (self.bound_u0 * self.finals_mask[j][1]));
            let (dw0, dw1, dw2) = (self.w0[0] ^ self.w0[1], self.w1[0] ^ self.w1[1], self.w2[0] ^ self.w2[1]);
            (0..=5)
                .map(|idx| {
                    let x = BinExt::domain_node(idx as u64);
                    let van = x * (x ^ BinExt::ONE);
                    let f0 = self.w0[0] ^ (x * dw0) ^ (van * d[0]);
                    let f1 = self.w1[0] ^ (x * dw1) ^ (van * d[1]);
                    let f2 = self.w2[0] ^ (x * dw2) ^ (van * d[2]);
                    let chi_v = self.eq_prefix * eq_1(r_k, x) * ChiGate::eval(f0, f1, f2);
                    chi_v ^ self.prev.round_eval(k, self.eq_prefix, r_k, self.bound_u0, self.bound_u1, x)
                })
                .collect()
        }
    }

    fn bind(&mut self, r: BinExt) {
        let k = self.round;
        if k == self.m {
            self.bound_u0 = r;
        } else if k == self.m + 1 {
            self.bound_u1 = r;
        }
        if k < self.m {
            let half_b = self.b_len / 2;
            let u_len = self.u_len;
            let mut next_eb = Vec::with_capacity(half_b);
            for h in 0..half_b {
                next_eb.push(self.eq_b[2 * h] ^ self.eq_b[2 * h + 1]);
            }
            self.eq_b = next_eb;
            let fold_b = |src: &[BinExt]| -> Vec<BinExt> {
                let mut dst = vec![BinExt::ZERO; half_b * u_len];
                for h in 0..half_b {
                    let s0 = &src[(2 * h) * u_len..(2 * h + 1) * u_len];
                    let s1 = &src[(2 * h + 1) * u_len..(2 * h + 2) * u_len];
                    let d = &mut dst[h * u_len..(h + 1) * u_len];
                    for u in 0..u_len.min(STATE_BITS) {
                        d[u] = s0[u] ^ (r * (s0[u] ^ s1[u]));
                    }
                }
                dst
            };
            self.w0 = fold_b(&self.w0);
            self.w1 = fold_b(&self.w1);
            self.w2 = fold_b(&self.w2);
            self.b_len = half_b;
        } else if k + 1 < self.m + ROW_VARS {
            let half_u = self.u_len / 2;
            self.eq_x = (0..half_u).map(|h| self.eq_x[2 * h] ^ self.eq_x[2 * h + 1]).collect();
            self.w0 = fold(&self.w0, r);
            self.w1 = fold(&self.w1, r);
            self.w2 = fold(&self.w2, r);
            self.u_len = half_u;
        } else {
            let van = r * (r ^ BinExt::ONE);
            let d: [BinExt; 3] = core::array::from_fn(|j| self.finals_mask[j][0] ^ (self.bound_u0 * self.finals_mask[j][1]));
            self.finals = [
                (self.w0[0] ^ (r * (self.w0[0] ^ self.w0[1]))) ^ (van * d[0]),
                (self.w1[0] ^ (r * (self.w1[0] ^ self.w1[1]))) ^ (van * d[1]),
                (self.w2[0] ^ (r * (self.w2[0] ^ self.w2[1]))) ^ (van * d[2]),
            ];
            self.u_len = 1;
        }
        self.eq_prefix *= eq_1(self.target[k], r);
        self.round += 1;
    }
}

/// Round oracle for one layer's 11-variable wiring sumcheck (`u_0..u_{10}`).
struct WiringOracle {
    k_vec: Vec<BinExt>,
    v_vec: Vec<BinExt>,
    target_w: [BinExt; ROW_VARS],
    prev: PrevTerm,
    below_mask: [BinExt; 2],
    round: usize,
    eq_prefix: BinExt,
    bound_u0: BinExt,
    below_masked: BinExt,
}

impl WiringOracle {
    fn new(
        k_vec: Vec<BinExt>,
        v_vec: Vec<BinExt>,
        rho_u0: BinExt,
        kappa_rho: BinExt,
        d_comb: [BinExt; 2],
        below_mask: [BinExt; 2],
    ) -> Self {
        let mut target_w = [BinExt::ZERO; ROW_VARS];
        target_w[0] = rho_u0;
        let prev = PrevTerm::Linear { coeffs: d_comb, kappa: kappa_rho, u0_round: 0, target_u0: rho_u0 };
        Self {
            k_vec,
            v_vec,
            target_w,
            prev,
            below_mask,
            round: 0,
            eq_prefix: BinExt::ONE,
            bound_u0: BinExt::ZERO,
            below_masked: BinExt::ZERO,
        }
    }
}

impl RoundOracle for WiringOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let k = self.round;
        let r_k = self.target_w[k];
        if k + 1 < ROW_VARS {
            debug_assert_eq!(degree, 2);
            let (mut c0, mut c1_at_1, mut c2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
            for (ks, vs) in self.k_vec.chunks_exact(2).zip(self.v_vec.chunks_exact(2)) {
                c0 ^= ks[0] * vs[0];
                c1_at_1 ^= ks[1] * vs[1];
                c2 ^= (ks[0] ^ ks[1]) * (vs[0] ^ vs[1]);
            }
            let c1 = c0 ^ c1_at_1 ^ c2;
            (0..=2)
                .map(|idx| {
                    let x = BinExt::domain_node(idx as u64);
                    let wv = c0 ^ (x * (c1 ^ (x * c2)));
                    wv ^ self.prev.round_eval(k, self.eq_prefix, r_k, self.bound_u0, BinExt::ZERO, x)
                })
                .collect()
        } else {
            debug_assert_eq!(degree, 3);
            debug_assert_eq!(self.k_vec.len(), 2);
            let r_val = self.below_mask[0] ^ (self.bound_u0 * self.below_mask[1]);
            let (dk, dv) = (self.k_vec[0] ^ self.k_vec[1], self.v_vec[0] ^ self.v_vec[1]);
            (0..=3)
                .map(|idx| {
                    let x = BinExt::domain_node(idx as u64);
                    let van = x * (x ^ BinExt::ONE);
                    let kx = self.k_vec[0] ^ (x * dk);
                    let vx = (self.v_vec[0] ^ (x * dv)) ^ (van * r_val);
                    (kx * vx) ^ self.prev.round_eval(k, self.eq_prefix, r_k, self.bound_u0, BinExt::ZERO, x)
                })
                .collect()
        }
    }

    fn bind(&mut self, r: BinExt) {
        let k = self.round;
        if k == 0 {
            self.bound_u0 = r;
        }
        if k + 1 < ROW_VARS {
            self.k_vec = fold(&self.k_vec, r);
            self.v_vec = fold(&self.v_vec, r);
        } else {
            let van = r * (r ^ BinExt::ONE);
            let r_val = self.below_mask[0] ^ (self.bound_u0 * self.below_mask[1]);
            self.below_masked = (self.v_vec[0] ^ (r * (self.v_vec[0] ^ self.v_vec[1]))) ^ (van * r_val);
        }
        self.eq_prefix *= eq_1(self.target_w[k], r);
        self.round += 1;
    }
}

/// Compute `iota` evaluation at `(rx, rb)` for a midpoint-free variant.
fn iota_eval_direct(variant: Variant, l: usize, rx: &[BinExt], rb: &[BinExt]) -> BinExt {
    let ej_r = eq_table(rx);
    if variant == Variant::Keccak24 {
        let mut v = dsig_field::keccak::RC[l - 1];
        let mut s = BinExt::ZERO;
        while v != 0 {
            s ^= ej_r[v.trailing_zeros() as usize];
            v &= v - 1;
        }
        s
    } else {
        ChiGate::iota_eval(l - 1, false, variant == Variant::TurboShake12, &ej_r, rb)
    }
}

fn prove_zk_trace(
    variant: Variant,
    boundary_statement: &[u8],
    trace: &Trace,
    masks: &ZkKeccakMasks,
    layout: &ZkKeccakLayout,
    transcript: &mut BinTranscript,
) -> Result<(ZkKeccakProof, ZkKeccakObligations), GkrError> {
    let count = trace.total_halves;
    let log_instances = count.trailing_zeros() as usize;
    let rounds = variant.gkr_rounds();
    let n = ROW_VARS + log_instances;
    if masks.layers.len() != rounds || layout.layers.len() != rounds {
        return Err(GkrError::ProofShape);
    }

    bind_params(transcript, variant, log_instances, boundary_statement);
    let r0 = transcript.challenge_exts(n);
    let v_top = mle_eval(&fold_instances_bitsliced(trace, rounds, 0, count, &r0[ROW_VARS..]), &r0[..ROW_VARS]);
    let top_masked = v_top ^ masks.top[0] ^ (r0[0] * masks.top[1]) ^ (r0[1] * masks.top[2]);
    transcript.absorb_ext(b"keccak-zk/top", &[top_masked]);

    let mdeg = zk_main_degrees(log_instances);
    let wdeg = zk_wiring_degrees();
    let mut point = r0.clone();
    let mut claim_masked = top_masked;
    let mut prev_term = PrevTerm::Top {
        coeffs: masks.top,
        u0_round: log_instances,
        target_u0: r0[0],
        target_u1: r0[1],
    };
    let mut prev_slot_is_top = true;
    let mut prev_slot = layout.top_slot;
    let mut prev_kappa = BinExt::ONE;
    let mut top_main_u01 = (BinExt::ZERO, BinExt::ZERO);

    let mut layer_proofs = Vec::with_capacity(rounds);
    let mut mask_queries = Vec::new();

    for (idx, l) in (1..=rounds).rev().enumerate() {
        let (rx, rb) = point.split_at(ROW_VARS);
        let iota = iota_eval_direct(variant, l, rx, rb);
        let chi_claim = claim_masked ^ iota;
        let lm = &masks.layers[idx];
        let ll = &layout.layers[idx];

        let mut moracle = MainOracle::new(trace, l, rx, rb, prev_term, lm.finals);
        let (main_proof, rho_all) = zk_sumcheck::prove(chi_claim, &mut moracle, &mdeg, &lm.main, b"keccak-zk/main", transcript);
        let (rho_b, rho_x) = rho_all.split_at(log_instances);
        let finals = moracle.finals;
        transcript.absorb_ext(b"keccak-zk/finals", &finals);

        mask_queries.extend(sumcheck_queries(
            &ll.main,
            &MaskQueries { point: rho_all.clone(), evals: main_proof.mask_evals.clone() },
        ));
        let mut target_ord = Vec::with_capacity(n);
        target_ord.extend_from_slice(rb);
        target_ord.extend_from_slice(rx);
        let eq_pr = eq_eval(&target_ord, &rho_all);
        if prev_slot_is_top {
            top_main_u01 = (rho_x[0], rho_x[1]);
            let val = eq_pr * (masks.top[0] ^ (rho_x[0] * masks.top[1]) ^ (rho_x[1] * masks.top[2]));
            mask_queries.push(SparseQuery {
                terms: vec![
                    (prev_slot, eq_pr),
                    (prev_slot + 1, eq_pr * rho_x[0]),
                    (prev_slot + 2, eq_pr * rho_x[1]),
                ],
                value: val,
            });
        } else {
            let prev_c = masks.layers[idx - 1].below;
            let w = eq_pr * prev_kappa;
            let val = w * (prev_c[0] ^ (rho_x[0] * prev_c[1]));
            mask_queries.push(SparseQuery {
                terms: vec![(prev_slot, w), (prev_slot + 1, w * rho_x[0])],
                value: val,
            });
        }

        let kappa_rho = rho_x[ROW_VARS - 1] * (rho_x[ROW_VARS - 1] ^ BinExt::ONE);
        if kappa_rho == BinExt::ZERO || (!prev_slot_is_top && rho_x[0] == rx[0]) {
            return Err(GkrError::MainSumcheck { layer: l });
        }

        let gamma = transcript.challenge_ext();
        let g2 = gamma.square();
        let wclaim = finals[0] ^ (gamma * finals[1]) ^ (g2 * finals[2]);
        let d_comb = [
            lm.finals[0][0] ^ (gamma * lm.finals[1][0]) ^ (g2 * lm.finals[2][0]),
            lm.finals[0][1] ^ (gamma * lm.finals[1][1]) ^ (g2 * lm.finals[2][1]),
        ];
        let ej_rho = eq_table(rho_x);
        let k_vec = ChiGate::wiring_vector(&ej_rho, gamma);
        let v_vec = fold_instances_bitsliced(trace, l - 1, 0, count, rho_b);

        let mut woracle = WiringOracle::new(k_vec, v_vec, rho_x[0], kappa_rho, d_comb, lm.below);
        let (wiring_proof, ru) = zk_sumcheck::prove(wclaim, &mut woracle, &wdeg, &lm.wiring, b"keccak-zk/wire", transcript);
        let below = woracle.below_masked;
        transcript.absorb_ext(b"keccak-zk/below", &[below]);

        let kappa_ru = ru[ROW_VARS - 1] * (ru[ROW_VARS - 1] ^ BinExt::ONE);
        if kappa_ru == BinExt::ZERO || ru[0] == rho_x[0] {
            return Err(GkrError::Wiring { layer: l });
        }

        mask_queries.extend(sumcheck_queries(
            &ll.wiring,
            &MaskQueries { point: ru.clone(), evals: wiring_proof.mask_evals.clone() },
        ));
        let mut z_w = [BinExt::ZERO; ROW_VARS];
        z_w[0] = rho_x[0];
        let ww = eq_eval(&z_w, &ru) * kappa_rho;
        let wval = ww * (d_comb[0] ^ (ru[0] * d_comb[1]));
        let fs = ll.finals_slot;
        mask_queries.push(SparseQuery {
            terms: vec![
                (fs, ww),
                (fs + 1, ww * ru[0]),
                (fs + 2, ww * gamma),
                (fs + 3, ww * gamma * ru[0]),
                (fs + 4, ww * g2),
                (fs + 5, ww * g2 * ru[0]),
            ],
            value: wval,
        });

        point = ru.iter().copied().chain(rho_b.iter().copied()).collect();
        claim_masked = below;
        prev_term = PrevTerm::Linear {
            coeffs: lm.below,
            kappa: kappa_ru,
            u0_round: log_instances,
            target_u0: ru[0],
        };
        prev_slot_is_top = false;
        prev_slot = ll.below_slot;
        prev_kappa = kappa_ru;

        layer_proofs.push(ZkKeccakLayerProof { main: main_proof, finals, wiring: wiring_proof, below });
    }

    let proof = ZkKeccakProof { variant, log_instances: log_instances as u8, top_masked, layers: layer_proofs };
    let obligations = ZkKeccakObligations {
        top_point: r0,
        top_masked,
        top_slot: layout.top_slot,
        top_main_u01,
        bottom_point: point,
        bottom_masked: claim_masked,
        bottom_kappa: prev_kappa,
        bottom_slot: prev_slot,
        mask_queries,
    };
    Ok((proof, obligations))
}

/// Prove `Keccak-p` on `inputs` in zero knowledge using fresh `masks` (already committed in the
/// caller's `MaskBank` whose commitment root is bound inside `boundary_statement`).
pub fn prove_zk(
    variant: Variant,
    boundary_statement: &[u8],
    inputs: &[State],
    masks: &ZkKeccakMasks,
    layout: &ZkKeccakLayout,
    transcript: &mut BinTranscript,
) -> Result<(Vec<State>, ZkKeccakProof, ZkKeccakObligations), GkrError> {
    if variant.mixed() {
        return Err(GkrError::ProofShape);
    }
    if !inputs.len().is_power_of_two() {
        return Err(GkrError::InstanceCount);
    }
    let (trace, outputs, _) = Trace::build(variant, inputs);
    let (proof, obligations) = prove_zk_trace(variant, boundary_statement, &trace, masks, layout, transcript)?;
    Ok((outputs, proof, obligations))
}

/// Verify a masked `Keccak-GKR` proof, returning the masked boundary obligations and `MaskBank`
/// queries that the caller MUST discharge against its hiding `ZkBitPcs` and `ZkPcs` commitments.
#[must_use = "returned ZkKeccakObligations must be discharged against the hiding commitments"]
pub fn verify_zk(
    variant: Variant,
    num_instances: usize,
    boundary_statement: &[u8],
    layout: &ZkKeccakLayout,
    proof: &ZkKeccakProof,
    transcript: &mut BinTranscript,
) -> Result<ZkKeccakObligations, GkrError> {
    if variant.mixed() || !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount);
    }
    let log_instances = num_instances.trailing_zeros() as usize;
    let rounds = variant.gkr_rounds();
    let n = ROW_VARS + log_instances;
    if proof.variant != variant
        || proof.log_instances as usize != log_instances
        || proof.layers.len() != rounds
        || layout.layers.len() != rounds
    {
        return Err(GkrError::ProofShape);
    }

    bind_params(transcript, variant, log_instances, boundary_statement);
    let r0 = transcript.challenge_exts(n);
    transcript.absorb_ext(b"keccak-zk/top", &[proof.top_masked]);

    let mdeg = zk_main_degrees(log_instances);
    let wdeg = zk_wiring_degrees();
    let mut point = r0.clone();
    let mut claim_masked = proof.top_masked;
    let mut prev_slot_is_top = true;
    let mut prev_slot = layout.top_slot;
    let mut prev_kappa = BinExt::ONE;
    let mut top_main_u01 = (BinExt::ZERO, BinExt::ZERO);
    let mut mask_queries = Vec::new();

    for ((lp, ll), l) in proof.layers.iter().zip(&layout.layers).zip((1..=rounds).rev()) {
        let (rx, rb) = point.split_at(ROW_VARS);
        let iota = iota_eval_direct(variant, l, rx, rb);
        let chi_claim = claim_masked ^ iota;

        let (rho_all, f_main, mq_main) = zk_sumcheck::verify(chi_claim, &lp.main, &mdeg, b"keccak-zk/main", transcript)
            .ok_or(GkrError::MainSumcheck { layer: l })?;
        let (rho_b, rho_x) = rho_all.split_at(log_instances);
        transcript.absorb_ext(b"keccak-zk/finals", &lp.finals);

        mask_queries.extend(sumcheck_queries(&ll.main, &mq_main));

        let mut target_ord = Vec::with_capacity(n);
        target_ord.extend_from_slice(rb);
        target_ord.extend_from_slice(rx);
        let eq_pr = eq_eval(&target_ord, &rho_all);
        let chi_val = ChiGate::eval(lp.finals[0], lp.finals[1], lp.finals[2]);
        let residual = f_main ^ (eq_pr * chi_val);

        if prev_slot_is_top {
            top_main_u01 = (rho_x[0], rho_x[1]);
            mask_queries.push(SparseQuery {
                terms: vec![
                    (prev_slot, eq_pr),
                    (prev_slot + 1, eq_pr * rho_x[0]),
                    (prev_slot + 2, eq_pr * rho_x[1]),
                ],
                value: residual,
            });
        } else {
            if rho_x[0] == rx[0] {
                return Err(GkrError::MainSumcheck { layer: l });
            }
            let w = eq_pr * prev_kappa;
            mask_queries.push(SparseQuery {
                terms: vec![(prev_slot, w), (prev_slot + 1, w * rho_x[0])],
                value: residual,
            });
        }

        let kappa_rho = rho_x[ROW_VARS - 1] * (rho_x[ROW_VARS - 1] ^ BinExt::ONE);
        if kappa_rho == BinExt::ZERO {
            return Err(GkrError::MainSumcheck { layer: l });
        }

        let gamma = transcript.challenge_ext();
        let g2 = gamma.square();
        let wclaim = lp.finals[0] ^ (gamma * lp.finals[1]) ^ (g2 * lp.finals[2]);
        let (ru, f_wire, mq_wire) = zk_sumcheck::verify(wclaim, &lp.wiring, &wdeg, b"keccak-zk/wire", transcript)
            .ok_or(GkrError::Wiring { layer: l })?;
        transcript.absorb_ext(b"keccak-zk/below", &[lp.below]);

        let kappa_ru = ru[ROW_VARS - 1] * (ru[ROW_VARS - 1] ^ BinExt::ONE);
        if kappa_ru == BinExt::ZERO || ru[0] == rho_x[0] {
            return Err(GkrError::Wiring { layer: l });
        }

        mask_queries.extend(sumcheck_queries(&ll.wiring, &mq_wire));

        let ej_rho = eq_table(rho_x);
        let eu = eq_table(&ru);
        let k_eval = ChiGate::wiring_eval(&ej_rho, &eu, gamma);
        let wres = f_wire ^ (k_eval * lp.below);

        let mut z_w = [BinExt::ZERO; ROW_VARS];
        z_w[0] = rho_x[0];
        let ww = eq_eval(&z_w, &ru) * kappa_rho;
        let fs = ll.finals_slot;
        mask_queries.push(SparseQuery {
            terms: vec![
                (fs, ww),
                (fs + 1, ww * ru[0]),
                (fs + 2, ww * gamma),
                (fs + 3, ww * gamma * ru[0]),
                (fs + 4, ww * g2),
                (fs + 5, ww * g2 * ru[0]),
            ],
            value: wres,
        });

        point = ru.into_iter().chain(rho_b.iter().copied()).collect();
        claim_masked = lp.below;
        prev_slot_is_top = false;
        prev_slot = ll.below_slot;
        prev_kappa = kappa_ru;
    }

    Ok(ZkKeccakObligations {
        top_point: r0,
        top_masked: proof.top_masked,
        top_slot: layout.top_slot,
        top_main_u01,
        bottom_point: point,
        bottom_masked: claim_masked,
        bottom_kappa: prev_kappa,
        bottom_slot: prev_slot,
        mask_queries,
    })
}

// ------------------------------------------------------------------------------------------------
// Self-contained committed hiding Keccak-GKR (`ZkBitPcs` + shared `MaskBank` `ZkPcs`)
// ------------------------------------------------------------------------------------------------

/// Extra claim on the committed `Input || Output` data half (`ROW_VARS + log_b + 1` variables,
/// with the last coordinate `0 = Input, 1 = Output`), batched into the single hiding `ZkBitPcs`
/// and `MaskBank` `ZkPcs` openings alongside the GKR boundary claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkExtraClaim {
    /// Point in the data half (`ROW_VARS + log_b + 1` coordinates: `rx || rb || side`).
    pub point: Vec<BinExt>,
    /// Masked evaluation `Data~(point) + kappa * R(point[0])` (or plain if `mask_slot` is `None`).
    pub masked_value: BinExt,
    /// Nonzero vanishing factor multiplying `R(u_0)` whenever `mask_slot` is `Some`.
    pub kappa: BinExt,
    /// Optional 2-slot `MaskBank` offset of `R(u_0) = a + b u_0`.
    pub mask_slot: Option<usize>,
}

/// Complete self-contained hiding `Keccak-GKR` batch proof over a hiding `ZkBitPcs` commitment to
/// `Input || Output || random_blinding_half` and one hiding `MaskBank` `ZkPcs` commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBatchCommitProof {
    pub table_commitment: ZkBitCommitment,
    pub mask_commitment: ZkCommitment,
    pub gkr: ZkKeccakProof,
    pub batch: ZkSumcheckProof,
    pub mu: BinExt,
    pub bit_opening: ZkBitProof,
    pub mask_opening: ZkPcsProof,
}

impl ZkBatchCommitProof {
    pub fn byte_len(&self) -> usize {
        2 * BIN_DIGEST_BYTES
            + self.gkr.byte_len()
            + self.batch.byte_len()
            + BIN_EXT_BYTES
            + self.bit_opening.byte_len()
            + self.mask_opening.byte_len()
    }
}

/// Bit-table variables for a hiding committed `Keccak-GKR` batch of `2^log_b` permutations
/// (`Input || Output` in the data half, padded to at least `2^17` data bits + `2^17` blinding bits
/// so `table_vars >= 18` meets `ZkBitParams::qrom_128`).
pub fn zk_table_vars(log_b: usize) -> usize {
    let raw_data_vars = ROW_VARS + log_b + 1;
    (raw_data_vars + 1).max(MIN_ZK_TABLE_VARS)
}

/// Smallest `ZkPcsParams::qrom_128`-admissible variable count fitting `slots` `MaskBank` entries.
pub fn zk_bank_vars(slots: usize) -> usize {
    let mut v = slots.max(1).next_power_of_two().trailing_zeros() as usize;
    while ZkPcsParams::qrom_128(v).is_err() {
        v += 1;
    }
    v
}

fn rand_ext_xof(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

/// 3-point affine independence check for `R_top(u_0, u_1) = a + b u_0 + c u_1`.
fn three_point_independent(p0: (BinExt, BinExt), p1: (BinExt, BinExt), p2: (BinExt, BinExt)) -> bool {
    let det = ((p0.0 ^ p1.0) * (p0.1 ^ p2.1)) ^ ((p0.1 ^ p1.1) * (p0.0 ^ p2.0));
    det != BinExt::ZERO
}

fn lift_data_point(raw_pt: &[BinExt], table_vars: usize) -> Vec<BinExt> {
    let mut out = Vec::with_capacity(table_vars);
    out.extend_from_slice(raw_pt);
    out.resize(table_vars, BinExt::ZERO);
    out
}

enum BatchM<'a> {
    Bits(&'a [u64]),
    Folded(Vec<BinExt>),
}

struct MaskedBatchTerm {
    weight: BinExt,
    point: Vec<BinExt>,
    prev: PrevTerm,
    eq_prefix: BinExt,
}

/// Sparsified degree-2 sumcheck oracle for `M(x) * W(x) + P_masks(x)` over `table_vars` variables,
/// where `W(x)` is supported strictly on `x < 2^raw_data_vars` and `M(x)` is zero on the data
/// padding `2^raw_data_vars <= x < 2^(table_vars - 1)` and uniform random on `b_blind = 1`.
struct ZkBatchOracle<'a> {
    raw_data_vars: usize,
    table_vars: usize,
    blind_words: &'a [u64],
    m: BatchM<'a>,
    w: Vec<BinExt>,
    m_blind: Option<BinExt>,
    round: usize,
    bound_x0: BinExt,
    bound_x1: BinExt,
    rho: Vec<BinExt>,
    masks: Vec<MaskedBatchTerm>,
    mu: BinExt,
}

impl<'a> ZkBatchOracle<'a> {
    fn new(
        raw_data_vars: usize,
        table_vars: usize,
        stacked_words: &'a [u64],
        blind_words: &'a [u64],
        raw_points: &[(&[BinExt], BinExt)],
        masks: Vec<MaskedBatchTerm>,
    ) -> Self {
        let mut w = vec![BinExt::ZERO; 1usize << raw_data_vars];
        for &(pt, weight) in raw_points {
            for (slot, e) in w.iter_mut().zip(eq_table(pt)) {
                *slot ^= weight * e;
            }
        }
        Self {
            raw_data_vars,
            table_vars,
            blind_words,
            m: BatchM::Bits(stacked_words),
            w,
            m_blind: None,
            round: 0,
            bound_x0: BinExt::ZERO,
            bound_x1: BinExt::ZERO,
            rho: Vec::with_capacity(table_vars),
            masks,
            mu: BinExt::ZERO,
        }
    }

    fn mask_evals(&self, x_nodes: [BinExt; 3]) -> [BinExt; 3] {
        let k = self.round;
        let mut out = [BinExt::ZERO; 3];
        for term in &self.masks {
            let tk = term.point[k];
            for (o, &x) in out.iter_mut().zip(&x_nodes) {
                *o ^= term.weight * term.prev.round_eval(k, term.eq_prefix, tk, self.bound_x0, self.bound_x1, x);
            }
        }
        out
    }
}

impl RoundOracle for ZkBatchOracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 2);
        let x2 = BinExt::domain_node(2);
        let one_plus_x2 = BinExt::ONE ^ x2;
        let (e0, e1, e2) = if self.round < self.raw_data_vars {
            let half = self.w.len() / 2;
            match &self.m {
                BatchM::Bits(words) => par::fold_range(
                    half,
                    1 << 12,
                    || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                    |(mut a0, mut a1, mut a2), j| {
                        let b0 = (words[j / 32] >> (2 * (j % 32))) & 1 == 1;
                        let b1 = (words[j / 32] >> (2 * (j % 32) + 1)) & 1 == 1;
                        let (w0, w1) = (self.w[2 * j], self.w[2 * j + 1]);
                        if b0 {
                            a0 ^= w0;
                        }
                        if b1 {
                            a1 ^= w1;
                        }
                        let m2 = match (b0, b1) {
                            (false, false) => BinExt::ZERO,
                            (true, false) => one_plus_x2,
                            (false, true) => x2,
                            (true, true) => BinExt::ONE,
                        };
                        if m2 != BinExt::ZERO {
                            a2 ^= m2 * (w0 ^ (x2 * (w1 ^ w0)));
                        }
                        (a0, a1, a2)
                    },
                    |p, q| (p.0 ^ q.0, p.1 ^ q.1, p.2 ^ q.2),
                ),
                BatchM::Folded(m) => par::fold_range(
                    half,
                    1 << 12,
                    || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                    |(mut a0, mut a1, mut a2), j| {
                        let (m0, m1, w0, w1) = (m[2 * j], m[2 * j + 1], self.w[2 * j], self.w[2 * j + 1]);
                        a0 ^= m0 * w0;
                        a1 ^= m1 * w1;
                        a2 ^= (m0 ^ (x2 * (m1 ^ m0))) * (w0 ^ (x2 * (w1 ^ w0)));
                        (a0, a1, a2)
                    },
                    |p, q| (p.0 ^ q.0, p.1 ^ q.1, p.2 ^ q.2),
                ),
            }
        } else {
            let BatchM::Folded(m) = &self.m else { unreachable!("folded before padding/blinding rounds") };
            let (m_cur, w_cur) = (m[0], self.w[0]);
            if self.round + 1 < self.table_vars {
                let m2 = m_cur * one_plus_x2;
                let w2 = w_cur * one_plus_x2;
                (m_cur * w_cur, BinExt::ZERO, m2 * w2)
            } else {
                let mb = *self.m_blind.get_or_insert_with(|| mle_eval_bits(self.blind_words, &self.rho));
                let m2 = m_cur ^ (x2 * (m_cur ^ mb));
                let w2 = w_cur * one_plus_x2;
                (m_cur * w_cur, BinExt::ZERO, m2 * w2)
            }
        };
        let m_add = self.mask_evals([BinExt::ZERO, BinExt::ONE, x2]);
        vec![e0 ^ m_add[0], e1 ^ m_add[1], e2 ^ m_add[2]]
    }

    fn bind(&mut self, r: BinExt) {
        let k = self.round;
        if k == 0 {
            self.bound_x0 = r;
        } else if k == 1 {
            self.bound_x1 = r;
        }
        if k < self.raw_data_vars {
            let half = self.w.len() / 2;
            match &mut self.m {
                BatchM::Bits(words) => {
                    let one_plus_r = BinExt::ONE ^ r;
                    let next = par::map_range(half, 1 << 12, |j| {
                        let b0 = (words[j / 32] >> (2 * (j % 32))) & 1 == 1;
                        let b1 = (words[j / 32] >> (2 * (j % 32) + 1)) & 1 == 1;
                        match (b0, b1) {
                            (false, false) => BinExt::ZERO,
                            (true, false) => one_plus_r,
                            (false, true) => r,
                            (true, true) => BinExt::ONE,
                        }
                    });
                    self.m = BatchM::Folded(next);
                }
                BatchM::Folded(m) => {
                    *m = fold(m, r);
                }
            }
            self.w = fold(&self.w, r);
        } else {
            let BatchM::Folded(m) = &mut self.m else { unreachable!() };
            let one_plus_r = BinExt::ONE ^ r;
            if k + 1 < self.table_vars {
                m[0] *= one_plus_r;
                self.w[0] *= one_plus_r;
            } else {
                let mb = self.m_blind.expect("m_blind evaluated before final bind");
                self.mu = m[0] ^ (r * (m[0] ^ mb));
                self.w[0] *= one_plus_r;
            }
        }
        for term in &mut self.masks {
            term.eq_prefix *= eq_1(term.point[k], r);
        }
        self.rho.push(r);
        self.round += 1;
    }
}

fn bind_zk_batch_header(
    t: &mut BinTranscript,
    variant: Variant,
    log_b: usize,
    table_vars: usize,
    bank_vars: usize,
    table_comm: &ZkBitCommitment,
    mask_comm: &ZkCommitment,
) -> Vec<u8> {
    t.absorb_small(b"keccak-zk-batch/params", &[variant.tag(), log_b as u8, table_vars as u8, bank_vars as u8]);
    t.absorb_digest(b"keccak-zk-batch/table", &table_comm.0.root);
    t.absorb_digest(b"keccak-zk-batch/masks", &mask_comm.root);
    let mut stmt = Vec::with_capacity(2 * BIN_DIGEST_BYTES);
    stmt.extend_from_slice(&table_comm.0.root);
    stmt.extend_from_slice(&mask_comm.root);
    stmt
}

/// Commit `inputs || outputs || random_blinding_half` into a hiding `ZkBitPcs` commitment and all
/// Libra/LDE masks into a single hiding `ZkPcs` `MaskBank`, prove the batched `Keccak-GKR` in zero
/// knowledge, and discharge both boundary claims in one hiding opening.
pub fn prove_zk_committed(
    variant: Variant,
    inputs: &[State],
    rng: &mut XofRng,
    transcript: &mut BinTranscript,
) -> Result<(Vec<State>, ZkBatchCommitProof), GkrError> {
    prove_zk_committed_with(
        variant,
        inputs,
        rng,
        transcript,
        |_, _| (),
        |_, _, _, _| Ok((Vec::new(), Vec::new(), ())),
    )
    .map(|(outputs, proof, ())| (outputs, proof))
}

/// [`prove_zk_committed`] with additional caller-supplied zero-knowledge protocols (e.g. hiding
/// sponge wiring) sharing the exact same `ZkBitPcs` table commitment and `MaskBank` commitment.
///
/// * `alloc_extra_masks(&mut bank, rng)` pushes any caller masks into `bank` before `mask_comm` is
///   committed.
/// * `extra(&masks, stacked, outputs, transcript)` runs immediately after `prove_zk` and returns
///   extra masked claims on the data half (`ROW_VARS + log_b + 1` variables), extra `MaskBank`
///   [`SparseQuery`]s, and caller proof data.
pub fn prove_zk_committed_with<X, M, E: From<GkrError>>(
    variant: Variant,
    inputs: &[State],
    rng: &mut XofRng,
    transcript: &mut BinTranscript,
    alloc_extra_masks: impl FnOnce(&mut MaskBank, &mut XofRng) -> M,
    extra: impl FnOnce(&M, &[u64], &[State], &mut BinTranscript) -> Result<(Vec<ZkExtraClaim>, Vec<SparseQuery>, X), E>,
) -> Result<(Vec<State>, ZkBatchCommitProof, X), E> {
    if variant.mixed() {
        return Err(GkrError::ProofShape.into());
    }
    if !inputs.len().is_power_of_two() {
        return Err(GkrError::InstanceCount.into());
    }
    let count = inputs.len();
    let log_b = count.trailing_zeros() as usize;
    let raw_data_vars = ROW_VARS + log_b + 1;
    let table_vars = zk_table_vars(log_b);
    let bit_params = ZkBitParams::qrom_128(table_vars).map_err(GkrError::Pcs)?;

    let (trace, outputs, _) = Trace::build(variant, inputs);
    let stacked = stacked_boundary_words(inputs, &outputs);
    let half_words = bit_params.words() / 2;
    let mut full_words = vec![0u64; bit_params.words()];
    full_words[..stacked.len()].copy_from_slice(&stacked);
    for w in &mut full_words[half_words..] {
        *w = rng.next_u64();
    }
    let bit_state = zk_bitpcs::commit(&bit_params, &full_words, || rand_ext_xof(rng));
    let table_commitment = bit_state.commitment();

    let gkr_masks = ZkKeccakMasks::random(variant, log_b, || rand_ext_xof(rng));
    let mut bank = MaskBank::new();
    let gkr_layout = gkr_masks.push_into(&mut bank);
    let extra_masks = alloc_extra_masks(&mut bank, rng);
    let batch_degrees = vec![2usize; table_vars];
    let batch_mask = Char2Mask::random(&batch_degrees, || rand_ext_xof(rng));
    let batch_layout = bank.push_mask(&batch_mask);
    let bank_vars = zk_bank_vars(bank.values.len());
    let pcs_params = ZkPcsParams::qrom_128(bank_vars).map_err(GkrError::Pcs)?;
    let (mask_commitment, mask_state) = zk_pcs::commit(&pcs_params, &bank.message(bank_vars), || rand_ext_xof(rng));

    let boundary_stmt = bind_zk_batch_header(
        transcript,
        variant,
        log_b,
        table_vars,
        bank_vars,
        &table_commitment,
        &mask_commitment,
    );

    let (gkr, gkr_obl) = prove_zk_trace(variant, &boundary_stmt, &trace, &gkr_masks, &gkr_layout, transcript)?;
    let (extra_claims, extra_queries, x) = extra(&extra_masks, &stacked, &outputs, transcript)?;
    for ec in &extra_claims {
        if ec.point.len() != raw_data_vars {
            return Err(GkrError::ProofShape.into());
        }
        if ec.mask_slot.is_some() && ec.kappa == BinExt::ZERO {
            return Err(GkrError::Blinding.into());
        }
    }

    let eta = transcript.challenge_ext();
    let mut top_raw = gkr_obl.top_point.clone();
    top_raw.push(BinExt::ONE);
    let mut bot_raw = gkr_obl.bottom_point.clone();
    bot_raw.push(BinExt::ZERO);

    let mut raw_points: Vec<(&[BinExt], BinExt)> = Vec::with_capacity(2 + extra_claims.len());
    let mut masked_terms: Vec<MaskedBatchTerm> = Vec::with_capacity(2 + extra_claims.len());

    let top_full = lift_data_point(&top_raw, table_vars);
    let bot_full = lift_data_point(&bot_raw, table_vars);
    let mut pow = BinExt::ONE;
    let mut h_sum = gkr_obl.top_masked;
    raw_points.push((&top_raw, pow));
    masked_terms.push(MaskedBatchTerm {
        weight: pow,
        point: top_full.clone(),
        prev: PrevTerm::Top {
            coeffs: [bank.values[gkr_obl.top_slot], bank.values[gkr_obl.top_slot + 1], bank.values[gkr_obl.top_slot + 2]],
            u0_round: 0,
            target_u0: top_full[0],
            target_u1: top_full[1],
        },
        eq_prefix: BinExt::ONE,
    });

    pow *= eta;
    h_sum ^= pow * gkr_obl.bottom_masked;
    raw_points.push((&bot_raw, pow));
    masked_terms.push(MaskedBatchTerm {
        weight: pow,
        point: bot_full.clone(),
        prev: PrevTerm::Linear {
            coeffs: [bank.values[gkr_obl.bottom_slot], bank.values[gkr_obl.bottom_slot + 1]],
            kappa: gkr_obl.bottom_kappa,
            u0_round: 0,
            target_u0: bot_full[0],
        },
        eq_prefix: BinExt::ONE,
    });

    let mut extra_fulls = Vec::with_capacity(extra_claims.len());
    let mut extra_weights = Vec::with_capacity(extra_claims.len());
    for ec in &extra_claims {
        pow *= eta;
        h_sum ^= pow * ec.masked_value;
        raw_points.push((&ec.point, pow));
        let full = lift_data_point(&ec.point, table_vars);
        if let Some(slot) = ec.mask_slot {
            if slot + 2 > bank.values.len() {
                return Err(GkrError::ProofShape.into());
            }
            masked_terms.push(MaskedBatchTerm {
                weight: pow,
                point: full.clone(),
                prev: PrevTerm::Linear {
                    coeffs: [bank.values[slot], bank.values[slot + 1]],
                    kappa: ec.kappa,
                    u0_round: 0,
                    target_u0: full[0],
                },
                eq_prefix: BinExt::ONE,
            });
        }
        extra_fulls.push(full);
        extra_weights.push(pow);
    }

    let mut oracle = ZkBatchOracle::new(raw_data_vars, table_vars, &stacked, &full_words[half_words..], &raw_points, masked_terms);
    let (batch, rho) = zk_sumcheck::prove(h_sum, &mut oracle, &batch_degrees, &batch_mask, b"keccak-zk-batch/sc", transcript);
    let mu = oracle.mu;
    debug_assert_eq!(mu, mle_eval_bits(&full_words, &rho));
    transcript.absorb_ext(b"keccak-zk-batch/mu", &[mu]);

    if !zk_bitpcs::blinding_spans(&rho)
        || !three_point_independent((gkr_obl.top_point[0], gkr_obl.top_point[1]), gkr_obl.top_main_u01, (rho[0], rho[1]))
        || rho[0] == gkr_obl.bottom_point[0]
        || extra_claims.iter().any(|ec| ec.mask_slot.is_some() && rho[0] == ec.point[0])
    {
        return Err(GkrError::Blinding.into());
    }

    let bit_opening = zk_bitpcs::open(bit_state, &rho, mu, transcript).map_err(|_| GkrError::Blinding)?;

    let mut all_queries = gkr_obl.mask_queries;
    all_queries.extend(extra_queries);
    all_queries.extend(sumcheck_queries(&batch_layout, &MaskQueries { point: rho.clone(), evals: batch.mask_evals.clone() }));

    let mut res_terms: Vec<(usize, BinExt)> = Vec::with_capacity(5 + 2 * extra_claims.len());
    let eq_top = eq_eval(&top_full, &rho);
    res_terms.push((gkr_obl.top_slot, eq_top));
    res_terms.push((gkr_obl.top_slot + 1, eq_top * rho[0]));
    res_terms.push((gkr_obl.top_slot + 2, eq_top * rho[1]));
    let eq_bot = eta * eq_eval(&bot_full, &rho) * gkr_obl.bottom_kappa;
    res_terms.push((gkr_obl.bottom_slot, eq_bot));
    res_terms.push((gkr_obl.bottom_slot + 1, eq_bot * rho[0]));
    for ((ec, full), &wt) in extra_claims.iter().zip(&extra_fulls).zip(&extra_weights) {
        if let Some(slot) = ec.mask_slot {
            let w = wt * eq_eval(full, &rho) * ec.kappa;
            res_terms.push((slot, w));
            res_terms.push((slot + 1, w * rho[0]));
        }
    }
    let res_val = res_terms.iter().fold(BinExt::ZERO, |acc, &(slot, c)| acc ^ (c * bank.values[slot]));
    all_queries.push(SparseQuery { terms: res_terms, value: res_val });

    let dense = dense_queries(&all_queries, bank_vars).ok_or(GkrError::ProofShape)?;
    let mask_opening = zk_pcs::open(mask_state, &dense, transcript).map_err(GkrError::Pcs)?;
    Ok((
        outputs,
        ZkBatchCommitProof {
            table_commitment,
            mask_commitment,
            gkr,
            batch,
            mu,
            bit_opening,
            mask_opening,
        },
        x,
    ))
}

/// Verify a standalone [`ZkBatchCommitProof`] against `expected_table` and `expected_masks`.
pub fn verify_zk_committed(
    variant: Variant,
    num_instances: usize,
    expected_table: &ZkBitCommitment,
    expected_masks: &ZkCommitment,
    proof: &ZkBatchCommitProof,
    transcript: &mut BinTranscript,
) -> Result<(), GkrError> {
    verify_zk_committed_with(
        variant,
        num_instances,
        expected_table,
        expected_masks,
        proof,
        transcript,
        |start| ((), start),
        |_, _| Ok((Vec::new(), Vec::new())),
    )
}

/// Verifier corresponding to [`prove_zk_committed_with`].
#[allow(clippy::too_many_arguments)]
pub fn verify_zk_committed_with<L, E: From<GkrError>>(
    variant: Variant,
    num_instances: usize,
    expected_table: &ZkBitCommitment,
    expected_masks: &ZkCommitment,
    proof: &ZkBatchCommitProof,
    transcript: &mut BinTranscript,
    layout_extra_masks: impl FnOnce(usize) -> (L, usize),
    extra: impl FnOnce(&L, &mut BinTranscript) -> Result<(Vec<ZkExtraClaim>, Vec<SparseQuery>), E>,
) -> Result<(), E> {
    if variant.mixed() {
        return Err(GkrError::ProofShape.into());
    }
    if !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount.into());
    }
    if proof.table_commitment != *expected_table || proof.mask_commitment != *expected_masks {
        return Err(GkrError::CommitmentMismatch.into());
    }
    let log_b = num_instances.trailing_zeros() as usize;
    let raw_data_vars = ROW_VARS + log_b + 1;
    let table_vars = zk_table_vars(log_b);
    let bit_params = ZkBitParams::qrom_128(table_vars).map_err(GkrError::Pcs)?;

    let (gkr_layout, gkr_end) = zk_keccak_layout(0, variant, log_b);
    let (extra_layout, extra_end) = layout_extra_masks(gkr_end);
    let batch_degrees = vec![2usize; table_vars];
    let (batch_layout, total_slots) = MaskLayout::at(extra_end, &batch_degrees);
    let bank_vars = zk_bank_vars(total_slots);
    let pcs_params = ZkPcsParams::qrom_128(bank_vars).map_err(GkrError::Pcs)?;

    let boundary_stmt = bind_zk_batch_header(
        transcript,
        variant,
        log_b,
        table_vars,
        bank_vars,
        expected_table,
        expected_masks,
    );

    let gkr_obl = verify_zk(variant, num_instances, &boundary_stmt, &gkr_layout, &proof.gkr, transcript)?;
    let (extra_claims, extra_queries) = extra(&extra_layout, transcript)?;
    for ec in &extra_claims {
        if ec.point.len() != raw_data_vars {
            return Err(GkrError::ProofShape.into());
        }
        if ec.mask_slot.is_some() && ec.kappa == BinExt::ZERO {
            return Err(GkrError::Blinding.into());
        }
    }

    let eta = transcript.challenge_ext();
    let mut top_raw = gkr_obl.top_point.clone();
    top_raw.push(BinExt::ONE);
    let mut bot_raw = gkr_obl.bottom_point.clone();
    bot_raw.push(BinExt::ZERO);
    let top_full = lift_data_point(&top_raw, table_vars);
    let bot_full = lift_data_point(&bot_raw, table_vars);

    let mut pow = BinExt::ONE;
    let mut h_sum = gkr_obl.top_masked;
    pow *= eta;
    h_sum ^= pow * gkr_obl.bottom_masked;
    let mut extra_fulls = Vec::with_capacity(extra_claims.len());
    let mut extra_weights = Vec::with_capacity(extra_claims.len());
    for ec in &extra_claims {
        pow *= eta;
        h_sum ^= pow * ec.masked_value;
        extra_fulls.push(lift_data_point(&ec.point, table_vars));
        extra_weights.push(pow);
    }

    let (rho, f_batch, batch_q) = zk_sumcheck::verify(h_sum, &proof.batch, &batch_degrees, b"keccak-zk-batch/sc", transcript)
        .ok_or(GkrError::Batch)?;
    transcript.absorb_ext(b"keccak-zk-batch/mu", &[proof.mu]);

    if !zk_bitpcs::blinding_spans(&rho)
        || !three_point_independent((gkr_obl.top_point[0], gkr_obl.top_point[1]), gkr_obl.top_main_u01, (rho[0], rho[1]))
        || rho[0] == gkr_obl.bottom_point[0]
        || extra_claims.iter().any(|ec| ec.mask_slot.is_some() && rho[0] == ec.point[0])
    {
        return Err(GkrError::Blinding.into());
    }

    zk_bitpcs::verify(&bit_params, expected_table, &rho, proof.mu, &proof.bit_opening, transcript)
        .map_err(|_| GkrError::Blinding)?;

    let eq_top = eq_eval(&top_full, &rho);
    let eq_bot_raw = eq_eval(&bot_full, &rho);
    let mut w_rho = eq_top ^ (eta * eq_bot_raw);
    for (full, &wt) in extra_fulls.iter().zip(&extra_weights) {
        w_rho ^= wt * eq_eval(full, &rho);
    }
    let residual = f_batch ^ (proof.mu * w_rho);

    let mut all_queries = gkr_obl.mask_queries;
    all_queries.extend(extra_queries);
    all_queries.extend(sumcheck_queries(&batch_layout, &batch_q));
    let mut res_terms: Vec<(usize, BinExt)> = Vec::with_capacity(5 + 2 * extra_claims.len());
    res_terms.push((gkr_obl.top_slot, eq_top));
    res_terms.push((gkr_obl.top_slot + 1, eq_top * rho[0]));
    res_terms.push((gkr_obl.top_slot + 2, eq_top * rho[1]));
    let eq_bot = eta * eq_bot_raw * gkr_obl.bottom_kappa;
    res_terms.push((gkr_obl.bottom_slot, eq_bot));
    res_terms.push((gkr_obl.bottom_slot + 1, eq_bot * rho[0]));
    for ((ec, full), &wt) in extra_claims.iter().zip(&extra_fulls).zip(&extra_weights) {
        if let Some(slot) = ec.mask_slot {
            let w = wt * eq_eval(full, &rho) * ec.kappa;
            res_terms.push((slot, w));
            res_terms.push((slot + 1, w * rho[0]));
        }
    }
    all_queries.push(SparseQuery { terms: res_terms, value: residual });

    let dense = dense_queries(&all_queries, bank_vars).ok_or(GkrError::ProofShape)?;
    zk_pcs::verify(&pcs_params, expected_masks, &dense, &proof.mask_opening, transcript).map_err(|e| GkrError::Pcs(e).into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::boundary_words;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        let mut b = [0u8; 40];
        rng.fill(&mut b);
        BinExt::from_bytes(&b)
    }

    #[test]
    fn zk_keccak_gkr_verifies_all_mask_queries_and_hides_witness() {
        let mut rng = SplitMix64::new(0x55aa);
        let inputs: Vec<State> = (0..4).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
        let log_instances = 2;
        for variant in [Variant::TurboShake12, Variant::Keccak24] {
            let masks = ZkKeccakMasks::random(variant, log_instances, || rand_ext(&mut rng));
            let mut bank = MaskBank::new();
            let layout = masks.push_into(&mut bank);
            let (expected_layout, next_slot) = zk_keccak_layout(0, variant, log_instances);
            assert_eq!(layout, expected_layout);
            assert_eq!(bank.values.len(), next_slot);

            let mut pt = BinTranscript::new(b"zk-keccak-test");
            let (outputs, proof, p_obl) = prove_zk(variant, b"stmt", &inputs, &masks, &layout, &mut pt).unwrap();

            let mut vt = BinTranscript::new(b"zk-keccak-test");
            let v_obl = verify_zk(variant, 4, b"stmt", &expected_layout, &proof, &mut vt).unwrap();
            assert_eq!(p_obl, v_obl);

            for (qi, q) in v_obl.mask_queries.iter().enumerate() {
                let lhs = q.terms.iter().fold(BinExt::ZERO, |acc, &(slot, c)| acc ^ (c * bank.values[slot]));
                assert_eq!(lhs, q.value, "{variant:?} mask query {qi} mismatch");
            }

            let out_w = boundary_words(&outputs);
            let in_w = boundary_words(&inputs);
            let out_mle = mle_eval_bits(&out_w, &v_obl.top_point);
            let top_r = bank.values[v_obl.top_slot]
                ^ (v_obl.top_point[0] * bank.values[v_obl.top_slot + 1])
                ^ (v_obl.top_point[1] * bank.values[v_obl.top_slot + 2]);
            assert_eq!(v_obl.top_masked ^ top_r, out_mle, "{variant:?} top unmasked MLE mismatch");

            let in_mle = mle_eval_bits(&in_w, &v_obl.bottom_point);
            let bot_r = bank.values[v_obl.bottom_slot] ^ (v_obl.bottom_point[0] * bank.values[v_obl.bottom_slot + 1]);
            assert_eq!(v_obl.bottom_masked ^ (v_obl.bottom_kappa * bot_r), in_mle, "{variant:?} bottom unmasked MLE mismatch");

            let mut bad = proof.clone();
            bad.top_masked ^= BinExt::ONE;
            if let Ok(bad_obl) = verify_zk(variant, 4, b"stmt", &expected_layout, &bad, &mut BinTranscript::new(b"zk-keccak-test")) {
                let any_fail = bad_obl.mask_queries.iter().any(|q| {
                    let lhs = q.terms.iter().fold(BinExt::ZERO, |acc, &(slot, c)| acc ^ (c * bank.values[slot]));
                    lhs != q.value
                });
                assert!(any_fail, "tampered top_masked must fail MaskBank opening");
            }
        }
    }

    #[test]
    fn zk_keccak_proof_serialization_roundtrip_and_rejects_malformed() {
        let mut rng = SplitMix64::new(0x1234);
        let inputs: Vec<State> = (0..4).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
        for variant in [Variant::TurboShake12, Variant::Keccak24] {
            let masks = ZkKeccakMasks::random(variant, 2, || rand_ext(&mut rng));
            let mut bank = MaskBank::new();
            let layout = masks.push_into(&mut bank);
            let mut pt = BinTranscript::new(b"zk-ser");
            let (_, proof, _) = prove_zk(variant, b"s", &inputs, &masks, &layout, &mut pt).unwrap();
            let bytes = proof.to_bytes();
            assert_eq!(bytes.len(), proof.byte_len());
            assert_eq!(ZkKeccakProof::from_bytes(&bytes), Some(proof.clone()));
            assert_eq!(ZkKeccakProof::from_bytes(&bytes[..bytes.len() - 1]), None);
            let mut extra = bytes.clone();
            extra.push(0);
            assert_eq!(ZkKeccakProof::from_bytes(&extra), None);
            let mut bad_tag = bytes;
            bad_tag[0] = Variant::Keccak24Checkpointed.tag();
            assert_eq!(ZkKeccakProof::from_bytes(&bad_tag), None);
        }
    }

    #[test]
    fn zk_keccak_committed_roundtrip_extra_claim_hiding_and_falsifiers() {
        let mut rng_in = SplitMix64::new(0x7777);
        let inputs_a: Vec<State> = (0..4).map(|_| [(); 25].map(|_| rng_in.next_u64())).collect();
        let mut inputs_b = inputs_a.clone();
        inputs_b[0][0] ^= 1;

        for variant in [Variant::TurboShake12, Variant::Keccak24] {
            let mut rng1 = XofRng::from_seed([0x11; 32]);
            let mut pt1 = BinTranscript::new(b"zk-committed-test");
            let (_, proof1) = prove_zk_committed(variant, &inputs_a, &mut rng1, &mut pt1).unwrap();
            let mut vt1 = BinTranscript::new(b"zk-committed-test");
            verify_zk_committed(variant, 4, &proof1.table_commitment, &proof1.mask_commitment, &proof1, &mut vt1).unwrap();

            let mut rng2 = XofRng::from_seed([0x22; 32]);
            let (_, proof2) = prove_zk_committed(variant, &inputs_a, &mut rng2, &mut BinTranscript::new(b"zk-committed-test")).unwrap();
            let mut rng3 = XofRng::from_seed([0x33; 32]);
            let (_, proof3) = prove_zk_committed(variant, &inputs_b, &mut rng3, &mut BinTranscript::new(b"zk-committed-test")).unwrap();
            assert_ne!(proof1.table_commitment, proof2.table_commitment);
            assert_ne!(proof1.mask_commitment, proof2.mask_commitment);
            assert_ne!(proof1.gkr.top_masked, proof2.gkr.top_masked);
            assert_ne!(proof1.mu, proof2.mu);
            assert_ne!(proof1.table_commitment, proof3.table_commitment);
            verify_zk_committed(variant, 4, &proof3.table_commitment, &proof3.mask_commitment, &proof3, &mut BinTranscript::new(b"zk-committed-test")).unwrap();

            let mut bad_comm = proof1.table_commitment.clone();
            bad_comm.0.root[0] ^= 1;
            assert_eq!(
                verify_zk_committed(variant, 4, &bad_comm, &proof1.mask_commitment, &proof1, &mut BinTranscript::new(b"zk-committed-test")),
                Err(GkrError::CommitmentMismatch)
            );
            let mut bad_top = proof1.clone();
            bad_top.gkr.top_masked ^= BinExt::ONE;
            assert!(verify_zk_committed(variant, 4, &bad_top.table_commitment, &bad_top.mask_commitment, &bad_top, &mut BinTranscript::new(b"zk-committed-test")).is_err());
            let mut bad_mu = proof1.clone();
            bad_mu.mu ^= BinExt::ONE;
            assert!(verify_zk_committed(variant, 4, &bad_mu.table_commitment, &bad_mu.mask_commitment, &bad_mu, &mut BinTranscript::new(b"zk-committed-test")).is_err());
            let mut bad_below = proof1.clone();
            bad_below.gkr.layers[0].below ^= BinExt::ONE;
            assert!(verify_zk_committed(variant, 4, &bad_below.table_commitment, &bad_below.mask_commitment, &bad_below, &mut BinTranscript::new(b"zk-committed-test")).is_err());
        }

        // Extra masked claim sharing the exact same ZkBitPcs and MaskBank commitments.
        let mut rng = XofRng::from_seed([0x55; 32]);
        let mut pt = BinTranscript::new(b"zk-committed-extra");
        let (_, proof, extra_val) = prove_zk_committed_with::<BinExt, (usize, [BinExt; 2]), GkrError>(
            Variant::TurboShake12,
            &inputs_a,
            &mut rng,
            &mut pt,
            |bank, r| {
                let coeffs = [rand_ext_xof(r), rand_ext_xof(r)];
                let slot = bank.push(&coeffs);
                (slot, coeffs)
            },
            |&(slot, coeffs), stacked, _, t| {
                let raw_vars = ROW_VARS + 2 + 1;
                let z = t.challenge_exts(raw_vars);
                let kappa = z[raw_vars - 1] * (z[raw_vars - 1] ^ BinExt::ONE);
                let val = mle_eval_bits(stacked, &z) ^ (kappa * (coeffs[0] ^ (z[0] * coeffs[1])));
                t.absorb_ext(b"extra-masked", &[val]);
                Ok((
                    vec![ZkExtraClaim { point: z, masked_value: val, kappa, mask_slot: Some(slot) }],
                    Vec::new(),
                    val,
                ))
            },
        )
        .unwrap();
        let mut vt = BinTranscript::new(b"zk-committed-extra");
        verify_zk_committed_with::<usize, GkrError>(
            Variant::TurboShake12,
            4,
            &proof.table_commitment,
            &proof.mask_commitment,
            &proof,
            &mut vt,
            |start| (start, start + 2),
            |&slot, t| {
                let raw_vars = ROW_VARS + 2 + 1;
                let z = t.challenge_exts(raw_vars);
                let kappa = z[raw_vars - 1] * (z[raw_vars - 1] ^ BinExt::ONE);
                t.absorb_ext(b"extra-masked", &[extra_val]);
                Ok((
                    vec![ZkExtraClaim { point: z, masked_value: extra_val, kappa, mask_slot: Some(slot) }],
                    Vec::new(),
                ))
            },
        )
        .unwrap();
        let bad_val = extra_val ^ BinExt::ONE;
        let res = verify_zk_committed_with::<usize, GkrError>(
            Variant::TurboShake12,
            4,
            &proof.table_commitment,
            &proof.mask_commitment,
            &proof,
            &mut BinTranscript::new(b"zk-committed-extra"),
            |start| (start, start + 2),
            |&slot, t| {
                let raw_vars = ROW_VARS + 2 + 1;
                let z = t.challenge_exts(raw_vars);
                let kappa = z[raw_vars - 1] * (z[raw_vars - 1] ^ BinExt::ONE);
                t.absorb_ext(b"extra-masked", &[bad_val]);
                Ok((
                    vec![ZkExtraClaim { point: z, masked_value: bad_val, kappa, mask_slot: Some(slot) }],
                    Vec::new(),
                ))
            },
        );
        assert!(res.is_err(), "tampered extra claim must fail");
    }
}

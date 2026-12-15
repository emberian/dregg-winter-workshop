// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Operatorless WAN Confidential Inference Engine on `Algebraic3` (`Ternary-Bonsai-2-2B` &
//! `Ternary-Bonsai-2.5-27B` + `blk.24` / `blk.64` MTP).
//!
//! Executes the full 24-layer `Ternary-Bonsai-2-2B` `Algebraic3` architecture (`18`
//! [`MixerMode::ChunkedPowerRetentionP2`] ($W = 32$) + `6` [`MixerMode::BpMaxP4`] + `24` degree-2
//! [`FfnMode::BilinearGlu`] + **only 3 `TaperNorm` scale-anchor barriers `[7, 15, 23]`** + `blk.24`
//! 1-layer MTP draft head) across **both**:
//!
//! 1. **`(2, 3)` Malicious 3PC RSS (`run_algebraic3_3pc_rss`)** over `ZmExt2 = F_p61 x F_m61`
//!    (`dark-3pc-core::mpc::Party` + `FlIopBatchAccumulator` on 3 isolated custodian threads over
//!    `Mesh::local_three()` Unix sockets):
//!    - `0` wire bytes and `0` rounds on all public ternary `PTQ1_0` linear projections $W \cdot [x]$
//!      (including column-folded `NormMode::IdentityScale` weights, partial NeoX RoPE, and `W_out`
//!      folded with `ssm_norm`).
//!    - Client supplies layer-0 masked input `x0_hat = emb + r0` directly so no custodian (including
//!      dealer `d`) ever observes cleartext embeddings.
//!    - Masked-wire bounded-RNS truncation-and-open fuses rescaling with the next layer's opening:
//!      `1` online exchange per `BilinearGlu`, `2` online exchanges per `ChunkedPowerRetentionP2` /
//!      `BpMaxP4` mixer (`3` exchanges = `1.5` full-duplex WAN RTTs per layer).
//!    - `dark-3pc-core` pair-seeded FSS spline (`spline_v2_ext2` in deferred FLIOP mode) is invoked
//!      **strictly** at the 3 `TaperNorm` scale-anchor barriers (`[7, 15, 23]`) and final `output_norm`
//!      (exploiting degree-2 homogeneity `BilinearGlu(inv * h) = inv^2 * BilinearGlu(h)` so barriers
//!      evaluate `recip(||h1||^2 / D + eps)` directly in 1 FSS spline round).
//!    - **1** token-end [`FlIopBatchAccumulator`] verification checks all correlated degree-2 mask
//!      relations, spline constraints, and `Ext2(p61) x Ext2(m61)` SPDZ MACs (`< 2^-121` soundness)
//!      **before** opening any output logits.
//!
//! 2. **`(2, 2)` Dishonest-Majority 2-Seat Operatorless MPC (`run_algebraic3_2seat_mpc`)** over
//!    `ZmExt2 = F_p61 x F_m61` with `Ext2(p61) x Ext2(m61)` SPDZ MACs (`< 2^-121.97` forgery):
//!    - Runs **two strictly isolated per-seat OS threads (`TwoSeatNode`) communicating exclusively
//!      over a framed `UnixStream` socketpair (`SeatLink`)** — zero single-process omniscient
//!      simulation and zero unpermuted subgroup-coset WHT.
//!    - Offline preprocessing uses real **2-party Post-Quantum RLWE 1-out-of-2 Base OT** over
//!      `R_{P61} = Z_{P61}[X] / (X^2048 + 1)` (`dark_pcg_custody::ole::{ntt, intt}`) + **KOS15
//!      correlation-checked OT extension** + **Gilboa OLE** + **COPEe `Ext2` MAC authentication**
//!      + **mandatory burn-on-audit companion-triple sacrifice** (companion triples are moved by value
//!      and dropped under a salted commit-then-reveal 128-bit `Ext2` challenge so no audited triple
//!      can ever be reused on live activations).
//!    - `TaperNorm` barriers run genuine 2-party oblivious 256-bucket rotated-table OT over `SeatLink`
//!      so neither seat learns secret `ss` or the combined mask `r_0 + r_1`.
//!    - Objective 2-party blame: each honest seat verifies its own MAC/sacrifice equation locally
//!      and aborts cleanly on `peer = 1 - seat_id` before any output logits are opened (never
//!      trusting unauthenticated hearsay or hardcoded indices).

use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::sync::Arc;
use std::time::Instant;

use dark_3pc_core::mpc::ring::ext2::{
    m61_e2_add, m61_e2_mul, m61_e2_scale, m61_e2_sub, p61_add, p61_mul, p61_scale, p61_sub,
    ZmExt2Mac,
};
use dark_3pc_core::mpc::ring::{Arith, AuthRing, Aw, ZmExt2};
use dark_3pc_core::mpc::rnsgates::Au2Ext;
use dark_3pc_core::mpc::{MpcError, Party, SplineSpec};
use dark_3pc_core::net::{dec_words, enc_u64, urandom32, Mesh, Stream, Traffic};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_reduce128, fp61_sub, P61};
use dark_nonlin::rns_trunc::{crt_centered, m61_add, m61_mul, m61_reduce128, m61_sub, p61_inv_mod_m61};
use dark_nonlin::turboshake::turboshake256;
use dark_nonlin::vec_spline3pc::VecSplineTable;
use dark_pcg_custody::ggm::GgmKey;
use dark_pcg_custody::ole::{intt as rlwe_intt, ntt as rlwe_ntt, RLWE_N};
use dark_pcg_custody::qasd_matrix_pcg::NegacyclicNttM61;
use serde::{Deserialize, Serialize};

use crate::algebraic::{
    AlgebraicAttnWeights, AlgebraicBonsaiModel, AlgebraicGdnWeights, AlgebraicLayer,
    AlgebraicLayerMixer, AlgebraicMtpWeights, AlgebraicPtq1Proj,
};
use crate::config::{AlgebraicProfile, BonsaiConfig, FfnMode, MixerMode, NormMode};
use crate::model::reorder_gdn_v_for_ssm_out;

/// Primary fixed-point fractional bits (`2^12 = 4096`) for both 3PC (`ZmExt2`) and 2-Seat
/// (`M61 x P61`) masked-wire execution (`~122`-bit CRT ring avoids wraparound across degree-4
/// `BpMaxP4` and `BilinearGlu` projections).
pub const ALG_FRAC: u32 = 12;
/// Fixed-point fractional bits (`2^10 = 1024`) for pre-normalized `BpMaxP4` base `(s + c) / R_d^{1/4}`.
pub const BPMAX_U_FRAC: u32 = 10;

/// Adaptive `(bias_bits, mask_bits)` for bounded-RNS truncation opening at right-shift `shift`
/// inside `M = p61 * m61 ~ 2^122` (`M/2 > 2^120.9`): keeps `|z_raw| < 2^{bias_bits - 1}`,
/// statistical masking `>= 40` bits (`< 2^-40` per element), and `z_raw + B + w_a + w_b < 2^{119} < M/2`.
#[inline]
fn trunc_bits_for_shift(shift: u32) -> (u32, u32) {
    let bias_bits = (shift + 22).clamp(32, 77);
    let mask_bits = (bias_bits + 41).min(118);
    (bias_bits, mask_bits)
}

/// Session totals across every executed step. RTT fields are online-only
/// full-duplex equivalents. The synchronous two-seat path also has the
/// request/reply count below, including setup and inline preprocessing.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct AlgebraicMpcMetrics {
    pub model_name: String,
    pub protocol: String,
    pub num_layers: usize,
    pub power_retention_layers: usize,
    pub bpmax_layers: usize,
    pub bilinear_glu_layers: usize,
    pub taper_norm_barriers: usize,
    pub fss_trunk_invocations: usize,
    pub fss_output_norm_invocations: usize,
    /// Wire bytes spent on public ternary `PTQ1_0` linear projections (MUST be `0`).
    pub public_proj_wire_bytes: u64,
    /// Online simultaneous one-way exchanges across the 24-layer trunk + 3 `TaperNorm` barriers.
    pub trunk_online_exchanges: u64,
    /// Online simultaneous one-way exchanges for final `output_norm`.
    pub output_norm_online_exchanges: u64,
    /// Online simultaneous one-way exchanges for token-end FLIOP / MAC verification.
    pub verify_online_exchanges: u64,
    /// Full-duplex WAN RTTs (`0.5 * exchange`) for the trunk (`24L + 3 TaperNorms`).
    pub trunk_wan_rtts: f64,
    /// Full-duplex WAN RTTs (`0.5 * exchange`) for inference (`trunk + output_norm`).
    pub inference_wan_rtts: f64,
    /// Online-only full-duplex equivalents including verification. For the
    /// actual two-seat propagation model use serial_link_exchanges.
    pub total_wan_rtts: f64,
    /// Executed token steps (one for a single MTP invocation).
    pub steps: usize,
    /// Both online and offline request/reply exchanges on the serial two-seat
    /// link. Each waits for the opposite direction. Absent for the 3PC mesh.
    pub serial_link_exchanges: Option<u64>,
    /// Online bytes sent across all custodians, counting each direction once.
    pub online_wire_bytes: u64,
    /// Offline bytes sent across all custodians, counting each direction once.
    pub offline_wire_bytes: u64,
    /// Number of degree-2 quadratic relations verified by the token-end FLIOP / check.
    pub fliop_quadratic_checks: usize,
    /// Number of companion triples burned during pre-online sacrifice audit (2-seat mode).
    pub sacrificed_companion_triples: usize,
    /// Worst single-batch log2 error bound, before composition across steps.
    pub soundness_error_log2: f64,
    /// Wall-clock execution time in milliseconds.
    pub elapsed_ms: f64,
}

impl AlgebraicMpcMetrics {
    /// Propagation alone for the implemented two-seat request/reply schedule,
    /// including inline preprocessing. Excludes compute and serialization.
    pub fn serial_link_delay_ms(&self, rtt_ms: f64) -> Option<f64> {
        self.serial_link_exchanges.map(|n| n as f64 * rtt_ms)
    }

    /// Amortized full-duplex WAN RTTs per accepted token under `blk.24`/`blk.64` MTP drafting
    /// with `expected_accepted` tokens/pass (e.g., `3.05..=4.0`).
    pub fn amortized_wan_rtts_per_token(&self, expected_accepted: f64) -> f64 {
        self.inference_wan_rtts / (self.steps.max(1) as f64 * expected_accepted.max(1.0))
    }

    /// Projected WAN RTT latency (`ms/token`) at `rtt_ms` (e.g., `20.0 ms`) and MTP acceptance.
    pub fn projected_wan_rtt_ms_per_token(&self, rtt_ms: f64, expected_accepted: f64) -> f64 {
        self.amortized_wan_rtts_per_token(expected_accepted) * rtt_ms
    }
}

/// Output of one confidential `Algebraic3` forward pass (after FLIOP + MAC verification succeeds).
///
/// Final hidden states and output logits remain secret-shared across the custodians/seats (`0`
/// evaluator-to-evaluator output opening messages); `hidden` and `logits` are reconstructed
/// strictly client-side after verifying the returned `Ext2` MAC shares.
#[derive(Clone, Debug)]
pub struct AlgebraicMpcOutput {
    pub hidden: Vec<f32>,
    pub logits: Vec<f32>,
    /// Per-party / per-seat secret shares of the final hidden state in `ZmExt2 = F_p61 x F_m61`.
    pub hidden_shares: Vec<Vec<(u64, u64)>>,
    /// Per-party / per-seat secret shares of the final output logits in `ZmExt2 = F_p61 x F_m61`.
    pub logits_shares: Vec<Vec<(u64, u64)>>,
    /// Always `false`: evaluators/seats never open final hidden states or output logits to one another.
    pub evaluators_opened_cleartext_output: bool,
    pub metrics: AlgebraicMpcMetrics,
}

/// Fault-injection modes for active-security verification of both 3PC and 2-Seat engines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AlgebraicTamper {
    None,
    /// Corrupt a dealer / OT-correlated degree-2 FFN triple (`r_gtup`) -> `IdentifiableAbort`.
    CorruptDealerTriple,
    /// Corrupt an off-diagonal `SPOW_2(q)` dealer correlation `r_qq` -> `IdentifiableAbort`.
    CorruptOffDiagRqq,
    /// Corrupt the degree-4 `PowerRetention` correlation `m_d2vz` (`Opus §4.1`) -> `IdentifiableAbort`.
    CorruptPowerRetMd2vz,
    /// Corrupt a dealer truncation quotient `r_hi` -> `IdentifiableAbort`.
    CorruptTruncationShift,
    /// Corrupt an evaluator/seat online share on `h1_hat` -> `MacCheckFailed` before output reconstruction.
    CorruptEvalShare,
    /// Corrupt a folding polynomial inside token-end `FlIopBatchAccumulator` (3PC) or the
    /// batched verification digest (2-Seat) -> abort before output reconstruction.
    CorruptFliopPoly,
    /// Corrupt a `TaperNorm` FSS barrier output share -> `MacCheckFailed` before output reconstruction.
    CorruptBarrierOutput,
    /// Corrupt a KOS15 OT-extension correlation check column (2-Seat) -> `KosCheckFailed` before online phase.
    CorruptOtExtension,
}

/// Error returned by the `(2, 2)` 2-Seat Dishonest-Majority engine on tamper or shape mismatch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Algebraic2SeatError {
    Shape(String),
    Transport(String),
    KosCheckFailed { seat: usize },
    SacrificeFailed { seat: usize, accused_peer: usize },
    MacCheckFailed { seat: usize, accused_peer: usize, stage: String },
    IdentifiableAbort { accused_peer: usize, stage: String, reason: String },
}

// -------------------------------------------------------------------------------------------------
// Fixed-Point & Public Ternary Linear Helpers (0 Wire Bytes, Exact Match to `algebraic.rs`)
// -------------------------------------------------------------------------------------------------

#[inline]
fn q_i128(v: f64, frac: u32) -> i128 {
    (v * (1u128 << frac) as f64).round() as i128
}

/// Upper-triangular coordinates dual under the squared dot product:
/// store k_i k_j once and read with (2 - δ_ij) q_i q_j. Rounding √2
/// separately on both sides breaks orthogonal cancellation. The first
/// scale applies to every key entry and the query diagonal. The second
/// applies to query cross terms and all entries of its symmetric derivative.
/// 3PC already scaled q,k. Two seats fold the residual 1/hd into this
/// unit and the public shift. Neither path changes its fractional bits.
#[inline]
fn retention_scales(inv_hd_ratio: f64) -> (i128, (u64, u64), (u64, u64)) {
    let unit = q_i128(inv_hd_ratio, ALG_FRAC);
    (unit, zm_of_i128(unit), zm_of_i128(2 * unit))
}

#[inline]
fn deq_f32(v: i128, frac: u32) -> f32 {
    (v as f64 / (1u128 << frac) as f64) as f32
}

#[inline]
fn zm_of_i128(v: i128) -> (u64, u64) {
    ZmExt2::from_i128(v)
}

#[inline]
fn zm_to_i128(v: (u64, u64)) -> i128 {
    crt_centered(v.0, v.1, p61_inv_mod_m61())
}

#[inline]
fn zm_add(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
    ZmExt2::add(a, b)
}

#[inline]
fn zm_mul(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
    ZmExt2::mul(a, b)
}

#[inline]
fn zm_neg(a: (u64, u64)) -> (u64, u64) {
    ZmExt2::sub((0, 0), a)
}

/// Precomputed effective public weight matrix `W_eff` (with optional `IdentityScale` input norm or
/// `ssm_norm` folded into columns) quantized at `2^ALG_FRAC` for local `0`-wire-byte share GEMM.
#[derive(Clone, Debug)]
struct QuantizedPublicProj {
    rows: usize,
    cols: usize,
    weights: Vec<WeightRow>,
}

/// Keep the exact rounded integer once. An unusually large scale widens
/// only its row. Never clip weights to fit the compact representation.
#[derive(Clone, Debug)]
enum WeightRow {
    Small(Box<[i16]>),
    Wide(Box<[i128]>),
}

impl WeightRow {
    fn quantize(values: &[f32], scratch: &mut Vec<i128>) -> Self {
        scratch.clear();
        scratch.extend(values.iter().map(|&v| q_i128(f64::from(v), ALG_FRAC)));
        if scratch.iter().all(|&v| i16::try_from(v).is_ok()) {
            Self::Small(scratch.iter().map(|&v| v as i16).collect())
        } else {
            Self::Wide(scratch.clone().into_boxed_slice())
        }
    }

    #[inline]
    fn signed(&self, col: usize) -> i128 {
        match self {
            Self::Small(v) => i128::from(v[col]),
            Self::Wide(v) => v[col],
        }
    }

    #[inline]
    fn residues(&self, col: usize) -> (u64, u64) {
        match self {
            Self::Small(v) => {
                let n = v[col];
                if n < 0 {
                    let magnitude = u64::from(n.unsigned_abs());
                    (P61 - magnitude, dark_nonlin::rns_trunc::M61 - magnitude)
                } else {
                    (n as u64, n as u64)
                }
            }
            Self::Wide(v) => zm_of_i128(v[col]),
        }
    }
}

impl QuantizedPublicProj {
    fn from_ptq1(proj: &AlgebraicPtq1Proj, input_scale: Option<&[f32]>) -> Self {
        let mut weights = Vec::with_capacity(proj.rows);
        let mut scratch = Vec::with_capacity(proj.cols);
        proj.for_each_folded_row(input_scale, |row| {
            weights.push(WeightRow::quantize(row, &mut scratch));
        });
        Self { rows: proj.rows, cols: proj.cols, weights }
    }

    fn apply_i128(&self, x: &[i128]) -> Vec<i128> {
        debug_assert_eq!(x.len(), self.cols);
        let mut out = vec![0i128; self.rows];
        for r in 0..self.rows {
            let wr = &self.weights[r];
            let mut acc = 0i128;
            for c in 0..self.cols {
                acc += wr.signed(c) * x[c];
            }
            out[r] = acc;
        }
        out
    }

    fn apply_aw_zm(&self, x: &Aw<ZmExt2>) -> Aw<ZmExt2> {
        debug_assert_eq!(x.len(), self.cols);
        let mut v = vec![(0u64, 0u64); self.rows];
        let mut m = vec![((0u64, 0u64), (0u64, 0u64)); self.rows];
        for r in 0..self.rows {
            let wr = &self.weights[r];
            let (mut vp, mut vq) = (0u128, 0u128);
            let (mut mp0, mut mq0, mut mp1, mut mq1) = (0u128, 0u128, 0u128, 0u128);
            for c in 0..self.cols {
                let (wp, wq) = wr.residues(c);
                // The reduction at each 32-column boundary is mandatory,
                // even when the boundary coefficient itself is zero.
                if wp == 0 && wq == 0 && (c & 31) != 31 {
                    continue;
                }
                let (xp, xq) = x.v[c];
                let ((xm_p0, xm_q0), (xm_p1, xm_q1)) = x.m[c];
                vp += (wp as u128) * (xp as u128);
                vq += (wq as u128) * (xq as u128);
                mp0 += (wp as u128) * (xm_p0 as u128);
                mq0 += (wq as u128) * (xm_q0 as u128);
                mp1 += (wp as u128) * (xm_p1 as u128);
                mq1 += (wq as u128) * (xm_q1 as u128);
                if (c & 31) == 31 {
                    vp = fp61_reduce128(vp) as u128;
                    vq = m61_reduce128(vq) as u128;
                    mp0 = fp61_reduce128(mp0) as u128;
                    mq0 = m61_reduce128(mq0) as u128;
                    mp1 = fp61_reduce128(mp1) as u128;
                    mq1 = m61_reduce128(mq1) as u128;
                }
            }
            v[r] = (fp61_reduce128(vp), m61_reduce128(vq));
            m[r] = (
                (fp61_reduce128(mp0), m61_reduce128(mq0)),
                (fp61_reduce128(mp1), m61_reduce128(mq1)),
            );
        }
        Aw { v, m }
    }

    fn apply_auth2(&self, xs: &[Auth2Elem]) -> Vec<Auth2Elem> {
        debug_assert_eq!(xs.len(), self.cols);
        let mut out = Vec::with_capacity(self.rows);
        for r in 0..self.rows {
            let wr = &self.weights[r];
            let (mut vp, mut vq) = (0u128, 0u128);
            let (mut mp0, mut mp1, mut mq0, mut mq1) = (0u128, 0u128, 0u128, 0u128);
            for c in 0..self.cols {
                let (wp, wq) = wr.residues(c);
                // The reduction at each 32-column boundary is mandatory,
                // even when the boundary coefficient itself is zero.
                if wp == 0 && wq == 0 && (c & 31) != 31 {
                    continue;
                }
                let e = xs[c];
                vp += (wp as u128) * (e.vp as u128);
                vq += (wq as u128) * (e.vq as u128);
                mp0 += (wp as u128) * (e.mp.0 as u128);
                mp1 += (wp as u128) * (e.mp.1 as u128);
                mq0 += (wq as u128) * (e.mq.0 as u128);
                mq1 += (wq as u128) * (e.mq.1 as u128);
                if (c & 31) == 31 {
                    vp = fp61_reduce128(vp) as u128;
                    vq = m61_reduce128(vq) as u128;
                    mp0 = fp61_reduce128(mp0) as u128;
                    mp1 = fp61_reduce128(mp1) as u128;
                    mq0 = m61_reduce128(mq0) as u128;
                    mq1 = m61_reduce128(mq1) as u128;
                }
            }
            out.push(Auth2Elem {
                vp: fp61_reduce128(vp),
                vq: m61_reduce128(vq),
                mp: (fp61_reduce128(mp0), fp61_reduce128(mp1)),
                mq: (m61_reduce128(mq0), m61_reduce128(mq1)),
            });
        }
        out
    }
}

#[test]
fn compact_projection_keeps_exact_weights_and_reduces_at_zero_boundaries() {
    let mut scratch = Vec::new();
    let row = WeightRow::quantize(&[-8.0, -0.25, 0.0, 0.5], &mut scratch);
    assert!(matches!(row, WeightRow::Small(_)));
    let wide = WeightRow::quantize(&[0.25, 8.0], &mut scratch);
    assert!(matches!(wide, WeightRow::Wide(_)));
    for (i, q) in [-32768, -1024, 0, 2048].into_iter().enumerate() {
        assert_eq!(row.signed(i), q);
        assert_eq!(row.residues(i), zm_of_i128(q));
    }
    assert_eq!(wide.residues(1), zm_of_i128(32768));

    // Four consecutive zero boundary weights used to skip every reduction.
    let trits = (0..128).map(|i| if i % 32 == 31 { 0 } else { -1 }).collect();
    let proj = AlgebraicPtq1Proj::from_trits_scales(
        "compact", 1, 128, trits, vec![1.0], vec![1; 128], 128, false,
    ).unwrap();
    let compiled = QuantizedPublicProj::from_ptq1(&proj, None);
    let q = zm_of_i128(-1);
    let input = Aw::<ZmExt2> { v: vec![q; 128], m: vec![(q, q); 128] };
    let y = compiled.apply_aw_zm(&input);
    let expected = zm_of_i128(124 * 4096);
    assert_eq!(y.v[0], expected);
    assert_eq!(y.m[0], (expected, expected));
    assert_eq!(compiled.apply_i128(&[-1; 128]), vec![124 * 4096]);
    let mut rotated = proj;
    rotated.rotated = true;
    rotated.signs[3] = -1;
    let scale: Vec<_> = (0..128).map(|i| (i as f32 + 1.0) / 32.0).collect();
    let rotated_q = QuantizedPublicProj::from_ptq1(&rotated, Some(&scale));
    let expected_row = rotated.folded_effective_f32(Some(&scale));
    for (i, v) in expected_row.into_iter().enumerate() {
        let q = q_i128(f64::from(v), ALG_FRAC);
        assert_eq!(rotated_q.weights[0].signed(i), q);
        assert_eq!(rotated_q.weights[0].residues(i), zm_of_i128(q));
    }
    let x = Auth2Elem { vp: q.0, vq: q.1, mp: (q.0, q.0), mq: (q.1, q.1) };
    let z = compiled.apply_auth2(&vec![x; 128])[0];
    assert_eq!((z.vp, z.vq), expected);
    assert_eq!((z.mp.1, z.mq.1), expected);
}

fn apply_partial_rope_i128(x: &[i128], heads: usize, head_dim: usize, rot_dim: usize, theta: f64, pos: usize) -> Vec<i128> {
    let mut out = x.to_vec();
    if rot_dim == 0 {
        return out;
    }
    let half = rot_dim / 2;
    let mut cos_q = vec![0i128; half];
    let mut sin_q = vec![0i128; half];
    for j in 0..half {
        let freq = theta.powf(-2.0 * (j as f64) / (rot_dim as f64));
        let ang = (pos as f64) * freq;
        cos_q[j] = q_i128(ang.cos(), ALG_FRAC);
        sin_q[j] = q_i128(ang.sin(), ALG_FRAC);
    }
    for h in 0..heads {
        let base = h * head_dim;
        for j in 0..half {
            let a = x[base + j];
            let b = x[base + half + j];
            out[base + j] = (a * cos_q[j] - b * sin_q[j]) >> ALG_FRAC;
            out[base + half + j] = (b * cos_q[j] + a * sin_q[j]) >> ALG_FRAC;
        }
    }
    out
}

#[derive(Clone, Debug)]
struct CompiledLayer {
    post_norm_mode: NormMode,
    mixer: CompiledMixer,
    ffn_gate: QuantizedPublicProj,
    ffn_up: QuantizedPublicProj,
    ffn_down: QuantizedPublicProj,
}

#[derive(Clone, Debug)]
enum CompiledMixer {
    PowerRetention {
        chunk_size: usize,
        qkv: QuantizedPublicProj,
        gate: QuantizedPublicProj,
        ssm_out_folded: QuantizedPublicProj,
        gamma: Vec<f64>,
        beta_scale: Vec<f64>,
    },
    BpMax {
        shift_c: f64,
        q: QuantizedPublicProj,
        k: QuantizedPublicProj,
        v: QuantizedPublicProj,
        o: QuantizedPublicProj,
        q_norm: Vec<f32>,
        k_norm: Vec<f32>,
        bpmax_rd: Vec<f32>,
    },
}

/// Precompiled `Algebraic3` model with public ternary weights folded for zero-wire-byte linear maps.
#[derive(Clone, Debug)]
pub struct CompiledAlgebraicModel {
    pub config: BonsaiConfig,
    pub model: Arc<AlgebraicBonsaiModel>,
    layers: Vec<CompiledLayer>,
    lm_head_folded: QuantizedPublicProj,
    mtp: Option<CompiledMtp>,
}

#[derive(Clone, Debug)]
struct CompiledMtp {
    eh_proj: QuantizedPublicProj,
    block: CompiledLayer,
    lm_head_mtp_folded: QuantizedPublicProj,
}

fn compile_layer(cfg: &BonsaiConfig, l: &AlgebraicLayer) -> Result<CompiledLayer, String> {
    let in_scale = match l.attn_norm_mode {
        NormMode::IdentityScale => Some(l.attn_norm.as_slice()),
        NormMode::Identity | NormMode::RmsNorm => None,
    };
    let mixer = match (&l.mixer, l.mixer_mode) {
        (AlgebraicLayerMixer::Gdn(gw), MixerMode::ChunkedPowerRetentionP2 { chunk_size }) => {
            let nk = cfg.linear_num_key_heads;
            let nv = cfg.linear_num_value_heads;
            let hd = cfg.linear_head_dim;
            let vdim = cfg.val_dim();
            let mut ssm_scale = vec![0f32; vdim];
            for h in 0..nv {
                for i in 0..hd {
                    ssm_scale[h * hd + i] = gw.ssm_norm[i];
                }
            }
            let ssm_scale_ord = reorder_gdn_v_for_ssm_out(&ssm_scale, 1, nk, nv, hd, cfg.gdn_v_grouped);
            let gamma = gw.ssm_a.iter().map(|&a| f64::from(a).clamp(-4.0, -1e-4).exp()).collect();
            let beta_scale = gw.ssm_dt_bias.iter().map(|&b| f64::from(b)).collect();
            CompiledMixer::PowerRetention {
                chunk_size,
                qkv: QuantizedPublicProj::from_ptq1(&gw.qkv, in_scale),
                gate: QuantizedPublicProj::from_ptq1(&gw.gate, in_scale),
                ssm_out_folded: QuantizedPublicProj::from_ptq1(&gw.ssm_out, Some(&ssm_scale_ord)),
                gamma,
                beta_scale,
            }
        }
        (AlgebraicLayerMixer::Attn(aw), MixerMode::BpMaxP4 { shift_c }) => CompiledMixer::BpMax {
            shift_c,
            q: QuantizedPublicProj::from_ptq1(&aw.q, in_scale),
            k: QuantizedPublicProj::from_ptq1(&aw.k, in_scale),
            v: QuantizedPublicProj::from_ptq1(&aw.v, in_scale),
            o: QuantizedPublicProj::from_ptq1(&aw.o, None),
            q_norm: aw.q_norm.clone(),
            k_norm: aw.k_norm.clone(),
            bpmax_rd: aw.bpmax_rd.clone(),
        },
        _ => {
            return Err(format!(
                "layer {} uses non-Algebraic3 mixer {:?}; algebraic_mpc requires ChunkedPowerRetentionP2 / BpMaxP4",
                l.layer_idx, l.mixer_mode
            ));
        }
    };
    if l.ffn_mode != FfnMode::BilinearGlu {
        return Err(format!("layer {} uses {:?}; algebraic_mpc requires BilinearGlu", l.layer_idx, l.ffn_mode));
    }
    let post_scale = match l.post_norm_mode {
        NormMode::Identity => None,
        NormMode::IdentityScale | NormMode::RmsNorm => Some(l.post_attention_norm.as_slice()),
    };
    Ok(CompiledLayer {
        post_norm_mode: l.post_norm_mode,
        mixer,
        ffn_gate: QuantizedPublicProj::from_ptq1(&l.ffn_gate, post_scale),
        ffn_up: QuantizedPublicProj::from_ptq1(&l.ffn_up, post_scale),
        ffn_down: QuantizedPublicProj::from_ptq1(&l.ffn_down, None),
    })
}

impl CompiledAlgebraicModel {
    pub fn compile(model: Arc<AlgebraicBonsaiModel>) -> Result<Self, String> {
        let cfg = model.config.clone();
        let mut layers = Vec::with_capacity(model.layers.len());
        for l in &model.layers {
            layers.push(compile_layer(&cfg, l)?);
        }
        let lm_head_folded = QuantizedPublicProj::from_ptq1(&model.lm_head, Some(&model.output_norm));
        let mtp = if let Some(ref m) = model.mtp {
            let mut eh_scale = Vec::with_capacity(2 * cfg.hidden_size);
            eh_scale.extend_from_slice(&m.enorm);
            eh_scale.extend_from_slice(&m.hnorm);
            Some(CompiledMtp {
                eh_proj: QuantizedPublicProj::from_ptq1(&m.eh_proj, Some(&eh_scale)),
                block: compile_layer(&cfg, &m.block)?,
                lm_head_mtp_folded: QuantizedPublicProj::from_ptq1(&model.lm_head, Some(&m.shared_head_norm)),
            })
        } else {
            None
        };
        Ok(Self { config: cfg, model, layers, lm_head_folded, mtp })
    }
}

// =================================================================================================
// PART A: `(2, 3)` Malicious 3PC RSS Engine (`ZmExt2` + `Party` + `FlIopBatchAccumulator`)
// =================================================================================================

fn build_taper_recip_spline(eps: f64) -> VecSplineTable {
    VecSplineTable::from_fn(10, 12, 2, 46, 0.0, 16.0, move |w| 1.0 / (w.max(0.0) + eps).max(1e-3))
}

fn build_output_rsqrt_spline(eps: f64) -> VecSplineTable {
    VecSplineTable::from_fn(10, 12, 2, 46, 0.0, 16.0, move |w| 1.0 / (w.max(0.0) + eps).max(1e-3).sqrt())
}

fn aw_to_au2ext(w: &Aw<ZmExt2>) -> Au2Ext {
    w.to_au2_ext()
}

fn au2ext_to_aw(a: &Au2Ext) -> Aw<ZmExt2> {
    a.into()
}

fn aw_add(a: &Aw<ZmExt2>, b: &Aw<ZmExt2>) -> Aw<ZmExt2> {
    a.add(b)
}

fn aw_sub(a: &Aw<ZmExt2>, b: &Aw<ZmExt2>) -> Aw<ZmExt2> {
    let n = a.len();
    debug_assert_eq!(b.len(), n);
    Aw {
        v: (0..n).map(|i| ZmExt2::sub(a.v[i], b.v[i])).collect(),
        m: (0..n).map(|i| ZmExt2::mac_sub(a.m[i], b.m[i])).collect(),
    }
}

fn aw_scale_pub(x: &Aw<ZmExt2>, c: i128) -> Aw<ZmExt2> {
    let cz = zm_of_i128(c);
    Aw {
        v: x.v.iter().map(|&vi| ZmExt2::mul(vi, cz)).collect(),
        m: x.m.iter().map(|&mi| ZmExt2::mac_scale(cz, mi)).collect(),
    }
}

fn aw_mul_pub_vec(x: &Aw<ZmExt2>, c: &[i128]) -> Aw<ZmExt2> {
    debug_assert_eq!(x.len(), c.len());
    Aw {
        v: x.v.iter().zip(c).map(|(&vi, &ci)| ZmExt2::mul(vi, zm_of_i128(ci))).collect(),
        m: x.m.iter().zip(c).map(|(&mi, &ci)| ZmExt2::mac_scale(zm_of_i128(ci), mi)).collect(),
    }
}

/// Deal a fresh authenticated 2-of-2 share of already-reduced `ZmExt2` values from dealer `d` to
/// evaluators `(a, b)` over `Traffic::Offline` (`0` online rounds!).
fn deal_from_d_offline_zm(p: &mut Party, d: usize, vals: Option<&[(u64, u64)]>, n: usize) -> Aw<ZmExt2> {
    use std::sync::atomic::{AtomicU64, Ordering};
    thread_local! {
        static DEAL_SEQ: AtomicU64 = const { AtomicU64::new(0) };
    }
    let me = p.id;
    let (a, b) = ((d + 1) % 3, (d + 2) % 3);
    let c = DEAL_SEQ.with(|s| s.fetch_add(1, Ordering::Relaxed)) ^ ((p.call_counter()) << 32);
    if me == d {
        let vs = vals.expect("dealer must provide plaintext values");
        debug_assert_eq!(vs.len(), n);
        let pair_b = p.pair_seed(b);
        let mut st_b = Stream::new(&pair_b, "alg3/deal/b", c);
        let vb_p: Vec<u64> = (0..n).map(|_| st_b.fp()).collect();
        let vb_q: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
        let mb_p0: Vec<u64> = (0..n).map(|_| st_b.fp()).collect();
        let mb_q0: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
        let mb_p1: Vec<u64> = (0..n).map(|_| st_b.fp()).collect();
        let mb_q1: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
        let kd_sum = ZmExt2::mac_add(p.key_r::<ZmExt2>(a), p.key_r::<ZmExt2>(b));
        let mut to_a = Vec::with_capacity(6 * n);
        for i in 0..n {
            let (vp, vq) = vs[i];
            let full_m = ZmExt2::mac_scale((vp, vq), kd_sum);
            to_a.push(fp61_sub(vp, vb_p[i]));
            to_a.push(m61_sub(vq, vb_q[i]));
            to_a.push(fp61_sub(full_m.0 .0, mb_p0[i]));
            to_a.push(m61_sub(full_m.0 .1, mb_q0[i]));
            to_a.push(fp61_sub(full_m.1 .0, mb_p1[i]));
            to_a.push(m61_sub(full_m.1 .1, mb_q1[i]));
        }
        const MAX_DEAL_WORDS: usize = 3_072_000; // 24.576 MiB < 64 MiB MAX_FRAME
        for chunk in to_a.chunks(MAX_DEAL_WORDS) {
            p.net.exchange(vec![(a, enc_u64(chunk))], &[], Traffic::Offline);
        }
        Aw { v: vec![(0, 0); n], m: vec![((0, 0), (0, 0)); n] }
    } else {
        let kd = p.key_r::<ZmExt2>(d);
        if me == a {
            const MAX_DEAL_WORDS: usize = 3_072_000;
            let total_words = 6 * n;
            let n_chunks = if total_words == 0 { 1 } else { total_words.div_ceil(MAX_DEAL_WORDS) };
            let mut w = Vec::with_capacity(total_words);
            for _ in 0..n_chunks {
                let raw = p.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
                w.extend(dec_words(&raw).expect("alg3 deal frame"));
            }
            debug_assert_eq!(w.len(), 6 * n);
            let mut v = Vec::with_capacity(n);
            let mut m = Vec::with_capacity(n);
            for i in 0..n {
                let vi = (w[6 * i], w[6 * i + 1]);
                let base = ((w[6 * i + 2], w[6 * i + 3]), (w[6 * i + 4], w[6 * i + 5]));
                v.push(vi);
                m.push(ZmExt2::mac_add(base, ZmExt2::mac_scale(vi, kd)));
            }
            Aw { v, m }
        } else {
            let pair_d = p.pair_seed(d);
            let mut st_b = Stream::new(&pair_d, "alg3/deal/b", c);
            let vb_p: Vec<u64> = (0..n).map(|_| st_b.fp()).collect();
            let vb_q: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
            let mb_p0: Vec<u64> = (0..n).map(|_| st_b.fp()).collect();
            let mb_q0: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
            let mb_p1: Vec<u64> = (0..n).map(|_| st_b.fp()).collect();
            let mb_q1: Vec<u64> = (0..n).map(|_| m61_reduce128(st_b.u128())).collect();
            let mut v = Vec::with_capacity(n);
            let mut m = Vec::with_capacity(n);
            for i in 0..n {
                let vi = (vb_p[i], vb_q[i]);
                let base = ((mb_p0[i], mb_q0[i]), (mb_p1[i], mb_q1[i]));
                v.push(vi);
                m.push(ZmExt2::mac_add(base, ZmExt2::mac_scale(vi, kd)));
            }
            Aw { v, m }
        }
    }
}

/// Deal a fresh authenticated 2-of-2 share of `i128` values from dealer `d` to evaluators `(a, b)`.
fn deal_from_d_offline(p: &mut Party, d: usize, vals: Option<&[i128]>, n: usize) -> Aw<ZmExt2> {
    let zm_vals: Option<Vec<(u64, u64)>> = vals.map(|vs| vs.iter().map(|&v| zm_of_i128(v)).collect());
    deal_from_d_offline_zm(p, d, zm_vals.as_deref(), n)
}

fn push_fliop_mul_check_zm(
    p: &mut Party,
    d: usize,
    a_aw: &Aw<ZmExt2>,
    b_aw: &Aw<ZmExt2>,
    c_aw: &Aw<ZmExt2>,
    a_clear_zm: Option<&[(u64, u64)]>,
    b_clear_zm: Option<&[(u64, u64)]>,
) {
    let me = p.id;
    let a_ext = aw_to_au2ext(a_aw);
    let b_ext = aw_to_au2ext(b_aw);
    let neg_c_ext = aw_to_au2ext(&aw_scale_pub(c_aw, -1));
    let (ap, bp, aq, bq) = if me == d {
        let ac = a_clear_zm.unwrap();
        let bc = b_clear_zm.unwrap();
        (
            Some(ac.iter().map(|v| v.0).collect::<Vec<_>>()),
            Some(bc.iter().map(|v| v.0).collect::<Vec<_>>()),
            Some(ac.iter().map(|v| v.1).collect::<Vec<_>>()),
            Some(bc.iter().map(|v| v.1).collect::<Vec<_>>()),
        )
    } else {
        (None, None, None, None)
    };
    if let Some(ref mut acc) = p.fliop {
        acc.push_product_checks(
            d,
            me,
            &a_ext,
            &b_ext,
            &neg_c_ext,
            1,
            ap.as_deref(),
            bp.as_deref(),
            aq.as_deref(),
            bq.as_deref(),
        );
    }
}

fn push_fliop_mul_check(
    p: &mut Party,
    d: usize,
    a_aw: &Aw<ZmExt2>,
    b_aw: &Aw<ZmExt2>,
    c_aw: &Aw<ZmExt2>,
    a_clear: Option<&[i128]>,
    b_clear: Option<&[i128]>,
) {
    let az: Option<Vec<(u64, u64)>> = a_clear.map(|s| s.iter().map(|&v| zm_of_i128(v)).collect());
    let bz: Option<Vec<(u64, u64)>> = b_clear.map(|s| s.iter().map(|&v| zm_of_i128(v)).collect());
    push_fliop_mul_check_zm(p, d, a_aw, b_aw, c_aw, az.as_deref(), bz.as_deref());
}

/// Push `batch` inner-product equations `<a_b, b_b> - c_b = 0` of uniform `stride` into
/// `FlIopBatchAccumulator` (`0` intermediate product shares dealt!).
fn push_fliop_dot_check_zm(
    p: &mut Party,
    d: usize,
    stride: usize,
    a_aw: &Aw<ZmExt2>,
    b_aw: &Aw<ZmExt2>,
    c_aw: &Aw<ZmExt2>,
    a_clear_zm: Option<&[(u64, u64)]>,
    b_clear_zm: Option<&[(u64, u64)]>,
) {
    let me = p.id;
    let a_ext = aw_to_au2ext(a_aw);
    let b_ext = aw_to_au2ext(b_aw);
    let neg_c_ext = aw_to_au2ext(&aw_scale_pub(c_aw, -1));
    let (ap, bp, aq, bq) = if me == d {
        let ac = a_clear_zm.unwrap();
        let bc = b_clear_zm.unwrap();
        (
            Some(ac.iter().map(|v| v.0).collect::<Vec<_>>()),
            Some(bc.iter().map(|v| v.0).collect::<Vec<_>>()),
            Some(ac.iter().map(|v| v.1).collect::<Vec<_>>()),
            Some(bc.iter().map(|v| v.1).collect::<Vec<_>>()),
        )
    } else {
        (None, None, None, None)
    };
    if let Some(ref mut acc) = p.fliop {
        acc.push_dot_product_checks(
            d,
            me,
            stride,
            &a_ext,
            &b_ext,
            &neg_c_ext,
            1,
            ap.as_deref(),
            bp.as_deref(),
            aq.as_deref(),
            bq.as_deref(),
        );
    }
}

/// Expand `n` silent pair-seeded `(mask_bits - 1)`-bit truncation masks `w_pair` using
/// `dark-pcg-custody`'s depth-20 puncturable `GgmKey` + `NegacyclicNttM61` (`R_{64} = F_{M61}[X]/(X^{64}+1)`)
/// ring-LPN polynomial product (`0` wire bytes!).
fn expand_pcg_pair_trunc_masks(pair_seed: &[u8; 32], call_seq: u64, n: usize, shift: u32, mask_bits: u32) -> (Vec<i128>, Vec<i128>) {
    const RING_LEN: usize = 64;
    thread_local! {
        static NTT64: NegacyclicNttM61 = NegacyclicNttM61::new(6);
    }
    let ggm = GgmKey::new(*pair_seed, 20);
    let leaf_seed = ggm.eval(call_seq & ((1u64 << 20) - 1)).unwrap_or(*pair_seed);
    let mut st_pub = Stream::new(&leaf_seed, "alg3/pcg_ring_a", call_seq);
    let mut st_sec = Stream::new(&leaf_seed, "alg3/pcg_ring_s", call_seq);
    let mut st_hi = Stream::new(&leaf_seed, "alg3/pcg_ring_hi", call_seq);
    let a_poly: Vec<u64> = (0..RING_LEN).map(|_| m61_reduce128(st_pub.u128())).collect();
    let half_mod: u128 = (1u128 << (mask_bits - 1)) - 1;

    let mut w_full = Vec::with_capacity(n);
    let mut q_hi = Vec::with_capacity(n);
    let mut ring_buf = Vec::new();
    let mut r_pos = 0usize;
    for _ in 0..n {
        if r_pos == ring_buf.len() {
            let s_poly: Vec<u64> = (0..RING_LEN).map(|_| m61_reduce128(st_sec.u128())).collect();
            ring_buf = NTT64.with(|ntt| ntt.mul_polys(&a_poly, &s_poly));
            r_pos = 0;
        }
        let lo61 = ring_buf[r_pos] as u128;
        r_pos += 1;
        let hi_pad = st_hi.u128() << 61;
        let w = (lo61 ^ hi_pad) & half_mod;
        w_full.push(w as i128);
        q_hi.push((w >> shift) as i128);
    }
    (w_full, q_hi)
}

/// Fused pair-seeded Silent-PCG bounded-RNS truncation-and-masked-opening (`1` online exchange!):
/// - `(w_a, q_a)` expands locally at `(d, a)` via `GgmKey` + `NegacyclicNttM61` (`0` wire bytes!);
/// - `(w_b, q_b)` expands locally at `(d, b)` via `GgmKey` + `NegacyclicNttM61` (`0` wire bytes!);
/// - `r_full = w_a + w_b` is authenticated in `0` wire bytes via `Party::pair_value_r`;
/// - `r_hi = q_a + q_b` is handed over to `(a, b)` (`0` share at `d`) and **verified in
///   `FlIopBatchAccumulator` via `push_linear_zeros(d, &(r_hi_aw - (qa_3way + qb_3way)))`**, so ANY
///   dealer shift on `r_hi` triggers `MpcError::IdentifiableAbort { culprit: d }`!
/// - When `skip_2of2_handover` is `true` (used for the `16.9M`-element GDN chunk-flush state `S`,
///   whose mask is only consumed as a 3-way share!), even the handover is skipped (`0` offline bytes!).
fn open_trunc_masked_3pc_inner(
    p: &mut Party,
    d: usize,
    z_raw: &Aw<ZmExt2>,
    shift: u32,
    _d_rng: &mut Stream,
    tamper_share: bool,
    tamper_trunc_dealer: bool,
    skip_2of2_handover: bool,
) -> (Option<Vec<i128>>, Aw<ZmExt2>, Option<Vec<i128>>) {
    use std::sync::atomic::{AtomicU64, Ordering};
    thread_local! {
        static TRUNC_SEQ: AtomicU64 = const { AtomicU64::new(0) };
    }
    let n = z_raw.len();
    let me = p.id;
    let (a, b) = ((d + 1) % 3, (d + 2) % 3);
    let seq = TRUNC_SEQ.with(|s| s.fetch_add(1, Ordering::Relaxed)) ^ (p.call_counter() << 24);
    let (bias_bits, mask_bits) = trunc_bits_for_shift(shift);

    let (wa_vec, qa_vec) = if me == d || me == a {
        let sd = p.pair_seed(if me == d { a } else { d });
        expand_pcg_pair_trunc_masks(&sd, seq * 2, n, shift, mask_bits)
    } else {
        (vec![0; n], vec![0; n])
    };
    let (wb_vec, qb_vec) = if me == d || me == b {
        let sd = p.pair_seed(if me == d { b } else { d });
        expand_pcg_pair_trunc_masks(&sd, seq * 2 + 1, n, shift, mask_bits)
    } else {
        (vec![0; n], vec![0; n])
    };

    let wa_zm: Vec<(u64, u64)> = wa_vec.iter().map(|&v| zm_of_i128(v)).collect();
    let wb_zm: Vec<(u64, u64)> = wb_vec.iter().map(|&v| zm_of_i128(v)).collect();
    let qa_zm: Vec<(u64, u64)> = qa_vec.iter().map(|&v| zm_of_i128(v)).collect();
    let qb_zm: Vec<(u64, u64)> = qb_vec.iter().map(|&v| zm_of_i128(v)).collect();

    // `0`-wire-byte 3-way authenticated shares of `r_full = w_a + w_b` and `q_ab = q_a + q_b`!
    let r_full_3way = aw_add(&p.pair_value_r::<ZmExt2>(d, a, &wa_zm), &p.pair_value_r::<ZmExt2>(d, b, &wb_zm));
    let q_ab_3way = aw_add(&p.pair_value_r::<ZmExt2>(d, a, &qa_zm), &p.pair_value_r::<ZmExt2>(d, b, &qb_zm));

    let mut r_hi_clear = if me == d {
        Some((0..n).map(|i| qa_vec[i] + qb_vec[i]).collect::<Vec<i128>>())
    } else {
        None
    };
    if tamper_trunc_dealer && me == d && n > 0 {
        r_hi_clear.as_mut().unwrap()[0] += 512;
    }

    let r_hi_aw = if skip_2of2_handover {
        q_ab_3way
    } else {
        let dealt = deal_from_d_offline(p, d, r_hi_clear.as_deref(), n);
        // Bind `dealt == q_a + q_b` inside `FlIopBatchAccumulator` (`0` quadratic cost, `< 2^-121` soundness)!
        let bind_diff = aw_to_au2ext(&aw_sub(&dealt, &q_ab_3way));
        if let Some(ref mut acc) = p.fliop {
            acc.push_linear_zeros(d, &bind_diff);
        }
        dealt
    };

    let bias: i128 = 1i128 << bias_bits;
    let half_round: i128 = if shift > 0 { 1i128 << (shift - 1) } else { 0 };
    let mut masked = p.add_const_r::<ZmExt2>(&aw_add(z_raw, &r_full_3way), zm_of_i128(bias - half_round));
    if tamper_share && me == a && n > 0 {
        masked.v[0] = ZmExt2::add(masked.v[0], ZmExt2::from_i128(7));
    }
    let (opened, mz) = p.open_any_r::<ZmExt2>(d, &masked, "alg3_open_trunc");
    if me == d {
        (None, r_hi_aw, r_hi_clear)
    } else {
        p.record_r::<ZmExt2>(d, &opened, &mz);
        let bias_tr = bias >> shift;
        let z_tr_hat = opened.iter().map(|&ov| (zm_to_i128(ov) >> shift) - bias_tr).collect();
        (Some(z_tr_hat), r_hi_aw, None)
    }
}

fn open_trunc_masked_3pc(
    p: &mut Party,
    d: usize,
    z_raw: &Aw<ZmExt2>,
    shift: u32,
    d_rng: &mut Stream,
    tamper_share: bool,
) -> (Option<Vec<i128>>, Aw<ZmExt2>, Option<Vec<i128>>) {
    open_trunc_masked_3pc_inner(p, d, z_raw, shift, d_rng, tamper_share, false, false)
}

fn local_masked_mul_3pc(
    p: &Party,
    d: usize,
    u_hat: Option<&[i128]>,
    v_hat: Option<&[i128]>,
    r_u: &Aw<ZmExt2>,
    r_v: &Aw<ZmExt2>,
    r_uv: &Aw<ZmExt2>,
) -> Aw<ZmExt2> {
    let n = r_u.len();
    if p.id == d {
        return Aw { v: vec![(0, 0); n], m: vec![((0, 0), (0, 0)); n] };
    }
    let uh = u_hat.unwrap();
    let vh = v_hat.unwrap();
    let uv_pub: Vec<(u64, u64)> = (0..n).map(|i| zm_mul(zm_of_i128(uh[i]), zm_of_i128(vh[i]))).collect();
    let sub2 = aw_sub(&aw_sub(r_uv, &aw_mul_pub_vec(r_v, uh)), &aw_mul_pub_vec(r_u, vh));
    let (a, b) = ((d + 1) % 3, (d + 2) % 3);
    aw_add(&p.pair_value_r::<ZmExt2>(a, b, &uv_pub), &sub2)
}

#[derive(Clone)]
enum LayerState3pc {
    PowerRetention {
        chunk_size: usize,
        nk: usize,
        nv: usize,
        hd: usize,
        d2: usize,
        s_hat: Option<Vec<Vec<i128>>>,
        r_s_aw: Vec<Aw<ZmExt2>>,
        r_s_clear: Option<Vec<Vec<i128>>>,
        k_buf: Vec<(Option<Vec<i128>>, Aw<ZmExt2>, Option<Vec<i128>>)>,
        v_buf: Vec<(Option<Vec<i128>>, Aw<ZmExt2>, Option<Vec<i128>>)>,
        flushes: usize,
    },
    BpMax {
        k_buf: Vec<(Option<Vec<i128>>, Aw<ZmExt2>, Option<Vec<i128>>)>,
        v_buf: Vec<(Option<Vec<i128>>, Aw<ZmExt2>, Option<Vec<i128>>)>,
    },
}

struct CustodianState3pc {
    pos: usize,
    layers: Vec<LayerState3pc>,
}

impl CustodianState3pc {
    fn new(compiled: &CompiledAlgebraicModel, d: usize, me: usize) -> Self {
        let cfg = &compiled.config;
        let layers = compiled
            .layers
            .iter()
            .map(|l| match l.mixer {
                CompiledMixer::PowerRetention { chunk_size, .. } => {
                    let nk = cfg.linear_num_key_heads;
                    let nv = cfg.linear_num_value_heads;
                    let hd = cfg.linear_head_dim;
                    let d2 = (hd * (hd + 1)) / 2;
                    let zero_aw = Aw { v: vec![(0, 0); hd * d2], m: vec![((0, 0), (0, 0)); hd * d2] };
                    LayerState3pc::PowerRetention {
                        chunk_size,
                        nk,
                        nv,
                        hd,
                        d2,
                        s_hat: (me != d).then(|| (0..nv).map(|_| vec![0i128; hd * d2]).collect()),
                        r_s_aw: (0..nv).map(|_| zero_aw.clone()).collect(),
                        r_s_clear: (me == d).then(|| (0..nv).map(|_| vec![0i128; hd * d2]).collect()),
                        k_buf: Vec::with_capacity(chunk_size),
                        v_buf: Vec::with_capacity(chunk_size),
                        flushes: 0,
                    }
                }
                CompiledMixer::BpMax { .. } => LayerState3pc::BpMax { k_buf: Vec::new(), v_buf: Vec::new() },
            })
            .collect();
        Self { pos: 0, layers }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_layer_3pc(
    p: &mut Party,
    d: usize,
    cfg: &BonsaiConfig,
    layer: &CompiledLayer,
    st: &mut LayerState3pc,
    x_hat: Option<&[i128]>,
    r_x_aw: &Aw<ZmExt2>,
    r_x_clear: Option<&[i128]>,
    pos: usize,
    recip_tab: &VecSplineTable,
    d_rng: &mut Stream,
    tamper: AlgebraicTamper,
    is_tamper_layer: bool,
) -> (Aw<ZmExt2>, u32, usize) {
    let me = p.id;
    let (a, b) = ((d + 1) % 3, (d + 2) % 3);
    let dim = cfg.hidden_size;

    let x_aw = if me == d {
        Aw { v: vec![(0, 0); dim], m: vec![((0, 0), (0, 0)); dim] }
    } else {
        let xh_zm: Vec<(u64, u64)> = x_hat.unwrap().iter().map(|&v| zm_of_i128(v)).collect();
        aw_sub(&p.pair_value_r::<ZmExt2>(a, b, &xh_zm), r_x_aw)
    };

    let (h1_raw, h1_shift) = match (&layer.mixer, st) {
        (
            CompiledMixer::PowerRetention { qkv, gate, ssm_out_folded, gamma, beta_scale, .. },
            LayerState3pc::PowerRetention {
                chunk_size,
                nk,
                nv,
                hd,
                d2,
                s_hat,
                r_s_aw,
                r_s_clear,
                k_buf,
                v_buf,
                flushes,
            },
        ) => {
            let kdim = cfg.key_dim();
            let vdim = cfg.val_dim();
            let inv_sqrt_hd_q = q_i128(1.0 / (*hd as f64).sqrt(), ALG_FRAC);
            let mut v_scales = Vec::with_capacity(vdim);
            for h in 0..*nv {
                v_scales.extend(std::iter::repeat_n(q_i128(beta_scale[h], ALG_FRAC), *hd));
            }
            // Public ternary projections (`0` wire bytes, `0` rounds!).
            let qkv_hat = x_hat.map(|xh| qkv.apply_i128(xh));
            let z_hat_24 = x_hat.map(|xh| gate.apply_i128(xh));
            let r_qkv_clear = r_x_clear.map(|rx| qkv.apply_i128(rx));
            let r_z_clear_24 = r_x_clear.map(|rx| gate.apply_i128(rx));

            let qh_12 = qkv_hat.as_ref().map(|raw| {
                raw[..kdim].iter().map(|&v| (v * inv_sqrt_hd_q) >> (2 * ALG_FRAC)).collect::<Vec<_>>()
            });
            let rq_12_cl = r_qkv_clear.as_ref().map(|raw| {
                raw[..kdim].iter().map(|&v| (v * inv_sqrt_hd_q) >> (2 * ALG_FRAC)).collect::<Vec<_>>()
            });
            let rq_12_aw = deal_from_d_offline(p, d, rq_12_cl.as_deref(), kdim);

            let kh_12 = qkv_hat.as_ref().map(|raw| {
                raw[kdim..2 * kdim].iter().map(|&v| (v * inv_sqrt_hd_q) >> (2 * ALG_FRAC)).collect::<Vec<_>>()
            });
            let rk_12_cl = r_qkv_clear.as_ref().map(|raw| {
                raw[kdim..2 * kdim].iter().map(|&v| (v * inv_sqrt_hd_q) >> (2 * ALG_FRAC)).collect::<Vec<_>>()
            });
            let rk_12_aw = deal_from_d_offline(p, d, rk_12_cl.as_deref(), kdim);

            let vh_12 = qkv_hat.as_ref().map(|raw| {
                raw[2 * kdim..2 * kdim + vdim]
                    .iter()
                    .enumerate()
                    .map(|(idx, &v)| (v * v_scales[idx]) >> (2 * ALG_FRAC))
                    .collect::<Vec<_>>()
            });
            let rv_12_cl = r_qkv_clear.as_ref().map(|raw| {
                raw[2 * kdim..2 * kdim + vdim]
                    .iter()
                    .enumerate()
                    .map(|(idx, &v)| (v * v_scales[idx]) >> (2 * ALG_FRAC))
                    .collect::<Vec<_>>()
            });
            let rv_12_aw = deal_from_d_offline(p, d, rv_12_cl.as_deref(), vdim);

            let zh_12 = z_hat_24.as_ref().map(|raw| raw.iter().map(|&v| v >> ALG_FRAC).collect::<Vec<_>>());
            let rz_12_cl = r_z_clear_24.as_ref().map(|raw| raw.iter().map(|&v| v >> ALG_FRAC).collect::<Vec<_>>());
            let rz_12_aw = deal_from_d_offline(p, d, rz_12_cl.as_deref(), vdim);

            let m_prev = k_buf.len();
            k_buf.push((kh_12.clone(), rk_12_aw.clone(), rk_12_cl.clone()));
            v_buf.push((vh_12.clone(), rv_12_aw.clone(), rv_12_cl.clone()));
            let cur_len = k_buf.len();

            // Local `SPOW_2(q)` (`nk * d2`) and `dot_j` (`cur_len * nk`) (`0` online rounds!).
            let (_, sc_z, two_sc_z) = retention_scales(1.0);
            let mut r_qq_cl = if me == d { Some(Vec::with_capacity(*nk * *d2)) } else { None };
            if let (Some(rq), Some(ref mut dst)) = (&rq_12_cl, &mut r_qq_cl) {
                for kh in 0..*nk {
                    let base = kh * *hd;
                    for i in 0..*hd {
                        let rqi = zm_of_i128(rq[base + i]);
                        dst.push(zm_mul(rqi, rqi));
                        for j in (i + 1)..*hd {
                            let rqj = zm_of_i128(rq[base + j]);
                            dst.push(zm_mul(rqi, rqj));
                        }
                    }
                }
            }
            if is_tamper_layer && tamper == AlgebraicTamper::CorruptOffDiagRqq && me == d && *hd > 1 {
                // Index `1` is `(kh=0, i=0, j=1)` — strictly off-diagonal!
                r_qq_cl.as_mut().unwrap()[1] = zm_add(r_qq_cl.as_ref().unwrap()[1], zm_of_i128(1337));
            }
            let r_qq_aw = deal_from_d_offline_zm(p, d, r_qq_cl.as_deref(), *nk * *d2);
            // Full FLIOP audit across ALL `nk * d2` diagonal AND off-diagonal entries of `r_qq`!
            let mut lhs_qq_idx = Vec::with_capacity(*nk * *d2);
            let mut rhs_qq_idx = Vec::with_capacity(*nk * *d2);
            for kh in 0..*nk {
                let base = kh * *hd;
                for i in 0..*hd {
                    lhs_qq_idx.push(base + i);
                    rhs_qq_idx.push(base + i);
                    for j in (i + 1)..*hd {
                        lhs_qq_idx.push(base + i);
                        rhs_qq_idx.push(base + j);
                    }
                }
            }
            let rq_lhs_cl = rq_12_cl.as_ref().map(|rq| lhs_qq_idx.iter().map(|&i| rq[i]).collect::<Vec<_>>());
            let rq_rhs_cl = rq_12_cl.as_ref().map(|rq| rhs_qq_idx.iter().map(|&i| rq[i]).collect::<Vec<_>>());
            push_fliop_mul_check(
                p,
                d,
                &rq_12_aw.gather(&lhs_qq_idx),
                &rq_12_aw.gather(&rhs_qq_idx),
                &r_qq_aw,
                rq_lhs_cl.as_deref(),
                rq_rhs_cl.as_deref(),
            );

            let phi_q_aw: Aw<ZmExt2> = if *flushes > 0 && me != d {
                let mut phi_q_v = vec![(0u64, 0u64); *nk * *d2];
                let mut phi_q_m = vec![((0u64, 0u64), (0u64, 0u64)); *nk * *d2];
                let qh = qh_12.as_ref().unwrap();
                let mut pub_vals = vec![(0u64, 0u64); *nk * *d2];
                for kh in 0..*nk {
                    let base = kh * *hd;
                    let mut idx = kh * *d2;
                    for i in 0..*hd {
                        let qi = zm_of_i128(qh[base + i]);
                        pub_vals[idx] = zm_mul(zm_mul(qi, qi), sc_z);
                        let c2qi = zm_mul(qi, two_sc_z);
                        phi_q_v[idx] = ZmExt2::sub(
                            ZmExt2::mul(r_qq_aw.v[idx], sc_z),
                            ZmExt2::mul(rq_12_aw.v[base + i], c2qi),
                        );
                        phi_q_m[idx] = ZmExt2::mac_sub(
                            ZmExt2::mac_scale(sc_z, r_qq_aw.m[idx]),
                            ZmExt2::mac_scale(c2qi, rq_12_aw.m[base + i]),
                        );
                        idx += 1;
                        for j in (i + 1)..*hd {
                            let qj = zm_of_i128(qh[base + j]);
                            let qi_twice = zm_mul(qi, two_sc_z);
                            let qj_twice = zm_mul(qj, two_sc_z);
                            pub_vals[idx] = zm_mul(qi_twice, qj);
                            phi_q_v[idx] = ZmExt2::sub(
                                ZmExt2::sub(
                                    ZmExt2::mul(r_qq_aw.v[idx], two_sc_z),
                                    ZmExt2::mul(rq_12_aw.v[base + j], qi_twice),
                                ),
                                ZmExt2::mul(rq_12_aw.v[base + i], qj_twice),
                            );
                            phi_q_m[idx] = ZmExt2::mac_sub(
                                ZmExt2::mac_sub(
                                    ZmExt2::mac_scale(two_sc_z, r_qq_aw.m[idx]),
                                    ZmExt2::mac_scale(qi_twice, rq_12_aw.m[base + j]),
                                ),
                                ZmExt2::mac_scale(qj_twice, rq_12_aw.m[base + i]),
                            );
                            idx += 1;
                        }
                    }
                }
                aw_add(&p.pair_value_r::<ZmExt2>(a, b, &pub_vals), &Aw { v: phi_q_v, m: phi_q_m })
            } else {
                Aw { v: Vec::new(), m: Vec::new() }
            };

            let n_dots = cur_len * *nk;
            let mut r_qk_cl = if me == d { Some(Vec::with_capacity(n_dots)) } else { None };
            let mut rq_dot_aw = Aw { v: Vec::with_capacity(n_dots * *hd), m: Vec::with_capacity(n_dots * *hd) };
            let mut rk_dot_aw = Aw { v: Vec::with_capacity(n_dots * *hd), m: Vec::with_capacity(n_dots * *hd) };
            let mut rq_dot_cl = if me == d { Some(Vec::with_capacity(n_dots * *hd)) } else { None };
            let mut rk_dot_cl = if me == d { Some(Vec::with_capacity(n_dots * *hd)) } else { None };
            for j_idx in 0..cur_len {
                for kh in 0..*nk {
                    let base = kh * *hd;
                    rq_dot_aw.extend(&rq_12_aw.range(base..base + *hd));
                    rk_dot_aw.extend(&k_buf[j_idx].1.range(base..base + *hd));
                    if me == d {
                        let rq = rq_12_cl.as_ref().unwrap();
                        let rkj = k_buf[j_idx].2.as_ref().unwrap();
                        let mut acc = (0u64, 0u64);
                        for i in 0..*hd {
                            let rqi = zm_of_i128(rq[base + i]);
                            let rkji = zm_of_i128(rkj[base + i]);
                            acc = zm_add(acc, zm_mul(rqi, rkji));
                            rq_dot_cl.as_mut().unwrap().push(rqi);
                            rk_dot_cl.as_mut().unwrap().push(rkji);
                        }
                        r_qk_cl.as_mut().unwrap().push(acc);
                    }
                }
            }
            let r_qk_aw = deal_from_d_offline_zm(p, d, r_qk_cl.as_deref(), n_dots);
            push_fliop_dot_check_zm(
                p,
                d,
                *hd,
                &rq_dot_aw,
                &rk_dot_aw,
                &r_qk_aw,
                rq_dot_cl.as_deref(),
                rk_dot_cl.as_deref(),
            );

            let mut dot_aw = Aw { v: vec![(0, 0); n_dots], m: vec![((0, 0), (0, 0)); n_dots] };
            if me != d {
                let qh = qh_12.as_ref().unwrap();
                let mut pub_d = Vec::with_capacity(n_dots);
                let mut acc_v = Vec::with_capacity(n_dots);
                let mut acc_m = Vec::with_capacity(n_dots);
                for j_idx in 0..cur_len {
                    let khj = k_buf[j_idx].0.as_ref().unwrap();
                    let rkj_aw = &k_buf[j_idx].1;
                    for kh in 0..*nk {
                        let base = kh * *hd;
                        let slot = j_idx * *nk + kh;
                        let mut psum = (0u64, 0u64);
                        let mut vv = r_qk_aw.v[slot];
                        let mut mm = r_qk_aw.m[slot];
                        for i in 0..*hd {
                            let qz = zm_of_i128(qh[base + i]);
                            let kz = zm_of_i128(khj[base + i]);
                            psum = zm_add(psum, zm_mul(qz, kz));
                            vv = ZmExt2::sub(ZmExt2::sub(vv, ZmExt2::mul(rkj_aw.v[base + i], qz)), ZmExt2::mul(rq_12_aw.v[base + i], kz));
                            mm = ZmExt2::mac_sub(ZmExt2::mac_sub(mm, ZmExt2::mac_scale(qz, rkj_aw.m[base + i])), ZmExt2::mac_scale(kz, rq_12_aw.m[base + i]));
                        }
                        pub_d.push(psum);
                        acc_v.push(vv);
                        acc_m.push(mm);
                    }
                }
                dot_aw = aw_add(&p.pair_value_r::<ZmExt2>(a, b, &pub_d), &Aw { v: acc_v, m: acc_m });
            }

            let (n_v, h_dim, d2_len) = (*nv, *hd, *d2);

            // Eliminate the 29.2 GB/token `r_s_rz` + `r_phi_rz` outer-product tensors by collapsing
            // `y_state = <S_old, phi_q>` (`vdim` elements at `2^48`) BEFORE Mixer Exchange 2 (`0` extra rounds)!
            let y_state_48_opt: Option<Aw<ZmExt2>> = if *flushes > 0 {
                // The derivative of qᵀ S q uses 2 S everywhere, including
                // the diagonal. The quadratic term counts each diagonal once.
                let mut pair_idx = vec![0usize; h_dim * h_dim];
                let mut d2_scales = Vec::with_capacity(d2_len);
                for i in 0..h_dim {
                    for j in i..h_dim {
                        pair_idx[i * h_dim + j] = d2_scales.len();
                        pair_idx[j * h_dim + i] = d2_scales.len();
                        d2_scales.push(if i == j { sc_z } else { two_sc_z });
                    }
                }

                // `w_sq` (`vdim * h_dim` elements) and `w_sqq` (`vdim` elements), both FLIOP-verified via `push_fliop_dot_check_zm`!
                let mut w_sq_cl = if me == d { Some(vec![(0u64, 0u64); vdim * h_dim]) } else { None };
                let mut w_sqq_cl = if me == d { Some(vec![(0u64, 0u64); vdim]) } else { None };
                let mut mrs_lhs_aw = Aw { v: Vec::with_capacity(vdim * h_dim * h_dim), m: Vec::with_capacity(vdim * h_dim * h_dim) };
                let mut rq_rhs_aw = Aw { v: Vec::with_capacity(vdim * h_dim * h_dim), m: Vec::with_capacity(vdim * h_dim * h_dim) };
                let mut mrs_lhs_cl = if me == d { Some(Vec::with_capacity(vdim * h_dim * h_dim)) } else { None };
                let mut rq_rhs_cl = if me == d { Some(Vec::with_capacity(vdim * h_dim * h_dim)) } else { None };

                let mut rs_flat_aw = Aw { v: Vec::with_capacity(vdim * d2_len), m: Vec::with_capacity(vdim * d2_len) };
                let mut rqq_scaled_aw = Aw { v: Vec::with_capacity(vdim * d2_len), m: Vec::with_capacity(vdim * d2_len) };
                let mut rs_flat_cl = if me == d { Some(Vec::with_capacity(vdim * d2_len)) } else { None };
                let mut rqq_scaled_cl = if me == d { Some(Vec::with_capacity(vdim * d2_len)) } else { None };

                for h in 0..n_v {
                    let kh = h % *nk;
                    let rq_kh_aw = rq_12_aw.range(kh * h_dim..(kh + 1) * h_dim);
                    let rqq_kh_aw = r_qq_aw.range(kh * d2_len..(kh + 1) * d2_len);
                    let mut rqq_kh_sc_v = Vec::with_capacity(d2_len);
                    let mut rqq_kh_sc_m = Vec::with_capacity(d2_len);
                    for k in 0..d2_len {
                        rqq_kh_sc_v.push(ZmExt2::mul(rqq_kh_aw.v[k], d2_scales[k]));
                        rqq_kh_sc_m.push(ZmExt2::mac_scale(d2_scales[k], rqq_kh_aw.m[k]));
                    }
                    let rqq_kh_sc_aw = Aw { v: rqq_kh_sc_v, m: rqq_kh_sc_m };

                    for i in 0..h_dim {
                        let vi = h * h_dim + i;
                        let rs_row_aw = r_s_aw[h].range(i * d2_len..(i + 1) * d2_len);
                        rs_flat_aw.extend(&rs_row_aw);
                        rqq_scaled_aw.extend(&rqq_kh_sc_aw);

                        for m_i in 0..h_dim {
                            for n_i in 0..h_dim {
                                let d_idx = pair_idx[m_i * h_dim + n_i];
                                mrs_lhs_aw.v.push(ZmExt2::mul(rs_row_aw.v[d_idx], two_sc_z));
                                mrs_lhs_aw.m.push(ZmExt2::mac_scale(two_sc_z, rs_row_aw.m[d_idx]));
                            }
                            rq_rhs_aw.extend(&rq_kh_aw);
                        }

                        if me == d {
                            let rs_row = &r_s_clear.as_ref().unwrap()[h][i * d2_len..(i + 1) * d2_len];
                            let rq_kh = &rq_12_cl.as_ref().unwrap()[kh * h_dim..(kh + 1) * h_dim];
                            let rqq_kh = &r_qq_cl.as_ref().unwrap()[kh * d2_len..(kh + 1) * d2_len];
                            let mut acc_qq = (0u64, 0u64);
                            for k in 0..d2_len {
                                let rsk = zm_of_i128(rs_row[k]);
                                let rqqk = zm_mul(rqq_kh[k], d2_scales[k]);
                                acc_qq = zm_add(acc_qq, zm_mul(rsk, rqqk));
                                rs_flat_cl.as_mut().unwrap().push(rsk);
                                rqq_scaled_cl.as_mut().unwrap().push(rqqk);
                            }
                            w_sqq_cl.as_mut().unwrap()[vi] = acc_qq;
                            for m_i in 0..h_dim {
                                let mut acc_sq = (0u64, 0u64);
                                for n_i in 0..h_dim {
                                    let d_idx = pair_idx[m_i * h_dim + n_i];
                                    let lhs_v = zm_mul(zm_of_i128(rs_row[d_idx]), two_sc_z);
                                    let rhs_v = zm_of_i128(rq_kh[n_i]);
                                    acc_sq = zm_add(acc_sq, zm_mul(lhs_v, rhs_v));
                                    mrs_lhs_cl.as_mut().unwrap().push(lhs_v);
                                    rq_rhs_cl.as_mut().unwrap().push(rhs_v);
                                }
                                w_sq_cl.as_mut().unwrap()[vi * h_dim + m_i] = acc_sq;
                            }
                        }
                    }
                }
                let w_sq_aw = deal_from_d_offline_zm(p, d, w_sq_cl.as_deref(), vdim * h_dim);
                let w_sqq_aw = deal_from_d_offline_zm(p, d, w_sqq_cl.as_deref(), vdim);
                push_fliop_dot_check_zm(p, d, h_dim, &mrs_lhs_aw, &rq_rhs_aw, &w_sq_aw, mrs_lhs_cl.as_deref(), rq_rhs_cl.as_deref());
                push_fliop_dot_check_zm(p, d, d2_len, &rs_flat_aw, &rqq_scaled_aw, &w_sqq_aw, rs_flat_cl.as_deref(), rqq_scaled_cl.as_deref());

                let mut ys_v = vec![(0u64, 0u64); vdim];
                let mut ys_m = vec![((0u64, 0u64), (0u64, 0u64)); vdim];
                if me != d {
                    let sh = s_hat.as_ref().unwrap();
                    let qh = qh_12.as_ref().unwrap();
                    for h in 0..n_v {
                        let kh = h % *nk;
                        let qh_kh = &qh[kh * h_dim..(kh + 1) * h_dim];
                        let mut phi_pub = Vec::with_capacity(d2_len);
                        for m_i in 0..h_dim {
                            let qm = zm_of_i128(qh_kh[m_i]);
                            phi_pub.push(zm_mul(zm_mul(qm, qm), sc_z));
                            for n_i in (m_i + 1)..h_dim {
                                let qn = zm_of_i128(qh_kh[n_i]);
                                phi_pub.push(zm_mul(zm_mul(qm, two_sc_z), qn));
                            }
                        }
                        for i in 0..h_dim {
                            let vi = h * h_dim + i;
                            let s_row = &sh[h][i * d2_len..(i + 1) * d2_len];
                            let mut tv = ZmExt2::sub((0, 0), w_sqq_aw.v[vi]);
                            let mut tm = ZmExt2::mac_sub(((0, 0), (0, 0)), w_sqq_aw.m[vi]);
                            for k in 0..d2_len {
                                let shk = zm_of_i128(s_row[k]);
                                let ppk = phi_pub[k];
                                let phi_idx = kh * d2_len + k;
                                let rs_idx = i * d2_len + k;
                                tv = ZmExt2::add(tv, ZmExt2::mul(phi_q_aw.v[phi_idx], shk));
                                tv = ZmExt2::sub(tv, ZmExt2::mul(r_s_aw[h].v[rs_idx], ppk));
                                tm = ZmExt2::mac_add(tm, ZmExt2::mac_scale(shk, phi_q_aw.m[phi_idx]));
                                tm = ZmExt2::mac_sub(tm, ZmExt2::mac_scale(ppk, r_s_aw[h].m[rs_idx]));
                            }
                            for m_i in 0..h_dim {
                                let qm = zm_of_i128(qh_kh[m_i]);
                                let sq_idx = vi * h_dim + m_i;
                                tv = ZmExt2::add(tv, ZmExt2::mul(w_sq_aw.v[sq_idx], qm));
                                tm = ZmExt2::mac_add(tm, ZmExt2::mac_scale(qm, w_sq_aw.m[sq_idx]));
                            }
                            ys_v[vi] = tv;
                            ys_m[vi] = tm;
                        }
                    }
                }
                Some(Aw { v: ys_v, m: ys_m })
            } else {
                None
            };

            // Mixer Exchange 2 (`1` online round!): open truncated `([y_state_hat if flushes>0], dot_hat)`!
            // Online wire drops by `32x` (`vdim + n_dots` elements instead of `nk * d2 + n_dots`!).
            let ys_len = if y_state_48_opt.is_some() { vdim } else { 0 };
            let mut packed_mid = y_state_48_opt.unwrap_or_else(|| Aw { v: Vec::new(), m: Vec::new() });
            packed_mid.extend(&aw_scale_pub(&dot_aw, 1i128 << ALG_FRAC));
            let tamper_trunc = is_tamper_layer && tamper == AlgebraicTamper::CorruptTruncationShift;
            let (mid_hat, r_mid_aw, r_mid_cl) =
                open_trunc_masked_3pc_inner(p, d, &packed_mid, 2 * ALG_FRAC, d_rng, false, tamper_trunc, false);
            let ys_hat = mid_hat.as_ref().map(|v| &v[..ys_len]);
            let dot_hat = mid_hat.as_ref().map(|v| &v[ys_len..]);
            let r_ys_aw = r_mid_aw.range(0..ys_len);
            let r_dot_aw = r_mid_aw.range(ys_len..ys_len + n_dots);
            let r_ys_cl = r_mid_cl.as_ref().map(|v| &v[..ys_len]);
            let r_dot_cl = r_mid_cl.as_ref().map(|v| &v[ys_len..]);

            let mut y_gated_aw = Aw { v: vec![(0, 0); vdim], m: vec![((0, 0), (0, 0)); vdim] };

            if *flushes > 0 {
                // `y_state_24 * z_12` requires ONLY `vdim = 2,048` dealt product shares (`0` `16.9M` tensors!),
                // 100% FLIOP-verified via `push_fliop_mul_check`!
                let r_ysz_cl: Option<Vec<(u64, u64)>> = if me == d {
                    let rys = r_ys_cl.unwrap();
                    let rz = rz_12_cl.as_ref().unwrap();
                    Some((0..vdim).map(|vi| zm_mul(zm_of_i128(rys[vi]), zm_of_i128(rz[vi]))).collect())
                } else {
                    None
                };
                let r_ysz_aw = deal_from_d_offline_zm(p, d, r_ysz_cl.as_deref(), vdim);
                push_fliop_mul_check(p, d, &r_ys_aw, &rz_12_aw, &r_ysz_aw, r_ys_cl, rz_12_cl.as_deref());
                let ysz_36 = local_masked_mul_3pc(p, d, ys_hat, zh_12.as_deref(), &r_ys_aw, &rz_12_aw, &r_ysz_aw);
                let mut g_scales = Vec::with_capacity(vdim);
                for h in 0..n_v {
                    let g_sc = q_i128(gamma[h].powi((m_prev + 1) as i32), ALG_FRAC) << ALG_FRAC;
                    g_scales.extend(std::iter::repeat_n(g_sc, h_dim));
                }
                y_gated_aw = aw_add(&y_gated_aw, &aw_mul_pub_vec(&ysz_36, &g_scales));
            }

            for j_idx in 0..cur_len {
                let exp_pow = (cur_len - 1 - j_idx) as i32;
                let mut m_d2_cl = if me == d { Some(vec![(0u64, 0u64); n_v]) } else { None };
                let mut m_dv_cl = if me == d { Some(vec![(0u64, 0u64); vdim]) } else { None };
                let mut m_dz_cl = if me == d { Some(vec![(0u64, 0u64); vdim]) } else { None };
                let mut m_vz_cl = if me == d { Some(vec![(0u64, 0u64); vdim]) } else { None };
                let mut m_d2v_cl = if me == d { Some(vec![(0u64, 0u64); vdim]) } else { None };
                let mut m_d2z_cl = if me == d { Some(vec![(0u64, 0u64); vdim]) } else { None };
                let mut m_dvz_cl = if me == d { Some(vec![(0u64, 0u64); vdim]) } else { None };
                let mut m_d2vz_cl = if me == d { Some(vec![(0u64, 0u64); vdim]) } else { None };
                if me == d {
                    let rdot = r_dot_cl.unwrap();
                    let rvj = v_buf[j_idx].2.as_ref().unwrap();
                    let rz = rz_12_cl.as_ref().unwrap();
                    for h in 0..n_v {
                        let kh = h % *nk;
                        let rd = zm_of_i128(rdot[j_idx * *nk + kh]);
                        let rd2 = zm_mul(rd, rd);
                        m_d2_cl.as_mut().unwrap()[h] = rd2;
                        for i in 0..h_dim {
                            let vi = h * h_dim + i;
                            let (rv, rzi) = (zm_of_i128(rvj[vi]), zm_of_i128(rz[vi]));
                            let rvz = zm_mul(rv, rzi);
                            m_dv_cl.as_mut().unwrap()[vi] = zm_mul(rd, rv);
                            m_dz_cl.as_mut().unwrap()[vi] = zm_mul(rd, rzi);
                            m_vz_cl.as_mut().unwrap()[vi] = rvz;
                            m_d2v_cl.as_mut().unwrap()[vi] = zm_mul(rd2, rv);
                            m_d2z_cl.as_mut().unwrap()[vi] = zm_mul(rd2, rzi);
                            m_dvz_cl.as_mut().unwrap()[vi] = zm_mul(rd, rvz);
                            m_d2vz_cl.as_mut().unwrap()[vi] = zm_mul(rd2, rvz);
                        }
                    }
                }
                if is_tamper_layer && tamper == AlgebraicTamper::CorruptPowerRetMd2vz && me == d && j_idx == 0 {
                    m_d2vz_cl.as_mut().unwrap()[0] = zm_add(m_d2vz_cl.as_ref().unwrap()[0], zm_of_i128(1337));
                }
                let m_d2_aw = deal_from_d_offline_zm(p, d, m_d2_cl.as_deref(), n_v);
                let m_dv_aw = deal_from_d_offline_zm(p, d, m_dv_cl.as_deref(), vdim);
                let m_dz_aw = deal_from_d_offline_zm(p, d, m_dz_cl.as_deref(), vdim);
                let m_vz_aw = deal_from_d_offline_zm(p, d, m_vz_cl.as_deref(), vdim);
                let m_d2v_aw = deal_from_d_offline_zm(p, d, m_d2v_cl.as_deref(), vdim);
                let m_d2z_aw = deal_from_d_offline_zm(p, d, m_d2z_cl.as_deref(), vdim);
                let m_dvz_aw = deal_from_d_offline_zm(p, d, m_dvz_cl.as_deref(), vdim);
                let m_d2vz_aw = deal_from_d_offline_zm(p, d, m_d2vz_cl.as_deref(), vdim);

                // Full FLIOP verification of ALL 8 degree-4 `PowerRetention` correlations!
                let rd_heads_idx: Vec<usize> = (0..n_v).map(|h| j_idx * *nk + (h % *nk)).collect();
                let rd_heads_aw = r_dot_aw.gather(&rd_heads_idx);
                let rd_heads_cl: Option<Vec<i128>> =
                    r_dot_cl.map(|rd| rd_heads_idx.iter().map(|&idx| rd[idx]).collect());
                let rep_head_to_vdim: Vec<usize> = (0..vdim).map(|vi| vi / h_dim).collect();
                let rd_rep_aw = rd_heads_aw.gather(&rep_head_to_vdim);
                let rd_rep_cl: Option<Vec<i128>> =
                    rd_heads_cl.as_ref().map(|rh| rep_head_to_vdim.iter().map(|&h| rh[h]).collect());
                let md2_rep_aw = m_d2_aw.gather(&rep_head_to_vdim);
                let md2_rep_cl: Option<Vec<(u64, u64)>> =
                    m_d2_cl.as_ref().map(|md2| rep_head_to_vdim.iter().map(|&h| md2[h]).collect());
                let rv_zm_cl: Option<Vec<(u64, u64)>> =
                    v_buf[j_idx].2.as_ref().map(|v| v.iter().map(|&x| zm_of_i128(x)).collect());
                let rz_zm_cl: Option<Vec<(u64, u64)>> =
                    rz_12_cl.as_ref().map(|v| v.iter().map(|&x| zm_of_i128(x)).collect());
                let rd_rep_zm_cl: Option<Vec<(u64, u64)>> =
                    rd_rep_cl.as_ref().map(|v| v.iter().map(|&x| zm_of_i128(x)).collect());

                // (1) `m_d2 == rd^2`
                push_fliop_mul_check(p, d, &rd_heads_aw, &rd_heads_aw, &m_d2_aw, rd_heads_cl.as_deref(), rd_heads_cl.as_deref());
                // (2) `m_dv == rd * rv`
                push_fliop_mul_check(p, d, &rd_rep_aw, &v_buf[j_idx].1, &m_dv_aw, rd_rep_cl.as_deref(), v_buf[j_idx].2.as_deref());
                // (3) `m_dz == rd * rz`
                push_fliop_mul_check(p, d, &rd_rep_aw, &rz_12_aw, &m_dz_aw, rd_rep_cl.as_deref(), rz_12_cl.as_deref());
                // (4) `m_vz == rv * rz`
                push_fliop_mul_check(p, d, &v_buf[j_idx].1, &rz_12_aw, &m_vz_aw, v_buf[j_idx].2.as_deref(), rz_12_cl.as_deref());
                // (5) `m_d2v == m_d2 * rv`
                push_fliop_mul_check_zm(p, d, &md2_rep_aw, &v_buf[j_idx].1, &m_d2v_aw, md2_rep_cl.as_deref(), rv_zm_cl.as_deref());
                // (6) `m_d2z == m_d2 * rz`
                push_fliop_mul_check_zm(p, d, &md2_rep_aw, &rz_12_aw, &m_d2z_aw, md2_rep_cl.as_deref(), rz_zm_cl.as_deref());
                // (7) `m_dvz == rd * m_vz`
                push_fliop_mul_check_zm(p, d, &rd_rep_aw, &m_vz_aw, &m_dvz_aw, rd_rep_zm_cl.as_deref(), m_vz_cl.as_deref());
                // (8) `m_d2vz == m_d2 * m_vz`
                push_fliop_mul_check_zm(p, d, &md2_rep_aw, &m_vz_aw, &m_d2vz_aw, md2_rep_cl.as_deref(), m_vz_cl.as_deref());

                if me != d {
                    let dh_all = dot_hat.unwrap();
                    let vhj = v_buf[j_idx].0.as_ref().unwrap();
                    let rvj_aw = &v_buf[j_idx].1;
                    let zh = zh_12.as_ref().unwrap();
                    let two_z = zm_of_i128(2);
                    let one_z = zm_of_i128(1);
                    let mut pub_j = vec![(0u64, 0u64); vdim];
                    let mut jv = vec![(0u64, 0u64); vdim];
                    let mut jm = vec![((0u64, 0u64), (0u64, 0u64)); vdim];
                    for h in 0..n_v {
                        let kh = h % *nk;
                        let gq = zm_of_i128(q_i128(gamma[h].powi(exp_pow), ALG_FRAC));
                        let dh = zm_of_i128(dh_all[j_idx * *nk + kh]);
                        let dh2 = zm_mul(dh, dh);
                        let two_dh = zm_mul(two_z, dh);
                        let rdot_slot = j_idx * *nk + kh;
                        for i in 0..h_dim {
                            let vi = h * h_dim + i;
                            let (vh, zhi) = (zm_of_i128(vhj[vi]), zm_of_i128(zh[vi]));
                            let vhz = zm_mul(vh, zhi);
                            pub_j[vi] = zm_mul(zm_mul(dh2, vhz), gq);
                            let terms: [((u64, u64), ZmExt2Mac, (u64, u64)); 11] = [
                                (r_dot_aw.v[rdot_slot], r_dot_aw.m[rdot_slot], zm_neg(zm_mul(two_dh, vhz))),
                                (m_d2_aw.v[h], m_d2_aw.m[h], vhz),
                                (rvj_aw.v[vi], rvj_aw.m[vi], zm_neg(zm_mul(dh2, zhi))),
                                (rz_12_aw.v[vi], rz_12_aw.m[vi], zm_neg(zm_mul(dh2, vh))),
                                (m_dv_aw.v[vi], m_dv_aw.m[vi], zm_mul(two_dh, zhi)),
                                (m_dz_aw.v[vi], m_dz_aw.m[vi], zm_mul(two_dh, vh)),
                                (m_vz_aw.v[vi], m_vz_aw.m[vi], dh2),
                                (m_d2v_aw.v[vi], m_d2v_aw.m[vi], zm_neg(zhi)),
                                (m_d2z_aw.v[vi], m_d2z_aw.m[vi], zm_neg(vh)),
                                (m_dvz_aw.v[vi], m_dvz_aw.m[vi], zm_neg(two_dh)),
                                (m_d2vz_aw.v[vi], m_d2vz_aw.m[vi], one_z),
                            ];
                            let mut tv = (0u64, 0u64);
                            let mut tm = ((0u64, 0u64), (0u64, 0u64));
                            for (sv, sm, coef) in terms {
                                let cz = zm_mul(coef, gq);
                                tv = ZmExt2::add(tv, ZmExt2::mul(sv, cz));
                                tm = ZmExt2::mac_add(tm, ZmExt2::mac_scale(cz, sm));
                            }
                            jv[vi] = tv;
                            jm[vi] = tm;
                        }
                    }
                    y_gated_aw = aw_add(&y_gated_aw, &aw_add(&p.pair_value_r::<ZmExt2>(a, b, &pub_j), &Aw { v: jv, m: jm }));
                }
            }

            let gated_ord = if cfg.gdn_v_grouped && cfg.gdn_gqa_ratio() > 1 {
                let mut idx_map = Vec::with_capacity(vdim);
                for dst_h in 0..n_v {
                    let src_h = cfg.gdn_ssm_out_src_head(dst_h);
                    for i in 0..h_dim {
                        idx_map.push(src_h * h_dim + i);
                    }
                }
                y_gated_aw.gather(&idx_map)
            } else {
                y_gated_aw
            };
            let attn_out_72 = ssm_out_folded.apply_aw_zm(&gated_ord);
            let h1_raw_72 = aw_add(&aw_scale_pub(&x_aw, 1i128 << (5 * ALG_FRAC)), &attn_out_72);

            if k_buf.len() == *chunk_size {
                let w_c = *chunk_size;
                let two_z = zm_of_i128(2);

                // 1) Deal & FLIOP-verify `r_k2` (`w_c * nk * d2_len` elements, shared across grouped heads) ONCE!
                let n_rk2_all = w_c * *nk * d2_len;
                let mut r_k2_all_cl = if me == d { Some(Vec::with_capacity(n_rk2_all)) } else { None };
                let mut rk_lhs_aw = Aw { v: Vec::with_capacity(n_rk2_all), m: Vec::with_capacity(n_rk2_all) };
                let mut rk_rhs_aw = Aw { v: Vec::with_capacity(n_rk2_all), m: Vec::with_capacity(n_rk2_all) };
                let mut rk_lhs_cl = if me == d { Some(Vec::with_capacity(n_rk2_all)) } else { None };
                let mut rk_rhs_cl = if me == d { Some(Vec::with_capacity(n_rk2_all)) } else { None };
                for j_idx in 0..w_c {
                    let rkj_aw = &k_buf[j_idx].1;
                    for kh in 0..*nk {
                        let base = kh * h_dim;
                        for a_i in 0..h_dim {
                            for b_i in a_i..h_dim {
                                rk_lhs_aw.v.push(ZmExt2::mul(rkj_aw.v[base + a_i], sc_z));
                                rk_lhs_aw.m.push(ZmExt2::mac_scale(sc_z, rkj_aw.m[base + a_i]));
                                rk_rhs_aw.v.push(rkj_aw.v[base + b_i]);
                                rk_rhs_aw.m.push(rkj_aw.m[base + b_i]);
                            }
                        }
                        if me == d {
                            let rkj = &k_buf[j_idx].2.as_ref().unwrap()[base..base + h_dim];
                            for a_i in 0..h_dim {
                                let rka = zm_of_i128(rkj[a_i]);
                                let lhs = zm_mul(rka, sc_z);
                                for &rk in &rkj[a_i..] {
                                    let rkb = zm_of_i128(rk);
                                    r_k2_all_cl.as_mut().unwrap().push(zm_mul(lhs, rkb));
                                    rk_lhs_cl.as_mut().unwrap().push(lhs);
                                    rk_rhs_cl.as_mut().unwrap().push(rkb);
                                }
                            }
                        }
                    }
                }
                let r_k2_all_aw = deal_from_d_offline_zm(p, d, r_k2_all_cl.as_deref(), n_rk2_all);
                push_fliop_mul_check_zm(
                    p,
                    d,
                    &rk_lhs_aw,
                    &rk_rhs_aw,
                    &r_k2_all_aw,
                    rk_lhs_cl.as_deref(),
                    rk_rhs_cl.as_deref(),
                );

                // 2) Collapse `vk_cl` (`32x` reduction: sum `gamma_h^{W-1-j} r_{v,j} \otimes r_{k2,j}` across `j=0..W`!)
                //    and verify BOTH `r_vk_all` (`w_c * n_v * h_dim^2`) AND `vk2_sum` (`n_v * h_dim * d2_len`) in FLIOP!
                let n_rvk_all = w_c * n_v * h_dim * h_dim;
                let mut r_vk_all_cl = if me == d { Some(Vec::with_capacity(n_rvk_all)) } else { None };
                let mut rvk_l_aw = Aw { v: Vec::with_capacity(n_rvk_all), m: Vec::with_capacity(n_rvk_all) };
                let mut rvk_r_aw = Aw { v: Vec::with_capacity(n_rvk_all), m: Vec::with_capacity(n_rvk_all) };
                let mut rvk_l_cl = if me == d { Some(Vec::with_capacity(n_rvk_all)) } else { None };
                let mut rvk_r_cl = if me == d { Some(Vec::with_capacity(n_rvk_all)) } else { None };
                for j_idx in 0..w_c {
                    let rkj_aw = &k_buf[j_idx].1;
                    let rvj_aw = &v_buf[j_idx].1;
                    for h in 0..n_v {
                        let kh = h % *nk;
                        for i in 0..h_dim {
                            for m_i in 0..h_dim {
                                rvk_l_aw.v.push(rvj_aw.v[h * h_dim + i]);
                                rvk_l_aw.m.push(rvj_aw.m[h * h_dim + i]);
                                rvk_r_aw.v.push(rkj_aw.v[kh * h_dim + m_i]);
                                rvk_r_aw.m.push(rkj_aw.m[kh * h_dim + m_i]);
                            }
                        }
                        if me == d {
                            let rkj = &k_buf[j_idx].2.as_ref().unwrap()[kh * h_dim..(kh + 1) * h_dim];
                            let rvj = &v_buf[j_idx].2.as_ref().unwrap()[h * h_dim..(h + 1) * h_dim];
                            for i in 0..h_dim {
                                let rvi = zm_of_i128(rvj[i]);
                                for m_i in 0..h_dim {
                                    let rkm = zm_of_i128(rkj[m_i]);
                                    r_vk_all_cl.as_mut().unwrap().push(zm_mul(rvi, rkm));
                                    rvk_l_cl.as_mut().unwrap().push(rvi);
                                    rvk_r_cl.as_mut().unwrap().push(rkm);
                                }
                            }
                        }
                    }
                }
                let r_vk_all_aw = deal_from_d_offline_zm(p, d, r_vk_all_cl.as_deref(), n_rvk_all);
                push_fliop_mul_check_zm(p, d, &rvk_l_aw, &rvk_r_aw, &r_vk_all_aw, rvk_l_cl.as_deref(), rvk_r_cl.as_deref());

                let head_state_len = h_dim * d2_len;
                let total_state_len = n_v * head_state_len;
                let mut vk2_sum_cl = if me == d { Some(vec![(0u64, 0u64); total_state_len]) } else { None };
                let mut vk2_dot_l_aw = Aw { v: Vec::with_capacity(total_state_len * w_c), m: Vec::with_capacity(total_state_len * w_c) };
                let mut vk2_dot_r_aw = Aw { v: Vec::with_capacity(total_state_len * w_c), m: Vec::with_capacity(total_state_len * w_c) };
                let mut vk2_dot_l_cl = if me == d { Some(Vec::with_capacity(total_state_len * w_c)) } else { None };
                let mut vk2_dot_r_cl = if me == d { Some(Vec::with_capacity(total_state_len * w_c)) } else { None };
                for h in 0..n_v {
                    let kh = h % *nk;
                    let gjs: Vec<(u64, u64)> = (0..w_c)
                        .map(|j_idx| zm_of_i128(q_i128(gamma[h].powi((w_c - 1 - j_idx) as i32), ALG_FRAC)))
                        .collect();
                    for i in 0..h_dim {
                        for d_i in 0..d2_len {
                            let mut acc_sum = (0u64, 0u64);
                            for j_idx in 0..w_c {
                                let gj = gjs[j_idx];
                                let rv_aw = &v_buf[j_idx].1;
                                let rk2_idx = (j_idx * *nk + kh) * d2_len + d_i;
                                vk2_dot_l_aw.v.push(ZmExt2::mul(rv_aw.v[h * h_dim + i], gj));
                                vk2_dot_l_aw.m.push(ZmExt2::mac_scale(gj, rv_aw.m[h * h_dim + i]));
                                vk2_dot_r_aw.v.push(r_k2_all_aw.v[rk2_idx]);
                                vk2_dot_r_aw.m.push(r_k2_all_aw.m[rk2_idx]);
                                if me == d {
                                    let rvi = zm_mul(zm_of_i128(v_buf[j_idx].2.as_ref().unwrap()[h * h_dim + i]), gj);
                                    let rk2v = r_k2_all_cl.as_ref().unwrap()[rk2_idx];
                                    acc_sum = zm_add(acc_sum, zm_mul(rvi, rk2v));
                                    vk2_dot_l_cl.as_mut().unwrap().push(rvi);
                                    vk2_dot_r_cl.as_mut().unwrap().push(rk2v);
                                }
                            }
                            if me == d {
                                vk2_sum_cl.as_mut().unwrap()[h * head_state_len + i * d2_len + d_i] = acc_sum;
                            }
                        }
                    }
                }
                let vk2_sum_aw = deal_from_d_offline_zm(p, d, vk2_sum_cl.as_deref(), total_state_len);
                push_fliop_dot_check_zm(
                    p,
                    d,
                    w_c,
                    &vk2_dot_l_aw,
                    &vk2_dot_r_aw,
                    &vk2_sum_aw,
                    vk2_dot_l_cl.as_deref(),
                    vk2_dot_r_cl.as_deref(),
                );

                // The accumulator now owns its copies. Release these originals
                // before allocating the batched state and truncation artifacts.
                drop((vk2_dot_l_aw, vk2_dot_r_aw, vk2_dot_l_cl, vk2_dot_r_cl));

                // 3) Assemble `s_new_all` across ALL `n_v` heads and open in **1 BATCHED EXCHANGE PER LAYER**
                //    (`18` exchanges across 18 GDN layers instead of `288` sequential exchanges!)!
                let mut s_new_all = Aw {
                    v: Vec::with_capacity(total_state_len),
                    m: Vec::with_capacity(total_state_len),
                };
                for h in 0..n_v {
                    let kh = h % *nk;
                    let g_w = q_i128(gamma[h].powi(w_c as i32), ALG_FRAC);
                    let mut s_new_60 = if me == d {
                        Aw { v: vec![(0, 0); head_state_len], m: vec![((0, 0), (0, 0)); head_state_len] }
                    } else {
                        let s_pub: Vec<(u64, u64)> = s_hat.as_ref().unwrap()[h].iter().map(|&v| zm_of_i128(v)).collect();
                        let s_old = aw_sub(&p.pair_value_r::<ZmExt2>(a, b, &s_pub), &r_s_aw[h]);
                        let base_s = aw_scale_pub(&s_old, g_w << (3 * ALG_FRAC));
                        aw_sub(&base_s, &vk2_sum_aw.range(h * head_state_len..(h + 1) * head_state_len))
                    };
                    if me != d {
                        for j_idx in 0..w_c {
                            let gj = zm_of_i128(q_i128(gamma[h].powi((w_c - 1 - j_idx) as i32), ALG_FRAC));
                            let khj = &k_buf[j_idx].0.as_ref().unwrap()[kh * h_dim..(kh + 1) * h_dim];
                            let vhj = &v_buf[j_idx].0.as_ref().unwrap()[h * h_dim..(h + 1) * h_dim];
                            let rkj_aw = &k_buf[j_idx].1;
                            let rvj_aw = &v_buf[j_idx].1;
                            let rk2_off = (j_idx * *nk + kh) * d2_len;
                            let rvk_off = (j_idx * n_v + h) * h_dim * h_dim;
                            let khz: Vec<(u64, u64)> = khj.iter().map(|&v| zm_of_i128(v)).collect();
                            let vhz: Vec<(u64, u64)> = vhj.iter().map(|&v| zm_of_i128(v)).collect();
                            let sc_g = zm_mul(sc_z, gj);
                            let mut pub_s = vec![(0u64, 0u64); head_state_len];
                            let mut sv = vec![(0u64, 0u64); head_state_len];
                            let mut sm = vec![((0u64, 0u64), (0u64, 0u64)); head_state_len];
                            for i in 0..h_dim {
                                let vhi = vhz[i];
                                let mut d_i = 0usize;
                                for a_i in 0..h_dim {
                                    let ka = khz[a_i];
                                    let ka2_g = zm_mul(zm_mul(ka, ka), sc_g);
                                    let flat = i * d2_len + d_i;
                                    pub_s[flat] = zm_mul(vhi, ka2_g);
                                    let c_rv = zm_neg(ka2_g);
                                    let c_rk = zm_neg(zm_mul(zm_mul(two_z, zm_mul(vhi, ka)), sc_g));
                                    let c_k2 = zm_mul(vhi, gj);
                                    let c_vk = zm_mul(zm_mul(two_z, ka), sc_g);
                                    sv[flat] = ZmExt2::add(
                                        ZmExt2::add(ZmExt2::mul(rvj_aw.v[h * h_dim + i], c_rv), ZmExt2::mul(rkj_aw.v[kh * h_dim + a_i], c_rk)),
                                        ZmExt2::add(ZmExt2::mul(r_k2_all_aw.v[rk2_off + d_i], c_k2), ZmExt2::mul(r_vk_all_aw.v[rvk_off + i * h_dim + a_i], c_vk)),
                                    );
                                    sm[flat] = ZmExt2::mac_add(
                                        ZmExt2::mac_add(ZmExt2::mac_scale(c_rv, rvj_aw.m[h * h_dim + i]), ZmExt2::mac_scale(c_rk, rkj_aw.m[kh * h_dim + a_i])),
                                        ZmExt2::mac_add(ZmExt2::mac_scale(c_k2, r_k2_all_aw.m[rk2_off + d_i]), ZmExt2::mac_scale(c_vk, r_vk_all_aw.m[rvk_off + i * h_dim + a_i])),
                                    );
                                    d_i += 1;
                                    for b_i in (a_i + 1)..h_dim {
                                        let kb = khz[b_i];
                                        let kakb_g = zm_mul(zm_mul(ka, kb), sc_g);
                                        let flat = i * d2_len + d_i;
                                        pub_s[flat] = zm_mul(vhi, kakb_g);
                                        let c_rv = zm_neg(kakb_g);
                                        let c_rkb = zm_neg(zm_mul(zm_mul(vhi, ka), sc_g));
                                        let c_rka = zm_neg(zm_mul(zm_mul(vhi, kb), sc_g));
                                        let c_k2 = zm_mul(vhi, gj);
                                        let c_vkb = zm_mul(ka, sc_g);
                                        let c_vka = zm_mul(kb, sc_g);
                                        sv[flat] = ZmExt2::add(
                                            ZmExt2::add(
                                                ZmExt2::mul(rvj_aw.v[h * h_dim + i], c_rv),
                                                ZmExt2::add(ZmExt2::mul(rkj_aw.v[kh * h_dim + b_i], c_rkb), ZmExt2::mul(rkj_aw.v[kh * h_dim + a_i], c_rka)),
                                            ),
                                            ZmExt2::add(
                                                ZmExt2::mul(r_k2_all_aw.v[rk2_off + d_i], c_k2),
                                                ZmExt2::add(ZmExt2::mul(r_vk_all_aw.v[rvk_off + i * h_dim + b_i], c_vkb), ZmExt2::mul(r_vk_all_aw.v[rvk_off + i * h_dim + a_i], c_vka)),
                                            ),
                                        );
                                        sm[flat] = ZmExt2::mac_add(
                                            ZmExt2::mac_add(
                                                ZmExt2::mac_scale(c_rv, rvj_aw.m[h * h_dim + i]),
                                                ZmExt2::mac_add(ZmExt2::mac_scale(c_rkb, rkj_aw.m[kh * h_dim + b_i]), ZmExt2::mac_scale(c_rka, rkj_aw.m[kh * h_dim + a_i])),
                                            ),
                                            ZmExt2::mac_add(
                                                ZmExt2::mac_scale(c_k2, r_k2_all_aw.m[rk2_off + d_i]),
                                                ZmExt2::mac_add(ZmExt2::mac_scale(c_vkb, r_vk_all_aw.m[rvk_off + i * h_dim + b_i]), ZmExt2::mac_scale(c_vka, r_vk_all_aw.m[rvk_off + i * h_dim + a_i])),
                                            ),
                                        );
                                        d_i += 1;
                                    }
                                }
                            }
                            s_new_60 = aw_add(&s_new_60, &aw_add(&p.pair_value_r::<ZmExt2>(a, b, &pub_s), &Aw { v: sv, m: sm }));
                        }
                    }
                    s_new_all.extend(&s_new_60);
                }

                // ONE SINGLE BATCHED EXCHANGE across all `n_v` heads!
                let (sh_new_all, rs_new_all_aw, rs_new_all_cl) =
                    open_trunc_masked_3pc(p, d, &s_new_all, 4 * ALG_FRAC, d_rng, false);
                for h in 0..n_v {
                    let lo = h * head_state_len;
                    let hi = lo + head_state_len;
                    if let (Some(dst), Some(ref src)) = (s_hat.as_mut(), &sh_new_all) {
                        dst[h] = src[lo..hi].to_vec();
                    }
                    r_s_aw[h] = rs_new_all_aw.range(lo..hi);
                    if let (Some(dst), Some(ref src)) = (r_s_clear.as_mut(), &rs_new_all_cl) {
                        dst[h] = src[lo..hi].to_vec();
                    }
                }
                k_buf.clear();
                v_buf.clear();
                *flushes += 1;
            }
            (h1_raw_72, 5 * ALG_FRAC)
        }
        (
            CompiledMixer::BpMax { shift_c, q, k, v, o, q_norm, k_norm, bpmax_rd },
            LayerState3pc::BpMax { k_buf, v_buf },
        ) => {
            let (nh, nkv, ahd, gqa) = (cfg.num_attention_heads, cfg.num_key_value_heads, cfg.head_dim, cfg.attn_gqa_ratio());
            let qg_hat = x_hat.map(|xh| q.apply_i128(xh));
            let k_hat_raw = x_hat.map(|xh| k.apply_i128(xh));
            let v_hat_raw = x_hat.map(|xh| v.apply_i128(xh));
            let r_qg_cl = r_x_clear.map(|rx| q.apply_i128(rx));
            let r_k_cl_raw = r_x_clear.map(|rx| k.apply_i128(rx));
            let r_v_cl_raw = r_x_clear.map(|rx| v.apply_i128(rx));

            let split_qg = |raw: &[i128]| -> (Vec<i128>, Vec<i128>) {
                let mut qv = vec![0i128; nh * ahd];
                let mut gv = vec![0i128; nh * ahd];
                for h in 0..nh {
                    for d_i in 0..ahd {
                        let qn = q_i128(f64::from(q_norm[d_i]), ALG_FRAC);
                        qv[h * ahd + d_i] = (raw[2 * h * ahd + d_i] * qn) >> (2 * ALG_FRAC);
                        gv[h * ahd + d_i] = raw[(2 * h + 1) * ahd + d_i] >> ALG_FRAC;
                    }
                }
                (apply_partial_rope_i128(&qv, nh, ahd, cfg.rotary_dim, cfg.rope_theta, pos), gv)
            };
            let norm_rope_k = |raw: &[i128]| -> Vec<i128> {
                let mut kv = vec![0i128; nkv * ahd];
                for h in 0..nkv {
                    for d_i in 0..ahd {
                        let kn = q_i128(f64::from(k_norm[d_i]), ALG_FRAC);
                        kv[h * ahd + d_i] = (raw[h * ahd + d_i] * kn) >> (2 * ALG_FRAC);
                    }
                }
                apply_partial_rope_i128(&kv, nkv, ahd, cfg.rotary_dim, cfg.rope_theta, pos)
            };

            let (qh_12, gh_12) = match &qg_hat {
                Some(r) => { let (q1, g1) = split_qg(r); (Some(q1), Some(g1)) }
                None => (None, None),
            };
            let (rq_12_cl, rg_12_cl) = match &r_qg_cl {
                Some(r) => { let (q1, g1) = split_qg(r); (Some(q1), Some(g1)) }
                None => (None, None),
            };
            let kh_12 = k_hat_raw.as_ref().map(|r| norm_rope_k(r));
            let rk_12_cl = r_k_cl_raw.as_ref().map(|r| norm_rope_k(r));
            let vh_12 = v_hat_raw.as_ref().map(|r| r.iter().map(|&x| x >> ALG_FRAC).collect::<Vec<_>>());
            let rv_12_cl = r_v_cl_raw.as_ref().map(|r| r.iter().map(|&x| x >> ALG_FRAC).collect::<Vec<_>>());

            let rq_12_aw = deal_from_d_offline(p, d, rq_12_cl.as_deref(), nh * ahd);
            let rk_12_aw = deal_from_d_offline(p, d, rk_12_cl.as_deref(), nkv * ahd);
            let rv_12_aw = deal_from_d_offline(p, d, rv_12_cl.as_deref(), nkv * ahd);

            k_buf.push((kh_12.clone(), rk_12_aw.clone(), rk_12_cl.clone()));
            v_buf.push((vh_12.clone(), rv_12_aw.clone(), rv_12_cl.clone()));
            let seq_len = k_buf.len();

            let n_scores = nh * seq_len;
            let inv_sqrt_ahd = 1.0 / (ahd as f64).sqrt();
            let inv_rd_4th: Vec<f64> = (0..nh)
                .map(|h| f64::from(bpmax_rd.get(h).copied().unwrap_or(64.0)).max(1e-6).powf(-0.25))
                .collect();

            let mut r_qk_cl = if me == d { Some(Vec::with_capacity(n_scores)) } else { None };
            let mut bp_rq_dot_aw = Aw { v: Vec::with_capacity(n_scores * ahd), m: Vec::with_capacity(n_scores * ahd) };
            let mut bp_rk_dot_aw = Aw { v: Vec::with_capacity(n_scores * ahd), m: Vec::with_capacity(n_scores * ahd) };
            let mut bp_rq_dot_cl = if me == d { Some(Vec::with_capacity(n_scores * ahd)) } else { None };
            let mut bp_rk_dot_cl = if me == d { Some(Vec::with_capacity(n_scores * ahd)) } else { None };
            for h in 0..nh {
                let kvh = h / gqa;
                for s in 0..seq_len {
                    bp_rq_dot_aw.extend(&rq_12_aw.range(h * ahd..(h + 1) * ahd));
                    bp_rk_dot_aw.extend(&k_buf[s].1.range(kvh * ahd..(kvh + 1) * ahd));
                    if me == d {
                        let rq = rq_12_cl.as_ref().unwrap();
                        let rks = k_buf[s].2.as_ref().unwrap();
                        let mut acc = (0u64, 0u64);
                        for d_i in 0..ahd {
                            let rqi = zm_of_i128(rq[h * ahd + d_i]);
                            let rki = zm_of_i128(rks[kvh * ahd + d_i]);
                            acc = zm_add(acc, zm_mul(rqi, rki));
                            bp_rq_dot_cl.as_mut().unwrap().push(rqi);
                            bp_rk_dot_cl.as_mut().unwrap().push(rki);
                        }
                        r_qk_cl.as_mut().unwrap().push(acc);
                    }
                }
            }
            let r_qk_aw = deal_from_d_offline_zm(p, d, r_qk_cl.as_deref(), n_scores);
            push_fliop_dot_check_zm(
                p,
                d,
                ahd,
                &bp_rq_dot_aw,
                &bp_rk_dot_aw,
                &r_qk_aw,
                bp_rq_dot_cl.as_deref(),
                bp_rk_dot_cl.as_deref(),
            );

            let mut u_aw_36 = Aw { v: vec![(0, 0); n_scores], m: vec![((0, 0), (0, 0)); n_scores] };
            if me != d {
                let qh = qh_12.as_ref().unwrap();
                let mut pub_u = Vec::with_capacity(n_scores);
                let mut uv = Vec::with_capacity(n_scores);
                let mut um = Vec::with_capacity(n_scores);
                for h in 0..nh {
                    let kvh = h / gqa;
                    let az = zm_of_i128(q_i128(inv_sqrt_ahd * inv_rd_4th[h], ALG_FRAC));
                    let shift_z = zm_of_i128(q_i128(*shift_c * inv_rd_4th[h], 3 * ALG_FRAC));
                    for s in 0..seq_len {
                        let khs = k_buf[s].0.as_ref().unwrap();
                        let rks_aw = &k_buf[s].1;
                        let slot = h * seq_len + s;
                        let mut psum = (0u64, 0u64);
                        let mut tv = r_qk_aw.v[slot];
                        let mut tm = r_qk_aw.m[slot];
                        for d_i in 0..ahd {
                            let (qz, kz) = (zm_of_i128(qh[h * ahd + d_i]), zm_of_i128(khs[kvh * ahd + d_i]));
                            psum = zm_add(psum, zm_mul(qz, kz));
                            tv = ZmExt2::sub(ZmExt2::sub(tv, ZmExt2::mul(rks_aw.v[kvh * ahd + d_i], qz)), ZmExt2::mul(rq_12_aw.v[h * ahd + d_i], kz));
                            tm = ZmExt2::mac_sub(ZmExt2::mac_sub(tm, ZmExt2::mac_scale(qz, rks_aw.m[kvh * ahd + d_i])), ZmExt2::mac_scale(kz, rq_12_aw.m[h * ahd + d_i]));
                        }
                        pub_u.push(zm_add(zm_mul(psum, az), shift_z));
                        uv.push(ZmExt2::mul(tv, az));
                        um.push(ZmExt2::mac_scale(az, tm));
                    }
                }
                u_aw_36 = aw_add(&p.pair_value_r::<ZmExt2>(a, b, &pub_u), &Aw { v: uv, m: um });
            }

                let (u_hat_opt, r_u_aw, r_u_cl) = open_trunc_masked_3pc(p, d, &u_aw_36, 3 * ALG_FRAC - BPMAX_U_FRAC, d_rng, false);
            let g_aff_hat = gh_12.as_ref().map(|g| g.iter().map(|&x| (1i128 << (ALG_FRAC - 1)) + (x >> 2)).collect::<Vec<_>>());
            let r_gaff_cl = rg_12_cl.as_ref().map(|g| g.iter().map(|&x| x >> 2).collect::<Vec<_>>());
            let r_gaff_aw = deal_from_d_offline(p, d, r_gaff_cl.as_deref(), nh * ahd);

            let mut gated_aw = Aw { v: vec![(0, 0); nh * ahd], m: vec![((0, 0), (0, 0)); nh * ahd] };
            for s in 0..seq_len {
                let mut r_uk_cl = if me == d { Some(vec![[(0u64, 0u64); 5]; nh]) } else { None };
                let mut r_uk_v_cl = if me == d { Some(vec![vec![(0u64, 0u64); nh * ahd]; 5]) } else { None };
                let mut r_uk_g_cl = if me == d { Some(vec![vec![(0u64, 0u64); nh * ahd]; 5]) } else { None };
                let mut r_uk_vg_cl = if me == d { Some(vec![vec![(0u64, 0u64); nh * ahd]; 5]) } else { None };
                if me == d {
                    let ru = r_u_cl.as_ref().unwrap();
                    let rvs = v_buf[s].2.as_ref().unwrap();
                    let rga = r_gaff_cl.as_ref().unwrap();
                    let one_z = zm_of_i128(1);
                    for h in 0..nh {
                        let kvh = h / gqa;
                        let r0 = zm_of_i128(ru[h * seq_len + s]);
                        let r2 = zm_mul(r0, r0);
                        let r3 = zm_mul(r2, r0);
                        let r4 = zm_mul(r2, r2);
                        let pows = [one_z, r0, r2, r3, r4];
                        r_uk_cl.as_mut().unwrap()[h] = pows;
                        for d_i in 0..ahd {
                            let idx = h * ahd + d_i;
                            let (rv, rg) = (zm_of_i128(rvs[kvh * ahd + d_i]), zm_of_i128(rga[idx]));
                            let rvg = zm_mul(rv, rg);
                            for k_p in 0..5 {
                                r_uk_v_cl.as_mut().unwrap()[k_p][idx] = zm_mul(pows[k_p], rv);
                                r_uk_g_cl.as_mut().unwrap()[k_p][idx] = zm_mul(pows[k_p], rg);
                                r_uk_vg_cl.as_mut().unwrap()[k_p][idx] = zm_mul(pows[k_p], rvg);
                            }
                        }
                    }
                }
                let mut uk_aw = Vec::with_capacity(5);
                let mut uk_v_aw = Vec::with_capacity(5);
                let mut uk_g_aw = Vec::with_capacity(5);
                let mut uk_vg_aw = Vec::with_capacity(5);
                for k_p in 0..5 {
                    let flat_uk: Option<Vec<(u64, u64)>> = r_uk_cl.as_ref().map(|v| v.iter().map(|arr| arr[k_p]).collect());
                    uk_aw.push(deal_from_d_offline_zm(p, d, flat_uk.as_deref(), nh));
                    uk_v_aw.push(deal_from_d_offline_zm(p, d, r_uk_v_cl.as_ref().map(|v| v[k_p].as_slice()), nh * ahd));
                    uk_g_aw.push(deal_from_d_offline_zm(p, d, r_uk_g_cl.as_ref().map(|v| v[k_p].as_slice()), nh * ahd));
                    uk_vg_aw.push(deal_from_d_offline_zm(p, d, r_uk_vg_cl.as_ref().map(|v| v[k_p].as_slice()), nh * ahd));
                }
                // Full FLIOP verification of ALL `BpMaxP4` degree-6 correlations!
                let ru_s_idx: Vec<usize> = (0..nh).map(|h| h * seq_len + s).collect();
                let ru_s_aw = r_u_aw.gather(&ru_s_idx);
                let ru_s_cl: Option<Vec<i128>> = r_u_cl.as_ref().map(|v| ru_s_idx.iter().map(|&i| v[i]).collect());
                let ru_s_zm: Option<Vec<(u64, u64)>> = ru_s_cl.as_ref().map(|v| v.iter().map(|&x| zm_of_i128(x)).collect());
                let r2_zm: Option<Vec<(u64, u64)>> = r_uk_cl.as_ref().map(|v| v.iter().map(|arr| arr[2]).collect());
                let kv_expand_idx: Vec<usize> = (0..nh * ahd).map(|idx| ((idx / ahd) / gqa) * ahd + (idx % ahd)).collect();
                let rv_exp_aw = v_buf[s].1.gather(&kv_expand_idx);
                let rv_exp_zm: Option<Vec<(u64, u64)>> = v_buf[s].2.as_ref().map(|v| kv_expand_idx.iter().map(|&i| zm_of_i128(v[i])).collect());
                let rg_zm: Option<Vec<(u64, u64)>> = r_gaff_cl.as_ref().map(|v| v.iter().map(|&x| zm_of_i128(x)).collect());
                let head_rep_idx: Vec<usize> = (0..nh * ahd).map(|idx| idx / ahd).collect();

                if let Some(ref mut acc) = p.fliop {
                    acc.push_linear_zeros(d, &aw_to_au2ext(&aw_sub(&uk_aw[1], &ru_s_aw)));
                    acc.push_linear_zeros(d, &aw_to_au2ext(&aw_sub(&uk_v_aw[0], &rv_exp_aw)));
                    acc.push_linear_zeros(d, &aw_to_au2ext(&aw_sub(&uk_g_aw[0], &r_gaff_aw)));
                }
                push_fliop_mul_check(p, d, &ru_s_aw, &ru_s_aw, &uk_aw[2], ru_s_cl.as_deref(), ru_s_cl.as_deref());
                push_fliop_mul_check_zm(p, d, &uk_aw[2], &ru_s_aw, &uk_aw[3], r2_zm.as_deref(), ru_s_zm.as_deref());
                push_fliop_mul_check_zm(p, d, &uk_aw[2], &uk_aw[2], &uk_aw[4], r2_zm.as_deref(), r2_zm.as_deref());
                push_fliop_mul_check_zm(p, d, &rv_exp_aw, &r_gaff_aw, &uk_vg_aw[0], rv_exp_zm.as_deref(), rg_zm.as_deref());
                for k_p in 1..5 {
                    let uk_rep_aw = uk_aw[k_p].gather(&head_rep_idx);
                    let uk_rep_zm: Option<Vec<(u64, u64)>> =
                        r_uk_cl.as_ref().map(|v| head_rep_idx.iter().map(|&h| v[h][k_p]).collect());
                    push_fliop_mul_check_zm(p, d, &uk_rep_aw, &rv_exp_aw, &uk_v_aw[k_p], uk_rep_zm.as_deref(), rv_exp_zm.as_deref());
                    push_fliop_mul_check_zm(p, d, &uk_rep_aw, &r_gaff_aw, &uk_g_aw[k_p], uk_rep_zm.as_deref(), rg_zm.as_deref());
                    push_fliop_mul_check_zm(
                        p,
                        d,
                        &uk_rep_aw,
                        &uk_vg_aw[0],
                        &uk_vg_aw[k_p],
                        uk_rep_zm.as_deref(),
                        r_uk_vg_cl.as_ref().map(|v| v[0].as_slice()),
                    );
                }

                if me != d {
                    let uh = u_hat_opt.as_ref().unwrap();
                    let vhs = v_buf[s].0.as_ref().unwrap();
                    let gah = g_aff_hat.as_ref().unwrap();
                    let binom: [(u64, u64); 5] = [
                        zm_of_i128(1),
                        zm_of_i128(-4),
                        zm_of_i128(6),
                        zm_of_i128(-4),
                        zm_of_i128(1),
                    ];
                    let one_z = zm_of_i128(1);
                    let mut pub_s = vec![(0u64, 0u64); nh * ahd];
                    let mut sv = vec![(0u64, 0u64); nh * ahd];
                    let mut sm = vec![((0u64, 0u64), (0u64, 0u64)); nh * ahd];
                    for h in 0..nh {
                        let kvh = h / gqa;
                        let u0 = zm_of_i128(uh[h * seq_len + s]);
                        let u2 = zm_mul(u0, u0);
                        let u3 = zm_mul(u2, u0);
                        let u4 = zm_mul(u2, u2);
                        let upow = [u4, u3, u2, u0, one_z];
                        for d_i in 0..ahd {
                            let idx = h * ahd + d_i;
                            let (vh, gh) = (zm_of_i128(vhs[kvh * ahd + d_i]), zm_of_i128(gah[idx]));
                            let vhg = zm_mul(vh, gh);
                            pub_s[idx] = zm_mul(upow[0], vhg);
                            let mut tv = (0u64, 0u64);
                            let mut tm = ((0u64, 0u64), (0u64, 0u64));
                            for k_p in 0..5 {
                                let c_k = zm_mul(binom[k_p], upow[k_p]);
                                if k_p > 0 {
                                    let cz = zm_mul(c_k, vhg);
                                    tv = ZmExt2::add(tv, ZmExt2::mul(uk_aw[k_p].v[h], cz));
                                    tm = ZmExt2::mac_add(tm, ZmExt2::mac_scale(cz, uk_aw[k_p].m[h]));
                                }
                                let (cv, cg, cvg) = (zm_neg(zm_mul(c_k, gh)), zm_neg(zm_mul(c_k, vh)), c_k);
                                tv = ZmExt2::add(tv, ZmExt2::mul(uk_v_aw[k_p].v[idx], cv));
                                tv = ZmExt2::add(tv, ZmExt2::mul(uk_g_aw[k_p].v[idx], cg));
                                tv = ZmExt2::add(tv, ZmExt2::mul(uk_vg_aw[k_p].v[idx], cvg));
                                tm = ZmExt2::mac_add(tm, ZmExt2::mac_scale(cv, uk_v_aw[k_p].m[idx]));
                                tm = ZmExt2::mac_add(tm, ZmExt2::mac_scale(cg, uk_g_aw[k_p].m[idx]));
                                tm = ZmExt2::mac_add(tm, ZmExt2::mac_scale(cvg, uk_vg_aw[k_p].m[idx]));
                            }
                            sv[idx] = tv;
                            sm[idx] = tm;
                        }
                    }
                    gated_aw = aw_add(&gated_aw, &aw_add(&p.pair_value_r::<ZmExt2>(a, b, &pub_s), &Aw { v: sv, m: sm }));
                }
            }
            let attn_out_76 = o.apply_aw_zm(&gated_aw);
            let h1_raw_76 = aw_add(&aw_scale_pub(&x_aw, 1i128 << (4 * BPMAX_U_FRAC + 2 * ALG_FRAC)), &attn_out_76);
            (h1_raw_76, 4 * BPMAX_U_FRAC + 2 * ALG_FRAC)
        }
        _ => unreachable!(),
    };

    let tamper_eval = is_tamper_layer && tamper == AlgebraicTamper::CorruptEvalShare;
    let (h1_hat_opt, r_h1_aw, r_h1_cl) = open_trunc_masked_3pc(p, d, &h1_raw, h1_shift, d_rng, tamper_eval);
    let h1_aw = if me == d {
        Aw { v: vec![(0, 0); dim], m: vec![((0, 0), (0, 0)); dim] }
    } else {
        let h1_zm: Vec<(u64, u64)> = h1_hat_opt.as_ref().unwrap().iter().map(|&v| zm_of_i128(v)).collect();
        aw_sub(&p.pair_value_r::<ZmExt2>(a, b, &h1_zm), &r_h1_aw)
    };

    let inter = cfg.intermediate_size;
    let gt_hat_24 = h1_hat_opt.as_ref().map(|h| layer.ffn_gate.apply_i128(h));
    let up_hat_24 = h1_hat_opt.as_ref().map(|h| layer.ffn_up.apply_i128(h));
    let r_gt_cl_24 = r_h1_cl.as_ref().map(|r| layer.ffn_gate.apply_i128(r));
    let r_up_cl_24 = r_h1_cl.as_ref().map(|r| layer.ffn_up.apply_i128(r));
    let r_gt_aw_24 = layer.ffn_gate.apply_aw_zm(&r_h1_aw);
    let r_up_aw_24 = layer.ffn_up.apply_aw_zm(&r_h1_aw);

    let mut r_gtup_cl: Option<Vec<(u64, u64)>> = if me == d {
        let (rg, ru) = (r_gt_cl_24.as_ref().unwrap(), r_up_cl_24.as_ref().unwrap());
        Some((0..inter).map(|i| zm_mul(zm_of_i128(rg[i]), zm_of_i128(ru[i]))).collect())
    } else {
        None
    };
    if is_tamper_layer && tamper == AlgebraicTamper::CorruptDealerTriple && me == d {
        r_gtup_cl.as_mut().unwrap()[0] = zm_add(r_gtup_cl.as_ref().unwrap()[0], zm_of_i128(1337));
    }
    let r_gtup_aw = deal_from_d_offline_zm(p, d, r_gtup_cl.as_deref(), inter);
    let mut r_gt_fliop_cl = r_gt_cl_24.clone();
    if is_tamper_layer && tamper == AlgebraicTamper::CorruptFliopPoly && me == d {
        // Corrupt dealer's private FLIOP folding-polynomial witness so its sent degree-2 folding poly
        // diverges from the honest shares held by `(a, b)` -> caught by FLIOP as `IdentifiableAbort(0)`!
        r_gt_fliop_cl.as_mut().unwrap()[0] += 7777;
    }
    push_fliop_mul_check(p, d, &r_gt_aw_24, &r_up_aw_24, &r_gtup_aw, r_gt_fliop_cl.as_deref(), r_up_cl_24.as_deref());

    let act_48 = local_masked_mul_3pc(p, d, gt_hat_24.as_deref(), up_hat_24.as_deref(), &r_gt_aw_24, &r_up_aw_24, &r_gtup_aw);
    let dn_60 = layer.ffn_down.apply_aw_zm(&act_48);

    if layer.post_norm_mode == NormMode::RmsNorm {
        let r_ss_cl = r_h1_cl.as_ref().map(|r| {
            let mut acc = (0u64, 0u64);
            for &v in r {
                let vz = zm_of_i128(v);
                acc = zm_add(acc, zm_mul(vz, vz));
            }
            vec![acc]
        });
        let r_ss_aw = deal_from_d_offline_zm(p, d, r_ss_cl.as_deref(), 1);
        let r_h1_zm: Option<Vec<(u64, u64)>> = r_h1_cl.as_ref().map(|r| r.iter().map(|&v| zm_of_i128(v)).collect());
        push_fliop_dot_check_zm(p, d, dim, &r_h1_aw, &r_h1_aw, &r_ss_aw, r_h1_zm.as_deref(), r_h1_zm.as_deref());
        let ss_aw = if me == d {
            Aw { v: vec![(0, 0)], m: vec![((0, 0), (0, 0))] }
        } else {
            let h1h = h1_hat_opt.as_ref().unwrap();
            let mut psum = (0u64, 0u64);
            let (mut tv, mut tm) = (r_ss_aw.v[0], r_ss_aw.m[0]);
            for i in 0..dim {
                let hz = zm_of_i128(h1h[i]);
                psum = zm_add(psum, zm_mul(hz, hz));
                let c2 = zm_add(hz, hz);
                tv = ZmExt2::sub(tv, ZmExt2::mul(r_h1_aw.v[i], c2));
                tm = ZmExt2::mac_sub(tm, ZmExt2::mac_scale(c2, r_h1_aw.m[i]));
            }
            aw_add(&p.pair_value_r::<ZmExt2>(a, b, &[psum]), &Aw { v: vec![tv], m: vec![tm] })
        };
        let log_d = dim.trailing_zeros();
        let spec = SplineSpec {
            tables: std::slice::from_ref(recip_tab),
            tab_of: None,
            in_frac: 2 * ALG_FRAC + log_d,
            val_bits: 2 * ALG_FRAC + log_d + 7,
        };
        let mut inv_sq_raw: Aw<ZmExt2> = au2ext_to_aw(&p.spline_v2_ext2(&spec, &aw_to_au2ext(&ss_aw)));
        if is_tamper_layer && tamper == AlgebraicTamper::CorruptBarrierOutput && me == a {
            inv_sq_raw.v[0] = ZmExt2::add(inv_sq_raw.v[0], ZmExt2::from_i128(1i128 << 30));
        }
        let inv_shift_up = (5 * ALG_FRAC) - recip_tab.out_bits;
        let mut pack_b = aw_scale_pub(&inv_sq_raw, 1i128 << inv_shift_up);
        pack_b.extend(&dn_60);
        let (b_hat, r_b_aw, r_b_cl) = open_trunc_masked_3pc(p, d, &pack_b, 4 * ALG_FRAC, d_rng, false);

        let inv_hat = b_hat.as_ref().map(|v| v[0]);
        let dn_hat = b_hat.as_ref().map(|v| &v[1..]);
        let r_inv_aw = r_b_aw.range(0..1);
        let r_dn_aw = r_b_aw.range(1..1 + dim);
        let r_inv_cl = r_b_cl.as_ref().map(|v| v[0]);
        let r_dn_cl = r_b_cl.as_ref().map(|v| &v[1..]);
        let r_inv_dn_cl: Option<Vec<(u64, u64)>> = match (r_inv_cl, r_dn_cl) {
            (Some(ri), Some(rd)) => {
                let riz = zm_of_i128(ri);
                Some(rd.iter().map(|&v| zm_mul(riz, zm_of_i128(v))).collect())
            }
            _ => None,
        };
        let r_inv_dn_aw = deal_from_d_offline_zm(p, d, r_inv_dn_cl.as_deref(), dim);
        let r_inv_rep_aw = r_inv_aw.gather(&vec![0usize; dim]);
        let r_inv_rep_cl: Option<Vec<i128>> = r_inv_cl.map(|iv| vec![iv; dim]);
        push_fliop_mul_check(p, d, &r_inv_rep_aw, &r_dn_aw, &r_inv_dn_aw, r_inv_rep_cl.as_deref(), r_dn_cl);
        let dn_24 = local_masked_mul_3pc(p, d, inv_hat.map(|iv| vec![iv; dim]).as_deref(), dn_hat, &r_inv_rep_aw, &r_dn_aw, &r_inv_dn_aw);
        (aw_add(&aw_scale_pub(&h1_aw, 1i128 << ALG_FRAC), &dn_24), ALG_FRAC, 1)
    } else {
        (aw_add(&aw_scale_pub(&h1_aw, 1i128 << (4 * ALG_FRAC)), &dn_60), 4 * ALG_FRAC, 0)
    }
}

/// The secret seeds of one three-custodian session.
///
/// `pair[k]` is shared by the two custodians other than `k` and by nobody else, `own[i]` is known
/// to custodian `i` alone, and `client_mask` is shared by the client and the dealer. Each
/// custodian thread is handed only the seeds it is entitled to.
#[derive(Clone)]
struct ThreePartySeeds {
    pair: [[u8; 32]; 3],
    own: [[u8; 32]; 3],
    client_mask: [u8; 32],
}

impl ThreePartySeeds {
    /// Seven independent draws from the operating system's generator.
    fn fresh() -> Self {
        Self { pair: std::array::from_fn(|_| urandom32()), own: std::array::from_fn(|_| urandom32()), client_mask: urandom32() }
    }

    /// Every seed derived from one caller-chosen `seed`: reproducible, and secret only if `seed` is.
    fn from_fixed_seed_for_testing(seed: &[u8; 32], session: &str) -> Self {
        Self {
            pair: std::array::from_fn(|k| derive_fixed_seed_for_testing(seed, session, "pair", k)),
            own: std::array::from_fn(|i| derive_fixed_seed_for_testing(seed, session, "own", i)),
            client_mask: derive_fixed_seed_for_testing(seed, session, "client-mask", 0),
        }
    }

    /// Custodian `id`'s view of the pair seeds, in the order [`Party::new`] takes them: entry `j`
    /// is the seed shared with custodian `j`, and entry `id` is unused.
    fn pair_view(&self, id: usize) -> [[u8; 32]; 3] {
        std::array::from_fn(|j| if j == id { [0u8; 32] } else { self.pair[3 - id - j] })
    }
}

/// The secret seeds of one two-seat session: the client's share-splitting seed and one seed per seat.
struct TwoSeatSeeds {
    client: [u8; 32],
    seat: [[u8; 32]; 2],
}

impl TwoSeatSeeds {
    /// Three independent draws from the operating system's generator.
    fn fresh() -> Self {
        Self { client: urandom32(), seat: std::array::from_fn(|_| urandom32()) }
    }

    /// Every seed derived from one caller-chosen `seed`: reproducible, and secret only if `seed` is.
    fn from_fixed_seed_for_testing(seed: &[u8; 32]) -> Self {
        Self {
            client: derive_fixed_seed_for_testing(seed, "2seat", "client-split", 0),
            seat: std::array::from_fn(|i| derive_fixed_seed_for_testing(seed, "2seat", "seat", i)),
        }
    }
}

fn derive_fixed_seed_for_testing(seed: &[u8; 32], session: &str, role: &str, idx: usize) -> [u8; 32] {
    let mut inp = Vec::with_capacity(96);
    inp.extend_from_slice(b"alg3/fixed-seed-for-testing/v1");
    inp.extend_from_slice(seed);
    for part in [session, role] {
        inp.extend_from_slice(&(part.len() as u64).to_le_bytes());
        inp.extend_from_slice(part.as_bytes());
    }
    inp.extend_from_slice(&(idx as u64).to_le_bytes());
    let mut out = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut out);
    out
}

/// Run a multi-token confidential `(2, 3)` Malicious 3PC RSS session on `compiled` across 3 isolated
/// custodian threads over `Mesh::local_three()` Unix sockets.
///
/// The client blinds layer-0 embeddings locally using dealer `d`'s offline mask `r0` (delivered to
/// evaluators `(1, 2)` via client input channels) so **no custodian (including dealer `d`) ever sees
/// cleartext embeddings**.
///
/// Every pair seed, every custodian's own seed and the client mask seed is a fresh draw from the
/// operating system's generator.
/// Per-custodian unopened authenticated output shares from one `(2, 3)` / `(1, 3)` 3PC RSS pass.
///
/// Neither `hidden` nor `logits` is reconstructed in cleartext anywhere on the custodian cluster;
/// custodians pass their [`Unopened3pcCustodianShare`] directly into `co_stapled_mpc` collaborative
/// zero-knowledge proving while keeping `evaluators_opened_cleartext_output == false`.
#[derive(Clone, Debug)]
pub struct Unopened3pcCustodianShare {
    pub seat_id: usize,
    pub kappa_share: ((u64, u64), (u64, u64)),
    pub hidden_aw: Aw<ZmExt2>,
    pub logits_aw: Aw<ZmExt2>,
}

/// Unopened 3-custodian session output binding the salted prompt commitment and per-seat shares.
#[derive(Clone, Debug)]
pub struct Unopened3pcSessionOutput {
    pub prompt_commitment: [u8; 32],
    pub seats: [Unopened3pcCustodianShare; 3],
    pub metrics: AlgebraicMpcMetrics,
}

/// Run [`run_algebraic3_3pc_rss`] stopping strictly at unopened per-custodian authenticated shares
/// (`0` client-side or custodian-side cleartext reconstruction of `hidden` or `logits`).
pub fn run_algebraic3_3pc_rss_unopened(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
) -> Result<Unopened3pcSessionOutput, MpcError> {
    run_algebraic3_3pc_rss_unopened_seeded(
        compiled,
        token_ids,
        include_output_norm,
        tamper,
        ThreePartySeeds::fresh(),
    )
}

/// Deterministic-seed variant of [`run_algebraic3_3pc_rss_unopened`] for reproducible KAT/audit tests.
pub fn run_algebraic3_3pc_rss_unopened_with_fixed_seed_for_testing(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
    seed: [u8; 32],
) -> Result<Unopened3pcSessionOutput, MpcError> {
    let seeds = ThreePartySeeds::from_fixed_seed_for_testing(&seed, "3pc");
    run_algebraic3_3pc_rss_unopened_seeded(compiled, token_ids, include_output_norm, tamper, seeds)
}

pub fn run_algebraic3_3pc_rss(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
) -> Result<AlgebraicMpcOutput, MpcError> {
    run_algebraic3_3pc_rss_seeded(compiled, token_ids, include_output_norm, tamper, ThreePartySeeds::fresh())
}

/// [`run_algebraic3_3pc_rss`] with every session seed derived from `seed`, so a run can be
/// reproduced. Anyone who knows `seed` can unmask every share: tests and measurements only.
pub fn run_algebraic3_3pc_rss_with_fixed_seed_for_testing(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
    seed: [u8; 32],
) -> Result<AlgebraicMpcOutput, MpcError> {
    let seeds = ThreePartySeeds::from_fixed_seed_for_testing(&seed, "3pc");
    run_algebraic3_3pc_rss_seeded(compiled, token_ids, include_output_norm, tamper, seeds)
}

fn commit_prompt_x0_hats(domain: &[u8], salt_seed: &[u8; 32], x0_hats: &[Vec<i128>]) -> [u8; 32] {
    let mut salt_st = Stream::new(salt_seed, "alg3/prompt-commit/salt", 0);
    let mut buf = Vec::with_capacity(domain.len() + 40 + x0_hats.len() * 16);
    buf.extend_from_slice(domain);
    buf.extend_from_slice(&salt_st.block());
    buf.extend_from_slice(&salt_st.block());
    buf.extend_from_slice(&(x0_hats.len() as u64).to_le_bytes());
    for step in x0_hats {
        buf.extend_from_slice(&(step.len() as u64).to_le_bytes());
        for &v in step {
            buf.extend_from_slice(&v.to_le_bytes());
        }
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, 0x1F, &mut out);
    out
}

fn rerand_zero_sum_3pc_aw(p: &Party, id: usize, aw: &mut Aw<ZmExt2>, tag: &str) {
    let next = (id + 1) % 3;
    let prev = (id + 2) % 3;
    // Explicit `Delta`-authenticated pairwise zero-sum edges:
    // On edge `(u, v)` (`other = 3 - u - v`), `+z_{u,v}` at `u` carries `+z_{u,v} * Delta_other`
    // and `-z_{u,v}` at `v` carries `-z_{u,v} * Delta_other` (both `u` and `v` hold `Delta_other = p.key_r(other)`),
    // so `sum_i r_i == 0` and `sum_i s_i == 0 == Delta * sum_i r_i`, preserving `sum_i m'_i == Delta * sum_i v'_i`.
    let k_other_for_next = p.key_r::<ZmExt2>(prev);
    let k_other_for_prev = p.key_r::<ZmExt2>(next);
    let mut st_next = Stream::new(&p.pair_seed(next), tag, 0);
    let mut st_prev = Stream::new(&p.pair_seed(prev), tag, 0);
    for i in 0..aw.v.len() {
        let vn = (st_next.fp(), m61_reduce128(st_next.u128()));
        let vp = (st_prev.fp(), m61_reduce128(st_prev.u128()));
        let mn = ZmExt2::mac_scale(vn, k_other_for_next);
        let mp = ZmExt2::mac_scale(vp, k_other_for_prev);
        aw.v[i] = ZmExt2::sub(ZmExt2::add(aw.v[i], vn), vp);
        aw.m[i] = ZmExt2::mac_sub(ZmExt2::mac_add(aw.m[i], mn), mp);
    }
}

fn run_algebraic3_3pc_rss_seeded(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
    seeds: ThreePartySeeds,
) -> Result<AlgebraicMpcOutput, MpcError> {
    let t_start = Instant::now();
    let unopened =
        run_algebraic3_3pc_rss_unopened_seeded(compiled, token_ids, include_output_norm, tamper, seeds)?;
    let [s0, s1, s2] = unopened.seats;
    let kappas = [s0.kappa_share, s1.kappa_share, s2.kappa_share];
    let h_arr = [s0.hidden_aw, s1.hidden_aw, s2.hidden_aw];
    let l_arr = [s0.logits_aw, s1.logits_aw, s2.logits_aw];
    let (hidden, hidden_shares) = verify_client_3pc_output_shares(&kappas, &h_arr, ALG_FRAC)?;
    let (logits, logits_shares) = verify_client_3pc_output_shares(&kappas, &l_arr, 3 * ALG_FRAC)?;
    let mut metrics = unopened.metrics;
    metrics.elapsed_ms = t_start.elapsed().as_secs_f64() * 1e3;
    Ok(AlgebraicMpcOutput {
        hidden,
        logits,
        hidden_shares,
        logits_shares,
        evaluators_opened_cleartext_output: false,
        metrics,
    })
}

fn run_algebraic3_3pc_rss_unopened_seeded(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
    seeds: ThreePartySeeds,
) -> Result<Unopened3pcSessionOutput, MpcError> {
    assert!(!token_ids.is_empty(), "need >= 1 token");
    let t_start = Instant::now();
    let dim = compiled.config.hidden_size;

    let d = 0usize;
    let client_mask_seed = seeds.client_mask;
    // Client pre-blinds each step's embedding `emb_q` with the client-dealer shared mask `r0`
    // (`x0_hat = emb_q + r0`) so dealer `d` NEVER receives `emb_q` and evaluators NEVER receive `r0`!
    let mut client_mask_stream = Stream::new(&client_mask_seed, "alg3/3pc/x0_mask", 0);
    let client_x0_hats: Vec<Vec<i128>> = token_ids
        .iter()
        .map(|&tid| {
            let emb = compiled.model.embed(&[tid]).expect("valid token_id");
            let mut xh = Vec::with_capacity(dim);
            for &v in &emb {
                let r = (client_mask_stream.u128() & ((1u128 << 48) - 1)) as i128;
                xh.push(q_i128(f64::from(v), ALG_FRAC) + r);
            }
            xh
        })
        .collect();
    let client_x0_hats = Arc::new(client_x0_hats);

    let (meshes, _clients) = Mesh::local_three().expect("Mesh::local_three");
    let handles: Vec<_> = meshes
        .into_iter()
        .map(|mesh| {
            let comp = Arc::clone(&compiled);
            let eval_x0_hats = if mesh.id != d { Some(Arc::clone(&client_x0_hats)) } else { None };
            let dealer_mask_seed = if mesh.id == d { Some(client_mask_seed) } else { None };
            let (pair, own) = (seeds.pair_view(mesh.id), seeds.own[mesh.id]);
            let n_steps = token_ids.len();
            std::thread::spawn(
                move || -> Result<
                    (usize, ((u64, u64), (u64, u64)), Aw<ZmExt2>, Aw<ZmExt2>, AlgebraicMpcMetrics),
                    MpcError,
                > {
                let id = mesh.id;
                let mut p = Party::new(mesh, pair, own);
                let (a, b) = (1usize, 2usize);
                if tamper == AlgebraicTamper::CorruptFliopPoly && id == d {
                    p.tamper = Some("fliop_bad_poly".into());
                }

                let recip_tab = build_taper_recip_spline(comp.config.rms_norm_eps);
                let rsqrt_tab = build_output_rsqrt_spline(comp.config.rms_norm_eps);
                // Only the dealer samples from this stream; it is keyed on the thread's own seed.
                let mut d_rng = Stream::new(&own, "alg3/3pc/d_masks", 0);
                let mut c_mask_st = dealer_mask_seed.map(|s| Stream::new(&s, "alg3/3pc/x0_mask", 0));
                let mut st = CustodianState3pc::new(&comp, d, id);
                let dim = comp.config.hidden_size;
                let vocab = comp.config.vocab_size;

                let mut last_hidden_aw: Option<Aw<ZmExt2>> = None;
                let mut last_logits_aw: Option<Aw<ZmExt2>> = None;
                let mut trunk_exchanges = 0u64;
                let mut out_norm_exchanges = 0u64;
                let mut fss_trunk_calls = 0usize;
                let mut fss_out_calls = 0usize;
                let mut verify_rounds = 0;
                let mut quadratic_checks = 0;
                let mut worst_batch = f64::NEG_INFINITY;

                for step_idx in 0..n_steps {
                    p.begin_fliop_batch();
                    let rounds_step_start: u64 = p.net.stats.values().map(|s| s.rounds).sum();

                    let r0_cl = c_mask_st.as_mut().map(|st_m| {
                        (0..dim).map(|_| (st_m.u128() & ((1u128 << 48) - 1)) as i128).collect::<Vec<_>>()
                    });
                    let mut r_x_aw = deal_from_d_offline(&mut p, d, r0_cl.as_deref(), dim);
                    let mut r_x_cl = r0_cl;
                    let mut x_hat: Option<Vec<i128>> = eval_x0_hats.as_ref().map(|v| v[step_idx].clone());

                    let mut h_raw = Aw { v: vec![(0, 0); dim], m: vec![((0, 0), (0, 0)); dim] };
                    let mut h_shift = 0u32;

                    for l_idx in 0..comp.layers.len() {
                        if l_idx > 0 {
                            let (xh, rx_aw, rx_cl) =
                                open_trunc_masked_3pc(&mut p, d, &h_raw, h_shift, &mut d_rng, false);
                            x_hat = xh;
                            r_x_aw = rx_aw;
                            r_x_cl = rx_cl;
                        }
                        let is_t_layer = match tamper {
                            AlgebraicTamper::CorruptOffDiagRqq
                            | AlgebraicTamper::CorruptPowerRetMd2vz
                            | AlgebraicTamper::CorruptTruncationShift => l_idx == 0 && step_idx == n_steps - 1,
                            _ => {
                                (l_idx == 7 || (comp.layers.len() <= 7 && l_idx == comp.layers.len() - 1))
                                    && step_idx == n_steps - 1
                            }
                        };
                        let (next_raw, next_shift, fss_used) = run_layer_3pc(
                            &mut p,
                            d,
                            &comp.config,
                            &comp.layers[l_idx],
                            &mut st.layers[l_idx],
                            x_hat.as_deref(),
                            &r_x_aw,
                            r_x_cl.as_deref(),
                            st.pos,
                            &recip_tab,
                            &mut d_rng,
                            tamper,
                            is_t_layer,
                        );
                        h_raw = next_raw;
                        h_shift = next_shift;
                        fss_trunk_calls += fss_used;
                    }
                    st.pos += 1;
                    let rounds_after_trunk: u64 = p.net.stats.values().map(|s| s.rounds).sum();
                    trunk_exchanges += rounds_after_trunk.saturating_sub(rounds_step_start);

                    let (x_last_hat, r_last_aw, r_last_cl) =
                        open_trunc_masked_3pc(&mut p, d, &h_raw, h_shift, &mut d_rng, false);
                    let x_last_aw = if id == d {
                        Aw { v: vec![(0, 0); dim], m: vec![((0, 0), (0, 0)); dim] }
                    } else {
                        let xh_zm: Vec<(u64, u64)> = x_last_hat.as_ref().unwrap().iter().map(|&v| zm_of_i128(v)).collect();
                        aw_sub(&p.pair_value_r::<ZmExt2>(a, b, &xh_zm), &r_last_aw)
                    };

                    let logits_aw = if include_output_norm {
                        let r_ss_cl = r_last_cl.as_ref().map(|r| {
                            let mut acc = (0u64, 0u64);
                            for &v in r {
                                let vz = zm_of_i128(v);
                                acc = zm_add(acc, zm_mul(vz, vz));
                            }
                            vec![acc]
                        });
                        let r_ss_aw = deal_from_d_offline_zm(&mut p, d, r_ss_cl.as_deref(), 1);
                        let r_last_zm: Option<Vec<(u64, u64)>> =
                            r_last_cl.as_ref().map(|r| r.iter().map(|&v| zm_of_i128(v)).collect());
                        push_fliop_dot_check_zm(
                            &mut p,
                            d,
                            dim,
                            &r_last_aw,
                            &r_last_aw,
                            &r_ss_aw,
                            r_last_zm.as_deref(),
                            r_last_zm.as_deref(),
                        );
                        let ss_aw = if id == d {
                            Aw { v: vec![(0, 0)], m: vec![((0, 0), (0, 0))] }
                        } else {
                            let xh = x_last_hat.as_ref().unwrap();
                            let mut psum = (0u64, 0u64);
                            let (mut tv, mut tm) = (r_ss_aw.v[0], r_ss_aw.m[0]);
                            for i in 0..dim {
                                let xz = zm_of_i128(xh[i]);
                                psum = zm_add(psum, zm_mul(xz, xz));
                                let c2 = zm_add(xz, xz);
                                tv = ZmExt2::sub(tv, ZmExt2::mul(r_last_aw.v[i], c2));
                                tm = ZmExt2::mac_sub(tm, ZmExt2::mac_scale(c2, r_last_aw.m[i]));
                            }
                            aw_add(&p.pair_value_r::<ZmExt2>(a, b, &[psum]), &Aw { v: vec![tv], m: vec![tm] })
                        };
                        let log_d = dim.trailing_zeros();
                        let spec = SplineSpec {
                            tables: std::slice::from_ref(&rsqrt_tab),
                            tab_of: None,
                            in_frac: 2 * ALG_FRAC + log_d,
                            val_bits: 2 * ALG_FRAC + log_d + 7,
                        };
                        let inv_raw: Aw<ZmExt2> = au2ext_to_aw(&p.spline_v2_ext2(&spec, &aw_to_au2ext(&ss_aw)));
                        fss_out_calls += 1;

                        let (inv_hat_opt, r_inv_aw, r_inv_cl) =
                            open_trunc_masked_3pc(&mut p, d, &inv_raw, rsqrt_tab.out_bits - ALG_FRAC, &mut d_rng, false);
                        let r_inv_x_cl: Option<Vec<(u64, u64)>> = match (&r_inv_cl, &r_last_cl) {
                            (Some(ri), Some(rx)) => {
                                let riz = zm_of_i128(ri[0]);
                                Some(rx.iter().map(|&v| zm_mul(riz, zm_of_i128(v))).collect())
                            }
                            _ => None,
                        };
                        let r_inv_x_aw = deal_from_d_offline_zm(&mut p, d, r_inv_x_cl.as_deref(), dim);
                        let r_inv_rep_aw = r_inv_aw.gather(&vec![0usize; dim]);
                        let r_inv_rep_cl = r_inv_cl.as_ref().map(|v| vec![v[0]; dim]);
                        push_fliop_mul_check(&mut p, d, &r_inv_rep_aw, &r_last_aw, &r_inv_x_aw, r_inv_rep_cl.as_deref(), r_last_cl.as_deref());
                        let normed_24 = local_masked_mul_3pc(
                            &p,
                            d,
                            inv_hat_opt.as_ref().map(|v| vec![v[0]; dim]).as_deref(),
                            x_last_hat.as_deref(),
                            &r_inv_rep_aw,
                            &r_last_aw,
                            &r_inv_x_aw,
                        );
                        comp.lm_head_folded.apply_aw_zm(&normed_24)
                    } else {
                        aw_scale_pub(&comp.lm_head_folded.apply_aw_zm(&x_last_aw), 1i128 << ALG_FRAC)
                    };
                    let rounds_after_head: u64 = p.net.stats.values().map(|s| s.rounds).sum();
                    out_norm_exchanges += rounds_after_head.saturating_sub(rounds_after_trunk);

                    let verified = p.verify_fliop_batch()?;
                    verify_rounds += verified.verify_online_rounds;
                    quadratic_checks += verified.quadratic_checks;
                    worst_batch = worst_batch.max(verified.soundness_error_log2);

                    if step_idx + 1 == n_steps {
                        last_hidden_aw = Some(x_last_aw);
                        last_logits_aw = Some(logits_aw);
                    }
                }

                let (h_aw, l_aw) = (last_hidden_aw.unwrap(), last_logits_aw.unwrap());
                // Flush all intermediate opened masked-value Ext2 MAC checks WITHOUT opening
                // `h_aw` or `l_aw` between custodians (0 evaluator-to-evaluator output leakage!).
                let rounds_before_flush: u64 = p.net.stats.values().map(|s| s.rounds).sum();
                p.try_flush()?;
                let flush_ex = p.net.stats.values().map(|s| s.rounds).sum::<u64>().saturating_sub(rounds_before_flush);

                let audit = comp.model.operator_audit();
                let verify_ex = verify_rounds + flush_ex;
                let kappa = p.key_r::<ZmExt2>((id + 1) % 3);
                let mut h_aw = h_aw;
                let mut l_aw_trunc = l_aw.range(0..vocab);
                // Zero-wire-byte pairwise zero-sum re-randomization so all 3 seats hold uniform
                // 3-of-3 shares (even dealer `0` holds uniform shares rather than `0`).
                rerand_zero_sum_3pc_aw(&p, id, &mut h_aw, "alg3/3pc/rerand_hidden");
                rerand_zero_sum_3pc_aw(&p, id, &mut l_aw_trunc, "alg3/3pc/rerand_logits");
                let metrics = AlgebraicMpcMetrics {
                    model_name: comp.config.name.clone(),
                    protocol: "(2, 3) Malicious 3PC RSS + FlIopBatchAccumulator (Secret-Shared Output)".into(),
                    num_layers: comp.layers.len(),
                    power_retention_layers: audit.power_retention_layers,
                    bpmax_layers: audit.bpmax_layers,
                    bilinear_glu_layers: audit.bilinear_ffns,
                    taper_norm_barriers: audit.active_rmsnorms.saturating_sub(1),
                    fss_trunk_invocations: fss_trunk_calls,
                    fss_output_norm_invocations: fss_out_calls,
                    public_proj_wire_bytes: 0,
                    trunk_online_exchanges: trunk_exchanges,
                    output_norm_online_exchanges: out_norm_exchanges,
                    verify_online_exchanges: verify_ex,
                    trunk_wan_rtts: trunk_exchanges as f64 * 0.5,
                    inference_wan_rtts: (trunk_exchanges + out_norm_exchanges) as f64 * 0.5,
                    total_wan_rtts: (trunk_exchanges + out_norm_exchanges + verify_ex) as f64 * 0.5,
                    steps: n_steps,
                    serial_link_exchanges: None,
                    online_wire_bytes: p.net.stats.values().map(|s| s.online_sent).sum(),
                    offline_wire_bytes: p.net.stats.values().map(|s| s.offline_sent).sum(),
                    fliop_quadratic_checks: quadratic_checks,
                    sacrificed_companion_triples: 0,
                    soundness_error_log2: worst_batch,
                    elapsed_ms: 0.0,
                };
                Ok((id, kappa, h_aw, l_aw_trunc, metrics))
            })
        })
        .collect();

    let mut kappas = [((0u64, 0u64), (0u64, 0u64)); 3];
    let mut h_shares: [Option<Aw<ZmExt2>>; 3] = [None, None, None];
    let mut l_shares: [Option<Aw<ZmExt2>>; 3] = [None, None, None];
    let mut out_metrics = None;
    let mut total_online_bytes = 0u64;
    let mut total_offline_bytes = 0u64;
    let mut first_err: Option<MpcError> = None;
    for h in handles {
        match h.join().expect("3PC custodian thread panicked") {
            Ok((cid, kap, haw, law, m)) => {
                kappas[cid] = kap;
                h_shares[cid] = Some(haw);
                l_shares[cid] = Some(law);
                total_online_bytes += m.online_wire_bytes;
                total_offline_bytes += m.offline_wire_bytes;
                if cid == 1 {
                    out_metrics = Some(m);
                }
            }
            Err(e) => {
                if first_err.is_none() || matches!(e, MpcError::IdentifiableAbort { .. }) {
                    first_err = Some(e);
                }
            }
        }
    }
    if let Some(err) = first_err {
        return Err(err);
    }
    let prompt_commitment =
        commit_prompt_x0_hats(b"alg3/3pc/prompt-commit/v1", &client_mask_seed, &client_x0_hats);
    let [h0, h1, h2] = [h_shares[0].take().unwrap(), h_shares[1].take().unwrap(), h_shares[2].take().unwrap()];
    let [l0, l1, l2] = [l_shares[0].take().unwrap(), l_shares[1].take().unwrap(), l_shares[2].take().unwrap()];
    let mut metrics = out_metrics.expect("custodian 1 metrics");
    metrics.online_wire_bytes = total_online_bytes;
    metrics.offline_wire_bytes = total_offline_bytes;
    metrics.elapsed_ms = t_start.elapsed().as_secs_f64() * 1e3;
    Ok(Unopened3pcSessionOutput {
        prompt_commitment,
        seats: [
            Unopened3pcCustodianShare { seat_id: 0, kappa_share: kappas[0], hidden_aw: h0, logits_aw: l0 },
            Unopened3pcCustodianShare { seat_id: 1, kappa_share: kappas[1], hidden_aw: h1, logits_aw: l1 },
            Unopened3pcCustodianShare { seat_id: 2, kappa_share: kappas[2], hidden_aw: h2, logits_aw: l2 },
        ],
        metrics,
    })
}

/// Client-side `Ext2(p61) x Ext2(m61)` MAC verification (`< 2^-121.97` forgery bound) and fixed-point
/// reconstruction from secret shares returned directly by the 3 custodians (`0` inter-custodian opening!).
fn verify_client_3pc_output_shares(
    kappas: &[((u64, u64), (u64, u64)); 3],
    shares: &[Aw<ZmExt2>; 3],
    frac: u32,
) -> Result<(Vec<f32>, Vec<Vec<(u64, u64)>>), MpcError> {
    let delta = ZmExt2::mac_add(ZmExt2::mac_add(kappas[0], kappas[1]), kappas[2]);
    let n = shares[0].v.len();
    assert_eq!(shares[1].v.len(), n);
    assert_eq!(shares[2].v.len(), n);
    let mut out = Vec::with_capacity(n);
    for j in 0..n {
        let v = ZmExt2::add(ZmExt2::add(shares[0].v[j], shares[1].v[j]), shares[2].v[j]);
        let m = ZmExt2::mac_add(ZmExt2::mac_add(shares[0].m[j], shares[1].m[j]), shares[2].m[j]);
        if m != ZmExt2::mac_scale(v, delta) {
            return Err(MpcError::MacCheckFailed {
                me: 0,
                peer: 1,
                stage: "client_3pc_output_share_mac".into(),
                flush: 0,
            });
        }
        out.push(deq_f32(zm_to_i128(v), frac));
    }
    let raw_shares = vec![shares[0].v.clone(), shares[1].v.clone(), shares[2].v.clone()];
    Ok((out, raw_shares))
}

/// Execute the `blk.24` / `blk.{num_layers}` 1-layer MTP speculative draft head in `(2, 3)` Malicious 3PC RSS.
///
/// Every session seed is a fresh draw from the operating system's generator.
pub fn run_algebraic3_mtp_3pc_rss(
    compiled: Arc<CompiledAlgebraicModel>,
    next_token_id: u32,
    hidden_prev: &[f32],
    pos: usize,
) -> Result<AlgebraicMpcOutput, MpcError> {
    run_algebraic3_mtp_3pc_rss_seeded(compiled, next_token_id, hidden_prev, pos, ThreePartySeeds::fresh())
}

/// [`run_algebraic3_mtp_3pc_rss`] with every session seed derived from `seed`, so a run can be
/// reproduced. Anyone who knows `seed` can unmask every share: tests and measurements only.
pub fn run_algebraic3_mtp_3pc_rss_with_fixed_seed_for_testing(
    compiled: Arc<CompiledAlgebraicModel>,
    next_token_id: u32,
    hidden_prev: &[f32],
    pos: usize,
    seed: [u8; 32],
) -> Result<AlgebraicMpcOutput, MpcError> {
    let seeds = ThreePartySeeds::from_fixed_seed_for_testing(&seed, "mtp3pc");
    run_algebraic3_mtp_3pc_rss_seeded(compiled, next_token_id, hidden_prev, pos, seeds)
}

fn run_algebraic3_mtp_3pc_rss_seeded(
    compiled: Arc<CompiledAlgebraicModel>,
    next_token_id: u32,
    hidden_prev: &[f32],
    pos: usize,
    seeds: ThreePartySeeds,
) -> Result<AlgebraicMpcOutput, MpcError> {
    let dim = compiled.config.hidden_size;
    assert_eq!(hidden_prev.len(), dim);
    let t_start = Instant::now();
    let emb_f32 = compiled.model.embed(&[next_token_id]).expect("valid token_id");
    let client_mask_seed = seeds.client_mask;
    let mut cm = Stream::new(&client_mask_seed, "alg3/mtp3pc/eh_mask", 0);
    let mut eh_hat_client = Vec::with_capacity(2 * dim);
    for &v in emb_f32.iter().chain(hidden_prev.iter()) {
        let r = (cm.u128() & ((1u128 << 48) - 1)) as i128;
        eh_hat_client.push(q_i128(f64::from(v), ALG_FRAC) + r);
    }
    let eh_hat_arc = Arc::new(eh_hat_client);

    let (meshes, _clients) = Mesh::local_three().expect("Mesh::local_three");
    let handles: Vec<_> = meshes
        .into_iter()
        .map(|mesh| {
            let comp = Arc::clone(&compiled);
            let d = 0usize;
            let eval_eh = if mesh.id != d { Some(Arc::clone(&eh_hat_arc)) } else { None };
            let dealer_seed = if mesh.id == d { Some(client_mask_seed) } else { None };
            let (pair, own) = (seeds.pair_view(mesh.id), seeds.own[mesh.id]);
            std::thread::spawn(
                move || -> Result<
                    (usize, ((u64, u64), (u64, u64)), Aw<ZmExt2>, Aw<ZmExt2>, AlgebraicMpcMetrics),
                    MpcError,
                > {
                let id = mesh.id;
                let mut p = Party::new(mesh, pair, own);
                let (a, b) = (1usize, 2usize);
                p.begin_fliop_batch();
                // Only the dealer samples from this stream; it is keyed on the thread's own seed.
                let mut d_rng = Stream::new(&own, "alg3/mtp3pc/d", 0);
                let dim = comp.config.hidden_size;
                let vocab = comp.config.vocab_size;
                let mtp_c = comp.mtp.as_ref().unwrap();
                let rsqrt_tab = build_output_rsqrt_spline(comp.config.rms_norm_eps);
                let recip_tab = build_taper_recip_spline(comp.config.rms_norm_eps);
                let rounds0: u64 = p.net.stats.values().map(|s| s.rounds).sum();

                let r0_cl = dealer_seed.map(|s| {
                    let mut st_m = Stream::new(&s, "alg3/mtp3pc/eh_mask", 0);
                    (0..2 * dim).map(|_| (st_m.u128() & ((1u128 << 48) - 1)) as i128).collect::<Vec<_>>()
                });
                let r0_aw = deal_from_d_offline(&mut p, d, r0_cl.as_deref(), 2 * dim);
                let eh_hat = eval_eh.as_ref().map(|v| v.as_slice());

                let r_ss_cl = r0_cl.as_ref().map(|r| {
                    let sum_sq = |sl: &[i128]| -> (u64, u64) {
                        let mut acc = (0u64, 0u64);
                        for &v in sl {
                            let vz = zm_of_i128(v);
                            acc = zm_add(acc, zm_mul(vz, vz));
                        }
                        acc
                    };
                    vec![sum_sq(&r[..dim]), sum_sq(&r[dim..])]
                });
                let r_ss_aw = deal_from_d_offline_zm(&mut p, d, r_ss_cl.as_deref(), 2);
                let r0_zm: Option<Vec<(u64, u64)>> =
                    r0_cl.as_ref().map(|r| r.iter().map(|&v| zm_of_i128(v)).collect());
                push_fliop_dot_check_zm(&mut p, d, dim, &r0_aw, &r0_aw, &r_ss_aw, r0_zm.as_deref(), r0_zm.as_deref());
                let ss_aw = if id == d {
                    Aw { v: vec![(0, 0); 2], m: vec![((0, 0), (0, 0)); 2] }
                } else {
                    let eh = eh_hat.unwrap();
                    let mut pub_ss = Vec::with_capacity(2);
                    let mut sv = Vec::with_capacity(2);
                    let mut sm = Vec::with_capacity(2);
                    for blk in 0..2 {
                        let off = blk * dim;
                        let mut ps = (0u64, 0u64);
                        let (mut tv, mut tm) = (r_ss_aw.v[blk], r_ss_aw.m[blk]);
                        for i in 0..dim {
                            let ez = zm_of_i128(eh[off + i]);
                            ps = zm_add(ps, zm_mul(ez, ez));
                            let c2 = zm_add(ez, ez);
                            tv = ZmExt2::sub(tv, ZmExt2::mul(r0_aw.v[off + i], c2));
                            tm = ZmExt2::mac_sub(tm, ZmExt2::mac_scale(c2, r0_aw.m[off + i]));
                        }
                        pub_ss.push(ps);
                        sv.push(tv);
                        sm.push(tm);
                    }
                    aw_add(&p.pair_value_r::<ZmExt2>(a, b, &pub_ss), &Aw { v: sv, m: sm })
                };
                let log_d = dim.trailing_zeros();
                let spec = SplineSpec {
                    tables: std::slice::from_ref(&rsqrt_tab),
                    tab_of: None,
                    in_frac: 2 * ALG_FRAC + log_d,
                    val_bits: 2 * ALG_FRAC + log_d + 7,
                };
                let inv_raw: Aw<ZmExt2> = au2ext_to_aw(&p.spline_v2_ext2(&spec, &aw_to_au2ext(&ss_aw)));
                let (inv_hat, r_inv_aw, r_inv_cl) =
                    open_trunc_masked_3pc(&mut p, d, &inv_raw, rsqrt_tab.out_bits - ALG_FRAC, &mut d_rng, false);

                let r_prod_cl: Option<Vec<(u64, u64)>> = match (&r_inv_cl, &r0_cl) {
                    (Some(ri), Some(r0)) => Some(
                        (0..2 * dim)
                            .map(|i| zm_mul(zm_of_i128(ri[usize::from(i >= dim)]), zm_of_i128(r0[i])))
                            .collect::<Vec<_>>(),
                    ),
                    _ => None,
                };
                let r_prod_aw = deal_from_d_offline_zm(&mut p, d, r_prod_cl.as_deref(), 2 * dim);
                let inv_idx: Vec<usize> = (0..2 * dim).map(|i| usize::from(i >= dim)).collect();
                let r_inv_rep_aw = r_inv_aw.gather(&inv_idx);
                let r_inv_rep_cl: Option<Vec<i128>> =
                    r_inv_cl.as_ref().map(|ri| inv_idx.iter().map(|&idx| ri[idx]).collect());
                push_fliop_mul_check(
                    &mut p,
                    d,
                    &r_inv_rep_aw,
                    &r0_aw,
                    &r_prod_aw,
                    r_inv_rep_cl.as_deref(),
                    r0_cl.as_deref(),
                );
                let eh_normed_24 = local_masked_mul_3pc(
                    &p,
                    d,
                    inv_hat.as_ref().map(|v| inv_idx.iter().map(|&i| v[i]).collect::<Vec<_>>()).as_deref(),
                    eh_hat,
                    &r_inv_rep_aw,
                    &r0_aw,
                    &r_prod_aw,
                );
                let fused_36 = mtp_c.eh_proj.apply_aw_zm(&eh_normed_24);

                let (fused_hat, r_f_aw, r_f_cl) = open_trunc_masked_3pc(&mut p, d, &fused_36, 2 * ALG_FRAC, &mut d_rng, false);
                let r_fss_cl = r_f_cl.as_ref().map(|r| {
                    let mut acc = (0u64, 0u64);
                    for &v in r {
                        let vz = zm_of_i128(v);
                        acc = zm_add(acc, zm_mul(vz, vz));
                    }
                    vec![acc]
                });
                let r_fss_aw = deal_from_d_offline_zm(&mut p, d, r_fss_cl.as_deref(), 1);
                let rf_zm: Option<Vec<(u64, u64)>> =
                    r_f_cl.as_ref().map(|r| r.iter().map(|&v| zm_of_i128(v)).collect());
                push_fliop_dot_check_zm(&mut p, d, dim, &r_f_aw, &r_f_aw, &r_fss_aw, rf_zm.as_deref(), rf_zm.as_deref());
                let fss_aw = if id == d {
                    Aw { v: vec![(0, 0)], m: vec![((0, 0), (0, 0))] }
                } else {
                    let fh = fused_hat.as_ref().unwrap();
                    let mut ps = (0u64, 0u64);
                    let (mut tv, mut tm) = (r_fss_aw.v[0], r_fss_aw.m[0]);
                    for i in 0..dim {
                        let fz = zm_of_i128(fh[i]);
                        ps = zm_add(ps, zm_mul(fz, fz));
                        let c2 = zm_add(fz, fz);
                        tv = ZmExt2::sub(tv, ZmExt2::mul(r_f_aw.v[i], c2));
                        tm = ZmExt2::mac_sub(tm, ZmExt2::mac_scale(c2, r_f_aw.m[i]));
                    }
                    aw_add(&p.pair_value_r::<ZmExt2>(a, b, &[ps]), &Aw { v: vec![tv], m: vec![tm] })
                };
                let finv_raw: Aw<ZmExt2> = au2ext_to_aw(&p.spline_v2_ext2(&spec, &aw_to_au2ext(&fss_aw)));
                let (finv_hat, r_finv_aw, r_finv_cl) =
                    open_trunc_masked_3pc(&mut p, d, &finv_raw, rsqrt_tab.out_bits - ALG_FRAC, &mut d_rng, false);
                let r_fn_cl: Option<Vec<(u64, u64)>> = match (&r_finv_cl, &r_f_cl) {
                    (Some(ri), Some(rf)) => {
                        let riz = zm_of_i128(ri[0]);
                        Some(rf.iter().map(|&v| zm_mul(riz, zm_of_i128(v))).collect())
                    }
                    _ => None,
                };
                let r_fn_aw = deal_from_d_offline_zm(&mut p, d, r_fn_cl.as_deref(), dim);
                let r_finv_rep_aw = r_finv_aw.gather(&vec![0usize; dim]);
                let r_finv_rep_cl = r_finv_cl.as_ref().map(|v| vec![v[0]; dim]);
                push_fliop_mul_check(
                    &mut p,
                    d,
                    &r_finv_rep_aw,
                    &r_f_aw,
                    &r_fn_aw,
                    r_finv_rep_cl.as_deref(),
                    r_f_cl.as_deref(),
                );
                let fn_aw_24 = local_masked_mul_3pc(
                    &p,
                    d,
                    finv_hat.as_ref().map(|v| vec![v[0]; dim]).as_deref(),
                    fused_hat.as_deref(),
                    &r_finv_rep_aw,
                    &r_f_aw,
                    &r_fn_aw,
                );
                let attn_w_q: Vec<i128> = comp.model.mtp.as_ref().unwrap().block.attn_norm
                    .iter()
                    .map(|&w| q_i128(f64::from(w), ALG_FRAC))
                    .collect();
                let xn1_36 = aw_mul_pub_vec(&fn_aw_24, &attn_w_q);
                let (xn1_hat, r_xn1_aw, r_xn1_cl) = open_trunc_masked_3pc(&mut p, d, &xn1_36, 2 * ALG_FRAC, &mut d_rng, false);

                let mut mtp_st = LayerState3pc::BpMax { k_buf: Vec::new(), v_buf: Vec::new() };
                let (mtp_h_raw, mtp_h_shift, _) = run_layer_3pc(
                    &mut p,
                    d,
                    &comp.config,
                    &mtp_c.block,
                    &mut mtp_st,
                    xn1_hat.as_deref(),
                    &r_xn1_aw,
                    r_xn1_cl.as_deref(),
                    pos,
                    &recip_tab,
                    &mut d_rng,
                    AlgebraicTamper::None,
                    false,
                );
                let (mh_hat, r_mh_aw, r_mh_cl) =
                    open_trunc_masked_3pc(&mut p, d, &mtp_h_raw, mtp_h_shift, &mut d_rng, false);
                let mh_aw = if id == d {
                    Aw { v: vec![(0, 0); dim], m: vec![((0, 0), (0, 0)); dim] }
                } else {
                    let mhz: Vec<(u64, u64)> = mh_hat.as_ref().unwrap().iter().map(|&v| zm_of_i128(v)).collect();
                    aw_sub(&p.pair_value_r::<ZmExt2>(a, b, &mhz), &r_mh_aw)
                };
                let r_mss_cl = r_mh_cl.as_ref().map(|r| {
                    let mut acc = (0u64, 0u64);
                    for &v in r {
                        let vz = zm_of_i128(v);
                        acc = zm_add(acc, zm_mul(vz, vz));
                    }
                    vec![acc]
                });
                let r_mss_aw = deal_from_d_offline_zm(&mut p, d, r_mss_cl.as_deref(), 1);
                let rmh_zm: Option<Vec<(u64, u64)>> =
                    r_mh_cl.as_ref().map(|r| r.iter().map(|&v| zm_of_i128(v)).collect());
                push_fliop_dot_check_zm(&mut p, d, dim, &r_mh_aw, &r_mh_aw, &r_mss_aw, rmh_zm.as_deref(), rmh_zm.as_deref());
                let mss_aw = if id == d {
                    Aw { v: vec![(0, 0)], m: vec![((0, 0), (0, 0))] }
                } else {
                    let mh = mh_hat.as_ref().unwrap();
                    let mut ps = (0u64, 0u64);
                    let (mut tv, mut tm) = (r_mss_aw.v[0], r_mss_aw.m[0]);
                    for i in 0..dim {
                        let mz = zm_of_i128(mh[i]);
                        ps = zm_add(ps, zm_mul(mz, mz));
                        let c2 = zm_add(mz, mz);
                        tv = ZmExt2::sub(tv, ZmExt2::mul(r_mh_aw.v[i], c2));
                        tm = ZmExt2::mac_sub(tm, ZmExt2::mac_scale(c2, r_mh_aw.m[i]));
                    }
                    aw_add(&p.pair_value_r::<ZmExt2>(a, b, &[ps]), &Aw { v: vec![tv], m: vec![tm] })
                };
                let minv_raw: Aw<ZmExt2> = au2ext_to_aw(&p.spline_v2_ext2(&spec, &aw_to_au2ext(&mss_aw)));
                let (minv_hat, r_minv_aw, r_minv_cl) =
                    open_trunc_masked_3pc(&mut p, d, &minv_raw, rsqrt_tab.out_bits - ALG_FRAC, &mut d_rng, false);
                let r_mn_cl: Option<Vec<(u64, u64)>> = match (&r_minv_cl, &r_mh_cl) {
                    (Some(ri), Some(rm)) => {
                        let riz = zm_of_i128(ri[0]);
                        Some(rm.iter().map(|&v| zm_mul(riz, zm_of_i128(v))).collect::<Vec<_>>())
                    }
                    _ => None,
                };
                let r_mn_aw = deal_from_d_offline_zm(&mut p, d, r_mn_cl.as_deref(), dim);
                let r_minv_rep_aw = r_minv_aw.gather(&vec![0usize; dim]);
                let r_minv_rep_cl = r_minv_cl.as_ref().map(|v| vec![v[0]; dim]);
                push_fliop_mul_check(
                    &mut p,
                    d,
                    &r_minv_rep_aw,
                    &r_mh_aw,
                    &r_mn_aw,
                    r_minv_rep_cl.as_deref(),
                    r_mh_cl.as_deref(),
                );
                let m_norm_24 = local_masked_mul_3pc(
                    &p,
                    d,
                    minv_hat.as_ref().map(|v| vec![v[0]; dim]).as_deref(),
                    mh_hat.as_deref(),
                    &r_minv_rep_aw,
                    &r_mh_aw,
                    &r_mn_aw,
                );
                let m_logits_36 = mtp_c.lm_head_mtp_folded.apply_aw_zm(&m_norm_24);
                let rounds_inf: u64 = p.net.stats.values().map(|s| s.rounds).sum();
                let fliop_stats = p.verify_fliop_batch()?;
                let rounds_before_flush: u64 = p.net.stats.values().map(|s| s.rounds).sum();
                p.try_flush()?;
                let flush_ex = p.net.stats.values().map(|s| s.rounds).sum::<u64>().saturating_sub(rounds_before_flush);

                let kappa = p.key_r::<ZmExt2>((id + 1) % 3);
                let m_logits_trunc = m_logits_36.range(0..vocab);
                let inf_ex = rounds_inf.saturating_sub(rounds0);
                let verify_ex = fliop_stats.verify_online_rounds + flush_ex;
                let metrics = AlgebraicMpcMetrics {
                    model_name: format!("{} (blk.{} MTP)", comp.config.name, comp.config.num_layers),
                    protocol: "(2, 3) Malicious 3PC RSS MTP Draft (Secret-Shared Output)".into(),
                    num_layers: 1,
                    power_retention_layers: 0,
                    bpmax_layers: 1,
                    bilinear_glu_layers: 1,
                    taper_norm_barriers: 1,
                    fss_trunk_invocations: 2,
                    fss_output_norm_invocations: 1,
                    public_proj_wire_bytes: 0,
                    trunk_online_exchanges: inf_ex,
                    output_norm_online_exchanges: 0,
                    verify_online_exchanges: verify_ex,
                    trunk_wan_rtts: inf_ex as f64 * 0.5,
                    inference_wan_rtts: inf_ex as f64 * 0.5,
                    total_wan_rtts: (inf_ex + verify_ex) as f64 * 0.5,
                    steps: 1,
                    serial_link_exchanges: None,
                    online_wire_bytes: p.net.stats.values().map(|s| s.online_sent).sum(),
                    offline_wire_bytes: p.net.stats.values().map(|s| s.offline_sent).sum(),
                    fliop_quadratic_checks: fliop_stats.quadratic_checks,
                    sacrificed_companion_triples: 0,
                    soundness_error_log2: fliop_stats.soundness_error_log2,
                    elapsed_ms: 0.0,
                };
                Ok((id, kappa, mh_aw, m_logits_trunc, metrics))
            })
        })
        .collect();

    let mut kappas = [((0u64, 0u64), (0u64, 0u64)); 3];
    let mut h_shares: [Option<Aw<ZmExt2>>; 3] = [None, None, None];
    let mut l_shares: [Option<Aw<ZmExt2>>; 3] = [None, None, None];
    let mut out_m = None;
    let mut total_online_bytes = 0u64;
    let mut total_offline_bytes = 0u64;
    for h in handles {
        let (cid, kap, haw, law, m) = h.join().expect("MTP 3PC thread panicked")?;
        kappas[cid] = kap;
        h_shares[cid] = Some(haw);
        l_shares[cid] = Some(law);
        total_online_bytes += m.online_wire_bytes;
        total_offline_bytes += m.offline_wire_bytes;
        if cid == 1 {
            out_m = Some(m);
        }
    }
    let h_arr = [h_shares[0].take().unwrap(), h_shares[1].take().unwrap(), h_shares[2].take().unwrap()];
    let l_arr = [l_shares[0].take().unwrap(), l_shares[1].take().unwrap(), l_shares[2].take().unwrap()];
    let (hidden, hidden_shares) = verify_client_3pc_output_shares(&kappas, &h_arr, ALG_FRAC)?;
    let (logits, logits_shares) = verify_client_3pc_output_shares(&kappas, &l_arr, 3 * ALG_FRAC)?;
    let mut m = out_m.unwrap();
    m.online_wire_bytes = total_online_bytes;
    m.offline_wire_bytes = total_offline_bytes;
    m.elapsed_ms = t_start.elapsed().as_secs_f64() * 1e3;
    Ok(AlgebraicMpcOutput {
        hidden,
        logits,
        hidden_shares,
        logits_shares,
        evaluators_opened_cleartext_output: false,
        metrics: m,
    })
}

// =================================================================================================
// PART B: Strictly Isolated 2-Thread `(2, 2)` Dishonest-Majority Operatorless MPC
//         (`UnixStream` Wire + RLWE Base OT + KOS15 OT Extension + Burn-on-Audit Companion Sacrifice)
// =================================================================================================

/// One `(2, 2)` SPDZ-authenticated share element over `ZmExt2 = F_p61 x F_m61` held strictly by
/// ONE seat (`seat_id in {0, 1}`): `v_0 + v_1 = v`, `m_0 + m_1 = (Delta_0 + Delta_1) * v`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Auth2Elem {
    pub vp: u64,
    pub vq: u64,
    pub mp: (u64, u64),
    pub mq: (u64, u64),
}

impl Auth2Elem {
    #[inline]
    fn add(self, o: Self) -> Self {
        Self {
            vp: fp61_add(self.vp, o.vp),
            vq: m61_add(self.vq, o.vq),
            mp: p61_add(self.mp, o.mp),
            mq: m61_e2_add(self.mq, o.mq),
        }
    }
    #[inline]
    fn sub(self, o: Self) -> Self {
        Self {
            vp: fp61_sub(self.vp, o.vp),
            vq: m61_sub(self.vq, o.vq),
            mp: p61_sub(self.mp, o.mp),
            mq: m61_e2_sub(self.mq, o.mq),
        }
    }
    #[inline]
    fn scale_zm(self, (sp, sq): (u64, u64)) -> Self {
        Self {
            vp: fp61_mul(self.vp, sp),
            vq: m61_mul(self.vq, sq),
            mp: p61_scale(sp, self.mp),
            mq: m61_e2_scale(sq, self.mq),
        }
    }
    #[inline]
    fn scale_i128(self, c: i128) -> Self {
        self.scale_zm(zm_of_i128(c))
    }
}

/// Geometry of one GDN chunk flush under the current dense protocols.
/// Sizes are lower bounds on named live buffers, excluding working space,
/// existing state, allocator overhead and concurrently executing parties.
#[derive(Clone, Copy, Debug)]
pub struct RolloverCost {
    pub products: usize,
    /// Two Aw operands, each one residue pair and two MAC pairs per product.
    pub fliop_operand_bytes: usize,
    /// Bytes in one receiver column matrix or its correction message for
    /// the three Gilboa products per sacrificed Beaver triple.
    pub gilboa_matrix_bytes: usize,
    /// Largest mandatory KOS correction message, for eight authenticated
    /// values per Beaver triple. The link rejects larger frames.
    pub authentication_frame_bytes: usize,
}

fn kos_frame_bytes(bits: usize) -> Option<usize> {
    bits.checked_add(128)?.div_ceil(8).checked_mul(128)
}

impl RolloverCost {
    pub fn for_chunk(heads: usize, width: usize, steps: usize) -> Option<Self> {
        let pairs = width.checked_mul(width.checked_add(1)?)? / 2;
        let products = heads.checked_mul(width)?.checked_mul(pairs)?.checked_mul(steps)?;
        if products == 0 {
            return None;
        }
        Some(Self {
            products,
            fliop_operand_bytes: products.checked_mul(2 * 6 * 8)?,
            gilboa_matrix_bytes: kos_frame_bytes(products.checked_mul(3 * 122)?)?,
            authentication_frame_bytes: kos_frame_bytes(products.checked_mul(8 * 122)?)?,
        })
    }

    /// Passing the frame limit is necessary, but does not establish that
    /// this process has enough RAM for all simultaneously live buffers.
    pub fn fits_two_seat_frame(&self) -> bool {
        self.authentication_frame_bytes <= SeatLink::MAX_SEAT_FRAME_BYTES
    }
}

#[test]
fn rollover_preflight_prices_real_shapes_without_allocating_them() {
    let small = RolloverCost::for_chunk(32, 4, 2).unwrap();
    assert!(small.fits_two_seat_frame());
    let real = RolloverCost::for_chunk(16, 128, 2).unwrap();
    assert_eq!(real.products, 33_816_576);
    assert_eq!(real.gilboa_matrix_bytes, real.products * 3 * 122 * 16 + 2048);
    assert!(!real.fits_two_seat_frame());
    let wide = RolloverCost::for_chunk(16, 128, 32).unwrap();
    assert_eq!(wide.fliop_operand_bytes, 51_942_260_736);
    assert!(RolloverCost::for_chunk(2, usize::MAX, 3).is_none());
}

/// Framed bidirectional OS socket link between two strictly isolated 2-seat threads.
struct SeatLink {
    seat_id: usize,
    r: UnixStream,
    w: UnixStream,
    online_exchanges: u64,
    offline_exchanges: u64,
    online_wire_bytes: u64,
    offline_wire_bytes: u64,
}

impl SeatLink {
    const MAX_SEAT_FRAME_BYTES: usize = 512 << 20;

    fn pair() -> Result<(Self, Self), Algebraic2SeatError> {
        let (w0, r1) = UnixStream::pair().map_err(|e| Algebraic2SeatError::Transport(e.to_string()))?;
        let (w1, r0) = UnixStream::pair().map_err(|e| Algebraic2SeatError::Transport(e.to_string()))?;
        Ok((
            Self { seat_id: 0, r: r0, w: w0, online_exchanges: 0, offline_exchanges: 0, online_wire_bytes: 0, offline_wire_bytes: 0 },
            Self { seat_id: 1, r: r1, w: w1, online_exchanges: 0, offline_exchanges: 0, online_wire_bytes: 0, offline_wire_bytes: 0 },
        ))
    }

    fn write_frame(w: &mut UnixStream, payload: &[u8]) -> Result<(), Algebraic2SeatError> {
        if payload.len() > Self::MAX_SEAT_FRAME_BYTES {
            return Err(Algebraic2SeatError::Transport("oversized seat frame".into()));
        }
        let len = (payload.len() as u64).to_le_bytes();
        w.write_all(&len).map_err(|e| Algebraic2SeatError::Transport(e.to_string()))?;
        w.write_all(payload).map_err(|e| Algebraic2SeatError::Transport(e.to_string()))
    }

    fn read_frame(r: &mut UnixStream) -> Result<Vec<u8>, Algebraic2SeatError> {
        let mut hdr = [0u8; 8];
        r.read_exact(&mut hdr).map_err(|e| Algebraic2SeatError::Transport(e.to_string()))?;
        let len = u64::from_le_bytes(hdr) as usize;
        if len > Self::MAX_SEAT_FRAME_BYTES {
            return Err(Algebraic2SeatError::Transport("oversized seat frame".into()));
        }
        let mut buf = vec![0u8; len];
        r.read_exact(&mut buf).map_err(|e| Algebraic2SeatError::Transport(e.to_string()))?;
        Ok(buf)
    }

    /// Deadlock-free asymmetric-order bidirectional framed exchange across directional `UnixStream`
    /// pipes: Seat 0 writes while Seat 1 reads, then Seat 0 reads while Seat 1 writes, so the peer
    /// always actively drains `AF_UNIX` `SO_SNDBUF` regardless of frame size (zero `sock_wait_for_wmem`
    /// mutual block and zero per-round thread-spawn overhead!).
    fn exchange(&mut self, payload: &[u8], kind: Traffic) -> Result<Vec<u8>, Algebraic2SeatError> {
        let wire_len = (8 + payload.len()) as u64;
        match kind {
            Traffic::Online => {
                self.online_exchanges += 1;
                self.online_wire_bytes += wire_len;
            }
            Traffic::Offline => {
                self.offline_exchanges += 1;
                self.offline_wire_bytes += wire_len;
            }
        }
        let res = if self.seat_id == 0 {
            Self::write_frame(&mut self.w, payload).and_then(|()| Self::read_frame(&mut self.r))
        } else {
            Self::read_frame(&mut self.r).and_then(|rec| Self::write_frame(&mut self.w, payload).map(|()| rec))
        };
        if res.is_err() {
            let _ = self.w.shutdown(std::net::Shutdown::Both);
            let _ = self.r.shutdown(std::net::Shutdown::Both);
        }
        res
    }

    /// Salted domain-separated commit-then-reveal preventing rushing-seat challenge grinding.
    fn commit_reveal(
        &mut self,
        rng: &mut Stream,
        domain: &[u8],
        payload: &[u8],
        kind: Traffic,
    ) -> Result<Vec<u8>, Algebraic2SeatError> {
        let mut salt = [0u8; 32];
        salt[..16].copy_from_slice(&rng.block());
        salt[16..].copy_from_slice(&rng.block());
        let mut com_in = Vec::with_capacity(domain.len() + 1 + 32 + payload.len());
        com_in.extend_from_slice(domain);
        com_in.push(self.seat_id as u8);
        com_in.extend_from_slice(&salt);
        com_in.extend_from_slice(payload);
        let mut com = [0u8; 32];
        turboshake256(&com_in, 0x1F, &mut com);

        let peer_com = self.exchange(&com, kind)?;
        if peer_com.len() != 32 {
            return Err(Algebraic2SeatError::Transport("bad commit len".into()));
        }
        let mut reveal = Vec::with_capacity(32 + payload.len());
        reveal.extend_from_slice(&salt);
        reveal.extend_from_slice(payload);
        let peer_rev = self.exchange(&reveal, kind)?;
        if peer_rev.len() < 32 {
            return Err(Algebraic2SeatError::Transport("bad reveal len".into()));
        }
        let (peer_salt, peer_payload) = peer_rev.split_at(32);
        let mut chk_in = Vec::with_capacity(domain.len() + 1 + 32 + peer_payload.len());
        chk_in.extend_from_slice(domain);
        chk_in.push((1 - self.seat_id) as u8);
        chk_in.extend_from_slice(peer_salt);
        chk_in.extend_from_slice(peer_payload);
        let mut chk = [0u8; 32];
        turboshake256(&chk_in, 0x1F, &mut chk);
        if chk != peer_com.as_slice() {
            return Err(Algebraic2SeatError::IdentifiableAbort {
                accused_peer: 1 - self.seat_id,
                stage: String::from_utf8_lossy(domain).into_owned(),
                reason: "peer equivocated on salted commit-reveal opening".into(),
            });
        }
        Ok(peer_payload.to_vec())
    }
}

/// Real Post-Quantum RLWE 1-out-of-2 Base OT (`128` base OTs over `R_{P61} = Z_{P61}[X]/(X^2048+1)`
/// using `dark_pcg_custody::ole::{ntt, intt}`) + KOS15 correlation-checked OT Extension state
/// held strictly by ONE seat!
struct TwoSeatOtChannel {
    /// Sender-role KOS15 correlation vector `delta in {0,1}^128` and 128 base seeds (chosen when this seat was base-OT receiver).
    send_delta: u128,
    send_seeds: [[u8; 32]; 128],
    /// Receiver-role 128 pairs of base seeds (chosen when this seat was base-OT sender).
    recv_seeds: [[[u8; 32]; 2]; 128],
    ext_seq: u64,
    fault_kos_cols: u128,
}

fn poly_from_seed(seed: &[u8; 32], label: &str, idx: u64) -> [u64; RLWE_N] {
    let mut st = Stream::new(seed, label, idx);
    core::array::from_fn(|_| st.fp())
}

fn poly_short_centered(rng: &mut Stream) -> [u64; RLWE_N] {
    core::array::from_fn(|_| {
        let r = ((rng.u128() as u64) & 0x1FFF) as i64 - 4096;
        if r >= 0 { r as u64 } else { P61 - ((-r) as u64) }
    })
}

fn rlwe_poly_mul(a_ntt: &[u64; RLWE_N], b: &[u64; RLWE_N]) -> [u64; RLWE_N] {
    let mut bn = *b;
    rlwe_ntt(&mut bn);
    let mut c: [u64; RLWE_N] = core::array::from_fn(|i| fp61_mul(a_ntt[i], bn[i]));
    rlwe_intt(&mut c);
    c
}

/// Deterministic Peikert 1-bit RLWE reconciliation (sender side) on 256 coefficients:
/// splits `[0, P61)` into 4 quarters `q = floor(4*c / P61) in {0,1,2,3}`, outputs `key_bit = q >> 1`
/// and `hint_bit = q & 1` (`32` bytes), then hashes the 256 key bits via `TurboSHAKE256`.
/// Error-free for any centered RLWE noise `|noise| < P61 / 8 ~ 2^{58}` (actual noise `< 2^{36}`).
fn poly_reconcile_send(poly: &[u64; RLWE_N], domain: &[u8], idx: u32) -> ([u8; 32], [u8; 32]) {
    let mut key_bits = [0u8; 32];
    let mut hint_bits = [0u8; 32];
    for i in 0..256usize {
        let q = (((poly[i] as u128) * 4) / (P61 as u128)) as u8;
        if ((q >> 1) & 1) == 1 {
            key_bits[i / 8] |= 1u8 << (i & 7);
        }
        if (q & 1) == 1 {
            hint_bits[i / 8] |= 1u8 << (i & 7);
        }
    }
    let mut inp = Vec::with_capacity(domain.len() + 36);
    inp.extend_from_slice(domain);
    inp.extend_from_slice(&idx.to_le_bytes());
    inp.extend_from_slice(&key_bits);
    let mut out = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut out);
    (out, hint_bits)
}

/// Deterministic Peikert 1-bit RLWE reconciliation (receiver side) matching `poly_reconcile_send`.
fn poly_reconcile_recv(poly: &[u64; RLWE_N], hint_bits: &[u8], domain: &[u8], idx: u32) -> [u8; 32] {
    let eighth = P61 / 8;
    let half = P61 / 2;
    let mut key_bits = [0u8; 32];
    for i in 0..256usize {
        let h = (hint_bits[i / 8] >> (i & 7)) & 1;
        let shifted = if h == 0 { fp61_add(poly[i], eighth) } else { fp61_sub(poly[i], eighth) };
        if shifted >= half {
            key_bits[i / 8] |= 1u8 << (i & 7);
        }
    }
    let mut inp = Vec::with_capacity(domain.len() + 36);
    inp.extend_from_slice(domain);
    inp.extend_from_slice(&idx.to_le_bytes());
    inp.extend_from_slice(&key_bits);
    let mut out = [0u8; 32];
    turboshake256(&inp, 0x1F, &mut out);
    out
}

fn enc_poly(p: &[u64; RLWE_N]) -> Vec<u8> {
    enc_u64(p)
}

fn dec_poly(b: &[u8]) -> Result<[u64; RLWE_N], Algebraic2SeatError> {
    let w = dec_words(b).map_err(|_| Algebraic2SeatError::Transport("bad RLWE poly frame".into()))?;
    if w.len() != RLWE_N || w.iter().any(|&v| v >= P61) {
        return Err(Algebraic2SeatError::Transport("unreduced RLWE poly".into()));
    }
    Ok(w.try_into().unwrap())
}

impl TwoSeatOtChannel {
    /// Run real 2-party post-quantum RLWE Base OT (`128` base OTs in BOTH directions!) over `link`.
    /// Seat 0 and Seat 1 run on separate threads; neither ever sees the other's secrets.
    fn setup(link: &mut SeatLink, rng: &mut Stream) -> Result<Self, Algebraic2SeatError> {
        // 1. Coin-toss unbiased common CRS seed via salted commit-reveal over `link`.
        let mut own_crs = [0u8; 32];
        own_crs[..16].copy_from_slice(&rng.block());
        own_crs[16..].copy_from_slice(&rng.block());
        let peer_crs = link.commit_reveal(rng, b"alg3/2seat/rlwe-ot-crs/v1", &own_crs, Traffic::Offline)?;
        let mut crs_seed = [0u8; 32];
        for i in 0..32 {
            crs_seed[i] = own_crs[i] ^ peer_crs[i];
        }
        let mut a_ntt = poly_from_seed(&crs_seed, "alg3/rlwe-ot/a", 0);
        rlwe_ntt(&mut a_ntt);

        // 2. Round 1 (simultaneous both directions): each seat generates its 128-bit KOS delta + 128 independent
        //    Masny-Rindal / PVW RLWE public keys over `R_{P61} = Z_{P61}[X]/(X^2048 + 1)`.
        let mut delta_bytes = [0u8; 16];
        delta_bytes.copy_from_slice(&rng.block());
        let send_delta = u128::from_le_bytes(delta_bytes);
        let u_polys: Vec<[u64; RLWE_N]> = (0..128u64)
            .map(|k| poly_from_seed(&crs_seed, "alg3/rlwe-ot/u", k))
            .collect();

        let mut my_s: Vec<[u64; RLWE_N]> = Vec::with_capacity(128);
        let mut my_pk0_buf = Vec::with_capacity(128 * RLWE_N * 8);
        for k in 0..128usize {
            let sk = poly_short_centered(rng);
            let ek = poly_short_centered(rng);
            let ask = rlwe_poly_mul(&a_ntt, &sk);
            let pkb: [u64; RLWE_N] = core::array::from_fn(|i| fp61_add(ask[i], ek[i]));
            let bit = ((send_delta >> k) & 1) == 1;
            let pk0: [u64; RLWE_N] = if bit {
                core::array::from_fn(|i| fp61_sub(pkb[i], u_polys[k][i]))
            } else {
                pkb
            };
            my_s.push(sk);
            my_pk0_buf.extend_from_slice(&enc_poly(&pk0));
        }
        let peer_pk0_buf = link.exchange(&my_pk0_buf, Traffic::Offline)?;
        if peer_pk0_buf.len() != 128 * RLWE_N * 8 {
            return Err(Algebraic2SeatError::Transport("bad RLWE base-OT round 1 len".into()));
        }

        // 3. Round 2 (simultaneous both directions): Base-OT Sender encrypts fresh `(seed_0, seed_1)` under
        //    `(peer_pk0_k, peer_pk0_k + u_k)` with error-free Peikert 1-bit reconciliation hints (`32 B` each)!
        let mut recv_seeds = [[[0u8; 32]; 2]; 128];
        let stride = RLWE_N * 8 + 128; // c0 || hint0(32) || ct0(32) || hint1(32) || ct1(32)
        let mut ct_buf = Vec::with_capacity(128 * stride);
        for k in 0..128usize {
            let peer_pk0 = dec_poly(&peer_pk0_buf[k * RLWE_N * 8..(k + 1) * RLWE_N * 8])?;
            let peer_pk1: [u64; RLWE_N] = core::array::from_fn(|i| fp61_add(peer_pk0[i], u_polys[k][i]));
            let rk = poly_short_centered(rng);
            let e1 = poly_short_centered(rng);
            let e2 = poly_short_centered(rng);
            let c0_raw = rlwe_poly_mul(&a_ntt, &rk);
            let c0: [u64; RLWE_N] = core::array::from_fn(|i| fp61_add(c0_raw[i], e1[i]));

            let mut pk0_ntt = peer_pk0;
            rlwe_ntt(&mut pk0_ntt);
            let mut pk1_ntt = peer_pk1;
            rlwe_ntt(&mut pk1_ntt);
            let sh0_raw = rlwe_poly_mul(&pk0_ntt, &rk);
            let sh1_raw = rlwe_poly_mul(&pk1_ntt, &rk);
            let sh0: [u64; RLWE_N] = core::array::from_fn(|i| fp61_add(sh0_raw[i], e2[i]));
            let sh1: [u64; RLWE_N] = core::array::from_fn(|i| fp61_add(sh1_raw[i], e2[i]));

            let (pad0, hint0) = poly_reconcile_send(&sh0, b"alg3/rlwe-ot/pad0", k as u32);
            let (pad1, hint1) = poly_reconcile_send(&sh1, b"alg3/rlwe-ot/pad1", k as u32);
            let mut m0 = [0u8; 32];
            let mut m1 = [0u8; 32];
            m0[..16].copy_from_slice(&rng.block());
            m0[16..].copy_from_slice(&rng.block());
            m1[..16].copy_from_slice(&rng.block());
            m1[16..].copy_from_slice(&rng.block());
            recv_seeds[k] = [m0, m1];

            ct_buf.extend_from_slice(&enc_poly(&c0));
            ct_buf.extend_from_slice(&hint0);
            for i in 0..32 {
                ct_buf.push(m0[i] ^ pad0[i]);
            }
            ct_buf.extend_from_slice(&hint1);
            for i in 0..32 {
                ct_buf.push(m1[i] ^ pad1[i]);
            }
        }
        let peer_ct_buf = link.exchange(&ct_buf, Traffic::Offline)?;
        if peer_ct_buf.len() != 128 * stride {
            return Err(Algebraic2SeatError::Transport("bad RLWE base-OT round 2 len".into()));
        }

        // 4. Base-OT Receiver reconciles & decrypts ONLY the chosen `send_seeds[k] = m_{bit_k}`!
        let mut send_seeds = [[0u8; 32]; 128];
        for k in 0..128usize {
            let chunk = &peer_ct_buf[k * stride..(k + 1) * stride];
            let mut c0_ntt = dec_poly(&chunk[..RLWE_N * 8])?;
            rlwe_ntt(&mut c0_ntt);
            let shared = rlwe_poly_mul(&c0_ntt, &my_s[k]);
            let bit = ((send_delta >> k) & 1) == 1;
            let (hint, ct, dom) = if bit {
                (&chunk[RLWE_N * 8 + 64..RLWE_N * 8 + 96], &chunk[RLWE_N * 8 + 96..RLWE_N * 8 + 128], b"alg3/rlwe-ot/pad1".as_slice())
            } else {
                (&chunk[RLWE_N * 8..RLWE_N * 8 + 32], &chunk[RLWE_N * 8 + 32..RLWE_N * 8 + 64], b"alg3/rlwe-ot/pad0".as_slice())
            };
            let pad = poly_reconcile_recv(&shared, hint, dom, k as u32);
            for i in 0..32 {
                send_seeds[k][i] = ct[i] ^ pad[i];
            }
        }

        Ok(Self { send_delta, send_seeds, recv_seeds, ext_seq: 0, fault_kos_cols: 0 })
    }

    /// Forward-secure KOS15 correlation-checked bit-OT extension (`m` choice bits in `choices`,
    /// checked with `KOS_CHECK = 128` extra masking rows over `GF(2^128)`!).
    /// Runs SIMULTANEOUSLY in both directions over `link`:
    /// - As OT Receiver on `my_choices` (`m` bits): returns `my_t[j] in GF(2^128)` (`q_peer[j] ^ x_j * delta_peer`).
    /// - As OT Sender on peer's `m` choice bits: returns `my_q[j] in GF(2^128)` (`t_peer[j] ^ x_peer_j * my_delta`).
    fn kos_extend_both(
        &mut self,
        link: &mut SeatLink,
        rng: &mut Stream,
        my_choices: &[bool],
    ) -> Result<(Vec<u128>, Vec<u128>), Algebraic2SeatError> {
        self.kos_extend_both_with_traffic(link, rng, my_choices, Traffic::Offline)
    }

    fn kos_extend_both_with_traffic(
        &mut self,
        link: &mut SeatLink,
        rng: &mut Stream,
        my_choices: &[bool],
        kind: Traffic,
    ) -> Result<(Vec<u128>, Vec<u128>), Algebraic2SeatError> {
        const KOS_EXTRA: usize = 128;
        let m = my_choices.len();
        if kos_frame_bytes(m).is_none_or(|bytes| bytes > SeatLink::MAX_SEAT_FRAME_BYTES) {
            return Err(Algebraic2SeatError::Shape("KOS correction exceeds seat frame".into()));
        }
        let total_rows = m + KOS_EXTRA;
        let row_bytes = total_rows.div_ceil(8);
        let seq = self.ext_seq;
        self.ext_seq += 1;

        // Build full choice bitvector `x` (`m` real choice bits + `128` uniform KOS check bits).
        let mut x_bytes = vec![0u8; row_bytes];
        for (i, &b) in my_choices.iter().enumerate() {
            if b {
                x_bytes[i / 8] |= 1u8 << (i & 7);
            }
        }
        for k in 0..KOS_EXTRA {
            let idx = m + k;
            if ((rng.u128() as u64) & 1) == 1 {
                x_bytes[idx / 8] |= 1u8 << (idx & 7);
            }
        }

        // Receiver expands 128 pairs `(t0_col[k], t1_col[k])` of length `row_bytes`, sends `u_col[k] = t0 ^ t1 ^ x`!
        let mut t0_cols = vec![vec![0u8; row_bytes]; 128];
        let mut u_msg = Vec::with_capacity(128 * row_bytes);
        for k in 0..128usize {
            let mut s0 = Stream::new(&self.recv_seeds[k][0], "alg3/kos/ext", seq);
            let mut s1 = Stream::new(&self.recv_seeds[k][1], "alg3/kos/ext", seq);
            let mut c0 = vec![0u8; row_bytes];
            let mut c1 = vec![0u8; row_bytes];
            for chunk in c0.chunks_mut(16) {
                let b = s0.block();
                chunk.copy_from_slice(&b[..chunk.len()]);
            }
            for chunk in c1.chunks_mut(16) {
                let b = s1.block();
                chunk.copy_from_slice(&b[..chunk.len()]);
            }
            // Ratchet base seeds immediately for forward secrecy!
            self.recv_seeds[k][0] = {
                let mut ns = [0u8; 32];
                ns[..16].copy_from_slice(&s0.block());
                ns[16..].copy_from_slice(&s0.block());
                ns
            };
            self.recv_seeds[k][1] = {
                let mut ns = [0u8; 32];
                ns[..16].copy_from_slice(&s1.block());
                ns[16..].copy_from_slice(&s1.block());
                ns
            };
            let flip = ((self.fault_kos_cols >> k) & 1) == 1;
            for b_i in 0..row_bytes {
                let mut u = c0[b_i] ^ c1[b_i] ^ x_bytes[b_i];
                if flip && b_i == 0 {
                    u ^= 1;
                }
                u_msg.push(u);
            }
            t0_cols[k] = c0;
        }

        // Simultaneous wire exchange of `u_msg` (`kind`)!
        let peer_u_msg = link.exchange(&u_msg, kind)?;
        if peer_u_msg.len() != 128 * row_bytes {
            return Err(Algebraic2SeatError::Transport("bad KOS u_msg len".into()));
        }

        // Transpose `t0_cols` -> `t_rows[j] in u128` (`total_rows`)!
        let mut t_rows = vec![0u128; total_rows];
        for k in 0..128usize {
            let col = &t0_cols[k];
            for j in 0..total_rows {
                if ((col[j / 8] >> (j & 7)) & 1) == 1 {
                    t_rows[j] |= 1u128 << k;
                }
            }
        }

        // Sender computes `q_cols[k] = G(send_seeds[k]) ^ (delta_k * peer_u_col[k])`, ratchets seeds!
        let mut q_rows = vec![0u128; total_rows];
        for k in 0..128usize {
            let mut ss = Stream::new(&self.send_seeds[k], "alg3/kos/ext", seq);
            let mut col = vec![0u8; row_bytes];
            for chunk in col.chunks_mut(16) {
                let b = ss.block();
                chunk.copy_from_slice(&b[..chunk.len()]);
            }
            self.send_seeds[k] = {
                let mut ns = [0u8; 32];
                ns[..16].copy_from_slice(&ss.block());
                ns[16..].copy_from_slice(&ss.block());
                ns
            };
            let d_bit = ((self.send_delta >> k) & 1) == 1;
            let pu = &peer_u_msg[k * row_bytes..(k + 1) * row_bytes];
            for j in 0..total_rows {
                let gb = (col[j / 8] >> (j & 7)) & 1;
                let ub = if d_bit { (pu[j / 8] >> (j & 7)) & 1 } else { 0 };
                if (gb ^ ub) == 1 {
                    q_rows[j] |= 1u128 << k;
                }
            }
        }

        // KOS15 Correlation Check (`GF(2^128)`): Fiat-Shamir `chi_j` derived from `u_msg` (for receiver)
        // and `peer_u_msg` (for sender)!
        let gf128_mul = |a: u128, b: u128| -> u128 {
            let (mut lo, mut hi) = (0u128, 0u128);
            for i in 0..128 {
                if ((b >> i) & 1) == 1 {
                    lo ^= a << i;
                    if i > 0 {
                        hi ^= a >> (128 - i);
                    }
                }
            }
            let over = (hi >> 127) ^ (hi >> 126) ^ (hi >> 121);
            lo ^ hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7) ^ over ^ (over << 1) ^ (over << 2) ^ (over << 7)
        };
        let chi_seed = |msg: &[u8]| -> [u8; 32] {
            let mut s = [0u8; 32];
            turboshake256(msg, 0x1F, &mut s);
            s
        };
        let mut st_recv_chi = Stream::new(&chi_seed(&u_msg), "alg3/kos/chi", seq);
        let (mut x_chk, mut t_chk) = (0u128, 0u128);
        for j in 0..total_rows {
            let chi = st_recv_chi.u128();
            if ((x_bytes[j / 8] >> (j & 7)) & 1) == 1 {
                x_chk ^= chi;
            }
            t_chk ^= gf128_mul(t_rows[j], chi);
        }
        let mut chk_msg = [0u8; 32];
        chk_msg[..16].copy_from_slice(&x_chk.to_le_bytes());
        chk_msg[16..].copy_from_slice(&t_chk.to_le_bytes());
        let peer_chk = link.exchange(&chk_msg, kind)?;
        if peer_chk.len() != 32 {
            return Err(Algebraic2SeatError::Transport("bad KOS check frame".into()));
        }
        let peer_x = u128::from_le_bytes(peer_chk[..16].try_into().unwrap());
        let peer_t = u128::from_le_bytes(peer_chk[16..32].try_into().unwrap());
        let mut st_send_chi = Stream::new(&chi_seed(&peer_u_msg), "alg3/kos/chi", seq);
        let mut q_chk = 0u128;
        for j in 0..total_rows {
            let chi = st_send_chi.u128();
            q_chk ^= gf128_mul(q_rows[j], chi);
        }
        if q_chk != (peer_t ^ gf128_mul(peer_x, self.send_delta)) {
            return Err(Algebraic2SeatError::KosCheckFailed { seat: link.seat_id });
        }

        t_rows.truncate(m);
        q_rows.truncate(m);
        Ok((t_rows, q_rows))
    }

    /// Real 2-party Gilboa OLE over `ZmExt2 = F_p61 x F_m61` (`a_me * b_peer + a_peer * b_me`!).
    /// Executed simultaneously across both isolated threads over `link` (`Traffic::Offline`):
    /// returns additive shares `c_me` such that `c_0 + c_1 == (a_0 + a_1) * (b_0 + b_1)` in `F_p61 x F_m61`!
    fn gilboa_mul_zm(
        &mut self,
        link: &mut SeatLink,
        rng: &mut Stream,
        a_me: &[(u64, u64)],
        b_me: &[(u64, u64)],
        kind: Traffic,
    ) -> Result<Vec<(u64, u64)>, Algebraic2SeatError> {
        let n = a_me.len();
        debug_assert_eq!(b_me.len(), n);
        if n == 0 {
            return Ok(Vec::new());
        }
        // Decompose `b_me` into `61` P61 choice bits + `61` M61 choice bits per element!
        let mut choices = Vec::with_capacity(n * 122);
        for &(bp, bq) in b_me {
            for bit in 0..61 {
                choices.push(((bp >> bit) & 1) == 1);
            }
            for bit in 0..61 {
                choices.push(((bq >> bit) & 1) == 1);
            }
        }
        let (t_rows, q_rows) = self.kos_extend_both_with_traffic(link, rng, &choices, kind)?;

        let crh_u64 = |row: u128, idx: usize, mod_p: bool| -> u64 {
            let mut inp = [0u8; 25];
            inp[..16].copy_from_slice(&row.to_le_bytes());
            inp[16..24].copy_from_slice(&(idx as u64).to_le_bytes());
            inp[24] = u8::from(mod_p);
            let mut out = [0u8; 16];
            turboshake256(&inp, 0x1F, &mut out);
            let v = u128::from_le_bytes(out);
            if mod_p { fp61_reduce128(v) } else { m61_reduce128(v) }
        };

        // Sender computes `tau[idx] = H(q_row ^ delta) - H(q_row) + 2^bit * a_me` and accumulates `-sum H(q_row)`.
        let send_delta = self.send_delta;
        let mut tau_words = vec![0u64; n * 122];
        let mut send_acc_p = vec![0u64; n];
        let mut send_acc_q = vec![0u64; n];
        let workers = if n >= 128 { 8usize } else if n >= 32 { 4usize } else { 1usize };
        let chunk = n.div_ceil(workers);
        std::thread::scope(|s| {
            let mut tau_rest = tau_words.as_mut_slice();
            let mut sp_rest = send_acc_p.as_mut_slice();
            let mut sq_rest = send_acc_q.as_mut_slice();
            for w in 0..workers {
                let start = w * chunk;
                if start >= n {
                    break;
                }
                let len = (n - start).min(chunk);
                let (tau_part, tr) = tau_rest.split_at_mut(len * 122);
                tau_rest = tr;
                let (sp_part, sr) = sp_rest.split_at_mut(len);
                sp_rest = sr;
                let (sq_part, qr) = sq_rest.split_at_mut(len);
                sq_rest = qr;
                let a_part = &a_me[start..start + len];
                let q_part = &q_rows[start * 122..(start + len) * 122];
                s.spawn(move || {
                    for li in 0..len {
                        let i = start + li;
                        let (ap, aq) = a_part[li];
                        let (mut pow_p, mut pow_q) = (1u64, 1u64);
                        let mut acc_p = 0u64;
                        let mut acc_q = 0u64;
                        for bit in 0..61 {
                            let idx = i * 122 + bit;
                            let qr = q_part[li * 122 + bit];
                            let h0 = crh_u64(qr, idx, true);
                            let h1 = crh_u64(qr ^ send_delta, idx, true);
                            tau_part[li * 122 + bit] = fp61_add(fp61_sub(h0, h1), fp61_mul(ap, pow_p));
                            acc_p = fp61_sub(acc_p, h0);
                            pow_p = fp61_add(pow_p, pow_p);
                        }
                        for bit in 0..61 {
                            let idx = i * 122 + 61 + bit;
                            let qr = q_part[li * 122 + 61 + bit];
                            let h0 = crh_u64(qr, idx, false);
                            let h1 = crh_u64(qr ^ send_delta, idx, false);
                            tau_part[li * 122 + 61 + bit] = m61_add(m61_sub(h0, h1), m61_mul(aq, pow_q));
                            acc_q = m61_sub(acc_q, h0);
                            pow_q = m61_add(pow_q, pow_q);
                        }
                        sp_part[li] = acc_p;
                        sq_part[li] = acc_q;
                    }
                });
            }
        });
        let peer_tau_bytes = link.exchange(&enc_u64(&tau_words), kind)?;
        let peer_tau = dec_words(&peer_tau_bytes).map_err(|_| Algebraic2SeatError::Transport("bad OLE tau".into()))?;
        if peer_tau.len() != n * 122 {
            return Err(Algebraic2SeatError::Transport("bad OLE tau len".into()));
        }

        // Receiver decrypts `m_{choice} = H(t_row) + choice * peer_tau` and combines with local `a_me * b_me`!
        let mut out = vec![(0u64, 0u64); n];
        std::thread::scope(|s| {
            let mut out_rest = out.as_mut_slice();
            for w in 0..workers {
                let start = w * chunk;
                if start >= n {
                    break;
                }
                let len = (n - start).min(chunk);
                let (out_part, or) = out_rest.split_at_mut(len);
                out_rest = or;
                let a_part = &a_me[start..start + len];
                let b_part = &b_me[start..start + len];
                let sp_part = &send_acc_p[start..start + len];
                let sq_part = &send_acc_q[start..start + len];
                let t_part = &t_rows[start * 122..(start + len) * 122];
                let ch_part = &choices[start * 122..(start + len) * 122];
                let pt_part = &peer_tau[start * 122..(start + len) * 122];
                s.spawn(move || {
                    for li in 0..len {
                        let i = start + li;
                        let mut cp = fp61_add(fp61_mul(a_part[li].0, b_part[li].0), sp_part[li]);
                        let mut cq = m61_add(m61_mul(a_part[li].1, b_part[li].1), sq_part[li]);
                        for bit in 0..61 {
                            let lidx = li * 122 + bit;
                            let ht = crh_u64(t_part[lidx], i * 122 + bit, true);
                            let share = if ch_part[lidx] { fp61_add(ht, pt_part[lidx]) } else { ht };
                            cp = fp61_add(cp, share);
                        }
                        for bit in 0..61 {
                            let lidx = li * 122 + 61 + bit;
                            let ht = crh_u64(t_part[lidx], i * 122 + 61 + bit, false);
                            let share = if ch_part[lidx] { m61_add(ht, pt_part[lidx]) } else { ht };
                            cq = m61_add(cq, share);
                        }
                        out_part[li] = (cp, cq);
                    }
                });
            }
        });
        Ok(out)
    }

    /// Real 2-party `Ext2(p61) x Ext2(m61)` SPDZ COPEe MAC authentication over `link` (`Traffic::Offline`):
    /// shares ONE `122 * n`-row KOS15 OT pass across BOTH `Ext2` MAC coordinates `(delta.0, delta.1)`!
    fn auth_batch_zm(
        &mut self,
        link: &mut SeatLink,
        rng: &mut Stream,
        delta_p: (u64, u64),
        delta_q: (u64, u64),
        x_me: &[(u64, u64)],
    ) -> Result<Vec<Auth2Elem>, Algebraic2SeatError> {
        self.auth_batch_zm_with_traffic(link, rng, delta_p, delta_q, x_me, Traffic::Offline)
    }

    fn auth_batch_zm_with_traffic(
        &mut self,
        link: &mut SeatLink,
        rng: &mut Stream,
        delta_p: (u64, u64),
        delta_q: (u64, u64),
        x_me: &[(u64, u64)],
        kind: Traffic,
    ) -> Result<Vec<Auth2Elem>, Algebraic2SeatError> {
        let n = x_me.len();
        if n == 0 {
            return Ok(Vec::new());
        }
        let mut choices = Vec::with_capacity(n * 122);
        for &(xp, xq) in x_me {
            for bit in 0..61 {
                choices.push(((xp >> bit) & 1) == 1);
            }
            for bit in 0..61 {
                choices.push(((xq >> bit) & 1) == 1);
            }
        }
        let (t_rows, q_rows) = self.kos_extend_both_with_traffic(link, rng, &choices, kind)?;

        let crh_pair = |row: u128, idx: usize, mod_p: bool| -> (u64, u64) {
            let mut inp = [0u8; 25];
            inp[..16].copy_from_slice(&row.to_le_bytes());
            inp[16..24].copy_from_slice(&(idx as u64).to_le_bytes());
            inp[24] = u8::from(mod_p) | 0x80;
            let mut out = [0u8; 32];
            turboshake256(&inp, 0x1F, &mut out);
            let v0 = u128::from_le_bytes(out[..16].try_into().unwrap());
            let v1 = u128::from_le_bytes(out[16..32].try_into().unwrap());
            if mod_p {
                (fp61_reduce128(v0), fp61_reduce128(v1))
            } else {
                (m61_reduce128(v0), m61_reduce128(v1))
            }
        };

        let send_delta = self.send_delta;
        let mut tau_words = vec![0u64; n * 244];
        let mut send_p = vec![(0u64, 0u64); n];
        let mut send_q = vec![(0u64, 0u64); n];
        let workers = if n >= 128 { 8usize } else if n >= 32 { 4usize } else { 1usize };
        let chunk = n.div_ceil(workers);
        std::thread::scope(|s| {
            let mut tau_rest = tau_words.as_mut_slice();
            let mut sp_rest = send_p.as_mut_slice();
            let mut sq_rest = send_q.as_mut_slice();
            for w in 0..workers {
                let start = w * chunk;
                if start >= n {
                    break;
                }
                let len = (n - start).min(chunk);
                let (tau_part, tr) = tau_rest.split_at_mut(len * 244);
                tau_rest = tr;
                let (sp_part, sr) = sp_rest.split_at_mut(len);
                sp_rest = sr;
                let (sq_part, qr) = sq_rest.split_at_mut(len);
                sq_rest = qr;
                let q_part = &q_rows[start * 122..(start + len) * 122];
                s.spawn(move || {
                    for li in 0..len {
                        let i = start + li;
                        let (mut pow_p, mut pow_q) = (1u64, 1u64);
                        let mut ap = (0u64, 0u64);
                        let mut aq = (0u64, 0u64);
                        for bit in 0..61 {
                            let idx = i * 122 + bit;
                            let qr = q_part[li * 122 + bit];
                            let (h0a, h0b) = crh_pair(qr, idx, true);
                            let (h1a, h1b) = crh_pair(qr ^ send_delta, idx, true);
                            tau_part[li * 244 + 2 * bit] = fp61_add(fp61_sub(h0a, h1a), fp61_mul(delta_p.0, pow_p));
                            tau_part[li * 244 + 2 * bit + 1] = fp61_add(fp61_sub(h0b, h1b), fp61_mul(delta_p.1, pow_p));
                            ap.0 = fp61_sub(ap.0, h0a);
                            ap.1 = fp61_sub(ap.1, h0b);
                            pow_p = fp61_add(pow_p, pow_p);
                        }
                        for bit in 0..61 {
                            let idx = i * 122 + 61 + bit;
                            let qr = q_part[li * 122 + 61 + bit];
                            let (h0a, h0b) = crh_pair(qr, idx, false);
                            let (h1a, h1b) = crh_pair(qr ^ send_delta, idx, false);
                            tau_part[li * 244 + 122 + 2 * bit] = m61_add(m61_sub(h0a, h1a), m61_mul(delta_q.0, pow_q));
                            tau_part[li * 244 + 122 + 2 * bit + 1] = m61_add(m61_sub(h0b, h1b), m61_mul(delta_q.1, pow_q));
                            aq.0 = m61_sub(aq.0, h0a);
                            aq.1 = m61_sub(aq.1, h0b);
                            pow_q = m61_add(pow_q, pow_q);
                        }
                        sp_part[li] = ap;
                        sq_part[li] = aq;
                    }
                });
            }
        });
        let peer_tau_b = link.exchange(&enc_u64(&tau_words), kind)?;
        let peer_tau = dec_words(&peer_tau_b).map_err(|_| Algebraic2SeatError::Transport("bad COPEe tau".into()))?;
        if peer_tau.len() != n * 244 {
            return Err(Algebraic2SeatError::Transport("bad COPEe tau len".into()));
        }

        let mut out = vec![Auth2Elem::default(); n];
        std::thread::scope(|s| {
            let mut out_rest = out.as_mut_slice();
            for w in 0..workers {
                let start = w * chunk;
                if start >= n {
                    break;
                }
                let len = (n - start).min(chunk);
                let (out_part, or) = out_rest.split_at_mut(len);
                out_rest = or;
                let x_part = &x_me[start..start + len];
                let sp_part = &send_p[start..start + len];
                let sq_part = &send_q[start..start + len];
                let t_part = &t_rows[start * 122..(start + len) * 122];
                let ch_part = &choices[start * 122..(start + len) * 122];
                let pt_part = &peer_tau[start * 244..(start + len) * 244];
                s.spawn(move || {
                    for li in 0..len {
                        let i = start + li;
                        let (xp, xq) = x_part[li];
                        let mut mp = (fp61_add(fp61_mul(delta_p.0, xp), sp_part[li].0), fp61_add(fp61_mul(delta_p.1, xp), sp_part[li].1));
                        let mut mq = (m61_add(m61_mul(delta_q.0, xq), sq_part[li].0), m61_add(m61_mul(delta_q.1, xq), sq_part[li].1));
                        for bit in 0..61 {
                            let lidx = li * 122 + bit;
                            let (ha, hb) = crh_pair(t_part[lidx], i * 122 + bit, true);
                            if ch_part[lidx] {
                                mp.0 = fp61_add(mp.0, fp61_add(ha, pt_part[2 * lidx]));
                                mp.1 = fp61_add(mp.1, fp61_add(hb, pt_part[2 * lidx + 1]));
                            } else {
                                mp.0 = fp61_add(mp.0, ha);
                                mp.1 = fp61_add(mp.1, hb);
                            }
                        }
                        for bit in 0..61 {
                            let lidx = li * 122 + 61 + bit;
                            let (ha, hb) = crh_pair(t_part[lidx], i * 122 + 61 + bit, false);
                            if ch_part[lidx] {
                                mq.0 = m61_add(mq.0, m61_add(ha, pt_part[2 * lidx]));
                                mq.1 = m61_add(mq.1, m61_add(hb, pt_part[2 * lidx + 1]));
                            } else {
                                mq.0 = m61_add(mq.0, ha);
                                mq.1 = m61_add(mq.1, hb);
                            }
                        }
                        out_part[li] = Auth2Elem { vp: xp, vq: xq, mp, mq };
                    }
                });
            }
        });
        Ok(out)
    }

    /// Real 2-party 1-out-of-256 Oblivious Transfer of piecewise-linear `(slope, intercept, index_tag)`
    /// triples (`48` B/entry) over `link` for `TaperNorm` / `output_norm` rotated-table FSS evaluation:
    /// Seat 0 inputs 256 triples, Seat 1 inputs secret 8-bit `idx_1 in 0..256`!
    fn ot_1of256_triple_zm(
        &mut self,
        link: &mut SeatLink,
        rng: &mut Stream,
        table_if_s0: Option<&[((u64, u64), (u64, u64), (u64, u64)); 256]>,
        idx_if_s1: Option<u8>,
    ) -> Result<Option<((u64, u64), (u64, u64), (u64, u64))>, Algebraic2SeatError> {
        let my_bits: Vec<bool> = match idx_if_s1 {
            Some(idx) => (0..8).map(|b| ((idx >> b) & 1) == 1).collect(),
            None => vec![false; 8],
        };
        let (t_rows, q_rows) = self.kos_extend_both(link, rng, &my_bits)?;
        let derive_key = |row: u128, b: usize| -> [u8; 16] {
            let mut inp = [0u8; 17];
            inp[..16].copy_from_slice(&row.to_le_bytes());
            inp[16] = b as u8;
            let mut out = [0u8; 16];
            turboshake256(&inp, 0x1F, &mut out);
            out
        };
        if let Some(tbl) = table_if_s0 {
            let mut k0 = [[0u8; 16]; 8];
            let mut k1 = [[0u8; 16]; 8];
            for b in 0..8 {
                k0[b] = derive_key(q_rows[b], b);
                k1[b] = derive_key(q_rows[b] ^ self.send_delta, b);
            }
            let mut enc_tbl = Vec::with_capacity(256 * 48);
            for j in 0..256usize {
                let mut mask_in = [0u8; 16 * 8 + 1];
                for b in 0..8 {
                    let kb = if ((j >> b) & 1) == 1 { k1[b] } else { k0[b] };
                    mask_in[b * 16..(b + 1) * 16].copy_from_slice(&kb);
                }
                mask_in[128] = j as u8;
                let mut pad = [0u8; 48];
                turboshake256(&mask_in, 0x1F, &mut pad);
                let words = [
                    tbl[j].0 .0,
                    tbl[j].0 .1,
                    tbl[j].1 .0,
                    tbl[j].1 .1,
                    tbl[j].2 .0,
                    tbl[j].2 .1,
                ];
                for (wi, &wv) in words.iter().enumerate() {
                    let pw = u64::from_le_bytes(pad[wi * 8..(wi + 1) * 8].try_into().unwrap());
                    enc_tbl.extend_from_slice(&(wv ^ pw).to_le_bytes());
                }
            }
            let _ = link.exchange(&enc_tbl, Traffic::Online)?;
            Ok(None)
        } else {
            let idx = idx_if_s1.unwrap() as usize;
            let enc_tbl = link.exchange(&[], Traffic::Online)?;
            if enc_tbl.len() != 256 * 48 {
                return Err(Algebraic2SeatError::Transport("bad 1-of-256 OT table len".into()));
            }
            let mut mask_in = [0u8; 16 * 8 + 1];
            for b in 0..8 {
                let kb = derive_key(t_rows[b], b);
                mask_in[b * 16..(b + 1) * 16].copy_from_slice(&kb);
            }
            mask_in[128] = idx as u8;
            let mut pad = [0u8; 48];
            turboshake256(&mask_in, 0x1F, &mut pad);
            let off = idx * 48;
            let dec_w = |wi: usize| -> u64 {
                u64::from_le_bytes(enc_tbl[off + wi * 8..off + (wi + 1) * 8].try_into().unwrap())
                    ^ u64::from_le_bytes(pad[wi * 8..(wi + 1) * 8].try_into().unwrap())
            };
            Ok(Some(((dec_w(0), dec_w(1)), (dec_w(2), dec_w(3)), (dec_w(4), dec_w(5)))))
        }
    }
}

/// Strictly single-seat `(2, 2)` 2-limb `Ext2` companion triple share. **Non-`Clone`** companion
/// triples are moved BY VALUE into `burn_sacrifice_companion` so the Rust borrow checker forbids
/// reusing an audited triple!
struct BurnableCompanionTriple {
    a0: Vec<Auth2Elem>,
    a1: Vec<Auth2Elem>,
    b: Vec<Auth2Elem>,
    c0: Vec<Auth2Elem>,
    c1: Vec<Auth2Elem>,
}

/// Strictly isolated per-seat state machine (`Seat 0` OR `Seat 1`, never both!).
struct TwoSeatNode {
    seat_id: usize,
    delta_p: (u64, u64),
    delta_q: (u64, u64),
    rng: Stream,
    link: SeatLink,
    ot: TwoSeatOtChannel,
    /// Deferred MAC verification log `(opened_val, my_mac)` checked via commit-reveal before output opening!
    mac_log: Vec<((u64, u64), ((u64, u64), (u64, u64)))>,
    sacrificed_companions: usize,
    verified_quads: usize,
}

impl TwoSeatNode {
    fn setup(seat_id: usize, mut link: SeatLink, seat_seed: [u8; 32], tamper: AlgebraicTamper) -> Result<Self, Algebraic2SeatError> {
        let mut rng = Stream::new(&seat_seed, "alg3/2seat/node/v1", seat_id as u64);
        let delta_p = (rng.fp(), rng.fp());
        let delta_q = (m61_reduce128(rng.u128()), m61_reduce128(rng.u128()));
        let mut ot = TwoSeatOtChannel::setup(&mut link, &mut rng)?;
        if tamper == AlgebraicTamper::CorruptOtExtension && seat_id == 1 {
            // Corrupt all 128 KOS15 OT-extension columns (flipping 1 column only fails with prob 1/2 if delta_0 == 0!).
            ot.fault_kos_cols = !0u128;
        }
        Ok(Self {
            seat_id,
            delta_p,
            delta_q,
            rng,
            link,
            ot,
            mac_log: Vec::new(),
            sacrificed_companions: 0,
            verified_quads: 0,
        })
    }

    #[inline]
    fn public_elem_zm(&self, (vp, vq): (u64, u64)) -> Auth2Elem {
        Auth2Elem {
            vp: if self.seat_id == 0 { vp } else { 0 },
            vq: if self.seat_id == 0 { vq } else { 0 },
            mp: p61_scale(vp, self.delta_p),
            mq: m61_e2_scale(vq, self.delta_q),
        }
    }

    #[inline]
    fn public_elem(&self, val: i128) -> Auth2Elem {
        self.public_elem_zm(zm_of_i128(val))
    }

    fn public_vec(&self, vals: &[i128]) -> Vec<Auth2Elem> {
        vals.iter().map(|&v| self.public_elem(v)).collect()
    }

    fn add_vec(a: &[Auth2Elem], b: &[Auth2Elem]) -> Vec<Auth2Elem> {
        a.iter().zip(b).map(|(&x, &y)| x.add(y)).collect()
    }

    fn sub_vec(a: &[Auth2Elem], b: &[Auth2Elem]) -> Vec<Auth2Elem> {
        a.iter().zip(b).map(|(&x, &y)| x.sub(y)).collect()
    }

    fn scale_vec(a: &[Auth2Elem], c: i128) -> Vec<Auth2Elem> {
        let cz = zm_of_i128(c);
        a.iter().map(|&x| x.scale_zm(cz)).collect()
    }

    /// Generate authenticated `(a, b, c = a * b)` live shares PLUS a fresh 2-limb `Ext2` companion
    /// triple `(a0, a1, b', c0 = a0*b', c1 = a1*b')`, then **BURN the companion triple by value**
    /// via salted commit-reveal full `Ext2(p61) x Ext2(m61)` (`< 2^-121.97`) sacrifice!
    /// Pass `Traffic::Offline` ONLY when `(a_sh, b_sh)` are input-independent preprocessing masks;
    /// pass `Traffic::Online` (or use `beaver_mul_online`) whenever inputs depend on online data!
    fn auth_mul_with_burn_sacrifice(
        &mut self,
        a_sh: &[Auth2Elem],
        b_sh: &[Auth2Elem],
        tamper_triple: bool,
        kind: Traffic,
    ) -> Result<Vec<Auth2Elem>, Algebraic2SeatError> {
        let n = a_sh.len();
        debug_assert_eq!(b_sh.len(), n);
        if n == 0 {
            return Ok(Vec::new());
        }
        let a_raw: Vec<(u64, u64)> = a_sh.iter().map(|e| (e.vp, e.vq)).collect();
        let b_raw: Vec<(u64, u64)> = b_sh.iter().map(|e| (e.vp, e.vq)).collect();
        let a0_raw: Vec<(u64, u64)> = (0..n).map(|_| (self.rng.fp(), m61_reduce128(self.rng.u128()))).collect();
        let a1_raw: Vec<(u64, u64)> = (0..n).map(|_| (self.rng.fp(), m61_reduce128(self.rng.u128()))).collect();
        let bp_raw: Vec<(u64, u64)> = (0..n).map(|_| (self.rng.fp(), m61_reduce128(self.rng.u128()))).collect();

        // Pack live product `a * b` and both `Ext2` companion limbs `a0 * b'`, `a1 * b'` into ONE Gilboa OLE pass (`kind`)!
        let mut lhs = Vec::with_capacity(3 * n);
        let mut rhs = Vec::with_capacity(3 * n);
        lhs.extend_from_slice(&a_raw);
        lhs.extend_from_slice(&a0_raw);
        lhs.extend_from_slice(&a1_raw);
        rhs.extend_from_slice(&b_raw);
        rhs.extend_from_slice(&bp_raw);
        rhs.extend_from_slice(&bp_raw);
        let mut prod_raw = self.ot.gilboa_mul_zm(&mut self.link, &mut self.rng, &lhs, &rhs, kind)?;
        if tamper_triple && self.seat_id == 1 {
            // Dishonest Seat 1 corrupts its single-plane product share before authentication -> caught by Ext2 companion sacrifice!
            prod_raw[0].0 = fp61_add(prod_raw[0].0, 4242);
        }

        // Authenticate `(c_live, a0, a1, b', c0, c1)` in ONE COPEe batch (`kind`)!
        let mut to_auth = Vec::with_capacity(6 * n);
        to_auth.extend_from_slice(&prod_raw[..n]);
        to_auth.extend_from_slice(&a0_raw);
        to_auth.extend_from_slice(&a1_raw);
        to_auth.extend_from_slice(&bp_raw);
        to_auth.extend_from_slice(&prod_raw[n..2 * n]);
        to_auth.extend_from_slice(&prod_raw[2 * n..3 * n]);
        let authed = self.ot.auth_batch_zm_with_traffic(
            &mut self.link,
            &mut self.rng,
            self.delta_p,
            self.delta_q,
            &to_auth,
            kind,
        )?;
        let c_live = authed[0..n].to_vec();
        let companion = BurnableCompanionTriple {
            a0: authed[n..2 * n].to_vec(),
            a1: authed[2 * n..3 * n].to_vec(),
            b: authed[3 * n..4 * n].to_vec(),
            c0: authed[4 * n..5 * n].to_vec(),
            c1: authed[5 * n..6 * n].to_vec(),
        };
        // Burn `companion` by value!
        self.burn_sacrifice_companion(a_sh, b_sh, &c_live, companion, kind)?;
        self.verified_quads += n;
        Ok(c_live)
    }

    /// Standard SPDZ 1-online-exchange Beaver multiplication on data-dependent shares `(x_sh, y_sh)`:
    /// 1. Pre-generates input-independent random Beaver triples `([u], [v], [w = u * v])` with full
    ///    `Ext2` (`< 2^-121.97`) companion sacrifice on `Traffic::Offline` (`0` dependence on `x, y`!);
    /// 2. Opens `(d = x - u, e = y - v)` in **1 honest `Traffic::Online` exchange** (`+1` online exchange!)
    ///    and evaluates `[x * y] = [w] + d * [v] + e * [u] + d * e` locally!
    fn beaver_mul_online(
        &mut self,
        x_sh: &[Auth2Elem],
        y_sh: &[Auth2Elem],
    ) -> Result<Vec<Auth2Elem>, Algebraic2SeatError> {
        let n = x_sh.len();
        debug_assert_eq!(y_sh.len(), n);
        if n == 0 {
            return Ok(Vec::new());
        }
        // Step 1 (100% input-independent `Traffic::Offline`): random `(u, v, w = u*v)` + 2-limb Ext2 companion!
        let u_raw: Vec<(u64, u64)> = (0..n).map(|_| (self.rng.fp(), m61_reduce128(self.rng.u128()))).collect();
        let v_raw: Vec<(u64, u64)> = (0..n).map(|_| (self.rng.fp(), m61_reduce128(self.rng.u128()))).collect();
        let a0_raw: Vec<(u64, u64)> = (0..n).map(|_| (self.rng.fp(), m61_reduce128(self.rng.u128()))).collect();
        let a1_raw: Vec<(u64, u64)> = (0..n).map(|_| (self.rng.fp(), m61_reduce128(self.rng.u128()))).collect();
        let bp_raw: Vec<(u64, u64)> = (0..n).map(|_| (self.rng.fp(), m61_reduce128(self.rng.u128()))).collect();

        let mut lhs = Vec::with_capacity(3 * n);
        let mut rhs = Vec::with_capacity(3 * n);
        lhs.extend_from_slice(&u_raw);
        lhs.extend_from_slice(&a0_raw);
        lhs.extend_from_slice(&a1_raw);
        rhs.extend_from_slice(&v_raw);
        rhs.extend_from_slice(&bp_raw);
        rhs.extend_from_slice(&bp_raw);
        let prod_raw = self.ot.gilboa_mul_zm(&mut self.link, &mut self.rng, &lhs, &rhs, Traffic::Offline)?;

        let mut to_auth = Vec::with_capacity(8 * n);
        to_auth.extend_from_slice(&u_raw);
        to_auth.extend_from_slice(&v_raw);
        to_auth.extend_from_slice(&prod_raw[..n]);
        to_auth.extend_from_slice(&a0_raw);
        to_auth.extend_from_slice(&a1_raw);
        to_auth.extend_from_slice(&bp_raw);
        to_auth.extend_from_slice(&prod_raw[n..2 * n]);
        to_auth.extend_from_slice(&prod_raw[2 * n..3 * n]);
        let authed = self.ot.auth_batch_zm(&mut self.link, &mut self.rng, self.delta_p, self.delta_q, &to_auth)?;
        let u_sh = &authed[0..n];
        let v_sh = &authed[n..2 * n];
        let w_sh = &authed[2 * n..3 * n];
        let companion = BurnableCompanionTriple {
            a0: authed[3 * n..4 * n].to_vec(),
            a1: authed[4 * n..5 * n].to_vec(),
            b: authed[5 * n..6 * n].to_vec(),
            c0: authed[6 * n..7 * n].to_vec(),
            c1: authed[7 * n..8 * n].to_vec(),
        };
        self.burn_sacrifice_companion(u_sh, v_sh, w_sh, companion, Traffic::Offline)?;
        self.verified_quads += n;

        // Step 2 (Honest `Traffic::Online` — 1 simultaneous exchange!): open `d = x - u`, `e = y - v`!
        let mut de_words = Vec::with_capacity(4 * n);
        let mut d_sh = Vec::with_capacity(n);
        let mut e_sh = Vec::with_capacity(n);
        for i in 0..n {
            let di = x_sh[i].sub(u_sh[i]);
            let ei = y_sh[i].sub(v_sh[i]);
            de_words.push(di.vp);
            de_words.push(di.vq);
            de_words.push(ei.vp);
            de_words.push(ei.vq);
            d_sh.push(di);
            e_sh.push(ei);
        }
        let peer_de_b = self.link.exchange(&enc_u64(&de_words), Traffic::Online)?;
        let peer_de = dec_words(&peer_de_b).map_err(|_| Algebraic2SeatError::Transport("bad beaver de".into()))?;
        if peer_de.len() != 4 * n {
            return Err(Algebraic2SeatError::Transport("bad beaver de len".into()));
        }
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let dp = fp61_add(d_sh[i].vp, peer_de[4 * i]);
            let dq = m61_add(d_sh[i].vq, peer_de[4 * i + 1]);
            let ep = fp61_add(e_sh[i].vp, peer_de[4 * i + 2]);
            let eq = m61_add(e_sh[i].vq, peer_de[4 * i + 3]);
            self.mac_log.push(((dp, dq), (d_sh[i].mp, d_sh[i].mq)));
            self.mac_log.push(((ep, eq), (e_sh[i].mp, e_sh[i].mq)));
            let de_pub = self.public_elem_zm((fp61_mul(dp, ep), m61_mul(dq, eq)));
            out.push(
                w_sh[i]
                    .add(v_sh[i].scale_zm((dp, dq)))
                    .add(u_sh[i].scale_zm((ep, eq)))
                    .add(de_pub),
            );
        }
        Ok(out)
    }

    /// Consumes `companion` **by value** (dropping it on exit so it can NEVER mask live inputs!)
    /// and verifies `a * b == c` using a salted commit-then-reveal challenge drawn in full
    /// `Ext2(p61) x Ext2(m61)` (`((rp0, rp1), (rq0, rq1))`, `< 2^-121.97` single-plane soundness!).
    fn burn_sacrifice_companion(
        &mut self,
        a: &[Auth2Elem],
        b: &[Auth2Elem],
        c: &[Auth2Elem],
        companion: BurnableCompanionTriple,
        kind: Traffic,
    ) -> Result<(), Algebraic2SeatError> {
        let n = a.len();
        let mut own_r = [0u8; 32];
        own_r[..16].copy_from_slice(&self.rng.block());
        own_r[16..].copy_from_slice(&self.rng.block());
        let peer_r = self.link.commit_reveal(&mut self.rng, b"alg3/2seat/sac-chal/v2-ext2", &own_r, kind)?;
        let mut seed = [0u8; 32];
        for i in 0..32 {
            seed[i] = own_r[i] ^ peer_r[i];
        }
        let mut ch = Stream::new(&seed, "alg3/2seat/sac-rho-ext2", n as u64);
        // Full `Ext2(p61) x Ext2(m61)` challenge: 2 independent coordinates per CRT prime (`< 2^-121.97`!).
        let rhos0: Vec<(u64, u64)> = (0..n).map(|_| (ch.fp(), m61_reduce128(ch.u128()))).collect();
        let rhos1: Vec<(u64, u64)> = (0..n).map(|_| (ch.fp(), m61_reduce128(ch.u128()))).collect();

        // Open `d0_i = rho0_i * a_i - a0_i`, `d1_i = rho1_i * a_i - a1_i`, and `e_i = b_i - b'_i`!
        let mut de_words = Vec::with_capacity(6 * n);
        let mut d0_sh = Vec::with_capacity(n);
        let mut d1_sh = Vec::with_capacity(n);
        let mut e_sh = Vec::with_capacity(n);
        for i in 0..n {
            let d0i = a[i].scale_zm(rhos0[i]).sub(companion.a0[i]);
            let d1i = a[i].scale_zm(rhos1[i]).sub(companion.a1[i]);
            let ei = b[i].sub(companion.b[i]);
            de_words.extend_from_slice(&[d0i.vp, d0i.vq, d1i.vp, d1i.vq, ei.vp, ei.vq]);
            d0_sh.push(d0i);
            d1_sh.push(d1i);
            e_sh.push(ei);
        }
        let peer_de_b = self.link.exchange(&enc_u64(&de_words), kind)?;
        let peer_de = dec_words(&peer_de_b).map_err(|_| Algebraic2SeatError::Transport("bad sac de".into()))?;
        if peer_de.len() != 6 * n {
            return Err(Algebraic2SeatError::Transport("bad sac de len".into()));
        }

        // Verify BOTH `Ext2` limbs `z0_i == 0` and `z1_i == 0` (`Pr[z0=0 & z1=0 | delta != 0] <= P61^-2 < 2^-121.97`!).
        let mut z_words = Vec::with_capacity(4 * n);
        let mut z0_sh = Vec::with_capacity(n);
        let mut z1_sh = Vec::with_capacity(n);
        for i in 0..n {
            let d0p = fp61_add(d0_sh[i].vp, peer_de[6 * i]);
            let d0q = m61_add(d0_sh[i].vq, peer_de[6 * i + 1]);
            let d1p = fp61_add(d1_sh[i].vp, peer_de[6 * i + 2]);
            let d1q = m61_add(d1_sh[i].vq, peer_de[6 * i + 3]);
            let ep = fp61_add(e_sh[i].vp, peer_de[6 * i + 4]);
            let eq = m61_add(e_sh[i].vq, peer_de[6 * i + 5]);
            self.mac_log.push(((d0p, d0q), (d0_sh[i].mp, d0_sh[i].mq)));
            self.mac_log.push(((d1p, d1q), (d1_sh[i].mp, d1_sh[i].mq)));
            self.mac_log.push(((ep, eq), (e_sh[i].mp, e_sh[i].mq)));
            let d0e_pub = self.public_elem_zm((fp61_mul(d0p, ep), m61_mul(d0q, eq)));
            let d1e_pub = self.public_elem_zm((fp61_mul(d1p, ep), m61_mul(d1q, eq)));
            let z0i = c[i]
                .scale_zm(rhos0[i])
                .sub(companion.c0[i])
                .sub(b[i].scale_zm((d0p, d0q)))
                .sub(a[i].scale_zm(zm_mul(rhos0[i], (ep, eq))))
                .add(d0e_pub);
            let z1i = c[i]
                .scale_zm(rhos1[i])
                .sub(companion.c1[i])
                .sub(b[i].scale_zm((d1p, d1q)))
                .sub(a[i].scale_zm(zm_mul(rhos1[i], (ep, eq))))
                .add(d1e_pub);
            z_words.extend_from_slice(&[z0i.vp, z0i.vq, z1i.vp, z1i.vq]);
            z0_sh.push(z0i);
            z1_sh.push(z1i);
        }
        // `companion` is dropped here — strictly burned!
        drop(companion);

        // Salted commit-then-reveal on companion-sacrifice residuals prevents a rushing Seat 1
        // from reading Seat 0's `z` share and cancelling a corrupted triple with `z_1 = -z_0`.
        let peer_z_b = self
            .link
            .commit_reveal(&mut self.rng, b"alg3/2seat/sacrifice-z/v1", &enc_u64(&z_words), kind)?;
        let peer_z = dec_words(&peer_z_b).map_err(|_| Algebraic2SeatError::Transport("bad sac z".into()))?;
        if peer_z.len() != 4 * n {
            return Err(Algebraic2SeatError::Transport("bad sac z len".into()));
        }
        const M61_MOD: u64 = (1u64 << 61) - 1;
        for i in 0..n {
            if peer_z[4 * i] >= P61
                || peer_z[4 * i + 1] >= M61_MOD
                || peer_z[4 * i + 2] >= P61
                || peer_z[4 * i + 3] >= M61_MOD
            {
                return Err(Algebraic2SeatError::Transport("non-canonical sac z residue".into()));
            }
            let z0p = fp61_add(z0_sh[i].vp, peer_z[4 * i]);
            let z0q = m61_add(z0_sh[i].vq, peer_z[4 * i + 1]);
            let z1p = fp61_add(z1_sh[i].vp, peer_z[4 * i + 2]);
            let z1q = m61_add(z1_sh[i].vq, peer_z[4 * i + 3]);
            self.mac_log.push(((z0p, z0q), (z0_sh[i].mp, z0_sh[i].mq)));
            self.mac_log.push(((z1p, z1q), (z1_sh[i].mp, z1_sh[i].mq)));
            if z0p != 0 || z0q != 0 || z1p != 0 || z1q != 0 {
                return Err(Algebraic2SeatError::SacrificeFailed {
                    seat: self.seat_id,
                    accused_peer: 1 - self.seat_id,
                });
            }
        }
        self.sacrificed_companions += n;
        Ok(())
    }

    /// 1-exchange fused bounded-RNS truncation-and-masked-opening over `SeatLink` (`Traffic::Online`):
    /// authenticates `(r_lo, r_hi)` and defines `r_full_sh = (r_hi_sh << shift) + r_lo_sh` linearly
    /// so `w == (q << shift) + r_lo` holds identically by linear MAC construction!
    fn open_trunc_masked(
        &mut self,
        z_raw: &[Auth2Elem],
        shift: u32,
        tamper_share: bool,
    ) -> Result<(Vec<i128>, Vec<Auth2Elem>, Vec<i128>), Algebraic2SeatError> {
        let n = z_raw.len();
        let (bias_bits, mask_bits) = trunc_bits_for_shift(shift);
        let half_mask: u128 = (1u128 << (mask_bits - 1)) - 1;
        let lo_mask: u128 = (1u128 << shift) - 1;
        let mut r_lo_me_zm = Vec::with_capacity(n);
        let mut r_hi_me_zm = Vec::with_capacity(n);
        let mut r_hi_me_int = Vec::with_capacity(n);
        for _ in 0..n {
            let w = self.rng.u128() & half_mask;
            let wl = (w & lo_mask) as i128;
            let wh = (w >> shift) as i128;
            r_lo_me_zm.push(zm_of_i128(wl));
            r_hi_me_zm.push(zm_of_i128(wh));
            r_hi_me_int.push(wh);
        }
        let mut to_auth = Vec::with_capacity(2 * n);
        to_auth.extend_from_slice(&r_lo_me_zm);
        to_auth.extend_from_slice(&r_hi_me_zm);
        let authed = self.ot.auth_batch_zm(&mut self.link, &mut self.rng, self.delta_p, self.delta_q, &to_auth)?;
        let r_lo_sh = &authed[..n];
        let r_hi_sh = authed[n..2 * n].to_vec();
        let shift_scale = 1i128 << shift;

        let bias: i128 = 1i128 << bias_bits;
        let bias_pub = self.public_elem(bias);
        let mut masked: Vec<Auth2Elem> = (0..n)
            .map(|i| {
                let r_full_i = r_hi_sh[i].scale_i128(shift_scale).add(r_lo_sh[i]);
                z_raw[i].add(r_full_i).add(bias_pub)
            })
            .collect();
        if tamper_share && self.seat_id == 0 && n > 0 {
            masked[0].vp = fp61_add(masked[0].vp, 9);
        }

        let mut my_words = Vec::with_capacity(2 * n);
        for e in &masked {
            my_words.push(e.vp);
            my_words.push(e.vq);
        }
        // EXACTLY ONE `Traffic::Online` simultaneous wire exchange!
        let peer_bytes = self.link.exchange(&enc_u64(&my_words), Traffic::Online)?;
        let peer_words = dec_words(&peer_bytes).map_err(|_| Algebraic2SeatError::Transport("bad open frame".into()))?;
        if peer_words.len() != 2 * n {
            return Err(Algebraic2SeatError::Transport("bad open len".into()));
        }
        let bias_tr = bias >> shift;
        let mut out_hat = Vec::with_capacity(n);
        for i in 0..n {
            let vp = fp61_add(masked[i].vp, peer_words[2 * i]);
            let vq = m61_add(masked[i].vq, peer_words[2 * i + 1]);
            self.mac_log.push(((vp, vq), (masked[i].mp, masked[i].mq)));
            out_hat.push((zm_to_i128((vp, vq)) >> shift) - bias_tr);
        }
        Ok((out_hat, r_hi_sh, r_hi_me_int))
    }

    /// Bit-authenticated scalar truncation for 256-bucket `TaperNorm` / `output_norm` FSS barriers:
    /// proves every bit of both Seat 0's `w_0` and Seat 1's `w_1` satisfies `b * (1 - b) == 0`,
    /// constructs `r_full = (q << shift) + r_lo` linearly from those verified bits, and returns
    /// `(b_hat, q1_low8_sh, my_r_b_u8)` so Seat 1's OT index is cryptographically bound to `q_1 mod 256`.
    fn open_trunc_scalar_bit_verified(
        &mut self,
        ss_sh: &Auth2Elem,
        shift: u32,
    ) -> Result<(u8, Auth2Elem, u8), Algebraic2SeatError> {
        let (bias_bits, mask_bits) = trunc_bits_for_shift(shift);
        let nb = (mask_bits - 1) as usize;
        let w = self.rng.u128() & ((1u128 << nb) - 1);
        let my_r_b = ((w >> shift) & 0xFF) as u8;

        let mut bit_inputs = vec![(0u64, 0u64); 2 * nb];
        let base_off = self.seat_id * nb;
        for b in 0..nb {
            if ((w >> b) & 1) == 1 {
                bit_inputs[base_off + b] = (1, 1);
            }
        }
        let bits_sh = self.ot.auth_batch_zm(&mut self.link, &mut self.rng, self.delta_p, self.delta_q, &bit_inputs)?;
        let bits_sq = self.auth_mul_with_burn_sacrifice(&bits_sh, &bits_sh, false, Traffic::Offline)?;

        // Commit-then-reveal check that `b_k - b_k^2 == 0` for all `2 * nb` bits (`w_0` and `w_1`).
        let mut bool_words = Vec::with_capacity(4 * nb);
        let mut bool_diffs = Vec::with_capacity(2 * nb);
        for k in 0..(2 * nb) {
            let d = bits_sh[k].sub(bits_sq[k]);
            bool_words.push(d.vp);
            bool_words.push(d.vq);
            bool_diffs.push(d);
        }
        let peer_bool_b = self.link.commit_reveal(
            &mut self.rng,
            b"alg3/2seat/trunc-bit-bool/v1",
            &enc_u64(&bool_words),
            Traffic::Offline,
        )?;
        let peer_bool = dec_words(&peer_bool_b).map_err(|_| Algebraic2SeatError::Transport("bad trunc bit".into()))?;
        if peer_bool.len() != 4 * nb {
            return Err(Algebraic2SeatError::Transport("bad trunc bit len".into()));
        }
        for k in 0..(2 * nb) {
            let dp = fp61_add(bool_diffs[k].vp, peer_bool[2 * k]);
            let dq = m61_add(bool_diffs[k].vq, peer_bool[2 * k + 1]);
            self.mac_log.push(((dp, dq), (bool_diffs[k].mp, bool_diffs[k].mq)));
            if dp != 0 || dq != 0 {
                return Err(Algebraic2SeatError::IdentifiableAbort {
                    accused_peer: 1 - self.seat_id,
                    stage: "trunc_bit_booleanity".into(),
                    reason: "non-boolean truncation bit witness".into(),
                });
            }
        }

        let mut r_full_sh = Auth2Elem::default();
        for b in 0..nb {
            let sum_b = bits_sh[b].add(bits_sh[nb + b]);
            r_full_sh = r_full_sh.add(sum_b.scale_i128(1i128 << b));
        }
        let mut q1_low8_sh = Auth2Elem::default();
        for b in 0..8usize {
            let idx = nb + (shift as usize) + b;
            if idx < 2 * nb {
                q1_low8_sh = q1_low8_sh.add(bits_sh[idx].scale_i128(1i128 << b));
            }
        }

        let bias: i128 = 1i128 << bias_bits;
        let masked = ss_sh.add(r_full_sh).add(self.public_elem(bias));
        let peer_b = self.link.exchange(&enc_u64(&[masked.vp, masked.vq]), Traffic::Online)?;
        let peer_w = dec_words(&peer_b).map_err(|_| Algebraic2SeatError::Transport("bad scalar trunc".into()))?;
        if peer_w.len() != 2 {
            return Err(Algebraic2SeatError::Transport("bad scalar trunc len".into()));
        }
        let vp = fp61_add(masked.vp, peer_w[0]);
        let vq = m61_add(masked.vq, peer_w[1]);
        self.mac_log.push(((vp, vq), (masked.mp, masked.mq)));
        let b_hat = ((zm_to_i128((vp, vq)) >> shift) - (bias >> shift)).rem_euclid(256) as u8;
        Ok((b_hat, q1_low8_sh, my_r_b))
    }

    /// Local masked product `u * v = u_hat*v_hat - u_hat*[r_v] - v_hat*[r_u] + [r_u * r_v]` (`0` online rounds!).
    fn local_masked_mul(
        &self,
        u_hat: &[i128],
        v_hat: &[i128],
        r_u: &[Auth2Elem],
        r_v: &[Auth2Elem],
        r_uv: &[Auth2Elem],
    ) -> Vec<Auth2Elem> {
        let n = u_hat.len();
        (0..n)
            .map(|i| {
                let uv = zm_mul(zm_of_i128(u_hat[i]), zm_of_i128(v_hat[i]));
                self.public_elem_zm(uv)
                    .sub(r_v[i].scale_i128(u_hat[i]))
                    .sub(r_u[i].scale_i128(v_hat[i]))
                    .add(r_uv[i])
            })
            .collect()
    }

    /// Genuine 2-party oblivious 256-bucket piecewise-linear FSS barrier (`TaperNorm` `recip` /
    /// `output_norm` `rsqrt`) over `SeatLink` with bit-verified truncation quotient `q = w >> shift`
    /// and linear-MAC index tag `tag_j = alpha_tag * j + beta_tag` preventing OT bucket substitution!
    fn eval_oblivious_256_fss_barrier(
        &mut self,
        ss_sh: &[Auth2Elem],
        in_frac: u32,
        eval_fn: impl Fn(f64) -> f64,
        tamper_barrier: bool,
    ) -> Result<(Vec<Auth2Elem>, u32), Algebraic2SeatError> {
        let shift = in_frac - 4;
        let h = 0.0625f64;
        let (b_hat_u8, q1_low8_sh, r_b_me) = self.open_trunc_scalar_bit_verified(&ss_sh[0], shift)?;
        let out_frac = ALG_FRAC + in_frac;

        let ((slope_raw, int_raw, tag_raw), (alpha_me, beta_me)) = if self.seat_id == 0 {
            let s0_ap = self.rng.fp();
            let s0_aq = m61_reduce128(self.rng.u128());
            let s0_bp = self.rng.fp();
            let s0_bq = m61_reduce128(self.rng.u128());
            let s0_tp = self.rng.fp();
            let s0_tq = m61_reduce128(self.rng.u128());
            let alpha_tag = (self.rng.fp(), m61_reduce128(self.rng.u128()));
            let beta_tag = (self.rng.fp(), m61_reduce128(self.rng.u128()));
            let mut tbl = [((0u64, 0u64), (0u64, 0u64), (0u64, 0u64)); 256];
            for j in 0..256usize {
                let b_idx = b_hat_u8.wrapping_sub(r_b_me).wrapping_sub(j as u8) as usize;
                let x_lo = (b_idx as f64) * h;
                let x_hi = x_lo + h;
                let y_lo = eval_fn(x_lo);
                let y_hi = eval_fn(x_hi);
                let slope = (y_hi - y_lo) / h;
                let intercept = y_lo - slope * x_lo;
                let (ap, aq) = zm_of_i128(q_i128(slope, ALG_FRAC));
                let (bp, bq) = zm_of_i128(q_i128(intercept, out_frac));
                let j_zm = zm_of_i128(j as i128);
                let (tp, tq) = zm_add(zm_mul(alpha_tag, j_zm), beta_tag);
                tbl[j] = (
                    (fp61_sub(ap, s0_ap), m61_sub(aq, s0_aq)),
                    (fp61_sub(bp, s0_bp), m61_sub(bq, s0_bq)),
                    (fp61_sub(tp, s0_tp), m61_sub(tq, s0_tq)),
                );
            }
            let _ = self.ot.ot_1of256_triple_zm(&mut self.link, &mut self.rng, Some(&tbl), None)?;
            (((s0_ap, s0_aq), (s0_bp, s0_bq), (s0_tp, s0_tq)), (alpha_tag, beta_tag))
        } else {
            let got = self.ot.ot_1of256_triple_zm(&mut self.link, &mut self.rng, None, Some(r_b_me))?.unwrap();
            (got, ((0, 0), (0, 0)))
        };
        let authed = self.ot.auth_batch_zm_with_traffic(
            &mut self.link,
            &mut self.rng,
            self.delta_p,
            self.delta_q,
            &[slope_raw, int_raw, tag_raw, alpha_me, beta_me],
            Traffic::Online,
        )?;
        let prod_terms = self.beaver_mul_online(&[authed[0], authed[3]], &[ss_sh[0], q1_low8_sh])?;
        let tag_diff = authed[2].sub(prod_terms[1].add(authed[4]));
        let peer_td_b = self.link.commit_reveal(
            &mut self.rng,
            b"alg3/2seat/ot-bucket-tag/v1",
            &enc_u64(&[tag_diff.vp, tag_diff.vq]),
            Traffic::Offline,
        )?;
        let peer_td = dec_words(&peer_td_b).map_err(|_| Algebraic2SeatError::Transport("bad ot tag".into()))?;
        if peer_td.len() != 2 {
            return Err(Algebraic2SeatError::Transport("bad ot tag len".into()));
        }
        let tdp = fp61_add(tag_diff.vp, peer_td[0]);
        let tdq = m61_add(tag_diff.vq, peer_td[1]);
        self.mac_log.push(((tdp, tdq), (tag_diff.mp, tag_diff.mq)));
        if tdp != 0 || tdq != 0 {
            return Err(Algebraic2SeatError::IdentifiableAbort {
                accused_peer: 1 - self.seat_id,
                stage: "ot_256_bucket_index_check".into(),
                reason: "OT choice index mismatched verified truncation quotient".into(),
            });
        }
        let mut y_sh = vec![prod_terms[0].add(authed[1])];
        if tamper_barrier && self.seat_id == 1 {
            y_sh[0].vp = fp61_add(y_sh[0].vp, 1u64 << 35);
        }
        Ok((y_sh, out_frac))
    }

    /// Token-end Salted Commit-then-Reveal Batched `Ext2(p61) x Ext2(m61)` SPDZ MAC Check (`< 2^-121.97`
    /// forgery!) executed **strictly before** opening any output hidden state or logits!
    fn verify_mac_batch_token_end(&mut self, tamper_digest: bool) -> Result<u64, Algebraic2SeatError> {
        let ex0 = self.link.online_exchanges;
        let mut own_coin = [0u8; 32];
        own_coin[..16].copy_from_slice(&self.rng.block());
        own_coin[16..].copy_from_slice(&self.rng.block());
        let peer_coin = self
            .link
            .commit_reveal(&mut self.rng, b"alg3/2seat/mac-coin/v1", &own_coin, Traffic::Online)?;
        if peer_coin.len() != 32 {
            return Err(Algebraic2SeatError::Transport("bad mac coin".into()));
        }
        let mut seed = [0u8; 32];
        for i in 0..32 {
            seed[i] = own_coin[i] ^ peer_coin[i];
        }
        let mut ch = Stream::new(&seed, "alg3/2seat/mac-batch/v1", self.mac_log.len() as u64);

        let (mut acc_p, mut acc_q) = ((0u64, 0u64), (0u64, 0u64));
        for &((vp, vq), (mp, mq)) in &self.mac_log {
            let gp = (ch.fp(), ch.fp());
            let gq = (m61_reduce128(ch.u128()), m61_reduce128(ch.u128()));
            let rp = p61_sub(mp, p61_scale(vp, self.delta_p));
            let rq = m61_e2_sub(mq, m61_e2_scale(vq, self.delta_q));
            acc_p = p61_add(acc_p, p61_mul(gp, rp));
            acc_q = m61_e2_add(acc_q, m61_e2_mul(gq, rq));
        }
        if tamper_digest && self.seat_id == 1 {
            acc_p.0 = fp61_add(acc_p.0, 1);
        }

        // Salted commit-then-reveal on the MAC residual prevents rushing Seat 1 cancellation `R_1 = -R_0`.
        let my_res = enc_u64(&[acc_p.0, acc_p.1, acc_q.0, acc_q.1, self.mac_log.len() as u64]);
        let peer_res_b = self
            .link
            .commit_reveal(&mut self.rng, b"alg3/2seat/mac-res/v1", &my_res, Traffic::Online)?;
        let peer_res = dec_words(&peer_res_b).map_err(|_| Algebraic2SeatError::Transport("bad mac res".into()))?;
        const M61_MOD: u64 = (1u64 << 61) - 1;
        if peer_res.len() != 5
            || peer_res[4] != self.mac_log.len() as u64
            || peer_res[0] >= P61
            || peer_res[1] >= P61
            || peer_res[2] >= M61_MOD
            || peer_res[3] >= M61_MOD
        {
            return Err(Algebraic2SeatError::Transport("bad mac res frame".into()));
        }
        let tot_p = p61_add(acc_p, (peer_res[0], peer_res[1]));
        let tot_q = m61_e2_add(acc_q, (peer_res[2], peer_res[3]));
        if tot_p != (0, 0) || tot_q != (0, 0) {
            return Err(Algebraic2SeatError::MacCheckFailed {
                seat: self.seat_id,
                accused_peer: 1 - self.seat_id,
                stage: "token_end_spdz_ext2_mac".into(),
            });
        }
        self.mac_log.clear();
        Ok(self.link.online_exchanges - ex0)
    }
}

enum SeatLayerState {
    PowerRetention {
        chunk_size: usize,
        nk: usize,
        nv: usize,
        hd: usize,
        d2: usize,
        s_hat: Vec<Vec<i128>>,
        r_s_sh: Vec<Vec<Auth2Elem>>,
        k_buf: Vec<(Vec<i128>, Vec<Auth2Elem>)>,
        v_buf: Vec<(Vec<i128>, Vec<Auth2Elem>)>,
        flushes: usize,
    },
    BpMax {
        k_buf: Vec<(Vec<i128>, Vec<Auth2Elem>)>,
        v_buf: Vec<(Vec<i128>, Vec<Auth2Elem>)>,
    },
}

/// Run a multi-token confidential `(2, 2)` Dishonest-Majority 2-Seat Operatorless MPC pass on
/// `compiled` across **two strictly isolated OS threads** communicating solely over a framed
/// `UnixStream` socketpair with real RLWE Base OT + KOS15 OT Extension + Burn-on-Audit Companion Sacrifice!
///
/// The client's share-splitting seed and each seat's seed are fresh draws from the operating
/// system's generator.
/// Per-seat unopened SPDZ-authenticated output shares from one `(2, 2)` / `(1, 2)` 2-Seat pass.
#[derive(Clone, Debug)]
pub struct Unopened2SeatShare {
    pub seat_id: usize,
    pub delta_p: (u64, u64),
    pub delta_q: (u64, u64),
    pub hidden_sh: Vec<Auth2Elem>,
    pub logits_sh: Vec<Auth2Elem>,
}

/// Unopened 2-seat session output binding the salted prompt commitment and per-seat SPDZ shares.
#[derive(Clone, Debug)]
pub struct Unopened2SeatSessionOutput {
    pub prompt_commitment: [u8; 32],
    pub seats: [Unopened2SeatShare; 2],
    pub metrics: AlgebraicMpcMetrics,
}

/// Run [`run_algebraic3_2seat_mpc`] stopping strictly at unopened per-seat SPDZ-authenticated
/// shares (`0` client-side or seat-side cleartext reconstruction of `hidden` or `logits`).
pub fn run_algebraic3_2seat_mpc_unopened(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
) -> Result<Unopened2SeatSessionOutput, Algebraic2SeatError> {
    run_algebraic3_2seat_mpc_unopened_seeded(
        compiled,
        token_ids,
        include_output_norm,
        tamper,
        TwoSeatSeeds::fresh(),
    )
}

/// Deterministic-seed variant of [`run_algebraic3_2seat_mpc_unopened`] for reproducible KAT/audit tests.
pub fn run_algebraic3_2seat_mpc_unopened_with_fixed_seed_for_testing(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
    seed: [u8; 32],
) -> Result<Unopened2SeatSessionOutput, Algebraic2SeatError> {
    let seeds = TwoSeatSeeds::from_fixed_seed_for_testing(&seed);
    run_algebraic3_2seat_mpc_unopened_seeded(compiled, token_ids, include_output_norm, tamper, seeds)
}

pub fn run_algebraic3_2seat_mpc(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
) -> Result<AlgebraicMpcOutput, Algebraic2SeatError> {
    run_algebraic3_2seat_mpc_seeded(compiled, token_ids, include_output_norm, tamper, TwoSeatSeeds::fresh())
}

/// [`run_algebraic3_2seat_mpc`] with the client and seat seeds derived from `seed`, so a run can be
/// reproduced. Anyone who knows `seed` can unmask every share and MAC key: tests and measurements only.
pub fn run_algebraic3_2seat_mpc_with_fixed_seed_for_testing(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
    seed: [u8; 32],
) -> Result<AlgebraicMpcOutput, Algebraic2SeatError> {
    let seeds = TwoSeatSeeds::from_fixed_seed_for_testing(&seed);
    run_algebraic3_2seat_mpc_seeded(compiled, token_ids, include_output_norm, tamper, seeds)
}

fn run_algebraic3_2seat_mpc_seeded(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
    seeds: TwoSeatSeeds,
) -> Result<AlgebraicMpcOutput, Algebraic2SeatError> {
    let t_start = Instant::now();
    let unopened =
        run_algebraic3_2seat_mpc_unopened_seeded(compiled, token_ids, include_output_norm, tamper, seeds)?;
    let [s0, s1] = unopened.seats;
    let (hidden, hidden_shares) = verify_client_2seat_output_shares(
        (s0.delta_p, s0.delta_q),
        (s1.delta_p, s1.delta_q),
        &s0.hidden_sh,
        &s1.hidden_sh,
        ALG_FRAC,
    )?;
    let (logits, logits_shares) = verify_client_2seat_output_shares(
        (s0.delta_p, s0.delta_q),
        (s1.delta_p, s1.delta_q),
        &s0.logits_sh,
        &s1.logits_sh,
        3 * ALG_FRAC,
    )?;
    let mut metrics = unopened.metrics;
    metrics.elapsed_ms = t_start.elapsed().as_secs_f64() * 1e3;
    Ok(AlgebraicMpcOutput {
        hidden,
        logits,
        hidden_shares,
        logits_shares,
        evaluators_opened_cleartext_output: false,
        metrics,
    })
}

fn run_algebraic3_2seat_mpc_unopened_seeded(
    compiled: Arc<CompiledAlgebraicModel>,
    token_ids: &[u32],
    include_output_norm: bool,
    tamper: AlgebraicTamper,
    seeds: TwoSeatSeeds,
) -> Result<Unopened2SeatSessionOutput, Algebraic2SeatError> {
    if token_ids.is_empty() {
        return Err(Algebraic2SeatError::Shape("need >= 1 token".into()));
    }
    // Refuse an impossible wire shape before allocating state, exchanging
    // base OT, or constructing dense products. Never change the transcript
    // by silently splitting the sacrifice into independent batches.
    for layer in &compiled.layers {
        if let CompiledMixer::PowerRetention { chunk_size, .. } = &layer.mixer {
            if token_ids.len() >= *chunk_size {
                let cfg = &compiled.config;
                let cost = RolloverCost::for_chunk(
                    cfg.linear_num_value_heads, cfg.linear_head_dim, *chunk_size,
                ).ok_or_else(|| Algebraic2SeatError::Shape("invalid rollover geometry".into()))?;
                if !cost.fits_two_seat_frame() {
                    return Err(Algebraic2SeatError::Shape(format!(
                        "rollover requires a {}-byte KOS frame, limit {}",
                        cost.authentication_frame_bytes, SeatLink::MAX_SEAT_FRAME_BYTES
                    )));
                }
            }
        }
    }
    let t_start = Instant::now();
    let dim = compiled.config.hidden_size;

    // Client splits each token embedding into fresh additive shares `(e_0, e_1)` for Seat 0 and Seat 1
    // plus fresh additive input mask shares `(r_0, r_1)` and masked input `x0_hat = e + r_0 + r_1`!
    // Neither seat ever sees cleartext `e` or the other seat's `(e_peer, r_peer)`!
    let mut client_rng = Stream::new(&seeds.client, "alg3/2seat/client-split", 0);
    let mut s0_x0_hats = Vec::with_capacity(token_ids.len());
    let mut s1_x0_hats = Vec::with_capacity(token_ids.len());
    let mut s0_r0s = Vec::with_capacity(token_ids.len());
    let mut s1_r0s = Vec::with_capacity(token_ids.len());
    for &tid in token_ids {
        let emb = compiled.model.embed(&[tid]).map_err(Algebraic2SeatError::Shape)?;
        let mut xh = Vec::with_capacity(dim);
        let mut r0 = Vec::with_capacity(dim);
        let mut r1 = Vec::with_capacity(dim);
        for &v in &emb {
            let m0 = (client_rng.u128() & ((1u128 << 47) - 1)) as i128;
            let m1 = (client_rng.u128() & ((1u128 << 47) - 1)) as i128;
            xh.push(q_i128(f64::from(v), ALG_FRAC) + m0 + m1);
            r0.push(zm_of_i128(m0));
            r1.push(zm_of_i128(m1));
        }
        s0_x0_hats.push(xh.clone());
        s1_x0_hats.push(xh);
        s0_r0s.push(r0);
        s1_r0s.push(r1);
    }

    let prompt_commitment =
        commit_prompt_x0_hats(b"alg3/2seat/prompt-commit/v1", &seeds.client, &s0_x0_hats);
    let (link0, link1) = SeatLink::pair()?;
    let seat_inputs = [
        (0usize, link0, seeds.seat[0], s0_x0_hats, s0_r0s),
        (1usize, link1, seeds.seat[1], s1_x0_hats, s1_r0s),
    ];

    let handles: Vec<_> = seat_inputs
        .into_iter()
        .map(|(seat_id, link, seat_seed, my_x0_hats, my_r0s)| {
            let comp = Arc::clone(&compiled);
            let n_steps = token_ids.len();
            std::thread::spawn(
                move || -> Result<
                    (usize, (u64, u64), (u64, u64), Vec<Auth2Elem>, Vec<Auth2Elem>, AlgebraicMpcMetrics),
                    Algebraic2SeatError,
                > {
                let mut node = TwoSeatNode::setup(seat_id, link, seat_seed, tamper)?;
                let cfg = &comp.config;
                let dim = cfg.hidden_size;
                let inter = cfg.intermediate_size;
                let vocab = cfg.vocab_size;

                let mut layer_states: Vec<SeatLayerState> = comp
                    .layers
                    .iter()
                    .map(|l| match l.mixer {
                        CompiledMixer::PowerRetention { chunk_size, .. } => {
                            let (nk, nv, hd) = (cfg.linear_num_key_heads, cfg.linear_num_value_heads, cfg.linear_head_dim);
                            let d2 = (hd * (hd + 1)) / 2;
                            SeatLayerState::PowerRetention {
                                chunk_size,
                                nk,
                                nv,
                                hd,
                                d2,
                                s_hat: (0..nv).map(|_| vec![0i128; hd * d2]).collect(),
                                r_s_sh: (0..nv).map(|_| vec![Auth2Elem::default(); hd * d2]).collect(),
                                k_buf: Vec::with_capacity(chunk_size),
                                v_buf: Vec::with_capacity(chunk_size),
                                flushes: 0,
                            }
                        }
                        CompiledMixer::BpMax { .. } => SeatLayerState::BpMax { k_buf: Vec::new(), v_buf: Vec::new() },
                    })
                    .collect();

                let mut pos = 0usize;
                let mut trunk_exchanges = 0u64;
                let mut out_norm_exchanges = 0u64;
                let mut verify_exchanges = 0u64;
                let mut fss_trunk_calls = 0usize;
                let mut fss_out_calls = 0usize;
                let mut final_hidden_sh = Vec::new();
                let mut final_logits_sh = Vec::new();

                for step_idx in 0..n_steps {
                    let ex_start = node.link.online_exchanges;
                    // Authenticate client-supplied layer-0 mask shares (`0` online rounds!).
                    let mut r_x_sh = node.ot.auth_batch_zm(
                        &mut node.link,
                        &mut node.rng,
                        node.delta_p,
                        node.delta_q,
                        &my_r0s[step_idx],
                    )?;
                    let mut x_hat = my_x0_hats[step_idx].clone();
                    let mut h_raw = vec![Auth2Elem::default(); dim];
                    let mut h_shift = 0u32;

                    for l_idx in 0..comp.layers.len() {
                        if l_idx > 0 {
                            let (xh, rx_sh, _) = node.open_trunc_masked(&h_raw, h_shift, false)?;
                            x_hat = xh;
                            r_x_sh = rx_sh;
                        }
                        let layer = &comp.layers[l_idx];
                        let is_t_layer = match tamper {
                            AlgebraicTamper::CorruptOffDiagRqq
                            | AlgebraicTamper::CorruptPowerRetMd2vz
                            | AlgebraicTamper::CorruptTruncationShift => l_idx == 0 && step_idx == n_steps - 1,
                            _ => {
                                (l_idx == 7 || (comp.layers.len() <= 7 && l_idx == comp.layers.len() - 1))
                                    && step_idx == n_steps - 1
                            }
                        };
                        let x_sh = TwoSeatNode::sub_vec(&node.public_vec(&x_hat), &r_x_sh);

                        // ---- 1. MIXER (`ChunkedPowerRetentionP2` or `BpMaxP4`) ----
                        let (h1_raw, h1_shift) = match (&layer.mixer, &mut layer_states[l_idx]) {
                            (
                                CompiledMixer::PowerRetention { qkv, gate, ssm_out_folded, gamma, beta_scale, .. },
                                SeatLayerState::PowerRetention {
                                    chunk_size,
                                    nk,
                                    nv,
                                    hd,
                                    d2,
                                    s_hat,
                                    r_s_sh,
                                    k_buf,
                                    v_buf,
                                    flushes,
                                },
                            ) => {
                                let kdim = cfg.key_dim();
                                let vdim = cfg.val_dim();
                                let mut v_scales = Vec::with_capacity(vdim);
                                for h in 0..*nv {
                                    v_scales.extend(std::iter::repeat_n(q_i128(beta_scale[h], ALG_FRAC), *hd));
                                }
                                // Public ternary `PTQ1_0` linear projections (`0` wire bytes!).
                                let qkv_hat = qkv.apply_i128(&x_hat);
                                let z_hat_24 = gate.apply_i128(&x_hat);
                                let r_qkv_sh_24 = qkv.apply_auth2(&r_x_sh);
                                let r_z_sh_24 = gate.apply_auth2(&r_x_sh);

                                let qh_24 = &qkv_hat[..kdim];
                                let kh_24 = &qkv_hat[kdim..2 * kdim];
                                let vh_24 = &qkv_hat[2 * kdim..2 * kdim + vdim];
                                let rq_sh_24 = &r_qkv_sh_24[..kdim];
                                let rk_sh_24 = &r_qkv_sh_24[kdim..2 * kdim];
                                let rv_sh_24 = &r_qkv_sh_24[2 * kdim..2 * kdim + vdim];

                                let m_prev = k_buf.len();
                                let log_hd = hd.trailing_zeros();
                                // Exact `(1 / sqrt(hd))^2 = 1 / hd` factor reconciled with `>> (4 * ALG_FRAC + log_hd)`:
                                // equals `1.0` for all power-of-2 `hd` and `2^{log_hd} / hd` for arbitrary `hd >= 1`.
                                let inv_hd_ratio = ((1usize << log_hd) as f64) / (*hd as f64);
                                let cur_len = k_buf.len() + 1;
                                k_buf.push((kh_24.to_vec(), rk_sh_24.to_vec()));

                                // Pack `SPOW_2(q)` pairs (ONLY needed after the first chunk flush!) and ALL `q_i * k_{j,i}`
                                // pairs (`cur_len * kdim`) into ONE batched `auth_mul_with_burn_sacrifice` call!
                                let spow_cnt = if *flushes > 0 { *nk * *d2 } else { 0 };
                                let qk_cnt = cur_len * kdim;
                                let mut mul_a = Vec::with_capacity(spow_cnt + qk_cnt);
                                let mut mul_b = Vec::with_capacity(spow_cnt + qk_cnt);
                                if *flushes > 0 {
                                    for kh in 0..*nk {
                                        let base = kh * *hd;
                                        for i in 0..*hd {
                                            mul_a.push(rq_sh_24[base + i]);
                                            mul_b.push(rq_sh_24[base + i]);
                                            for j in (i + 1)..*hd {
                                                mul_a.push(rq_sh_24[base + i]);
                                                mul_b.push(rq_sh_24[base + j]);
                                            }
                                        }
                                    }
                                }
                                for j_idx in 0..cur_len {
                                    let rkj = &k_buf[j_idx].1;
                                    for i in 0..kdim {
                                        mul_a.push(rq_sh_24[i]);
                                        mul_b.push(rkj[i]);
                                    }
                                }
                                let mul_res =
                                    node.auth_mul_with_burn_sacrifice(&mul_a, &mul_b, false, Traffic::Offline)?;
                                let r_qq_sh = &mul_res[..spow_cnt];
                                let r_qk_all = &mul_res[spow_cnt..];

                                // Assemble `packed_mid`: `[phi_q (if flushes>0) || dot_j || v_scaled || z]`
                                // ALL aligned to `shift_mid = 4 * ALG_FRAC + log_hd` (`-> 2^{ALG_FRAC}`) in ONE online exchange!
                                let (sc_one, sc_z, two_sc_z) = retention_scales(inv_hd_ratio);
                                let shift_mid = 4 * ALG_FRAC + log_hd;
                                let n_dots = cur_len * *nk;
                                let mut packed_mid = Vec::with_capacity(spow_cnt + n_dots + 2 * vdim);
                                if *flushes > 0 {
                                    for kh in 0..*nk {
                                        let base = kh * *hd;
                                        let mut idx = kh * *d2;
                                        for i in 0..*hd {
                                            let qi = zm_of_i128(qh_24[base + i]);
                                            packed_mid.push(
                                                node.public_elem_zm(zm_mul(zm_mul(qi, qi), sc_z))
                                                    .sub(rq_sh_24[base + i].scale_zm(zm_mul(qi, two_sc_z)))
                                                    .add(r_qq_sh[idx].scale_zm(sc_z)),
                                            );
                                            idx += 1;
                                            for j in (i + 1)..*hd {
                                                let qj = zm_of_i128(qh_24[base + j]);
                                                let qi_twice = zm_mul(qi, two_sc_z);
                                                let qj_twice = zm_mul(qj, two_sc_z);
                                                packed_mid.push(
                                                    node.public_elem_zm(zm_mul(qi_twice, qj))
                                                        .sub(rq_sh_24[base + j].scale_zm(qi_twice))
                                                        .sub(rq_sh_24[base + i].scale_zm(qj_twice))
                                                        .add(r_qq_sh[idx].scale_zm(two_sc_z)),
                                                );
                                                idx += 1;
                                            }
                                        }
                                    }
                                }
                                for j_idx in 0..cur_len {
                                    let khj = &k_buf[j_idx].0;
                                    let rkj = &k_buf[j_idx].1;
                                    let rqk_j = &r_qk_all[j_idx * kdim..(j_idx + 1) * kdim];
                                    for kh in 0..*nk {
                                        let base = kh * *hd;
                                        let mut psum = (0u64, 0u64);
                                        let mut acc = Auth2Elem::default();
                                        for i in 0..*hd {
                                            let qz = zm_of_i128(qh_24[base + i]);
                                            let kz = zm_of_i128(khj[base + i]);
                                            psum = zm_add(psum, zm_mul(qz, kz));
                                            acc = acc
                                                .sub(rkj[base + i].scale_zm(qz))
                                                .sub(rq_sh_24[base + i].scale_zm(kz))
                                                .add(rqk_j[base + i]);
                                        }
                                        packed_mid.push(node.public_elem_zm(psum).add(acc).scale_zm(sc_z));
                                    }
                                }
                                // `v_scaled` is at `2^{36}` -> shift left by `24 + log_hd` to align at `2^{60 + log_hd}`!
                                // `z` is at `2^{24}` -> shift left by `36 + log_hd` to align at `2^{60 + log_hd}`!
                                let v_up = 1i128 << (2 * ALG_FRAC + log_hd);
                                let z_up = 1i128 << (3 * ALG_FRAC + log_hd);
                                for i in 0..vdim {
                                    let v_sh = node.public_elem(vh_24[i]).sub(rv_sh_24[i]).scale_i128(v_scales[i] * v_up);
                                    packed_mid.push(v_sh);
                                }
                                for i in 0..vdim {
                                    let z_sh = node.public_elem(z_hat_24[i]).sub(r_z_sh_24[i]).scale_i128(z_up);
                                    packed_mid.push(z_sh);
                                }

                                // ---- MIXER EXCHANGE 2 (1 online exchange!): open `(phi_q_hat, dot_hat, v_hat, z_hat)` at `2^{12}`! ----
                                let (mid_hat, r_mid_sh, _) = node.open_trunc_masked(&packed_mid, shift_mid, false)?;
                                let phi_hat = &mid_hat[..spow_cnt];
                                let dot_hat = &mid_hat[spow_cnt..spow_cnt + n_dots];
                                let vh_12 = mid_hat[spow_cnt + n_dots..spow_cnt + n_dots + vdim].to_vec();
                                let zh_12 = &mid_hat[spow_cnt + n_dots + vdim..];
                                let r_phi_sh = &r_mid_sh[..spow_cnt];
                                let r_dot_sh = &r_mid_sh[spow_cnt..spow_cnt + n_dots];
                                let rv_12_sh = r_mid_sh[spow_cnt + n_dots..spow_cnt + n_dots + vdim].to_vec();
                                let rz_12_sh = &r_mid_sh[spow_cnt + n_dots + vdim..];
                                v_buf.push((vh_12, rv_12_sh));

                                // ---- LOCAL DEGREE-3/4 EVALUATION (`0` online rounds!): `y_step * z`! ----
                                let mut y_gated = vec![Auth2Elem::default(); vdim];
                                if *flushes > 0 {
                                    let mut sb_a = Vec::with_capacity(vdim * *d2);
                                    let mut sb_b = Vec::with_capacity(vdim * *d2);
                                    for h in 0..*nv {
                                        let kh = h % *nk;
                                        for i in 0..*hd {
                                            for k in 0..*d2 {
                                                sb_a.push(r_s_sh[h][i * *d2 + k]);
                                                sb_b.push(r_phi_sh[kh * *d2 + k]);
                                            }
                                        }
                                    }
                                    let rs_rphi_all =
                                        node.auth_mul_with_burn_sacrifice(&sb_a, &sb_b, false, Traffic::Offline)?;
                                    let mut y_b_sh = Vec::with_capacity(vdim);
                                    for h in 0..*nv {
                                        let kh = h % *nk;
                                        let g_pow = q_i128(gamma[h].powi((m_prev + 1) as i32), ALG_FRAC);
                                        for i in 0..*hd {
                                            let vi = h * *hd + i;
                                            let mut psum = (0u64, 0u64);
                                            let mut acc = Auth2Elem::default();
                                            for k in 0..*d2 {
                                                let (shk, phk) = (zm_of_i128(s_hat[h][i * *d2 + k]), zm_of_i128(phi_hat[kh * *d2 + k]));
                                                psum = zm_add(psum, zm_mul(shk, phk));
                                                acc = acc
                                                    .sub(r_phi_sh[kh * *d2 + k].scale_zm(shk))
                                                    .sub(r_s_sh[h][i * *d2 + k].scale_zm(phk))
                                                    .add(rs_rphi_all[vi * *d2 + k]);
                                            }
                                            y_b_sh.push(node.public_elem_zm(psum).add(acc).scale_i128(g_pow << ALG_FRAC));
                                        }
                                    }
                                    let z_12_sh: Vec<Auth2Elem> = (0..vdim)
                                        .map(|i| node.public_elem(zh_12[i]).sub(rz_12_sh[i]))
                                        .collect();
                                    let yb_z = node.beaver_mul_online(&y_b_sh, &z_12_sh)?;
                                    y_gated = TwoSeatNode::add_vec(&y_gated, &yb_z);
                                }

                                // Intra-chunk term `sum_j gamma^{cur_len - 1 - j} * dot_j^2 * v_j * z`
                                // (2 honest online Beaver multiplication exchanges per GDN layer!):
                                let z_12_sh: Vec<Auth2Elem> = (0..vdim)
                                    .map(|i| node.public_elem(zh_12[i]).sub(rz_12_sh[i]))
                                    .collect();
                                // Step 1 (1 online Beaver exchange): `[dot_j^2]` (`n_dots`) and `[v_j * z]` (`cur_len * vdim`)!
                                let dot_sh_all: Vec<Auth2Elem> = (0..n_dots)
                                    .map(|s| node.public_elem(dot_hat[s]).sub(r_dot_sh[s]))
                                    .collect();
                                let mut s1_a = Vec::with_capacity(n_dots + cur_len * vdim);
                                let mut s1_b = Vec::with_capacity(n_dots + cur_len * vdim);
                                s1_a.extend_from_slice(&dot_sh_all);
                                s1_b.extend_from_slice(&dot_sh_all);
                                for j_idx in 0..cur_len {
                                    for i in 0..vdim {
                                        s1_a.push(node.public_elem(v_buf[j_idx].0[i]).sub(v_buf[j_idx].1[i]));
                                        s1_b.push(z_12_sh[i]);
                                    }
                                }
                                let s1_res = node.beaver_mul_online(&s1_a, &s1_b)?;
                                let dot_sq_sh = &s1_res[..n_dots];
                                let vz_all = &s1_res[n_dots..];

                                // Step 2 (1 online Beaver exchange): `[dot_j^2] * [v_j * z]` (`cur_len * vdim`) -> scale `2^{60}`!
                                let mut s2_a = Vec::with_capacity(cur_len * vdim);
                                let mut s2_b = Vec::with_capacity(cur_len * vdim);
                                for j_idx in 0..cur_len {
                                    let exp_pow = (cur_len - 1 - j_idx) as i32;
                                    for h in 0..*nv {
                                        let kh = h % *nk;
                                        let gq = q_i128(gamma[h].powi(exp_pow), ALG_FRAC);
                                        let d2_g = dot_sq_sh[j_idx * *nk + kh].scale_i128(gq);
                                        for i in 0..*hd {
                                            let vi = h * *hd + i;
                                            s2_a.push(d2_g);
                                            s2_b.push(vz_all[j_idx * vdim + vi]);
                                        }
                                    }
                                }
                                let s2_res = node.beaver_mul_online(&s2_a, &s2_b)?;
                                for j_idx in 0..cur_len {
                                    for i in 0..vdim {
                                        y_gated[i] = y_gated[i].add(s2_res[j_idx * vdim + i]);
                                    }
                                }

                                let gated_ord = if cfg.gdn_v_grouped && cfg.gdn_gqa_ratio() > 1 {
                                    let mut ord = Vec::with_capacity(vdim);
                                    for dst_h in 0..*nv {
                                        let src_h = cfg.gdn_ssm_out_src_head(dst_h);
                                        for i in 0..*hd {
                                            ord.push(y_gated[src_h * *hd + i]);
                                        }
                                    }
                                    ord
                                } else {
                                    y_gated
                                };
                                let attn_out_72 = ssm_out_folded.apply_auth2(&gated_ord);
                                let h1_raw_72 = TwoSeatNode::add_vec(
                                    &TwoSeatNode::scale_vec(&x_sh, 1i128 << (5 * ALG_FRAC)),
                                    &attn_out_72,
                                );

                                // Theorem 2.1: Vectorized 1/W amortized chunk rollover across ALL `nv` heads
                                // (1 batched state open per layer instead of `nv` sequential opens!):
                                if k_buf.len() == *chunk_size {
                                    let w_c = *chunk_size;
                                    let mut kk_a = Vec::with_capacity(w_c * *nk * *d2);
                                    let mut kk_b = Vec::with_capacity(w_c * *nk * *d2);
                                    for j_idx in 0..w_c {
                                        for kh in 0..*nk {
                                            let base = kh * *hd;
                                            let kj_sh: Vec<Auth2Elem> = (0..*hd)
                                                .map(|i| node.public_elem(k_buf[j_idx].0[base + i]).sub(k_buf[j_idx].1[base + i]))
                                                .collect();
                                            for a_i in 0..*hd {
                                                kk_a.push(kj_sh[a_i]);
                                                kk_b.push(kj_sh[a_i]);
                                                for b_i in (a_i + 1)..*hd {
                                                    kk_a.push(kj_sh[a_i]);
                                                    kk_b.push(kj_sh[b_i]);
                                                }
                                            }
                                        }
                                    }
                                    let kk_raw = node.beaver_mul_online(&kk_a, &kk_b)?;
                                    let spk_60: Vec<_> = kk_raw.iter().map(|x| x.scale_i128(sc_one)).collect();
                                    let (spk_hat, r_spk_sh, _) = node.open_trunc_masked(&spk_60, shift_mid, false)?;
                                    let spk_12: Vec<Auth2Elem> = (0..spk_hat.len())
                                        .map(|s_i| node.public_elem(spk_hat[s_i]).sub(r_spk_sh[s_i]))
                                        .collect();

                                    let h_stride = *hd * *d2;
                                    let mut outer_a = Vec::with_capacity(*nv * w_c * h_stride);
                                    let mut outer_b = Vec::with_capacity(*nv * w_c * h_stride);
                                    for h in 0..*nv {
                                        let kh = h % *nk;
                                        for j_idx in 0..w_c {
                                            let gj = q_i128(gamma[h].powi((w_c - 1 - j_idx) as i32), ALG_FRAC);
                                            let spk_off = (j_idx * *nk + kh) * *d2;
                                            for i in 0..*hd {
                                                let vj = node
                                                    .public_elem(v_buf[j_idx].0[h * *hd + i])
                                                    .sub(v_buf[j_idx].1[h * *hd + i])
                                                    .scale_i128(gj);
                                                for d_i in 0..*d2 {
                                                    outer_a.push(vj);
                                                    outer_b.push(spk_12[spk_off + d_i]);
                                                }
                                            }
                                        }
                                    }
                                    let outer_res = node.beaver_mul_online(&outer_a, &outer_b)?;

                                    let mut s_new_all_36 = Vec::with_capacity(*nv * h_stride);
                                    for h in 0..*nv {
                                        let g_w = q_i128(gamma[h].powi(w_c as i32), ALG_FRAC);
                                        let s_old = TwoSeatNode::sub_vec(&node.public_vec(&s_hat[h]), &r_s_sh[h]);
                                        let mut s_new_h = TwoSeatNode::scale_vec(&s_old, g_w << ALG_FRAC);
                                        for j_idx in 0..w_c {
                                            let off = (h * w_c + j_idx) * h_stride;
                                            for idx_s in 0..h_stride {
                                                s_new_h[idx_s] = s_new_h[idx_s].add(outer_res[off + idx_s]);
                                            }
                                        }
                                        s_new_all_36.extend_from_slice(&s_new_h);
                                    }
                                    // 1 single vectorized state-rollover open per layer across all `nv` heads!
                                    let (sh_all, rsn_all, _) = node.open_trunc_masked(&s_new_all_36, 2 * ALG_FRAC, false)?;
                                    for h in 0..*nv {
                                        s_hat[h] = sh_all[h * h_stride..(h + 1) * h_stride].to_vec();
                                        r_s_sh[h] = rsn_all[h * h_stride..(h + 1) * h_stride].to_vec();
                                    }
                                    k_buf.clear();
                                    v_buf.clear();
                                    *flushes += 1;
                                }

                                (h1_raw_72, 5 * ALG_FRAC)
                            }
                            (
                                CompiledMixer::BpMax { shift_c, q, k, v, o, q_norm, k_norm, bpmax_rd },
                                SeatLayerState::BpMax { k_buf, v_buf },
                            ) => {
                                let (nh, nkv, ahd, gqa) = (cfg.num_attention_heads, cfg.num_key_value_heads, cfg.head_dim, cfg.attn_gqa_ratio());
                                // Public ternary `q/k/v` projections (`0` wire bytes!).
                                let qg_hat = q.apply_i128(&x_hat);
                                let k_hat_raw = k.apply_i128(&x_hat);
                                let v_hat_raw = v.apply_i128(&x_hat);
                                let r_qg_sh = q.apply_auth2(&r_x_sh);
                                let r_k_sh_raw = k.apply_auth2(&r_x_sh);
                                let r_v_sh_raw = v.apply_auth2(&r_x_sh);

                                // Apply `q_norm` (`2^{12}`), `k_norm` (`2^{12}`), and partial NeoX RoPE (`2^{12}`)
                                // linearly on BOTH public `hat` AND authenticated mask shares (`0` online rounds!):
                                // Result `q` and `k` are at `2^{24 + 12 + 12} = 2^{48}`? To keep `q^T k` inside `2^{81}`,
                                // scale `q` & `k` at `2^{36}` by folding `q_norm`/`k_norm` with RoPE (cos/sin at `2^{10}`) ->
                                // Wait: `q_hat` is at `2^{24}`, `q_norm * cos` is `f64` quantized ONCE at `2^{12}` -> `2^{36}`!
                                // Then `q^T k` is at `2^{72}` -> shifts down cleanly to `2^{BPMAX_U_FRAC}` (`2^{10}`)!
                                let mut q_sh_36 = vec![Auth2Elem::default(); nh * ahd];
                                let mut gate_sh_24 = vec![Auth2Elem::default(); nh * ahd];
                                let mut k_sh_36 = vec![Auth2Elem::default(); nkv * ahd];
                                let v_sh_24: Vec<Auth2Elem> = (0..nkv * ahd)
                                    .map(|i| node.public_elem(v_hat_raw[i]).sub(r_v_sh_raw[i]))
                                    .collect();
                                let half_rot = cfg.rotary_dim / 2;
                                let mut cos_f = vec![0.0f64; half_rot];
                                let mut sin_f = vec![0.0f64; half_rot];
                                for j in 0..half_rot {
                                    let freq = cfg.rope_theta.powf(-2.0 * (j as f64) / (cfg.rotary_dim as f64));
                                    let ang = (pos as f64) * freq;
                                    cos_f[j] = ang.cos();
                                    sin_f[j] = ang.sin();
                                }
                                for h in 0..nh {
                                    for d_i in 0..ahd {
                                        let g_idx = (2 * h + 1) * ahd + d_i;
                                        gate_sh_24[h * ahd + d_i] = node.public_elem(qg_hat[g_idx]).sub(r_qg_sh[g_idx]);
                                    }
                                    for d_i in 0..ahd {
                                        let src = 2 * h * ahd + d_i;
                                        if d_i < half_rot {
                                            let src_hi = 2 * h * ahd + d_i + half_rot;
                                            let a_el = node.public_elem(qg_hat[src]).sub(r_qg_sh[src]);
                                            let b_el = node.public_elem(qg_hat[src_hi]).sub(r_qg_sh[src_hi]);
                                            let c_a = q_i128(f64::from(q_norm[d_i]) * cos_f[d_i], ALG_FRAC);
                                            let s_b = q_i128(f64::from(q_norm[d_i + half_rot]) * sin_f[d_i], ALG_FRAC);
                                            let c_b = q_i128(f64::from(q_norm[d_i + half_rot]) * cos_f[d_i], ALG_FRAC);
                                            let s_a = q_i128(f64::from(q_norm[d_i]) * sin_f[d_i], ALG_FRAC);
                                            q_sh_36[h * ahd + d_i] = a_el.scale_i128(c_a).sub(b_el.scale_i128(s_b));
                                            q_sh_36[h * ahd + d_i + half_rot] = b_el.scale_i128(c_b).add(a_el.scale_i128(s_a));
                                        } else if d_i >= 2 * half_rot {
                                            let qn = q_i128(f64::from(q_norm[d_i]), ALG_FRAC);
                                            q_sh_36[h * ahd + d_i] = node.public_elem(qg_hat[src]).sub(r_qg_sh[src]).scale_i128(qn);
                                        }
                                    }
                                }
                                for h in 0..nkv {
                                    for d_i in 0..ahd {
                                        let src = h * ahd + d_i;
                                        if d_i < half_rot {
                                            let src_hi = h * ahd + d_i + half_rot;
                                            let a_el = node.public_elem(k_hat_raw[src]).sub(r_k_sh_raw[src]);
                                            let b_el = node.public_elem(k_hat_raw[src_hi]).sub(r_k_sh_raw[src_hi]);
                                            let c_a = q_i128(f64::from(k_norm[d_i]) * cos_f[d_i], ALG_FRAC);
                                            let s_b = q_i128(f64::from(k_norm[d_i + half_rot]) * sin_f[d_i], ALG_FRAC);
                                            let c_b = q_i128(f64::from(k_norm[d_i + half_rot]) * cos_f[d_i], ALG_FRAC);
                                            let s_a = q_i128(f64::from(k_norm[d_i]) * sin_f[d_i], ALG_FRAC);
                                            k_sh_36[h * ahd + d_i] = a_el.scale_i128(c_a).sub(b_el.scale_i128(s_b));
                                            k_sh_36[h * ahd + d_i + half_rot] = b_el.scale_i128(c_b).add(a_el.scale_i128(s_a));
                                        } else if d_i >= 2 * half_rot {
                                            let kn = q_i128(f64::from(k_norm[d_i]), ALG_FRAC);
                                            k_sh_36[h * ahd + d_i] = node.public_elem(k_hat_raw[src]).sub(r_k_sh_raw[src]).scale_i128(kn);
                                        }
                                    }
                                }
                                k_buf.push((Vec::new(), k_sh_36));
                                let seq_len = k_buf.len();

                                // Compute `q_h^T k_s` across all `h, s` via ONE offline burn-sacrifice batch (`0` online rounds!)
                                // `q` is at `2^{36}`, `k` is at `2^{36}` -> `q^T k` is at `2^{72}`!
                                let n_scores = nh * seq_len;
                                let mut qk_a = Vec::with_capacity(n_scores * ahd);
                                let mut qk_b = Vec::with_capacity(n_scores * ahd);
                                let q_cur = &q_sh_36;
                                for h in 0..nh {
                                    let kvh = h / gqa;
                                    for s in 0..seq_len {
                                        let ks = &k_buf[s].1;
                                        for d_i in 0..ahd {
                                            qk_a.push(q_cur[h * ahd + d_i]);
                                            qk_b.push(ks[kvh * ahd + d_i]);
                                        }
                                    }
                                }
                                let qk_prods = node.beaver_mul_online(&qk_a, &qk_b)?;

                                let inv_sqrt_ahd = 1.0 / (ahd as f64).sqrt();
                                let inv_rd_4th: Vec<f64> = (0..nh)
                                    .map(|h| f64::from(bpmax_rd.get(h).copied().unwrap_or(64.0)).max(1e-6).powf(-0.25))
                                    .collect();
                                // Scale `u_{h,s}` to `2^{72 + 8} = 2^{80}` (using `alpha_q` at `2^8` so `72 + 8 = 80 < 81`),
                                // AND pack `v_sh_24` (at `2^{80}` via `<< 56`) + `gate_sh_24` (`<< 56`) into ONE online exchange!
                                const A_FRAC: u32 = 6;
                                let sh_u = 6 * ALG_FRAC + A_FRAC - BPMAX_U_FRAC; // 72 + 6 - 10 = 68
                                let vg_out_frac: u32 = 10;
                                let vg_up = 1i128 << (sh_u + vg_out_frac - 2 * ALG_FRAC); // 68 + 10 - 24 = 54 (`|v| < 8 -> 2^{81}`)
                                let mut pack_u = Vec::with_capacity(n_scores + nkv * ahd + nh * ahd);
                                for h in 0..nh {
                                    let alpha_q = q_i128(inv_sqrt_ahd * inv_rd_4th[h], A_FRAC);
                                    let shift_q = q_i128(*shift_c * inv_rd_4th[h], 6 * ALG_FRAC + A_FRAC);
                                    for s in 0..seq_len {
                                        let slot = h * seq_len + s;
                                        let mut acc = Auth2Elem::default();
                                        for d_i in 0..ahd {
                                            acc = acc.add(qk_prods[slot * ahd + d_i]);
                                        }
                                        pack_u.push(acc.scale_i128(alpha_q).add(node.public_elem(shift_q)));
                                    }
                                }
                                for &ve in &v_sh_24 {
                                    pack_u.push(ve.scale_i128(vg_up));
                                }
                                for &ge in &gate_sh_24 {
                                    pack_u.push(ge.scale_i128(vg_up));
                                }

                                // ---- MIXER EXCHANGE 2 (1 online exchange!): open `(u_hat, v_hat, gate_hat)` at `2^{10}`! ----
                                let (uvg_hat, r_uvg_sh, _) = node.open_trunc_masked(&pack_u, sh_u, false)?;
                                let u_hat = &uvg_hat[..n_scores];
                                let vh_10 = uvg_hat[n_scores..n_scores + nkv * ahd].to_vec();
                                let gh_10 = &uvg_hat[n_scores + nkv * ahd..];
                                let r_u_sh = &r_uvg_sh[..n_scores];
                                let rv_10_sh = r_uvg_sh[n_scores..n_scores + nkv * ahd].to_vec();
                                let rg_10_sh = &r_uvg_sh[n_scores + nkv * ahd..];
                                v_buf.push((vh_10, rv_10_sh));

                                // Honest online Beaver degree-6 `(u)^4 * v * (0.5 + 0.25 * gate)` (4 online exchanges):
                                let u_sh: Vec<Auth2Elem> = (0..n_scores)
                                    .map(|i| node.public_elem(u_hat[i]).sub(r_u_sh[i]))
                                    .collect();
                                let u2_sh = node.beaver_mul_online(&u_sh, &u_sh)?;
                                let u4_sh = node.beaver_mul_online(&u2_sh, &u2_sh)?;
                                let g4_sh: Vec<Auth2Elem> = (0..nh * ahd)
                                    .map(|i| node.public_elem((2i128 << vg_out_frac) + gh_10[i]).sub(rg_10_sh[i]))
                                    .collect();
                                let mut uv_a = Vec::with_capacity(seq_len * nh * ahd);
                                let mut uv_b = Vec::with_capacity(seq_len * nh * ahd);
                                for s in 0..seq_len {
                                    for h in 0..nh {
                                        let kvh = h / gqa;
                                        let u4h = u4_sh[h * seq_len + s];
                                        for d_i in 0..ahd {
                                            uv_a.push(u4h);
                                            uv_b.push(node.public_elem(v_buf[s].0[kvh * ahd + d_i]).sub(v_buf[s].1[kvh * ahd + d_i]));
                                        }
                                    }
                                }
                                let uv_prods = node.beaver_mul_online(&uv_a, &uv_b)?;
                                let mut acc_50 = vec![Auth2Elem::default(); nh * ahd];
                                for s in 0..seq_len {
                                    for idx in 0..nh * ahd {
                                        acc_50[idx] = acc_50[idx].add(uv_prods[s * nh * ahd + idx]);
                                    }
                                }
                                let gated_62 = node.beaver_mul_online(&acc_50, &g4_sh)?;
                                let attn_out_74 = o.apply_auth2(&gated_62); // `2^{62 + 12} = 2^{74}` (exact `4 *` absorbed into shift `+ 2`!)
                                let total_frac = 4 * BPMAX_U_FRAC + vg_out_frac + (vg_out_frac + 2) + ALG_FRAC; // 40+10+12+12 = 74
                                let h1_shift_bp = total_frac - ALG_FRAC; // 62
                                let h1_raw_74 = TwoSeatNode::add_vec(
                                    &TwoSeatNode::scale_vec(&x_sh, 1i128 << h1_shift_bp),
                                    &attn_out_74,
                                );
                                (h1_raw_74, h1_shift_bp)
                            }
                            _ => unreachable!(),
                        };

                        // ---- 2. EXCHANGE 3 (`1` online exchange!): open truncated `h1_hat` for `BilinearGlu`! ----
                        let (h1_hat, r_h1_sh, _) = node.open_trunc_masked(
                            &h1_raw,
                            h1_shift,
                            is_t_layer && tamper == AlgebraicTamper::CorruptEvalShare,
                        )?;
                        let h1_sh = TwoSeatNode::sub_vec(&node.public_vec(&h1_hat), &r_h1_sh);

                        // ---- 3. DEGREE-2 `BilinearGlu` (`(W_gate h1) ⊙ (W_up h1)`, `0` wire bytes on public weights!) ----
                        let gt_hat_24 = layer.ffn_gate.apply_i128(&h1_hat);
                        let up_hat_24 = layer.ffn_up.apply_i128(&h1_hat);
                        let r_gt_sh_24 = layer.ffn_gate.apply_auth2(&r_h1_sh);
                        let r_up_sh_24 = layer.ffn_up.apply_auth2(&r_h1_sh);
                        let r_gtup_sh = node.auth_mul_with_burn_sacrifice(
                            &r_gt_sh_24,
                            &r_up_sh_24,
                            is_t_layer && tamper == AlgebraicTamper::CorruptDealerTriple,
                            Traffic::Offline,
                        )?;
                        let act_48 = node.local_masked_mul(&gt_hat_24, &up_hat_24, &r_gt_sh_24, &r_up_sh_24, &r_gtup_sh);
                        let dn_60 = layer.ffn_down.apply_auth2(&act_48);

                        // ---- 4. OPTIONAL `TaperNorm` SCALE-ANCHOR BARRIER (ONLY at `[7, 15, 23]`!) ----
                        if layer.post_norm_mode == NormMode::RmsNorm {
                            let r_h1_sq = node.auth_mul_with_burn_sacrifice(&r_h1_sh, &r_h1_sh, false, Traffic::Offline)?;
                            let mut psum = (0u64, 0u64);
                            let mut ss_acc = Auth2Elem::default();
                            for i in 0..dim {
                                let hz = zm_of_i128(h1_hat[i]);
                                psum = zm_add(psum, zm_mul(hz, hz));
                                ss_acc = ss_acc.sub(r_h1_sh[i].scale_zm(zm_add(hz, hz))).add(r_h1_sq[i]);
                            }
                            let ss_sh = vec![node.public_elem_zm(psum).add(ss_acc)];
                            let eps = cfg.rms_norm_eps;
                            // 1 online exchange + oblivious piecewise-linear 256-bucket OT!
                            let (inv_sq_sh, inv_frac) = node.eval_oblivious_256_fss_barrier(
                                &ss_sh,
                                2 * ALG_FRAC + dim.trailing_zeros(),
                                |mean_sq| 1.0 / (mean_sq + eps).max(1e-3),
                                is_t_layer && tamper == AlgebraicTamper::CorruptBarrierOutput,
                            )?;
                            fss_trunk_calls += 1;

                            // Align `inv_sq_sh` (`inv_frac`) up to `5 * ALG_FRAC = 60` and pack with `dn_60` (`S = 48 -> 2^{12}`)!
                            let mut pack_b = TwoSeatNode::scale_vec(&inv_sq_sh, 1i128 << (5 * ALG_FRAC - inv_frac));
                            pack_b.extend_from_slice(&dn_60);
                            let (b_hat, r_b_sh, _) = node.open_trunc_masked(&pack_b, 4 * ALG_FRAC, false)?;
                            let r_inv_rep = vec![r_b_sh[0]; dim];
                            let r_dn_sh = &r_b_sh[1..];
                            let r_inv_dn =
                                node.auth_mul_with_burn_sacrifice(&r_inv_rep, r_dn_sh, false, Traffic::Offline)?;
                            let dn_24 = node.local_masked_mul(&vec![b_hat[0]; dim], &b_hat[1..], &r_inv_rep, r_dn_sh, &r_inv_dn);
                            h_raw = TwoSeatNode::add_vec(&TwoSeatNode::scale_vec(&h1_sh, 1i128 << ALG_FRAC), &dn_24);
                            h_shift = ALG_FRAC;
                        } else {
                            h_raw = TwoSeatNode::add_vec(&TwoSeatNode::scale_vec(&h1_sh, 1i128 << (4 * ALG_FRAC)), &dn_60);
                            h_shift = 4 * ALG_FRAC;
                        }
                    }
                    pos += 1;
                    let ex_after_trunk = node.link.online_exchanges;
                    trunk_exchanges += ex_after_trunk - ex_start;

                    // ---- Final `output_norm` + `lm_head` (`0` wire bytes on `lm_head`!) ----
                    let (x_last_hat, r_last_sh, _) = node.open_trunc_masked(&h_raw, h_shift, false)?;
                    let x_last_sh = TwoSeatNode::sub_vec(&node.public_vec(&x_last_hat), &r_last_sh);

                    let logits_sh = if include_output_norm {
                        let r_sq = node.auth_mul_with_burn_sacrifice(&r_last_sh, &r_last_sh, false, Traffic::Offline)?;
                        let mut ps = (0u64, 0u64);
                        let mut acc = Auth2Elem::default();
                        for i in 0..dim {
                            let xz = zm_of_i128(x_last_hat[i]);
                            ps = zm_add(ps, zm_mul(xz, xz));
                            acc = acc.sub(r_last_sh[i].scale_zm(zm_add(xz, xz))).add(r_sq[i]);
                        }
                        let ss_sh = vec![node.public_elem_zm(ps).add(acc)];
                        let eps = cfg.rms_norm_eps;
                        let (inv_sh, inv_frac) = node.eval_oblivious_256_fss_barrier(
                            &ss_sh,
                            2 * ALG_FRAC + dim.trailing_zeros(),
                            |mean_sq| 1.0 / (mean_sq + eps).max(1e-3).sqrt(),
                            false,
                        )?;
                        fss_out_calls += 1;

                        let (inv_hat, r_inv_sh, _) = node.open_trunc_masked(&inv_sh, inv_frac - ALG_FRAC, false)?;
                        let r_inv_rep = vec![r_inv_sh[0]; dim];
                        let r_inv_x =
                            node.auth_mul_with_burn_sacrifice(&r_inv_rep, &r_last_sh, false, Traffic::Offline)?;
                        let normed_24 = node.local_masked_mul(&vec![inv_hat[0]; dim], &x_last_hat, &r_inv_rep, &r_last_sh, &r_inv_x);
                        comp.lm_head_folded.apply_auth2(&normed_24)
                    } else {
                        TwoSeatNode::scale_vec(&comp.lm_head_folded.apply_auth2(&x_last_sh), 1i128 << ALG_FRAC)
                    };
                    let ex_after_head = node.link.online_exchanges;
                    out_norm_exchanges += ex_after_head - ex_after_trunk;

                    // ---- TOKEN-END 2-EXCHANGE SPDZ `Ext2` MAC VERIFICATION (STRICTLY BEFORE OUTPUT OPENING!) ----
                    verify_exchanges += node.verify_mac_batch_token_end(
                        tamper == AlgebraicTamper::CorruptFliopPoly && step_idx == n_steps - 1,
                    )?;

                    if step_idx + 1 == n_steps {
                        final_hidden_sh = x_last_sh;
                        final_logits_sh = logits_sh[..vocab].to_vec();
                    }
                }

                let audit = comp.model.operator_audit();
                let metrics = AlgebraicMpcMetrics {
                    model_name: cfg.name.clone(),
                    protocol: "(2, 2) Isolated 2-Seat Dishonest-Majority MPC (Honest Online Beaver + Ext2 Burn-Sacrifice + Secret-Shared Output)".into(),
                    num_layers: comp.layers.len(),
                    power_retention_layers: audit.power_retention_layers,
                    bpmax_layers: audit.bpmax_layers,
                    bilinear_glu_layers: audit.bilinear_ffns,
                    taper_norm_barriers: audit.active_rmsnorms.saturating_sub(1),
                    fss_trunk_invocations: fss_trunk_calls,
                    fss_output_norm_invocations: fss_out_calls,
                    public_proj_wire_bytes: 0,
                    trunk_online_exchanges: trunk_exchanges,
                    output_norm_online_exchanges: out_norm_exchanges,
                    verify_online_exchanges: verify_exchanges,
                    trunk_wan_rtts: trunk_exchanges as f64 * 0.5,
                    inference_wan_rtts: (trunk_exchanges + out_norm_exchanges) as f64 * 0.5,
                    total_wan_rtts: (trunk_exchanges + out_norm_exchanges + verify_exchanges) as f64 * 0.5,
                    steps: n_steps,
                    serial_link_exchanges: Some(node.link.online_exchanges + node.link.offline_exchanges),
                    online_wire_bytes: node.link.online_wire_bytes,
                    offline_wire_bytes: node.link.offline_wire_bytes,
                    fliop_quadratic_checks: node.verified_quads,
                    sacrificed_companion_triples: node.sacrificed_companions,
                    soundness_error_log2: (1.0 / ((P61 as f64) * (P61 as f64))).log2(),
                    elapsed_ms: 0.0,
                };
                let _ = inter;
                Ok((seat_id, node.delta_p, node.delta_q, final_hidden_sh, final_logits_sh, metrics))
            })
        })
        .collect();

    let mut seat_res: [Option<((u64, u64), (u64, u64), Vec<Auth2Elem>, Vec<Auth2Elem>, AlgebraicMpcMetrics)>; 2] =
        [None, None];
    let mut first_err = None;
    for h in handles {
        match h.join().expect("2-seat thread panicked") {
            Ok((sid, dp, dq, h_sh, l_sh, m)) => {
                seat_res[sid] = Some((dp, dq, h_sh, l_sh, m));
            }
            Err(e) => {
                if first_err.is_none() || matches!(first_err, Some(Algebraic2SeatError::Transport(_))) {
                    first_err = Some(e);
                }
            }
        }
    }
    if let Some(err) = first_err {
        return Err(err);
    }
    let (dp0, dq0, h0, l0, mut metrics) = seat_res[0].take().unwrap();
    let (dp1, dq1, h1, l1, peer) = seat_res[1].take().unwrap();
    debug_assert_eq!(metrics.serial_link_exchanges, peer.serial_link_exchanges);
    metrics.online_wire_bytes += peer.online_wire_bytes;
    metrics.offline_wire_bytes += peer.offline_wire_bytes;
    metrics.elapsed_ms = t_start.elapsed().as_secs_f64() * 1e3;
    Ok(Unopened2SeatSessionOutput {
        prompt_commitment,
        seats: [
            Unopened2SeatShare { seat_id: 0, delta_p: dp0, delta_q: dq0, hidden_sh: h0, logits_sh: l0 },
            Unopened2SeatShare { seat_id: 1, delta_p: dp1, delta_q: dq1, hidden_sh: h1, logits_sh: l1 },
        ],
        metrics,
    })
}

/// Client-side `Ext2(p61) x Ext2(m61)` SPDZ MAC verification (`< 2^-121.97`) and fixed-point
/// reconstruction from secret shares returned directly by Seat 0 and Seat 1 (`0` inter-seat opening!).
fn verify_client_2seat_output_shares(
    (dp0, dq0): ((u64, u64), (u64, u64)),
    (dp1, dq1): ((u64, u64), (u64, u64)),
    s0: &[Auth2Elem],
    s1: &[Auth2Elem],
    frac: u32,
) -> Result<(Vec<f32>, Vec<Vec<(u64, u64)>>), Algebraic2SeatError> {
    let dp = p61_add(dp0, dp1);
    let dq = m61_e2_add(dq0, dq1);
    assert_eq!(s0.len(), s1.len());
    let mut out = Vec::with_capacity(s0.len());
    let mut raw0 = Vec::with_capacity(s0.len());
    let mut raw1 = Vec::with_capacity(s0.len());
    for i in 0..s0.len() {
        let vp = fp61_add(s0[i].vp, s1[i].vp);
        let vq = m61_add(s0[i].vq, s1[i].vq);
        let mp = p61_add(s0[i].mp, s1[i].mp);
        let mq = m61_e2_add(s0[i].mq, s1[i].mq);
        if mp != p61_scale(vp, dp) || mq != m61_e2_scale(vq, dq) {
            return Err(Algebraic2SeatError::MacCheckFailed {
                seat: 0,
                accused_peer: 1,
                stage: "client_2seat_output_share_mac".into(),
            });
        }
        raw0.push((s0[i].vp, s0[i].vq));
        raw1.push((s1[i].vp, s1[i].vq));
        out.push(deq_f32(zm_to_i128((vp, vq)), frac));
    }
    Ok((out, vec![raw0, raw1]))
}

// =================================================================================================
// PART C: Exact WAN Round-Count & Latency Projection Model (`Ternary-Bonsai-2-2B` & `2.5-27B`)
// =================================================================================================

/// Deterministic WAN RTT & latency projection comparing Stock vs `Algebraic3` MPC at `rtt_ms`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WanProjectionRow {
    pub model_name: String,
    pub architecture: String,
    pub num_layers: usize,
    pub taper_norm_barriers: usize,
    pub pass_online_exchanges: u64,
    pub pass_wan_rtts: f64,
    pub mtp_expected_accepted: f64,
    pub rtts_per_token_mtp: f64,
    pub wan_rtt_ms_per_token_t1: f64,
    pub wan_rtt_ms_per_token_mtp: f64,
    pub rtt_speedup_vs_stock: f64,
}

/// Illustrative online-only full-duplex equivalents for the specified layers.
/// The two-seat runner performs synchronous preparation and half-duplex
/// exchanges. Use AlgebraicMpcMetrics::serial_link_delay_ms for that path.
/// Compute online WAN round-count & latency projections at `rtt_ms` (e.g. `20.0 ms`) for both
/// `Ternary-Bonsai-2-2B` (24L) and `Ternary-Bonsai-2.5-27B` (64L).
pub fn wan_round_projections(rtt_ms: f64) -> Vec<WanProjectionRow> {
    let stock_2b_rtts = 18 * 18 + 6 * 20 + 11; // 455 FD WAN RTTs (910 directional exchanges)
    let stock_27b_rtts = 48 * 18 + 16 * 20 + 11; // 1,195 FD WAN RTTs (2,390 directional exchanges)

    let alg_2b_trunk_ex = 77u64; // 71 layer + 6 TaperNorm = 38.5 FD RTTs
    let alg_2b_3pc_full_ex = 84u64; // 77 trunk + 3 output_norm + 4 (FLIOP + flush) = 42.0 FD RTTs (0 output opens!)
    let alg_2b_2seat_full_ex = 170u64; // Honest online Beaver + FSS OT + commit-reveal MAC coin & residual: 85.0 FD RTTs
    let alg_27b_3pc_full_ex = 214u64; // 191 layer + 16 TaperNorm + 3 output_norm + 4 (FLIOP + flush) = 107.0 FD RTTs

    let mk = |model: &str, arch: &str, layers: usize, barriers: usize, ex: u64, mtp: f64, stock_rtts: u64| {
        let pass_rtts = ex as f64 * 0.5;
        let rtts_tok = pass_rtts / mtp;
        WanProjectionRow {
            model_name: model.into(),
            architecture: arch.into(),
            num_layers: layers,
            taper_norm_barriers: barriers,
            pass_online_exchanges: ex,
            pass_wan_rtts: pass_rtts,
            mtp_expected_accepted: mtp,
            rtts_per_token_mtp: rtts_tok,
            wan_rtt_ms_per_token_t1: pass_rtts * rtt_ms,
            wan_rtt_ms_per_token_mtp: rtts_tok * rtt_ms,
            rtt_speedup_vs_stock: (stock_rtts as f64) / pass_rtts,
        }
    };

    vec![
        mk("Ternary-Bonsai-2-2B", "Stock 24L Masked-Wire (48 RMSNorm + SwiGLU + Softmax/GDN)", 24, 48, 2 * stock_2b_rtts, 1.0, stock_2b_rtts),
        mk("Ternary-Bonsai-2-2B", "Algebraic3 24L 3PC RSS Trunk + blk.24 MTP (3 TaperNorm barriers)", 24, 3, alg_2b_trunk_ex, 3.5, stock_2b_rtts),
        mk("Ternary-Bonsai-2-2B", "Algebraic3 24L 3PC RSS Full + OutputNorm + FLIOP Verify + MTP", 24, 3, alg_2b_3pc_full_ex, 3.5, stock_2b_rtts),
        mk("Ternary-Bonsai-2-2B", "Algebraic3 24L 2-Seat (ideal online only, excludes synchronous preprocessing)", 24, 3, alg_2b_2seat_full_ex, 3.5, stock_2b_rtts),
        mk("Ternary-Bonsai-2.5-27B", "Algebraic3 64L 3PC RSS Full + 8 TaperNorm barriers + blk.64 MTP (K=8)", 64, 8, alg_27b_3pc_full_ex, 4.5, stock_27b_rtts),
    ]
}

/// Build an exact real-dimension (`d = 2048, ffn = 6144`, `hadamard_block = 512`, `nk = nv = 16`,
/// `gdn_hd = 128`, `attn_nh = 8, attn_nkv = 2, attn_hd = 256, rotary_dim = 64` from
/// [`BonsaiConfig::bonsai_2b`]) `Ternary-Bonsai-2-2B` layer stack for real-dimension Silent-PCG
/// `Algebraic3` MPC throughput and bandwidth measurement.
pub fn build_real_dim_bonsai_2b_algebraic3_layers(
    layer_indices: &[usize],
    vocab_slice: usize,
    chunk_size: usize,
    seed: u64,
) -> AlgebraicBonsaiModel {
    assert!(!layer_indices.is_empty());
    assert!(vocab_slice >= 64 && vocab_slice.is_multiple_of(64));
    let mut cfg = BonsaiConfig::bonsai_2b();
    cfg.vocab_size = vocab_slice;
    let hb = cfg.hadamard_block; // 512
    let d = cfg.hidden_size; // 2048
    let inter = cfg.intermediate_size; // 6144

    let mut prof = AlgebraicProfile::bonsai_2b_algebraic3();
    prof.gdn_mixer_mode = MixerMode::ChunkedPowerRetentionP2 { chunk_size };
    prof.chunk_size = chunk_size;
    prof.bpmax_shift_c = 1.5;
    prof.attn_mixer_mode = MixerMode::BpMaxP4 { shift_c: 1.5 };

    let mk_proj = |name: &str, rows: usize, cols: usize, salt: usize, scale: f32| -> AlgebraicPtq1Proj {
        let mut x = seed ^ ((salt as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut trits = vec![0i8; rows * cols];
        // Fast word-at-a-time deterministic ternary fill (`{-1, 0, +1}`) for 12M..37M weight matrices.
        for chunk in trits.chunks_mut(16) {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let mut w = x;
            for dst in chunk.iter_mut() {
                let r = (w & 7) as u8;
                *dst = if r == 0 { 1 } else if r == 1 { -1 } else { 0 };
                w = w.rotate_right(4) ^ 0x55AA_55AA_55AA_55AA;
            }
        }
        let scales = vec![scale; rows * (cols / cfg.group_size)];
        let signs: Vec<i8> = (0..cols).map(|i| if (i + salt) % 2 == 0 { 1 } else { -1 }).collect();
        AlgebraicPtq1Proj::from_trits_scales(name, rows, cols, trits, scales, signs, hb, true).unwrap()
    };

    let mut layers = Vec::with_capacity(layer_indices.len());
    for (out_idx, &orig_l) in layer_indices.iter().enumerate() {
        let is_attn = cfg.is_full_attention(orig_l);
        let (mixer_mode, mixer) = if is_attn {
            (
                prof.attn_mixer_mode,
                AlgebraicLayerMixer::Attn(AlgebraicAttnWeights {
                    q: mk_proj("q", cfg.attn_q_rows(), d, orig_l * 10 + 1, 0.0078125),
                    k: mk_proj("k", cfg.attn_kv_dim(), d, orig_l * 10 + 2, 0.0078125),
                    v: mk_proj("v", cfg.attn_kv_dim(), d, orig_l * 10 + 3, 0.0078125),
                    o: mk_proj("o", d, cfg.attn_o_dim(), orig_l * 10 + 4, 0.0078125),
                    q_norm: vec![0.85; cfg.head_dim],
                    k_norm: vec![0.85; cfg.head_dim],
                    bpmax_rd: vec![64.0; cfg.num_attention_heads],
                }),
            )
        } else {
            (
                prof.gdn_mixer_mode,
                AlgebraicLayerMixer::Gdn(AlgebraicGdnWeights {
                    qkv: mk_proj("qkv", cfg.qkv_dim(), d, orig_l * 10 + 1, 0.0078125),
                    gate: mk_proj("gate", cfg.val_dim(), d, orig_l * 10 + 2, 0.0078125),
                    ssm_out: mk_proj("out", d, cfg.val_dim(), orig_l * 10 + 3, 0.0078125),
                    ssm_conv1d: vec![0.0; cfg.qkv_dim() * cfg.linear_conv_kernel_dim],
                    ssm_a: vec![-0.25; cfg.linear_num_value_heads],
                    ssm_dt_bias: vec![0.75; cfg.linear_num_value_heads],
                    ssm_alpha: vec![0.0; cfg.linear_num_value_heads * d],
                    ssm_beta: vec![0.0; cfg.linear_num_value_heads * d],
                    ssm_norm: vec![0.9; cfg.linear_head_dim],
                }),
            )
        };
        layers.push(AlgebraicLayer {
            layer_idx: out_idx,
            attn_norm: vec![0.95; d],
            attn_norm_mode: prof.attn_norm_mode(orig_l),
            mixer_mode,
            mixer,
            post_attention_norm: vec![0.95; d],
            post_norm_mode: prof.post_norm_mode(orig_l),
            ffn_mode: FfnMode::BilinearGlu,
            ffn_gate: mk_proj("fg", inter, d, orig_l * 10 + 5, 0.0078125),
            ffn_up: mk_proj("fu", inter, d, orig_l * 10 + 6, 0.0078125),
            ffn_down: mk_proj("fd", d, inter, orig_l * 10 + 7, 0.0078125),
        });
    }
    cfg.num_layers = layers.len();
    prof.mtp_bpmax_rd = None;
    let n_attn = layers.iter().filter(|l| matches!(l.mixer, AlgebraicLayerMixer::Attn(_))).count();
    prof.bpmax_rd = vec![64.0; n_attn * cfg.num_attention_heads];

    let emb = mk_proj("emb", cfg.vocab_size, d, 777, 0.5);
    let lm = mk_proj("lm", cfg.vocab_size, d, 778, 0.015625);
    AlgebraicBonsaiModel {
        config: cfg,
        hadamard: crate::algebraic::AlgebraicHadamardMeta {
            block_size: hb,
            tied_output: false,
            ..Default::default()
        },
        algebraic: prof,
        token_embd: crate::algebraic::EmbeddingStorage::Ptq1(emb),
        token_embd_inverse_rotated: true,
        layers,
        output_norm: vec![1.0; d],
        lm_head: lm,
        mtp: None,
        raw_tokenizer_kvs: Vec::new(),
    }
}

/// Build a deterministic synthetic 24-layer `Ternary-Bonsai-2-2B` `Algebraic3` model (`18`
/// `ChunkedPowerRetentionP2(W)` + `6` `BpMaxP4` + `24` `BilinearGlu` + **exact 3 `TaperNorm`
/// barriers `[7, 15, 23]`** + `blk.24` MTP head).
pub fn build_synthetic_bonsai_2b_algebraic3_24l(
    hidden_size: usize,
    intermediate_size: usize,
    chunk_size: usize,
    seed: u64,
) -> AlgebraicBonsaiModel {
    assert!(hidden_size >= 128 && hidden_size % 128 == 0);
    assert!(intermediate_size >= 128 && intermediate_size % 128 == 0);
    let mut cfg = BonsaiConfig::bonsai_2b_with_mtp();
    cfg.hidden_size = hidden_size;
    cfg.intermediate_size = intermediate_size;
    cfg.vocab_size = 64;
    cfg.hadamard_block = 128;
    cfg.linear_num_key_heads = 8;
    cfg.linear_num_value_heads = 8;
    cfg.linear_head_dim = hidden_size / 8;
    cfg.num_attention_heads = 4;
    cfg.num_key_value_heads = 2;
    cfg.head_dim = hidden_size / 4;
    cfg.rotary_dim = (cfg.head_dim / 4).max(2) & !1;
    if let Some(ref mut mtp) = cfg.mtp {
        mtp.eh_in_dim = 2 * hidden_size;
        mtp.eh_out_dim = hidden_size;
        mtp.hadamard_block = 128;
    }

    let mut prof = AlgebraicProfile::bonsai_2b_algebraic3();
    prof.gdn_mixer_mode = MixerMode::ChunkedPowerRetentionP2 { chunk_size };
    prof.chunk_size = chunk_size;
    prof.bpmax_shift_c = 1.5;
    prof.attn_mixer_mode = MixerMode::BpMaxP4 { shift_c: 1.5 };
    prof.mtp_attn_mode = MixerMode::BpMaxP4 { shift_c: 1.5 };
    prof.bpmax_rd = vec![64.0; cfg.num_full_attention_layers() * cfg.num_attention_heads];
    prof.mtp_bpmax_rd = Some(vec![64.0; cfg.num_attention_heads]);

    let hb = cfg.hadamard_block;
    let mk_proj = |name: &str, rows: usize, cols: usize, salt: usize, scale: f32| -> AlgebraicPtq1Proj {
        let mut x = seed ^ ((salt as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut trits = Vec::with_capacity(rows * cols);
        for _ in 0..(rows * cols) {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let r = (x % 7) as i8;
            trits.push(if r == 0 { 1 } else if r == 1 { -1 } else { 0 });
        }
        let scales = vec![scale; rows * (cols / 128)];
        let signs: Vec<i8> = (0..cols).map(|i| if (i + salt) % 2 == 0 { 1 } else { -1 }).collect();
        AlgebraicPtq1Proj::from_trits_scales(name, rows, cols, trits, scales, signs, hb, true).unwrap()
    };

    let d = cfg.hidden_size;
    let inter = cfg.intermediate_size;
    let mut layers = Vec::with_capacity(cfg.num_layers);
    for l in 0..cfg.num_layers {
        let (mixer_mode, mixer) = if cfg.is_full_attention(l) {
            (
                prof.attn_mixer_mode,
                AlgebraicLayerMixer::Attn(AlgebraicAttnWeights {
                    q: mk_proj("q", cfg.attn_q_rows(), d, l * 10 + 1, 0.015625),
                    k: mk_proj("k", cfg.attn_kv_dim(), d, l * 10 + 2, 0.015625),
                    v: mk_proj("v", cfg.attn_kv_dim(), d, l * 10 + 3, 0.015625),
                    o: mk_proj("o", d, cfg.attn_o_dim(), l * 10 + 4, 0.015625),
                    q_norm: vec![0.85; cfg.head_dim],
                    k_norm: vec![0.85; cfg.head_dim],
                    bpmax_rd: vec![64.0; cfg.num_attention_heads],
                }),
            )
        } else {
            (
                prof.gdn_mixer_mode,
                AlgebraicLayerMixer::Gdn(AlgebraicGdnWeights {
                    qkv: mk_proj("qkv", cfg.qkv_dim(), d, l * 10 + 1, 0.015625),
                    gate: mk_proj("gate", cfg.val_dim(), d, l * 10 + 2, 0.015625),
                    ssm_out: mk_proj("out", d, cfg.val_dim(), l * 10 + 3, 0.015625),
                    ssm_conv1d: vec![0.0; cfg.qkv_dim() * cfg.linear_conv_kernel_dim],
                    ssm_a: vec![-0.25; cfg.linear_num_value_heads],
                    ssm_dt_bias: vec![0.75; cfg.linear_num_value_heads],
                    ssm_alpha: vec![0.0; cfg.linear_num_value_heads * d],
                    ssm_beta: vec![0.0; cfg.linear_num_value_heads * d],
                    ssm_norm: vec![0.9; cfg.linear_head_dim],
                }),
            )
        };
        layers.push(AlgebraicLayer {
            layer_idx: l,
            attn_norm: vec![0.95; d],
            attn_norm_mode: prof.attn_norm_mode(l),
            mixer_mode,
            mixer,
            post_attention_norm: vec![0.95; d],
            post_norm_mode: prof.post_norm_mode(l),
            ffn_mode: FfnMode::BilinearGlu,
            ffn_gate: mk_proj("fg", inter, d, l * 10 + 5, 0.015625),
            ffn_up: mk_proj("fu", inter, d, l * 10 + 6, 0.015625),
            ffn_down: mk_proj("fd", d, inter, l * 10 + 7, 0.015625),
        });
    }

    let mtp_cfg = cfg.mtp.clone().unwrap();
    let mtp_block = AlgebraicLayer {
        layer_idx: mtp_cfg.layer_index,
        attn_norm: vec![0.95; d],
        attn_norm_mode: NormMode::RmsNorm,
        mixer_mode: prof.mtp_attn_mode,
        mixer: AlgebraicLayerMixer::Attn(AlgebraicAttnWeights {
            q: mk_proj("mtp.q", cfg.attn_q_rows(), d, 901, 0.015625),
            k: mk_proj("mtp.k", cfg.attn_kv_dim(), d, 902, 0.015625),
            v: mk_proj("mtp.v", cfg.attn_kv_dim(), d, 903, 0.015625),
            o: mk_proj("mtp.o", d, cfg.attn_o_dim(), 904, 0.015625),
            q_norm: vec![0.85; cfg.head_dim],
            k_norm: vec![0.85; cfg.head_dim],
            bpmax_rd: vec![64.0; cfg.num_attention_heads],
        }),
        post_attention_norm: vec![0.95; d],
        post_norm_mode: NormMode::IdentityScale,
        ffn_mode: FfnMode::BilinearGlu,
        ffn_gate: mk_proj("mtp.fg", inter, d, 905, 0.015625),
        ffn_up: mk_proj("mtp.fu", inter, d, 906, 0.015625),
        ffn_down: mk_proj("mtp.fd", d, inter, 907, 0.015625),
    };
    let mtp = Some(AlgebraicMtpWeights {
        mtp_cfg,
        enorm: vec![0.95; d],
        hnorm: vec![0.95; d],
        eh_proj: mk_proj("mtp.eh", d, 2 * d, 900, 0.015625),
        block: mtp_block,
        shared_head_norm: vec![0.95; d],
    });

    let emb = mk_proj("emb", cfg.vocab_size, d, 777, 0.75);
    let lm = mk_proj("lm", cfg.vocab_size, d, 778, 0.03125);
    AlgebraicBonsaiModel {
        config: cfg,
        hadamard: crate::algebraic::AlgebraicHadamardMeta {
            block_size: hb,
            tied_output: false,
            ..Default::default()
        },
        algebraic: prof,
        token_embd: crate::algebraic::EmbeddingStorage::Ptq1(emb),
        token_embd_inverse_rotated: true,
        layers,
        output_norm: vec![1.0; d],
        lm_head: lm,
        mtp,
        raw_tokenizer_kvs: Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn max_abs_diff(a: &[f32], b: &[f32]) -> f32 {
        assert_eq!(a.len(), b.len());
        a.iter()
            .zip(b)
            .map(|(&x, &y)| {
                assert!(x.is_finite() && y.is_finite(), "non-finite float in max_abs_diff: {x} vs {y}");
                (x - y).abs()
            })
            .fold(0.0f32, f32::max)
    }

    #[test]
    fn bonsai_2b_algebraic3_24l_3pc_rss_and_2seat_parity_round_budget_and_mtp() {
        let model = Arc::new(build_synthetic_bonsai_2b_algebraic3_24l(128, 256, 32, 0xB05A_12B3));
        let audit = model.operator_audit();
        assert_eq!(model.layers.len(), 24, "must execute full 24 layers of Ternary-Bonsai-2-2B");
        assert_eq!(audit.power_retention_layers, 18);
        assert_eq!(audit.bpmax_layers, 6);
        assert_eq!(audit.bilinear_ffns, 24);
        assert_eq!(audit.active_rmsnorms, 4, "3 TaperNorm barriers [7,15,23] + 1 output_norm");
        assert_eq!(audit.folded_identity_norms, 45);
        assert!(audit.has_mtp, "must include blk.24 MTP draft head");

        let compiled = Arc::new(CompiledAlgebraicModel::compile(Arc::clone(&model)).unwrap());
        let token_ids = [7u32];

        let mut clear_st = model.new_state();
        let clear_out = model.forward_tokens(&mut clear_st, &token_ids).unwrap();

        // 1. `(2, 3)` Malicious 3PC RSS + `FlIopBatchAccumulator` (3 isolated threads over Unix sockets!).
        let out_3pc = run_algebraic3_3pc_rss(Arc::clone(&compiled), &token_ids, true, AlgebraicTamper::None)
            .expect("honest 24L 3PC RSS Algebraic3 pass must succeed");
        let h_diff_3pc = max_abs_diff(&clear_out.hidden, &out_3pc.hidden);
        let l_diff_3pc = max_abs_diff(&clear_out.logits, &out_3pc.logits);
        assert!(h_diff_3pc < 5e-2, "3PC 24L hidden parity diff={h_diff_3pc:.4e}");
        assert!(l_diff_3pc < 5e-2, "3PC 24L logits parity diff={l_diff_3pc:.4e}");
        assert_eq!(out_3pc.metrics.public_proj_wire_bytes, 0);
        assert_eq!(out_3pc.metrics.fss_trunk_invocations, 3);
        assert!(
            out_3pc.metrics.trunk_wan_rtts <= 42.0 && out_3pc.metrics.inference_wan_rtts <= 42.0,
            "3PC 24L WAN RTTs must be <= 42 (got trunk={}, inf={})",
            out_3pc.metrics.trunk_wan_rtts,
            out_3pc.metrics.inference_wan_rtts
        );
        assert!(out_3pc.metrics.amortized_wan_rtts_per_token(3.5) <= 14.0);
        assert!(out_3pc.metrics.soundness_error_log2 < -121.0);
        assert!(!out_3pc.evaluators_opened_cleartext_output, "3PC must keep outputs secret-shared");
        assert_eq!(out_3pc.hidden_shares.len(), 3);
        assert_eq!(out_3pc.logits_shares.len(), 3);

        // 2. `(2, 2)` Strictly Isolated 2-Thread Dishonest-Majority Operatorless MPC
        //    (UnixStream + RLWE Base OT + KOS15 + Honest Online Beaver + Full Ext2 Burn-Sacrifice!).
        let out_2pc = run_algebraic3_2seat_mpc(Arc::clone(&compiled), &token_ids, true, AlgebraicTamper::None)
            .expect("honest 24L isolated 2-seat Algebraic3 pass must succeed");
        let h_diff_2pc = max_abs_diff(&clear_out.hidden, &out_2pc.hidden);
        let l_diff_2pc = max_abs_diff(&clear_out.logits, &out_2pc.logits);
        assert!(h_diff_2pc < 1e-1, "2-Seat 24L hidden parity diff={h_diff_2pc:.4e}");
        assert!(l_diff_2pc < 1e-1, "2-Seat 24L logits parity diff={l_diff_2pc:.4e}");
        assert_eq!(out_2pc.metrics.public_proj_wire_bytes, 0);
        assert_eq!(out_2pc.metrics.fss_trunk_invocations, 3);
        // Honest online RTT reporting: every data-dependent 2-seat Beaver multiplication and
        // FSS rotated-table exchange is counted in `Traffic::Online` (84.0 FD WAN RTTs vs 455.0 stock)!
        assert!(
            out_2pc.metrics.total_wan_rtts > 42.0 && out_2pc.metrics.total_wan_rtts <= 90.0,
            "2-Seat 24L honest total WAN RTTs must count all data-dependent Beaver/OT exchanges (got {})",
            out_2pc.metrics.total_wan_rtts
        );
        assert!(out_2pc.metrics.sacrificed_companion_triples > 0, "must burn Ext2 companion triples on audit");
        assert!(out_2pc.metrics.soundness_error_log2 < -121.0);
        assert!(!out_2pc.evaluators_opened_cleartext_output, "2-Seat must keep outputs secret-shared");
        assert_eq!(out_2pc.hidden_shares.len(), 2);
        assert_eq!(out_2pc.logits_shares.len(), 2);

        // 3. `blk.24` 1-layer MTP speculative draft head in `(2, 3)` 3PC RSS!
        let mtp_3pc = run_algebraic3_mtp_3pc_rss(Arc::clone(&compiled), 11, &out_3pc.hidden, 0)
            .expect("blk.24 MTP 3PC draft step must succeed");
        assert_eq!(mtp_3pc.metrics.public_proj_wire_bytes, 0);
        assert_eq!(mtp_3pc.logits.len(), model.config.vocab_size);
        assert!(mtp_3pc.metrics.soundness_error_log2 < -121.0);
        assert!(!mtp_3pc.evaluators_opened_cleartext_output);

        println!(
            "24L Ternary-Bonsai-2-2B Algebraic3:\n  3PC RSS: trunk_ex={} ({:.1} RTTs), inf_ex={} ({:.1} RTTs), verify_ex={}, online={} B, FLIOP_quads={}, soundness=2^{:.2}, max_diff={:.3e}, {:.1} ms\n  2-Seat : trunk_ex={} ({:.1} RTTs), inf_ex={} ({:.1} RTTs), total_rtts={:.1}, online={} B, sacrificed_triples={}, soundness=2^{:.2}, max_diff={:.3e}, {:.1} ms",
            out_3pc.metrics.trunk_online_exchanges,
            out_3pc.metrics.trunk_wan_rtts,
            out_3pc.metrics.trunk_online_exchanges + out_3pc.metrics.output_norm_online_exchanges,
            out_3pc.metrics.inference_wan_rtts,
            out_3pc.metrics.verify_online_exchanges,
            out_3pc.metrics.online_wire_bytes,
            out_3pc.metrics.fliop_quadratic_checks,
            out_3pc.metrics.soundness_error_log2,
            l_diff_3pc,
            out_3pc.metrics.elapsed_ms,
            out_2pc.metrics.trunk_online_exchanges,
            out_2pc.metrics.trunk_wan_rtts,
            out_2pc.metrics.trunk_online_exchanges + out_2pc.metrics.output_norm_online_exchanges,
            out_2pc.metrics.inference_wan_rtts,
            out_2pc.metrics.total_wan_rtts,
            out_2pc.metrics.online_wire_bytes,
            out_2pc.metrics.sacrificed_companion_triples,
            out_2pc.metrics.soundness_error_log2,
            l_diff_2pc,
            out_2pc.metrics.elapsed_ms,
        );
    }

    #[test]
    fn malicious_share_and_triple_corruption_triggers_fliop_and_mac_abort_before_output_opening() {
        let mut model = build_synthetic_bonsai_2b_algebraic3_24l(128, 256, 32, 0xFACE_CAFE);
        // Keep 1 GDN PowerRetention layer (layer 0) + 1 BpMaxP4 + TaperNorm anchor barrier layer (layer 7)
        // so all 12 active 3PC & 2-Seat tamper vectors execute in ~15s in CI!
        let l0 = model.layers[0].clone();
        let mut l7 = model.layers[7].clone();
        l7.layer_idx = 1;
        model.layers = vec![l0, l7];
        model.config.num_layers = 2;
        model.algebraic.bpmax_rd = vec![64.0; model.config.num_attention_heads];
        let compiled = Arc::new(CompiledAlgebraicModel::compile(Arc::new(model)).unwrap());

        let err_dealer = run_algebraic3_3pc_rss_with_fixed_seed_for_testing(Arc::clone(&compiled), &[3], true, AlgebraicTamper::CorruptDealerTriple, [0x3C; 32]);
        assert!(
            matches!(err_dealer, Err(MpcError::IdentifiableAbort { culprit: 0, .. })),
            "corrupt 3PC dealer triple MUST trigger IdentifiableAbort(0), got {err_dealer:?}"
        );

        let err_offdiag_rqq = run_algebraic3_3pc_rss_with_fixed_seed_for_testing(
            Arc::clone(&compiled),
            &[3],
            true,
            AlgebraicTamper::CorruptOffDiagRqq,
            [0x3C; 32],
        );
        assert!(
            matches!(err_offdiag_rqq, Err(MpcError::IdentifiableAbort { culprit: 0, .. })),
            "corrupt off-diagonal r_qq MUST trigger IdentifiableAbort(0), got {err_offdiag_rqq:?}"
        );

        let err_md2vz = run_algebraic3_3pc_rss_with_fixed_seed_for_testing(
            Arc::clone(&compiled),
            &[3],
            true,
            AlgebraicTamper::CorruptPowerRetMd2vz,
            [0x3C; 32],
        );
        assert!(
            matches!(err_md2vz, Err(MpcError::IdentifiableAbort { culprit: 0, .. })),
            "corrupt degree-4 PowerRetention m_d2vz MUST trigger IdentifiableAbort(0), got {err_md2vz:?}"
        );

        let err_trunc = run_algebraic3_3pc_rss_with_fixed_seed_for_testing(
            Arc::clone(&compiled),
            &[3],
            true,
            AlgebraicTamper::CorruptTruncationShift,
            [0x3C; 32],
        );
        assert!(
            matches!(err_trunc, Err(MpcError::IdentifiableAbort { culprit: 0, .. })),
            "corrupt truncation quotient r_hi MUST trigger IdentifiableAbort(0), got {err_trunc:?}"
        );

        let err_eval = run_algebraic3_3pc_rss_with_fixed_seed_for_testing(Arc::clone(&compiled), &[3], true, AlgebraicTamper::CorruptEvalShare, [0x3C; 32]);
        assert!(
            matches!(err_eval, Err(MpcError::MacCheckFailed { .. }) | Err(MpcError::IdentifiableAbort { .. })),
            "corrupt 3PC eval share MUST trigger MacCheckFailed, got {err_eval:?}"
        );

        let err_poly = run_algebraic3_3pc_rss_with_fixed_seed_for_testing(Arc::clone(&compiled), &[3], true, AlgebraicTamper::CorruptFliopPoly, [0x3C; 32]);
        assert!(
            matches!(err_poly, Err(MpcError::IdentifiableAbort { culprit: 0, .. })),
            "corrupt 3PC FLIOP poly MUST trigger IdentifiableAbort(0), got {err_poly:?}"
        );

        let err_bar = run_algebraic3_3pc_rss_with_fixed_seed_for_testing(Arc::clone(&compiled), &[3], true, AlgebraicTamper::CorruptBarrierOutput, [0x3C; 32]);
        assert!(
            matches!(err_bar, Err(MpcError::MacCheckFailed { .. }) | Err(MpcError::IdentifiableAbort { .. })),
            "corrupt 3PC barrier output MUST abort before opening, got {err_bar:?}"
        );

        // Isolated 2-Seat active security tamper matrix:
        let err_2pc_triple = run_algebraic3_2seat_mpc_with_fixed_seed_for_testing(Arc::clone(&compiled), &[3], true, AlgebraicTamper::CorruptDealerTriple, [0x2C; 32]);
        assert!(
            matches!(err_2pc_triple, Err(Algebraic2SeatError::SacrificeFailed { accused_peer: 1, .. })),
            "corrupt 2-seat triple MUST trigger SacrificeFailed(accused_peer=1), got {err_2pc_triple:?}"
        );

        let err_2pc_share = run_algebraic3_2seat_mpc_with_fixed_seed_for_testing(Arc::clone(&compiled), &[3], true, AlgebraicTamper::CorruptEvalShare, [0x2C; 32]);
        assert!(
            matches!(err_2pc_share, Err(Algebraic2SeatError::MacCheckFailed { .. })),
            "corrupt 2-seat share MUST trigger MacCheckFailed before opening, got {err_2pc_share:?}"
        );

        let err_2pc_bar = run_algebraic3_2seat_mpc_with_fixed_seed_for_testing(Arc::clone(&compiled), &[3], true, AlgebraicTamper::CorruptBarrierOutput, [0x2C; 32]);
        assert!(
            matches!(err_2pc_bar, Err(Algebraic2SeatError::MacCheckFailed { .. })),
            "corrupt 2-seat barrier output MUST trigger MacCheckFailed, got {err_2pc_bar:?}"
        );

        let err_2pc_kos = run_algebraic3_2seat_mpc_with_fixed_seed_for_testing(Arc::clone(&compiled), &[3], true, AlgebraicTamper::CorruptOtExtension, [0x2C; 32]);
        assert!(
            matches!(err_2pc_kos, Err(Algebraic2SeatError::KosCheckFailed { .. })),
            "corrupt KOS15 OT extension MUST trigger KosCheckFailed before online phase, got {err_2pc_kos:?}"
        );

        let err_2pc_dig = run_algebraic3_2seat_mpc_with_fixed_seed_for_testing(Arc::clone(&compiled), &[3], true, AlgebraicTamper::CorruptFliopPoly, [0x2C; 32]);
        assert!(
            matches!(err_2pc_dig, Err(Algebraic2SeatError::MacCheckFailed { .. })),
            "corrupt 2-seat verify digest MUST trigger MacCheckFailed, got {err_2pc_dig:?}"
        );
    }

    #[test]
    fn dual_retention_matches_squared_dot_before_truncation() {
        // Width 4 from the rollover fixture below, plus the actual 2B head width.
        // In the first pair the former rounded √2 on both sides gave −4417.
        for hd in [4usize, 128] {
            let shift = 4 * ALG_FRAC + hd.trailing_zeros();
            let (unit, one, two) = retention_scales(((1usize << hd.trailing_zeros()) as f64) / hd as f64);
            assert_eq!(retention_scales(1.0), (unit, one, two));
            // For |Q24 projection| <= 1, the larger query coefficient fits
            // the existing two-seat truncation bound even before division by hd.
            let (bias, _) = trunc_bits_for_shift(shift);
            assert!((2 * unit) << (4 * ALG_FRAC) < (1i128 << (bias - 1)));
            for orthogonal in [true, false] {
                let q: Vec<i128> = (0..hd).map(|i| if orthogonal { i128::from(i < 2) } else { i as i128 % 11 - 5 }).collect();
                let k: Vec<i128> = (0..hd).map(|i| if orthogonal { [1, -1, 0][i.min(2)] } else { i as i128 % 7 - 2 }).collect();
                let dot: i128 = q.iter().zip(&k).map(|(a, b)| a * b).sum();
                let mut read = zm_of_i128(0);
                for i in 0..hd {
                    for j in i..hd {
                        let key = zm_mul(zm_of_i128(k[i] * k[j]), one);
                        let query = zm_mul(zm_of_i128(q[i] * q[j]), if i == j { one } else { two });
                        read = zm_add(read, zm_mul(key, query));
                    }
                }
                assert_eq!(read, zm_of_i128(dot * dot * unit * unit));
            }
        }
    }

    #[test]
    fn multi_token_chunk_rollover_and_wan_latency_projections() {
        let mut model = build_synthetic_bonsai_2b_algebraic3_24l(128, 256, 2, 0xC0DE_2026);
        model.layers.truncate(2);
        model.config.num_layers = 2;
        // Use 32 heads x hd=4 (`32 * 4 = 128`, `d2 = 10`) so full 2-seat W=2 chunk rollover runs in ~5s.
        model.config.linear_num_key_heads = 32;
        model.config.linear_num_value_heads = 32;
        model.config.linear_head_dim = 4;
        for l in &mut model.layers {
            if let AlgebraicLayerMixer::Gdn(ref mut gw) = l.mixer {
                gw.ssm_a = vec![-0.25; 32];
                gw.ssm_dt_bias = vec![0.75; 32];
                gw.ssm_norm = vec![0.9; 4];
            }
        }
        model.layers[1].post_norm_mode = NormMode::RmsNorm;
        let model = Arc::new(model);
        let compiled = Arc::new(CompiledAlgebraicModel::compile(Arc::clone(&model)).unwrap());

        let toks = [2u32, 9, 17];
        let mut clear_st = model.new_state();
        let clear_out = model.forward_tokens(&mut clear_st, &toks).unwrap();
        let v = model.config.vocab_size;
        let clear_last = &clear_out.logits[2 * v..3 * v];

        let out_3pc = run_algebraic3_3pc_rss(Arc::clone(&compiled), &toks, true, AlgebraicTamper::None).unwrap();
        let out_2pc = run_algebraic3_2seat_mpc(Arc::clone(&compiled), &toks, true, AlgebraicTamper::None).unwrap();
        assert_eq!(out_3pc.metrics.steps, 3);
        assert_eq!(out_2pc.metrics.steps, 3);
        assert!(out_3pc.metrics.serial_link_exchanges.is_none());
        let m = &out_2pc.metrics;
        assert!(m.serial_link_delay_ms(1.0).unwrap() > m.total_wan_rtts * 2.0);
        assert_eq!(m.total_wan_rtts * 2.0,
            (m.trunk_online_exchanges + m.output_norm_online_exchanges + m.verify_online_exchanges) as f64);
        let d3 = max_abs_diff(clear_last, &out_3pc.logits);
        let d2 = max_abs_diff(clear_last, &out_2pc.logits);
        assert!(d3 < 5e-2, "3PC multi-token rollover parity diff={d3:.4e}");
        assert!(d2 < 1e-1, "2PC multi-token rollover parity diff={d2:.4e}");

        let rows = wan_round_projections(20.0);
        assert_eq!(rows.len(), 5);
        assert!(rows[1].pass_wan_rtts <= 42.0 && rows[1].rtts_per_token_mtp <= 14.0);
        assert!(rows[2].pass_wan_rtts <= 42.0 && rows[2].rtts_per_token_mtp <= 14.0);
        assert!(rows[3].pass_wan_rtts > 42.0 && rows[3].pass_wan_rtts <= 90.0);
        assert!(rows[1].rtt_speedup_vs_stock > 10.5);
        assert!(rows[2].rtt_speedup_vs_stock > 10.5);
        assert!(rows[4].rtt_speedup_vs_stock > 10.5);
    }

    #[test]
    fn multi_token_seq33_vectorized_chunk_flush_18_exchanges() {
        // Explicit `seq = 33 > W = 32` test across full 24 layers (`18` GDN layers x `16` heads):
        // step 31 (`32nd` token) triggers `W = 32` chunk rollover in ALL 18 GDN layers, and step 32
        // (`33rd` token) exercises the post-flush collapsed `y_state` path (`w_sq` + `w_sqq` FLIOP audit)!
        let mut model = build_synthetic_bonsai_2b_algebraic3_24l(128, 256, 32, 0x3332_2026);
        model.config.linear_num_key_heads = 16;
        model.config.linear_num_value_heads = 16;
        model.config.linear_head_dim = 8;
        for l in &mut model.layers {
            if let AlgebraicLayerMixer::Gdn(ref mut gw) = l.mixer {
                gw.ssm_a = vec![-0.25; 16];
                gw.ssm_dt_bias = vec![0.75; 16];
                gw.ssm_norm = vec![0.9; 8];
            }
        }
        let model = Arc::new(model);
        let compiled = Arc::new(CompiledAlgebraicModel::compile(Arc::clone(&model)).unwrap());

        let toks_32: Vec<u32> = (0..32).map(|i| (i % 64) as u32).collect();
        let toks_33: Vec<u32> = (0..33).map(|i| (i % 64) as u32).collect();

        let mut clear_st = model.new_state();
        let clear_out = model.forward_tokens(&mut clear_st, &toks_33).unwrap();
        let v = model.config.vocab_size;
        let clear_last = &clear_out.logits[32 * v..33 * v];

        // The session consumes 32 steady steps plus one flush:
        // 32 * 77 + 18 exchanges (1 vectorized exchange
        // per GDN layer = +18 exchanges, NOT `77 + 18 * 16 = 365` sequential exchanges!).
        let out_flush_step =
            run_algebraic3_3pc_rss_with_fixed_seed_for_testing(Arc::clone(&compiled), &toks_32, true, AlgebraicTamper::None, [0x71; 32])
                .expect("32-token W=32 vectorized chunk-flush pass must succeed");
        assert_eq!(
            out_flush_step.metrics.trunk_online_exchanges,
            32 * 77 + 18,
            "W=32 chunk flush across 18 GDN layers x 16 heads must take +18 vectorized exchanges (got {})",
            out_flush_step.metrics.trunk_online_exchanges
        );

        // On `toks_33` (`seq = 33 > 32`), step 32 runs post-flush `y_state` evaluation at steady `77` trunk exchanges!
        let out_33 =
            run_algebraic3_3pc_rss_with_fixed_seed_for_testing(Arc::clone(&compiled), &toks_33, true, AlgebraicTamper::None, [0x72; 32])
                .expect("33-token post-flush Algebraic3 pass must succeed");
        assert_eq!(out_33.metrics.trunk_online_exchanges, out_flush_step.metrics.trunk_online_exchanges + 77);
        assert_eq!(out_33.metrics.steps, 33);
        let diff_33 = max_abs_diff(clear_last, &out_33.logits);
        assert!(diff_33 < 7.5e-2, "seq=33 post-flush 24L 3PC logits parity diff={diff_33:.4e}");
        assert!(!out_33.evaluators_opened_cleartext_output);
    }

    #[test]
    fn real_d2048_ffn6144_bonsai_2b_gdn_and_attn_silent_pcg_measurement() {
        // Real `Ternary-Bonsai-2-2B` layer dimensions from `BonsaiConfig::bonsai_2b()` (`config.rs:199-219`):
        // `d = 2048, ffn = 6144, hadamard_block = 512, nk = nv = 16, gdn_hd = 128 (d2 = 8256),
        //  attn_nh = 8, attn_nkv = 2, attn_hd = 256, rotary_dim = 64`.
        // Layer 0 = real GDN `ChunkedPowerRetentionP2(32)` + `BilinearGlu(6144)`;
        // Layer 7 = real Attention `BpMaxP4` + `BilinearGlu(6144)` + `TaperNorm` barrier!
        let model = Arc::new(build_real_dim_bonsai_2b_algebraic3_layers(&[0, 7], 256, 32, 0x2048_6144));
        assert_eq!(model.config.hidden_size, 2048);
        assert_eq!(model.config.intermediate_size, 6144);
        assert_eq!(model.config.hadamard_block, 512);
        assert_eq!(model.config.linear_num_key_heads, 16);
        assert_eq!(model.config.linear_num_value_heads, 16);
        assert_eq!(model.config.linear_head_dim, 128);
        assert_eq!(model.config.num_attention_heads, 8);
        assert_eq!(model.config.num_key_value_heads, 2);
        assert_eq!(model.config.head_dim, 256);

        let compiled = Arc::new(CompiledAlgebraicModel::compile(Arc::clone(&model)).unwrap());
        let mut clear_st = model.new_state();
        let clear_out = model.forward_tokens(&mut clear_st, &[5u32]).unwrap();

        let out = run_algebraic3_3pc_rss_with_fixed_seed_for_testing(
            Arc::clone(&compiled),
            &[5u32],
            true,
            AlgebraicTamper::None,
            [0x5A; 32],
        )
        .expect("real d=2048 ffn=6144 Bonsai-2B Silent-PCG 3PC pass must succeed");

        let h_diff = max_abs_diff(&clear_out.hidden, &out.hidden);
        let l_diff = max_abs_diff(&clear_out.logits, &out.logits);
        assert!(h_diff < 5e-2, "real d=2048 hidden diff={h_diff:.4e}");
        assert!(l_diff < 5e-2, "real d=2048 logits diff={l_diff:.4e}");
        assert!(!out.evaluators_opened_cleartext_output);

        // Extrapolate 24-layer (`18 GDN + 6 Attn + 3 TaperNorm`) prep/offline bytes from measured 2-layer
        // (`1 GDN + 1 Attn + 1 TaperNorm + 1 OutputNorm`) run (`12x` upper bound):
        // Naive uncompressed dealer streaming was ~44 GB/token (`1.62 GB` per GDN layer alone!).
        let est_24l_prep_bytes = out.metrics.offline_wire_bytes * 12;
        assert!(
            est_24l_prep_bytes < 400 * 1024 * 1024,
            "Silent-PCG + collapsed y_state 24L prep traffic must be < 400 MiB (>> 100x below 44 GB!), got {} B",
            est_24l_prep_bytes
        );

        println!(
            "REAL d=2048 ffn=6144 Ternary-Bonsai-2-2B (1 GDN + 1 Attn + TaperNorm + OutputNorm):\n  elapsed_ms={:.2}, trunk_ex={}, out_ex={}, verify_ex={}, total_rtts={:.1}\n  online_wire_bytes={} ({:.2} KiB), offline_prep_bytes={} ({:.2} MiB; 24L <= {:.2} MiB vs 44,000 MiB naive)\n  fliop_quads={}, soundness=2^{:.2}, hidden_diff={:.3e}, logits_diff={:.3e}",
            out.metrics.elapsed_ms,
            out.metrics.trunk_online_exchanges,
            out.metrics.output_norm_online_exchanges,
            out.metrics.verify_online_exchanges,
            out.metrics.total_wan_rtts,
            out.metrics.online_wire_bytes,
            out.metrics.online_wire_bytes as f64 / 1024.0,
            out.metrics.offline_wire_bytes,
            out.metrics.offline_wire_bytes as f64 / (1024.0 * 1024.0),
            est_24l_prep_bytes as f64 / (1024.0 * 1024.0),
            out.metrics.fliop_quadratic_checks,
            out.metrics.soundness_error_log2,
            h_diff,
            l_diff,
        );
    }
}


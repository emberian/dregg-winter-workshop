// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc `#![no_std]` canonical wire schemas, schedule math, and cross-program account
//! layout constants for the unified `Ring71 + OuterLab` (`ZCLB`), Batched `PTQ1_0` Sumcheck
//! (`BPS2`), and Sealed `Dark FBA` (`FBA1`) Solana SBF programs.
//!
//! Shared as the single source of truth between `dreggference-batch-sumcheck`,
//! `dreggference-program`, `dreggference-darkfba`, `dreggference-sdk`, and `dreggference-node`.

use crate::fp::{HALF_P, P, Q5};
use crate::keccak::TurboShake256;
use crate::ring71::{
    exact_decomp_params, sis_rank_ring71, Ring71Coeff, Ring71CoeffSbfExt as _, CHAL71_OP2_CEIL,
    DEG71, RING71_RAW_BYTES, RING71_WIRE_BYTES,
};

// ---------------------------------------------------------------------------------------------
// Zero-Copy `Ring71 + OuterLab` (`ZCLB`) Constants & Account Layout Offsets

pub const JL_ROWS: usize = 256;
pub const JL_COPIES: usize = 3;
pub const JL_BLOCK_COEFFS: usize = 136;
pub const JL_QUADS: usize = JL_ROWS / 4;
pub const WIDE_MAX_BITS: u32 = 64;

pub const MAX_ROUNDS: usize = 8;
pub const PLAN_TRANSCRIPT_MAX_BYTES: usize = 32 + MAX_ROUNDS * 54;
pub const MAX_ARITY: usize = 16;
pub const MAX_RANK: usize = 16;
pub const MAX_SUMCHECK_VARS: usize = 28;

pub const OLAB_STMT_MAGIC: [u8; 4] = *b"OLAB";
pub const WOPEN_STMT_MAGIC: [u8; 4] = *b"WOPN";
pub const ZCLB_STATE_MAGIC: [u8; 4] = *b"ZCLB";

pub const MODE_STANDALONE_OLAB: u8 = 0;
pub const MODE_STATIC_WEIGHT_OPENING: u8 = 1;

pub const PHASE_INIT_LANE: u8 = 0;
pub const PHASE_INIT_LANE_FROM_EQ: u8 = 1;
pub const PHASE_INIT_AND_JL: u8 = 2;
pub const PHASE_JL_BETA: u8 = 3;
pub const PHASE_JL_COMBINE: u8 = 4;
pub const PHASE_ROUND_FOLD_INIT: u8 = 5;
pub const PHASE_ROUND_FOLD_COLS: u8 = 6;
pub const PHASE_FINAL_INIT: u8 = 7;
pub const PHASE_FINAL_UNPACK: u8 = 8;
pub const PHASE_FINAL_COLS: u8 = 9;
pub const PHASE_VERIFIED: u8 = 10;

pub const OFF_MAGIC: usize = 0;
pub const OFF_MODE: usize = 4;
pub const OFF_PHASE: usize = 5;
pub const OFF_ROUND: usize = 6;
pub const OFF_VERIFIED: usize = 7;
pub const OFF_N_ROUNDS: usize = 8;
pub const OFF_V_W: usize = 9;
pub const OFF_UNPACK_MODE: usize = 10;
pub const OFF_JL_COPY_IDX: usize = 11;
pub const OFF_JL_NEXT_QUAD: usize = 12;
pub const OFF_JL_PENDING_LEN: usize = 13;
pub const OFF_UNPACK_WIDTH: usize = 14;
pub const OFF_FOLD_INIT_STAGE: usize = 15;
pub const OFF_AUTHORITY: usize = 16;
pub const OFF_PROOF_DIGEST: usize = 48;
pub const OFF_STMT_DIGEST: usize = 80;
pub const OFF_CRS_SEED: usize = 112;
pub const OFF_LANE_SEED: usize = 144;
pub const OFF_N0: usize = 176;
pub const OFF_MAX_LANE_RINGS: usize = 180;
pub const OFF_MAX_NEXT_RINGS: usize = 184;
pub const OFF_LANE_LEN: usize = 188;
pub const OFF_LANE_NEXT_LEN: usize = 192;
pub const OFF_RAW_PROOF_OFF: usize = 196;
pub const OFF_FINAL_OFF: usize = 200;
pub const OFF_PROOF_LEN: usize = 204;
pub const OFF_STEP_COUNT: usize = 208;
pub const OFF_NEXT_RING: usize = 212;
pub const OFF_JL_NEXT_BLK: usize = 216;
pub const OFF_JL_RING_IDX: usize = 220;
pub const OFF_NEXT_COL: usize = 224;
pub const OFF_LANE_OFFSET: usize = 228;
pub const OFF_LANE_NEXT_OFFSET: usize = 232;
pub const OFF_NEG_CA_OFFSET: usize = 236;
pub const OFF_NEG_HC_OFFSET: usize = 240;
pub const OFF_MAX_NEG_CA: usize = 244;
pub const OFF_MAX_NEG_HC: usize = 248;
pub const OFF_UNPACK_ELEM: usize = 252;
pub const OFF_IN_BOUND_SQ: usize = 256;
pub const OFF_UNPACK_NORM_SQ: usize = 272;
pub const OFF_UNPACK_BIT_ACC: usize = 288;
pub const OFF_UNPACK_MAX_ABS: usize = 304;
pub const OFF_UNPACK_MAX_U: usize = 312;
pub const OFF_UNPACK_BYTE_POS: usize = 320;
pub const OFF_UNPACK_BIT_N: usize = 324;
pub const OFF_JL_SEED: usize = 328;
pub const OFF_TRANSCRIPT: usize = 360; // 344 B (338 used)
pub const OFF_TRANSCRIPT_VERSION: usize = 703;
pub const OFF_LANE_RNG: usize = 704; // 184 B (177 used)
pub const OFF_RHS: usize = 888; // 560 B
pub const OFF_RHS_NEXT: usize = 1448; // 560 B
pub const OFF_RHS_F: usize = 2008; // 560 B
pub const OFF_ROUNDS: usize = 2568; // 8 * 104 = 832 B
pub const OFF_ROUND_OFFSETS: usize = 3400; // 8 * 24 = 192 B
pub const OFF_JL_GAMMAS: usize = 3592; // 3 * 3 * 8 = 72 B
pub const OFF_OPEN_GAMMAS: usize = 3664; // 5 * 3 * 8 = 120 B
pub const OFF_W_EVAL: usize = 3784; // 40 B
pub const OFF_R_PT: usize = 3824; // 28 * 40 = 1120 B
pub const OFF_UNPACK_GR_QSUM: usize = 4944; // 62 * 8 = 496 B
pub const OFF_JL_P_VALS: usize = 5440; // 256 * 8 = 2048 B
pub const OFF_JL_BETAS: usize = 7488; // 3 * 256 * 8 = 6144 B
pub const OFF_JL_BLK_WS: usize = 13632; // 136 * 3 * 8 = 3264 B
pub const OFF_JL_PENDING: usize = 16896; // 70 * 3 * 8 = 1680 B
pub const OFF_EQ_LO_CACHE: usize = 18576; // 256 * 40 = 10240 B
pub const OFF_CS: usize = 28816; // 16 * 560 = 8960 B
pub const OFF_ALPHA_A_NTT: usize = 37776; // 16 * 1152 = 18432 B
pub const OFF_ALPHA_BT_NTT: usize = 56208; // 16 * 1152 = 18432 B
pub const OFF_ALPHA_BH_NTT: usize = 74640; // 16 * 1152 = 18432 B
pub const OFF_A_RNGS: usize = 93072; // 16 * 184 = 2944 B
pub const OFF_BT_RNGS: usize = 96016; // 16 * 184 = 2944 B
pub const OFF_BH_RNGS: usize = 98960; // 16 * 184 = 2944 B
pub const OFF_LANE_ACC: usize = 101904; // 1152 B
pub const OFF_A_ACC: usize = 103056; // 16 * 1152 = 18432 B
pub const FIXED_HEADER_LEN: usize = 121488;

// ---------------------------------------------------------------------------------------------
// Batched `PTQ1_0` Sumcheck (`BPS2`) Constants & Account Layout Offsets

pub const BPSC_STATE_MAGIC: [u8; 4] = *b"BPS2";
pub const SCPF_PROOF_MAGIC: [u8; 4] = *b"SCPF";

pub const MAX_TAU_P: usize = 8;
pub const MAX_TAU_M: usize = 16;
pub const MAX_TAU_N: usize = 16;

pub const SC_OFF_MAGIC: usize = 0; // 4 B
pub const SC_OFF_VERIFIED: usize = 4; // 1 B
pub const SC_OFF_IO_VERIFIED: usize = 5; // 1 B
pub const SC_OFF_V_P: usize = 6; // 1 B
pub const SC_OFF_V_M: usize = 7; // 1 B
pub const SC_OFF_V_K: usize = 8; // 1 B
pub const SC_OFF_V_N: usize = 9; // 1 B
pub const SC_OFF_RANGE_VERSION: usize = 10; // 1 B
pub const SC_OFF_NUM_USERS: usize = 12; // 4 B
pub const SC_OFF_Q_MOD: usize = 16; // 8 B
pub const SC_OFF_AUTHORITY: usize = 24; // 32 B
pub const SC_OFF_WEIGHT_ROOT: usize = 56; // 32 B
pub const SC_OFF_BATCH_B_ROOT: usize = 88; // 32 B
pub const SC_OFF_BATCH_Y_ROOT: usize = 120; // 32 B
pub const SC_OFF_BATCH_Z_ROOT: usize = 152; // 32 B
pub const SC_OFF_Y_EVAL: usize = 184; // 40 B
pub const SC_OFF_Z_EVAL: usize = 224; // 40 B
pub const SC_OFF_B_EVAL: usize = 264; // 40 B
pub const SC_OFF_W_EVAL: usize = 304; // 40 B
pub const SC_OFF_TAU_P: usize = 344; // 8 * 40 = 320 B
pub const SC_OFF_TAU_M: usize = 664; // 16 * 40 = 640 B
pub const SC_OFF_TAU_N: usize = 1304; // 16 * 40 = 640 B
pub const SC_OFF_R_PT: usize = 1944; // 28 * 40 = 1120 B (r_p || r_k || r_n)
pub const Z_MAX: u64 = (HALF_P - 1) / Q5 - 1;
pub const BPSC_STATE_LEN: usize = 3064;

// ---------------------------------------------------------------------------------------------
// Sealed `Dark FBA` (`FBA1`) Constants & Account Layout Offsets

pub const FBA_STATE_MAGIC: [u8; 4] = *b"FBA1";
/// Unbonded standalone `FBA1` account size (`77 B`).
pub const FBA_STATE_SIZE: usize = 77;
/// `$DREGG`-bonded `FBA1` account size (`142 B`): canonical `77 B` state followed by
/// `require_bonded (1 B) || bond_program (32 B) || source_record (32 B)`.
pub const FBA_BONDED_STATE_SIZE: usize = 142;
pub const FBA_EMPTY_TICK: u8 = 64;
pub const FBA_OFF_MAGIC: usize = 0; // 4 B
pub const FBA_OFF_NUM_ORDERS: usize = 4; // 2 B
pub const FBA_OFF_BOOK_ROOT: usize = 6; // 32 B
pub const FBA_OFF_SETTLED: usize = 38; // 1 B
pub const FBA_OFF_PRICE: usize = 39; // 1 B
pub const FBA_OFF_DUAL: usize = 40; // 1 B
pub const FBA_OFF_VOLUME: usize = 41; // 4 B
pub const FBA_OFF_FILL_ROOT: usize = 45; // 32 B
pub const FBA_OFF_REQUIRE_BONDED: usize = 77; // 1 B
pub const FBA_OFF_BOND_PROGRAM: usize = 78; // 32 B
pub const FBA_OFF_SOURCE_RECORD: usize = 110; // 32 B
/// Exact byte offset of `FbaBatchRecord.status` inside a `DRGFBA01` account (`226`).
pub const FBA_REC_OFF_STATUS: usize = 8 + 32 * 5 + 2 + 32 + 8 * 3;

// ---------------------------------------------------------------------------------------------
// Zero-Alloc `OuterLabPlan` & Canonical Statement Digest

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OuterLabError {
    Shape,
    LinearLane,
    AjtaiCommitment,
    FinalL2Bound,
    JlProjectionBound,
    JlTraceMismatch,
    CorruptState,
    InvalidStatement,
    AccountTooSmall,
    ProofDigestMismatch,
    WrongStaticCommitment,
    OpeningTraceMismatch,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OuterRoundPlan {
    pub n_in: usize,
    pub arity: usize,
    pub bw: usize,
    pub rank_a: usize,
    pub commit_t: bool,
    pub commit_h: bool,
    pub rank_o: usize,
    pub digit_bits: u32,
    pub digits: usize,
    pub in_bound_sq: u128,
    pub out_bound_sq: u128,
    pub beta_a_sq: u128,
    pub beta_o_sq: u128,
}

impl OuterRoundPlan {
    pub const fn num_h(&self) -> usize {
        self.arity * (self.arity + 1) / 2 - 1
    }

    pub const fn len_t_digits(&self) -> usize {
        if self.commit_t {
            self.arity * self.rank_a * self.digits
        } else {
            0
        }
    }

    pub const fn len_h_digits(&self) -> usize {
        if self.commit_h {
            self.num_h() * self.digits
        } else {
            0
        }
    }

    pub const fn n_out(&self) -> usize {
        self.bw + self.len_t_digits() + self.len_h_digits()
    }
}

/// Fixed-capacity `OuterLabPlan` (zero heap allocations).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OuterLabPlan {
    pub n0: usize,
    pub in_bound_sq: u128,
    pub n_rounds: usize,
    pub rounds: [OuterRoundPlan; MAX_ROUNDS],
}

const fn ceil_sqrt(x: u128) -> u128 {
    let r = x.isqrt();
    if r * r == x {
        r
    } else {
        r + 1
    }
}

pub const fn jl_proven_sq(b_sq: u128) -> Option<u128> {
    let Some(m) = b_sq.checked_mul(256) else {
        return None;
    };
    Some(m.div_ceil(30))
}

const fn honest_fold_grow_sq(n_in: usize, arity: usize) -> u128 {
    if n_in < 64 {
        512
    } else {
        match arity {
            2 => 160,
            3 => 192,
            4 => 216,
            _ => 240,
        }
    }
}

pub const fn outer_lab_sis_bound_sq(
    z_proven_sq: u128,
    in_bound_sq: u128,
    arity: usize,
) -> Option<u128> {
    let Some(u_in_sq) = jl_proven_sq(in_bound_sq) else {
        return None;
    };
    let op2 = CHAL71_OP2_CEIL as u128;
    let Some(am1) = (arity as u128).checked_sub(1) else {
        return None;
    };
    let Some(prod) = am1.checked_mul(op2 * op2) else {
        return None;
    };
    let Some(l_sq_sum) = 1u128.checked_add(prod) else {
        return None;
    };
    let Some(fold_in_sq) = l_sq_sum.checked_mul(u_in_sq) else {
        return None;
    };
    let b_fold = ceil_sqrt(fold_in_sq);
    let b_z = ceil_sqrt(z_proven_sq);
    let Some(beta) = b_z.checked_add(b_fold) else {
        return None;
    };
    beta.checked_mul(beta)
}

#[inline(never)]
pub fn eval_schedule_into(
    n0: usize,
    in_bound_sq: u128,
    spec: &[(usize, bool, bool, u32)],
    out: &mut OuterLabPlan,
) -> bool {
    const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
    const MAX_BOUND_SQ: u128 = 1u128 << 115;

    if spec.is_empty() || spec.len() > MAX_ROUNDS {
        return false;
    }
    out.n0 = n0;
    out.in_bound_sq = in_bound_sq;
    out.n_rounds = spec.len();
    for r in out.rounds.iter_mut() {
        *r = OuterRoundPlan::default();
    }
    let mut n = n0.max(1);
    let mut b_in_sq = in_bound_sq.max(1);

    for (idx, &(arity, commit_t, commit_h, digit_bits)) in spec.iter().enumerate() {
        let is_last = idx + 1 == spec.len();
        if !(2..=MAX_ARITY).contains(&arity) || (is_last && (commit_t || commit_h)) {
            return false;
        }
        let bw = n.div_ceil(arity);
        let grow = honest_fold_grow_sq(n, arity);
        let Some(b_z_sq) = b_in_sq.checked_mul(grow) else {
            return false;
        };
        if b_in_sq >= MAX_BOUND_SQ || b_z_sq >= MAX_BOUND_SQ {
            return false;
        }
        let num_h = arity * (arity + 1) / 2 - 1;
        let (digits, coeff_sq_1) = if commit_t || commit_h {
            if !(2..=32).contains(&digit_bits) {
                return false;
            }
            exact_decomp_params(digit_bits)
        } else {
            (0, 0)
        };

        let mut rank_a = 4usize;
        let mut rank_o = 0usize;
        let mut out_bound_sq = b_z_sq;
        let mut beta_a_sq = 0u128;
        let mut beta_o_sq = 0u128;
        let mut converged = false;
        for _ in 0..8 {
            let t_rings = if commit_t { arity * rank_a } else { 0 };
            let h_rings = if commit_h { num_h } else { 0 };
            let th_rings = t_rings + h_rings;
            let th_dig_rings = th_rings * digits;
            let Some(raw_th_sq) = (th_rings as u128)
                .checked_mul(DEG71 as u128)
                .and_then(|v| v.checked_mul(coeff_sq_1))
            else {
                return false;
            };
            let b_th_sq = if th_dig_rings >= 60 {
                let Some(v) = raw_th_sq.checked_mul(55) else {
                    return false;
                };
                v.div_ceil(100)
            } else {
                raw_th_sq
            };
            let Some(ob) = b_z_sq.checked_add(b_th_sq) else {
                return false;
            };
            out_bound_sq = ob;
            if out_bound_sq >= MAX_BOUND_SQ {
                return false;
            }
            let z_proven_sq = if is_last {
                out_bound_sq
            } else {
                let Some(v) = jl_proven_sq(out_bound_sq) else {
                    return false;
                };
                v
            };
            let Some(ba) = outer_lab_sis_bound_sq(z_proven_sq, b_in_sq, arity) else {
                return false;
            };
            beta_a_sq = ba;
            if beta_a_sq >= MAX_BETA_SQ {
                return false;
            }
            let new_ra = sis_rank_ring71(beta_a_sq, 1);
            let (new_ro, new_bo_sq) = if commit_t || commit_h {
                let Some(bo_sq) = z_proven_sq.checked_mul(4) else {
                    return false;
                };
                if bo_sq >= MAX_BETA_SQ {
                    return false;
                }
                (sis_rank_ring71(bo_sq, 1), bo_sq)
            } else {
                (0, 0)
            };
            if new_ra > MAX_RANK || new_ro > MAX_RANK {
                return false;
            }
            beta_o_sq = new_bo_sq;
            if new_ra == rank_a && new_ro == rank_o {
                converged = true;
                break;
            }
            rank_a = new_ra;
            rank_o = new_ro;
        }
        if !converged {
            return false;
        }
        let rp = OuterRoundPlan {
            n_in: n,
            arity,
            bw,
            rank_a,
            commit_t,
            commit_h,
            rank_o,
            digit_bits: if commit_t || commit_h { digit_bits } else { 0 },
            digits,
            in_bound_sq: b_in_sq,
            out_bound_sq,
            beta_a_sq,
            beta_o_sq,
        };
        n = rp.n_out();
        b_in_sq = out_bound_sq;
        out.rounds[idx] = rp;
    }
    true
}

#[inline(never)]
pub fn eval_schedule(
    n0: usize,
    in_bound_sq: u128,
    spec: &[(usize, bool, bool, u32)],
) -> Option<OuterLabPlan> {
    let mut plan = OuterLabPlan {
        n0: 0,
        in_bound_sq: 0,
        n_rounds: 0,
        rounds: [OuterRoundPlan::default(); MAX_ROUNDS],
    };
    eval_schedule_into(n0, in_bound_sq, spec, &mut plan).then_some(plan)
}

pub fn estimate_outer_lab_bytes(plan: &OuterLabPlan) -> usize {
    let mut bytes = 0usize;
    for idx in 0..plan.n_rounds {
        let rp = plan.rounds[idx];
        let t_sent = if rp.commit_t {
            rp.rank_o
        } else {
            rp.arity * rp.rank_a
        };
        let h_sent = if rp.commit_h { rp.rank_o } else { rp.num_h() };
        bytes += (t_sent + h_sent + JL_COPIES) * RING71_WIRE_BYTES;
        let p_max_sq = rp.in_bound_sq.saturating_mul(256);
        let p_bits = if p_max_sq <= 1 {
            2
        } else {
            (128 - (p_max_sq - 1).leading_zeros()).div_ceil(2) as usize + 1
        };
        bytes += 1 + (JL_ROWS * p_bits).div_ceil(8);
    }
    let last = plan.rounds[plan.n_rounds - 1];
    let coeffs = last.bw * DEG71;
    let avg_sq = (last.out_bound_sq / (coeffs as u128).max(1)).max(1);
    let log_rms_x2 = 128 - (avg_sq - 1).leading_zeros();
    let est_bpc = (log_rms_x2.div_ceil(2) as usize).saturating_add(2);
    bytes += 2 + (coeffs * est_bpc).div_ceil(8);
    bytes
}

fn take_slice<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    if cur.len() < n {
        return None;
    }
    let (a, b) = cur.split_at(n);
    *cur = b;
    Some(a)
}

fn take_u8(cur: &mut &[u8]) -> Option<u8> {
    Some(take_slice(cur, 1)?[0])
}

fn take_bool(cur: &mut &[u8]) -> Option<bool> {
    match take_u8(cur)? {
        0 => Some(false),
        1 => Some(true),
        _ => None,
    }
}

fn take_u16(cur: &mut &[u8]) -> Option<u16> {
    Some(u16::from_le_bytes(take_slice(cur, 2)?.try_into().unwrap()))
}

fn take_u32(cur: &mut &[u8]) -> Option<u32> {
    Some(u32::from_le_bytes(take_slice(cur, 4)?.try_into().unwrap()))
}

fn take_u128(cur: &mut &[u8]) -> Option<u128> {
    Some(u128::from_le_bytes(
        take_slice(cur, 16)?.try_into().unwrap(),
    ))
}

impl OuterLabPlan {
    pub fn build(n0: usize, in_bound_sq: u128) -> Option<Self> {
        let mut best: Option<(usize, Self)> = None;
        let mut consider = |spec: &[(usize, bool, bool, u32)]| {
            if let Some(p) = eval_schedule(n0, in_bound_sq, spec) {
                let est = estimate_outer_lab_bytes(&p);
                if best
                    .as_ref()
                    .is_none_or(|(b, bp)| (est, p.n_rounds) < (*b, bp.n_rounds))
                {
                    best = Some((est, p));
                }
            }
        };
        for r0 in [2usize, 3, 4] {
            consider(&[(r0, false, false, 0)]);
        }
        for r0 in [2usize, 3, 4, 6, 8] {
            for b0 in [10u32, 11, 13, 16, 21] {
                for ch0 in [false, true] {
                    for r1 in [2usize, 3, 4] {
                        consider(&[(r0, true, ch0, b0), (r1, false, false, 0)]);
                    }
                }
            }
        }
        for r0 in [4usize, 6, 8, 12] {
            for b0 in [10u32, 11, 13, 16] {
                for r1 in [2usize, 3, 4, 6] {
                    for b1 in [13u32, 16, 21] {
                        for ch1 in [false, true] {
                            for r2 in [2usize, 3] {
                                consider(&[
                                    (r0, true, true, b0),
                                    (r1, true, ch1, b1),
                                    (r2, false, false, 0),
                                ]);
                            }
                        }
                    }
                }
            }
        }
        best.map(|(_, p)| p)
    }

    pub fn write_transcript_bytes(&self, out: &mut [u8; PLAN_TRANSCRIPT_MAX_BYTES]) -> usize {
        let mut pos = 0usize;
        out[pos..pos + 8].copy_from_slice(&(self.n0 as u64).to_le_bytes());
        pos += 8;
        out[pos..pos + 16].copy_from_slice(&self.in_bound_sq.to_le_bytes());
        pos += 16;
        out[pos..pos + 8].copy_from_slice(&(self.n_rounds as u64).to_le_bytes());
        pos += 8;
        for i in 0..self.n_rounds {
            let rp = self.rounds[i];
            out[pos..pos + 4].copy_from_slice(&(rp.arity as u32).to_le_bytes());
            pos += 4;
            out[pos..pos + 4].copy_from_slice(&(rp.bw as u32).to_le_bytes());
            pos += 4;
            out[pos..pos + 4].copy_from_slice(&(rp.rank_a as u32).to_le_bytes());
            pos += 4;
            out[pos] = rp.commit_t as u8;
            pos += 1;
            out[pos] = rp.commit_h as u8;
            pos += 1;
            out[pos..pos + 4].copy_from_slice(&(rp.rank_o as u32).to_le_bytes());
            pos += 4;
            out[pos..pos + 4].copy_from_slice(&rp.digit_bits.to_le_bytes());
            pos += 4;
            out[pos..pos + 16].copy_from_slice(&rp.in_bound_sq.to_le_bytes());
            pos += 16;
            out[pos..pos + 16].copy_from_slice(&rp.out_bound_sq.to_le_bytes());
            pos += 16;
        }
        pos
    }

    #[inline(never)]
    pub fn read_from_into(cur: &mut &[u8], out: &mut Self) -> bool {
        let Some(n0_u32) = take_u32(cur) else {
            return false;
        };
        let n0 = n0_u32 as usize;
        let Some(in_bound_sq) = take_u128(cur) else {
            return false;
        };
        let Some(nr_u8) = take_u8(cur) else {
            return false;
        };
        let n_rounds = nr_u8 as usize;
        if n_rounds == 0 || n_rounds > MAX_ROUNDS {
            return false;
        }
        let mut spec = [(0usize, false, false, 0u32); MAX_ROUNDS];
        let saved_cur = *cur;
        for i in 0..n_rounds {
            let Some(_) = take_u32(cur) else { return false; };
            let Some(arity_u) = take_u32(cur) else { return false; };
            let arity = arity_u as usize;
            let Some(bw_u) = take_u32(cur) else { return false; };
            let Some(ra_u) = take_u32(cur) else { return false; };
            let Some(commit_t) = take_bool(cur) else { return false; };
            let Some(commit_h) = take_bool(cur) else { return false; };
            let Some(ro_u) = take_u32(cur) else { return false; };
            let Some(digit_bits) = take_u32(cur) else { return false; };
            let Some(dig_u) = take_u32(cur) else { return false; };
            let Some(_) = take_slice(cur, 64) else { return false; };
            if arity < 2 || arity > MAX_ARITY || bw_u == 0 || ra_u == 0 || ra_u as usize > MAX_RANK
            {
                return false;
            }
            if (commit_t || commit_h)
                && (dig_u == 0
                    || ro_u == 0
                    || ro_u as usize > MAX_RANK
                    || digit_bits == 0
                    || digit_bits > 32)
            {
                return false;
            }
            spec[i] = (arity, commit_t, commit_h, digit_bits);
        }
        if !eval_schedule_into(n0, in_bound_sq, &spec[..n_rounds], out) {
            return false;
        }
        let mut check = saved_cur;
        for i in 0..n_rounds {
            let rp = &out.rounds[i];
            let ok = take_u32(&mut check) == Some(rp.n_in as u32)
                && take_u32(&mut check) == Some(rp.arity as u32)
                && take_u32(&mut check) == Some(rp.bw as u32)
                && take_u32(&mut check) == Some(rp.rank_a as u32)
                && take_bool(&mut check) == Some(rp.commit_t)
                && take_bool(&mut check) == Some(rp.commit_h)
                && take_u32(&mut check) == Some(rp.rank_o as u32)
                && take_u32(&mut check) == Some(rp.digit_bits)
                && take_u32(&mut check) == Some(rp.digits as u32)
                && take_u128(&mut check) == Some(rp.in_bound_sq)
                && take_u128(&mut check) == Some(rp.out_bound_sq)
                && take_u128(&mut check) == Some(rp.beta_a_sq)
                && take_u128(&mut check) == Some(rp.beta_o_sq);
            if !ok {
                return false;
            }
        }
        true
    }

    pub fn read_from(cur: &mut &[u8]) -> Option<Self> {
        let mut out = Self {
            n0: 0,
            in_bound_sq: 0,
            n_rounds: 0,
            rounds: [OuterRoundPlan::default(); MAX_ROUNDS],
        };
        Self::read_from_into(cur, &mut out).then_some(out)
    }

    /// Required PDA state account size in bytes for this plan.
    pub fn required_state_bytes(&self) -> Option<(usize, usize, usize, usize, usize)> {
        let mut max_lane = self.n0;
        let mut max_next = 0usize;
        let mut max_neg_ca = 0usize;
        let mut max_neg_hc = 0usize;
        for i in 0..self.n_rounds {
            let rp = self.rounds[i];
            let padded = rp.arity.checked_mul(rp.bw)?;
            if padded > max_lane {
                max_lane = padded;
            }
            let n_out = rp.n_out();
            if n_out > max_next {
                max_next = n_out;
            }
            if rp.bw > max_next {
                max_next = rp.bw;
            }
            if rp.commit_t {
                let nc = rp.arity.checked_mul(rp.rank_a)?;
                if nc > max_neg_ca {
                    max_neg_ca = nc;
                }
            }
            if rp.commit_h {
                let nh = rp.num_h();
                if nh > max_neg_hc {
                    max_neg_hc = nh;
                }
            }
        }
        let lane_bytes = max_lane.checked_mul(RING71_RAW_BYTES)?;
        let next_bytes = max_next.checked_mul(RING71_RAW_BYTES)?;
        let neg_ca_bytes = max_neg_ca.checked_mul(RING71_RAW_BYTES)?;
        let neg_hc_bytes = max_neg_hc.checked_mul(RING71_RAW_BYTES)?;
        let total = FIXED_HEADER_LEN
            .checked_add(lane_bytes)?
            .checked_add(next_bytes)?
            .checked_add(neg_ca_bytes)?
            .checked_add(neg_hc_bytes)?;
        Some((total, max_lane, max_next, max_neg_ca, max_neg_hc))
    }
}

/// Zero-alloc canonical 32-byte digest of a standalone `OLAB` statement prefix
/// (`TurboSHAKE256(0x33, "dreggference/olab-stmt/v1" || stmt_bytes)`), matching
/// `dreggference-batch-sumcheck`'s `ZCLB` `OFF_STMT_DIGEST` byte-for-byte.
pub fn outer_lab_statement_digest(payload: &[u8]) -> Option<[u8; 32]> {
    let mut cur = payload;
    if take_slice(&mut cur, 4)? != OLAB_STMT_MAGIC {
        return None;
    }
    let _crs_seed = take_slice(&mut cur, 32)?;
    let _lane_seed = take_slice(&mut cur, 32)?;
    let proto_len = take_u16(&mut cur)? as usize;
    if proto_len > 64 {
        return None;
    }
    let _protocol = take_slice(&mut cur, proto_len)?;
    let rhs_bytes: &[u8; RING71_WIRE_BYTES] = take_slice(&mut cur, RING71_WIRE_BYTES)?
        .try_into()
        .ok()?;
    let mut rhs = Ring71Coeff::ZERO;
    if !Ring71Coeff::from_wire_bytes_into(rhs_bytes, &mut rhs) {
        return None;
    }
    let _plan = OuterLabPlan::read_from(&mut cur)?;
    let stmt_len = payload.len() - cur.len();
    let mut h = TurboShake256::new(0x33);
    h.absorb(b"dreggference/olab-stmt/v1")
        .absorb(&payload[..stmt_len]);
    Some(h.digest32())
}

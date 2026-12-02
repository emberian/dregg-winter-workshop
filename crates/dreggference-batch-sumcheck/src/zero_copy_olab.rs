// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-Copy Account-Backed `Ring71 + OuterLab` Streaming Verifier (`0 B` heap!).
//!
//! Operates directly in-place on a Solana account's `&mut [u8]` buffer (up to `10 MiB`),
//! enabling full-scale multi-round `OuterLab` verification (`r2`, `n0 = 900`, `50,020 B` proof,
//! `~810 KiB` state account) AND chained static-weight multilinear openings from Batched `PTQ1_0`
//! Sumcheck with `pinocchio::no_allocator!()` (provably `0 B` SBF heap) and `< 1.0M CU/tx`.

use solana_sha256_hasher::hashv;

use crate::fp::{Ext5, Fp, P, TWO_P};
use crate::keccak::{keccak_p12, State, Transcript, TurboShake256, XofRng, DOMAIN_RNG};
use crate::ring71::{
    add_mul_deg2_acc, add_mul_deg2_into, crt_forward_into, crt_reduce_into, exact_decomp_params,
    fp_from_signed, ring_mul_into, sample_chal71_28_9_into, sample_deg2_71, sample_uniform71_into,
    sis_rank_ring71, CHAL71_L1, DEG71, NTT71_LEN, RING71_NTT_BYTES, RING71_RAW_BYTES,
    RING71_WIRE_BYTES, Ring71Coeff,
};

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

// ---------------------------------------------------------------------------------------------
// Fixed zero-copy state account offsets (all 8-byte aligned where needed).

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
pub const OFF_ALPHA_BT_NTT: usize = 56208; // 16 * 1152 = 18432 B (reused for expected_t in Final!)
pub const OFF_ALPHA_BH_NTT: usize = 74640; // 16 * 1152 = 18432 B
pub const OFF_A_RNGS: usize = 93072; // 16 * 184 = 2944 B
pub const OFF_BT_RNGS: usize = 96016; // 16 * 184 = 2944 B
pub const OFF_BH_RNGS: usize = 98960; // 16 * 184 = 2944 B
pub const OFF_LANE_ACC: usize = 101904; // 1152 B
pub const OFF_A_ACC: usize = 103056; // 16 * 1152 = 18432 B
pub const FIXED_HEADER_LEN: usize = 121488;

const ROUND_PLAN_DISK_BYTES: usize = 104;
const ROUND_OFF_DISK_BYTES: usize = 24;
const XOF_SLOT_BYTES: usize = 184;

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

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RoundOffsets {
    pub t_off: usize,
    pub proj_off: usize,
    pub proj_len: usize,
    pub trace_off: usize,
    pub h_off: usize,
    pub h_rings: usize,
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
    let l1 = CHAL71_L1 as u128;
    let Some(am1) = (arity as u128).checked_sub(1) else {
        return None;
    };
    let Some(prod) = am1.checked_mul(l1 * l1) else {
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
        // First pass: validate shape and extract spec without storing a duplicate OuterLabPlan!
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
            if arity < 2 || arity > MAX_ARITY || bw_u == 0 || ra_u == 0 || ra_u as usize > MAX_RANK {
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
        // Second pass: compare every serialized field byte-exact against canonical `out`!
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

    /// Required PDA state account size in bytes for this plan (exact dynamic layout!).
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

/// Compute the canonical 32-byte static weight commitment root for a registered `PTQ1_0` matrix:
/// `SHA-256("dreggference/static-w-commit/v2" || crs_seed || plan_tr_bytes || round0_t_msg_bytes || signed_i16_weights)`
/// (native `sol_sha256` syscall on Solana SBF -> ~8.7k CU even for 16-ring Ajtai commitments!).
pub fn static_weight_commit_root(
    crs_seed: &[u8; 32],
    plan: &OuterLabPlan,
    round0_t_msg_bytes: &[u8],
    weights_le: &[u8],
) -> [u8; 32]{
    let mut plan_buf = [0u8; PLAN_TRANSCRIPT_MAX_BYTES];
    let plan_len = plan.write_transcript_bytes(&mut plan_buf);
    hashv(&[
        b"dreggference/static-w-commit/v2",
        crs_seed,
        &plan_buf[..plan_len],
        round0_t_msg_bytes,
        weights_le,
    ])
    .to_bytes()
}

/// Compute the exact required PDA state account size for any `OuterLabStatement || raw_proof`
/// or `WOPN || raw_proof` buffer.
pub fn required_state_size_for_proof(proof_buf: &[u8]) -> Result<usize, OuterLabError> {
    if proof_buf.len() < 4 {
        return Err(OuterLabError::InvalidStatement);
    }
    let magic = &proof_buf[..4];
    let plan = if magic == OLAB_STMT_MAGIC {
        let mut cur = proof_buf;
        let _ = take_slice(&mut cur, 4 + 32 + 32).ok_or(OuterLabError::InvalidStatement)?;
        let proto_len = take_u16(&mut cur).ok_or(OuterLabError::InvalidStatement)? as usize;
        if proto_len > 64 {
            return Err(OuterLabError::InvalidStatement);
        }
        let _ = take_slice(&mut cur, proto_len + RING71_WIRE_BYTES)
            .ok_or(OuterLabError::InvalidStatement)?;
        OuterLabPlan::read_from(&mut cur).ok_or(OuterLabError::InvalidStatement)?
    } else if magic == WOPEN_STMT_MAGIC {
        let mut cur = proof_buf;
        let _ = take_slice(&mut cur, 4 + 32 + 5 * RING71_WIRE_BYTES)
            .ok_or(OuterLabError::InvalidStatement)?;
        OuterLabPlan::read_from(&mut cur).ok_or(OuterLabError::InvalidStatement)?
    } else {
        return Err(OuterLabError::InvalidStatement);
    };
    let (total, _, _, _, _) = plan.required_state_bytes().ok_or(OuterLabError::Shape)?;
    Ok(total)
}

#[inline(never)]
pub fn index_proof_rounds(
    plan: &OuterLabPlan,
    proof_bytes: &[u8],
) -> Result<([RoundOffsets; MAX_ROUNDS], usize), OuterLabError> {
    let mut off = 0usize;
    let mut out = [RoundOffsets::default(); MAX_ROUNDS];
    for i in 0..plan.n_rounds {
        let rp = plan.rounds[i];
        let t_off = off;
        let t_rings = if rp.commit_t {
            rp.rank_o
        } else {
            rp.arity * rp.rank_a
        };
        off = off
            .checked_add(t_rings * RING71_WIRE_BYTES)
            .ok_or(OuterLabError::Shape)?;
        if off >= proof_bytes.len() {
            return Err(OuterLabError::Shape);
        }
        let proj_off = off;
        let width = proof_bytes[proj_off] as usize;
        if !(2..=WIDE_MAX_BITS as usize).contains(&width) {
            return Err(OuterLabError::Shape);
        }
        let proj_len = 1 + (JL_ROWS * width).div_ceil(8);
        off = off.checked_add(proj_len).ok_or(OuterLabError::Shape)?;
        let trace_off = off;
        off = off
            .checked_add(JL_COPIES * RING71_WIRE_BYTES)
            .ok_or(OuterLabError::Shape)?;
        let h_off = off;
        let h_rings = if rp.commit_h { rp.rank_o } else { rp.num_h() };
        off = off
            .checked_add(h_rings * RING71_WIRE_BYTES)
            .ok_or(OuterLabError::Shape)?;
        if off > proof_bytes.len() {
            return Err(OuterLabError::Shape);
        }
        out[i] = RoundOffsets {
            t_off,
            proj_off,
            proj_len,
            trace_off,
            h_off,
            h_rings,
        };
    }
    Ok((out, off))
}

// ---------------------------------------------------------------------------------------------
// Zero-copy byte-slice helpers (100% safe Rust, compiles to direct ldxdw/stxdw on LE SBF).

#[inline(always)]
fn get_u32(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(buf[off..off + 4].try_into().unwrap())
}

#[inline(always)]
fn set_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

#[inline(always)]
fn get_u64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(buf[off..off + 8].try_into().unwrap())
}

#[inline(always)]
fn set_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

#[inline(always)]
fn get_u128(buf: &[u8], off: usize) -> u128 {
    u128::from_le_bytes(buf[off..off + 16].try_into().unwrap())
}

#[inline(always)]
fn set_u128(buf: &mut [u8], off: usize, v: u128) {
    buf[off..off + 16].copy_from_slice(&v.to_le_bytes());
}

#[inline(never)]
fn read_ring_raw(buf: &[u8], off: usize, out: &mut Ring71Coeff) -> Result<(), OuterLabError> {
    let slice = buf
        .get(off..off + RING71_RAW_BYTES)
        .ok_or(OuterLabError::CorruptState)?;
    for (dst, chunk) in out.0.iter_mut().zip(slice.chunks_exact(8)) {
        *dst = Fp::from_canonical(u64::from_le_bytes(chunk.try_into().unwrap()))
            .ok_or(OuterLabError::CorruptState)?;
    }
    Ok(())
}

#[inline(never)]
fn write_ring_raw(buf: &mut [u8], off: usize, val: &Ring71Coeff) {
    let slice = &mut buf[off..off + RING71_RAW_BYTES];
    for (chunk, &c) in slice.chunks_exact_mut(8).zip(&val.0) {
        chunk.copy_from_slice(&c.value().to_le_bytes());
    }
}

#[inline(never)]
fn add_ring_raw(buf: &mut [u8], off: usize, delta: &Ring71Coeff) {
    let slice = &mut buf[off..off + RING71_RAW_BYTES];
    for (chunk, &d) in slice.chunks_exact_mut(8).zip(&delta.0) {
        let cur = u64::from_le_bytes(chunk.try_into().unwrap());
        let sum = cur.wrapping_add(d.value());
        let red = if sum >= P { sum - P } else { sum };
        chunk.copy_from_slice(&red.to_le_bytes());
    }
}

#[inline(never)]
fn read_ntt_raw(buf: &[u8], off: usize, out: &mut [Fp; NTT71_LEN]) -> Result<(), OuterLabError> {
    let slice = buf
        .get(off..off + RING71_NTT_BYTES)
        .ok_or(OuterLabError::CorruptState)?;
    for (dst, chunk) in out.iter_mut().zip(slice.chunks_exact(8)) {
        *dst = Fp::from_canonical(u64::from_le_bytes(chunk.try_into().unwrap()))
            .ok_or(OuterLabError::CorruptState)?;
    }
    Ok(())
}

#[inline(never)]
fn write_ntt_raw(buf: &mut [u8], off: usize, val: &[Fp; NTT71_LEN]) {
    let slice = &mut buf[off..off + RING71_NTT_BYTES];
    for (chunk, &c) in slice.chunks_exact_mut(8).zip(val.iter()) {
        chunk.copy_from_slice(&c.value().to_le_bytes());
    }
}

#[inline(never)]
fn read_round_plan(buf: &[u8], idx: usize) -> OuterRoundPlan {
    let o = OFF_ROUNDS + idx * ROUND_PLAN_DISK_BYTES;
    OuterRoundPlan {
        n_in: get_u32(buf, o) as usize,
        arity: get_u32(buf, o + 4) as usize,
        bw: get_u32(buf, o + 8) as usize,
        rank_a: get_u32(buf, o + 12) as usize,
        commit_t: buf[o + 16] != 0,
        commit_h: buf[o + 17] != 0,
        rank_o: get_u32(buf, o + 20) as usize,
        digit_bits: get_u32(buf, o + 24),
        digits: get_u32(buf, o + 28) as usize,
        in_bound_sq: get_u128(buf, o + 32),
        out_bound_sq: get_u128(buf, o + 48),
        beta_a_sq: get_u128(buf, o + 64),
        beta_o_sq: get_u128(buf, o + 80),
    }
}

#[inline(never)]
fn write_round_plan(buf: &mut [u8], idx: usize, rp: &OuterRoundPlan) {
    let o = OFF_ROUNDS + idx * ROUND_PLAN_DISK_BYTES;
    set_u32(buf, o, rp.n_in as u32);
    set_u32(buf, o + 4, rp.arity as u32);
    set_u32(buf, o + 8, rp.bw as u32);
    set_u32(buf, o + 12, rp.rank_a as u32);
    buf[o + 16] = rp.commit_t as u8;
    buf[o + 17] = rp.commit_h as u8;
    buf[o + 18] = 0;
    buf[o + 19] = 0;
    set_u32(buf, o + 20, rp.rank_o as u32);
    set_u32(buf, o + 24, rp.digit_bits);
    set_u32(buf, o + 28, rp.digits as u32);
    set_u128(buf, o + 32, rp.in_bound_sq);
    set_u128(buf, o + 48, rp.out_bound_sq);
    set_u128(buf, o + 64, rp.beta_a_sq);
    set_u128(buf, o + 80, rp.beta_o_sq);
}

#[inline(never)]
fn read_round_offset(buf: &[u8], idx: usize) -> RoundOffsets {
    let o = OFF_ROUND_OFFSETS + idx * ROUND_OFF_DISK_BYTES;
    RoundOffsets {
        t_off: get_u32(buf, o) as usize,
        proj_off: get_u32(buf, o + 4) as usize,
        proj_len: get_u32(buf, o + 8) as usize,
        trace_off: get_u32(buf, o + 12) as usize,
        h_off: get_u32(buf, o + 16) as usize,
        h_rings: get_u32(buf, o + 20) as usize,
    }
}

#[inline(never)]
fn write_round_offset(buf: &mut [u8], idx: usize, ro: &RoundOffsets) {
    let o = OFF_ROUND_OFFSETS + idx * ROUND_OFF_DISK_BYTES;
    set_u32(buf, o, ro.t_off as u32);
    set_u32(buf, o + 4, ro.proj_off as u32);
    set_u32(buf, o + 8, ro.proj_len as u32);
    set_u32(buf, o + 12, ro.trace_off as u32);
    set_u32(buf, o + 16, ro.h_off as u32);
    set_u32(buf, o + 20, ro.h_rings as u32);
}

#[inline(never)]
fn read_transcript(buf: &[u8]) -> Result<Transcript, OuterLabError> {
    let arr: &[u8; Transcript::SERIALIZED_LEN] = buf
        [OFF_TRANSCRIPT..OFF_TRANSCRIPT + Transcript::SERIALIZED_LEN]
        .try_into()
        .unwrap();
    Transcript::from_bytes(arr).ok_or(OuterLabError::CorruptState)
}

#[inline(never)]
fn write_transcript(buf: &mut [u8], tr: &Transcript) {
    let mut tmp = [0u8; Transcript::SERIALIZED_LEN];
    tr.write_bytes(&mut tmp);
    buf[OFF_TRANSCRIPT..OFF_TRANSCRIPT + Transcript::SERIALIZED_LEN].copy_from_slice(&tmp);
}

#[inline(never)]
fn read_xof(buf: &[u8], off: usize) -> Result<XofRng, OuterLabError> {
    let arr: &[u8; XofRng::SERIALIZED_LEN] = buf[off..off + XofRng::SERIALIZED_LEN]
        .try_into()
        .unwrap();
    XofRng::from_bytes(arr).ok_or(OuterLabError::CorruptState)
}

#[inline(never)]
fn write_xof(buf: &mut [u8], off: usize, rng: &XofRng) {
    let mut tmp = [0u8; XofRng::SERIALIZED_LEN];
    rng.write_bytes(&mut tmp);
    buf[off..off + XofRng::SERIALIZED_LEN].copy_from_slice(&tmp);
}

#[inline(never)]
fn read_wire_ring_at(
    buf: &[u8],
    off: usize,
    out: &mut Ring71Coeff,
) -> Result<(), OuterLabError> {
    let slice = buf
        .get(off..off + RING71_WIRE_BYTES)
        .ok_or(OuterLabError::Shape)?;
    let arr: &[u8; RING71_WIRE_BYTES] = slice.try_into().unwrap();
    if !Ring71Coeff::from_wire_bytes_into(arr, out) {
        return Err(OuterLabError::Shape);
    }
    Ok(())
}

#[inline(always)]
fn round_label(rnd: usize, sub: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
    out[4..].copy_from_slice(&(sub as u32).to_le_bytes());
    out
}

#[inline(always)]
const fn final_width(max_abs: u64) -> u32 {
    let len = 64 - max_abs.leading_zeros();
    (if len == 0 { 1 } else { len }) + 1
}

#[inline(always)]
fn zigzag_encode(v: i64) -> Option<u64> {
    if v.unsigned_abs() >= (1u64 << 62) {
        return None;
    }
    Some(((v << 1) ^ (v >> 63)) as u64)
}

#[inline(always)]
fn zigzag_decode(u: u64) -> i64 {
    ((u >> 1) as i64) ^ (-((u & 1) as i64))
}

#[inline(never)]
fn unpack_wide_into_jl_p(bytes: &[u8], out_buf: &mut [u8]) -> Result<u128, OuterLabError> {
    let (&width, body) = bytes.split_first().ok_or(OuterLabError::Shape)?;
    let width = width as u32;
    if !(2..=WIDE_MAX_BITS).contains(&width)
        || body.len() != (JL_ROWS * width as usize).div_ceil(8)
    {
        return Err(OuterLabError::Shape);
    }
    let mask = if width == 64 {
        u128::from(u64::MAX)
    } else {
        (1u128 << width) - 1
    };
    let shift = 128 - width;
    let mut src_idx = 0usize;
    let (mut acc, mut n) = (0u128, 0u32);
    let mut max_abs = 0u64;
    let mut norm_sq = 0u128;
    for i in 0..JL_ROWS {
        while n < width {
            if src_idx >= body.len() {
                return Err(OuterLabError::Shape);
            }
            acc |= (body[src_idx] as u128) << n;
            src_idx += 1;
            n += 8;
        }
        let v = (((acc & mask) << shift) as i128 >> shift) as i64;
        acc >>= width;
        n -= width;
        let a = v.unsigned_abs();
        if a > max_abs {
            max_abs = a;
        }
        norm_sq = norm_sq.saturating_add((a as u128).saturating_mul(a as u128));
        let off = OFF_JL_P_VALS + i * 8;
        out_buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
    }
    if acc != 0 || src_idx != body.len() {
        return Err(OuterLabError::Shape);
    }
    if final_width(max_abs) != width {
        return Err(OuterLabError::Shape);
    }
    Ok(norm_sq)
}

#[inline(always)]
fn add3_mod_p(a: u64, b: u64, c: u64) -> u64 {
    let mut s = a.wrapping_add(b).wrapping_add(c);
    if s >= TWO_P {
        s = s.wrapping_sub(TWO_P);
    }
    if s >= P {
        s = s.wrapping_sub(P);
    }
    s
}

#[inline(always)]
fn jl_quad_state(seed: &[u64; 4], blk: usize, quad: usize) -> State {
    let mut st = [0u64; 25];
    st[0] = seed[0];
    st[1] = seed[1];
    st[2] = seed[2];
    st[3] = seed[3];
    st[4] = (blk as u64) | ((quad as u64) << 32);
    st[5] = DOMAIN_RNG as u64;
    st[16] = 1u64 << 63;
    st
}

#[inline(never)]
fn build_pair_table(state: &[u8], row: usize) -> [[u64; JL_COPIES]; 16] {
    let mut table = [[0u64; JL_COPIES]; 16];
    for c in 0..JL_COPIES {
        let off0 = OFF_JL_BETAS + (c * JL_ROWS + row) * 8;
        let b0 = Fp::from_canonical(get_u64(state, off0)).unwrap();
        let b1 = Fp::from_canonical(get_u64(state, off0 + 8)).unwrap();
        let a = [b0, -b0, Fp::ZERO, Fp::ZERO];
        let b = [b1, -b1, Fp::ZERO, Fp::ZERO];
        for nibble in 0..16usize {
            table[nibble][c] = (a[nibble & 3] + b[nibble >> 2]).value();
        }
    }
    table
}

/// Division-free in-place JL quad combiner (zero heap, `< 1.3 KiB` stack, fast slice iteration!).
#[inline(never)]
fn jl_combine_quad_range_in_place(
    state: &mut [u8],
    seed: &[u64; 4],
    blk: usize,
    q_start: usize,
    q_end: usize,
    n_coeffs: usize,
) {
    for q in q_start..q_end {
        let lo = build_pair_table(state, 4 * q);
        let hi = build_pair_table(state, 4 * q + 2);
        let mut st = jl_quad_state(seed, blk, q);
        keccak_p12(&mut st);
        let blk_slice = &mut state[OFF_JL_BLK_WS..OFF_JL_BLK_WS + n_coeffs * 24];
        let mut w_idx = 0usize;
        for eight_rows in blk_slice.chunks_mut(24 * 8) {
            let mut word = st[w_idx];
            w_idx += 1;
            for row in eight_rows.chunks_exact_mut(24) {
                let byte = (word & 0xFF) as usize;
                word >>= 8;
                let l = &lo[byte & 15];
                let h = &hi[byte >> 4];
                let c0 = u64::from_le_bytes(row[0..8].try_into().unwrap());
                let c1 = u64::from_le_bytes(row[8..16].try_into().unwrap());
                let c2 = u64::from_le_bytes(row[16..24].try_into().unwrap());
                row[0..8].copy_from_slice(&add3_mod_p(c0, l[0], h[0]).to_le_bytes());
                row[8..16].copy_from_slice(&add3_mod_p(c1, l[1], h[1]).to_le_bytes());
                row[16..24].copy_from_slice(&add3_mod_p(c2, l[2], h[2]).to_le_bytes());
            }
        }
    }
}

#[inline(never)]
fn derive_round_crs_rngs_into_state(
    state: &mut [u8],
    crs_seed: [u8; 32],
    n_rounds: usize,
    target_rnd: usize,
) {
    let mut rng = XofRng::from_seed(crs_seed);
    let mut tmp = [0u8; 32];
    for rnd in 0..n_rounds {
        let rp = read_round_plan(state, rnd);
        if rnd < target_rnd {
            for _ in 0..rp.rank_a {
                rng.fill(&mut tmp);
            }
            if rp.commit_t {
                for _ in 0..rp.rank_o {
                    rng.fill(&mut tmp);
                }
            }
            if rp.commit_h {
                for _ in 0..rp.rank_o {
                    rng.fill(&mut tmp);
                }
            }
        } else {
            for r in 0..rp.rank_a {
                rng.fill(&mut tmp);
                write_xof(state, OFF_A_RNGS + r * XOF_SLOT_BYTES, &XofRng::from_seed(tmp));
            }
            if rp.commit_t {
                for o in 0..rp.rank_o {
                    rng.fill(&mut tmp);
                    write_xof(
                        state,
                        OFF_BT_RNGS + o * XOF_SLOT_BYTES,
                        &XofRng::from_seed(tmp),
                    );
                }
            }
            if rp.commit_h {
                for o in 0..rp.rank_o {
                    rng.fill(&mut tmp);
                    write_xof(
                        state,
                        OFF_BH_RNGS + o * XOF_SLOT_BYTES,
                        &XofRng::from_seed(tmp),
                    );
                }
            }
            return;
        }
    }
}

#[inline(never)]
fn next_ring_coeff_into(rng: &mut XofRng, out: &mut Ring71Coeff) {
    for slot in &mut out.0 {
        *slot = rng.fp();
    }
}

/// Evaluate folded RHS `<l_f, z>` using zero-NTT sparse short-challenge multiplies!
#[inline(never)]
fn eval_folded_rhs_from_proof(
    state: &[u8],
    raw_proof: &[u8],
    h_off: usize,
    arity: usize,
    rhs: &Ring71Coeff,
    out: &mut Ring71Coeff,
) -> Result<(), OuterLabError> {
    *out = *rhs;
    let mut h_elem = Ring71Coeff::ZERO;
    let mut cs_a = Ring71Coeff::ZERO;
    let mut cs_b = Ring71Coeff::ZERO;
    let mut tmp1 = Ring71Coeff::ZERO;
    let mut tmp2 = Ring71Coeff::ZERO;
    let mut idx = 0usize;
    for a in 1..arity {
        read_wire_ring_at(raw_proof, h_off + idx * RING71_WIRE_BYTES, &mut h_elem)?;
        read_ring_raw(state, OFF_CS + a * RING71_RAW_BYTES, &mut cs_a)?;
        if !h_elem.mul_short_chal_into(&cs_a, &mut tmp1)
            || !tmp1.mul_short_chal_into(&cs_a, &mut tmp2)
        {
            return Err(OuterLabError::CorruptState);
        }
        tmp2.sub_into(&h_elem, &mut tmp1);
        out.add_assign(&tmp1);
        idx += 1;
    }
    for a in 0..arity {
        if a > 0 {
            read_ring_raw(state, OFF_CS + a * RING71_RAW_BYTES, &mut cs_a)?;
        }
        for b in (a + 1)..arity {
            read_wire_ring_at(raw_proof, h_off + idx * RING71_WIRE_BYTES, &mut h_elem)?;
            read_ring_raw(state, OFF_CS + b * RING71_RAW_BYTES, &mut cs_b)?;
            if !h_elem.mul_short_chal_into(&cs_b, &mut tmp1) {
                return Err(OuterLabError::CorruptState);
            }
            if a == 0 {
                out.add_assign(&tmp1);
            } else {
                if !tmp1.mul_short_chal_into(&cs_a, &mut tmp2) {
                    return Err(OuterLabError::CorruptState);
                }
                out.add_assign(&tmp2);
            }
            idx += 1;
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Initialization & Zero-Copy State Setup

pub fn proof_buffer_digest(proof_buf: &[u8]) -> [u8; 32] {
    hashv(&[b"dreggference/zclb-proof/v1", proof_buf]).to_bytes()
}

fn write_common_plan_layout(
    state: &mut [u8],
    authority: &[u8; 32],
    proof_digest: &[u8; 32],
    proof_len: usize,
    raw_proof_off: usize,
    crs_seed: &[u8; 32],
    plan: &OuterLabPlan,
    offsets: &[RoundOffsets; MAX_ROUNDS],
    final_off: usize,
) -> Result<(), OuterLabError> {
    let (total_bytes, max_lane, max_next, max_neg_ca, max_neg_hc) =
        plan.required_state_bytes().ok_or(OuterLabError::Shape)?;
    if state.len() < total_bytes {
        return Err(OuterLabError::AccountTooSmall);
    }
    state[..OFF_ROUNDS].fill(0);

    let lane_off = FIXED_HEADER_LEN;
    let lane_next_off = lane_off + max_lane * RING71_RAW_BYTES;
    let neg_ca_off = lane_next_off + max_next * RING71_RAW_BYTES;
    let neg_hc_off = neg_ca_off + max_neg_ca * RING71_RAW_BYTES;

    state[OFF_MAGIC..OFF_MAGIC + 4].copy_from_slice(&ZCLB_STATE_MAGIC);
    state[OFF_TRANSCRIPT_VERSION] = 1;
    state[OFF_ROUND] = 0;
    state[OFF_VERIFIED] = 0;
    state[OFF_N_ROUNDS] = plan.n_rounds as u8;
    state[OFF_AUTHORITY..OFF_AUTHORITY + 32].copy_from_slice(authority);
    state[OFF_PROOF_DIGEST..OFF_PROOF_DIGEST + 32].copy_from_slice(proof_digest);
    state[OFF_CRS_SEED..OFF_CRS_SEED + 32].copy_from_slice(crs_seed);

    set_u32(state, OFF_N0, plan.n0 as u32);
    set_u32(state, OFF_MAX_LANE_RINGS, max_lane as u32);
    set_u32(state, OFF_MAX_NEXT_RINGS, max_next as u32);
    let rp0 = plan.rounds[0];
    set_u32(state, OFF_LANE_LEN, (rp0.arity * rp0.bw) as u32);
    set_u32(state, OFF_LANE_NEXT_LEN, 0);
    set_u32(state, OFF_RAW_PROOF_OFF, raw_proof_off as u32);
    set_u32(state, OFF_FINAL_OFF, final_off as u32);
    set_u32(state, OFF_PROOF_LEN, proof_len as u32);
    set_u32(state, OFF_STEP_COUNT, 0);
    set_u32(state, OFF_NEXT_RING, 0);
    set_u32(state, OFF_LANE_OFFSET, lane_off as u32);
    set_u32(state, OFF_LANE_NEXT_OFFSET, lane_next_off as u32);
    set_u32(state, OFF_NEG_CA_OFFSET, neg_ca_off as u32);
    set_u32(state, OFF_NEG_HC_OFFSET, neg_hc_off as u32);
    set_u32(state, OFF_MAX_NEG_CA, max_neg_ca as u32);
    set_u32(state, OFF_MAX_NEG_HC, max_neg_hc as u32);
    set_u128(state, OFF_IN_BOUND_SQ, plan.in_bound_sq);

    for i in 0..plan.n_rounds {
        write_round_plan(state, i, &plan.rounds[i]);
        write_round_offset(state, i, &offsets[i]);
    }
    Ok(())
}

/// Initialize a Zero-Copy PDA verification session for a standalone `OuterLabStatement || raw_proof`
/// buffer (e.g., `tests/fixtures/ring71_outer_lab_r1.bin` or `ring71_outer_lab_r2.bin`).
#[inline(never)]
pub fn init_standalone_olab(
    state: &mut [u8],
    authority: &[u8; 32],
    proof_digest: &[u8; 32],
    proof_buf: &[u8],
) -> Result<(), OuterLabError> {
    let mut cur = proof_buf;
    let magic = take_slice(&mut cur, 4).ok_or(OuterLabError::InvalidStatement)?;
    if magic != OLAB_STMT_MAGIC {
        return Err(OuterLabError::InvalidStatement);
    }
    let crs_seed: [u8; 32] = take_slice(&mut cur, 32)
        .ok_or(OuterLabError::InvalidStatement)?
        .try_into()
        .unwrap();
    let lane_seed: [u8; 32] = take_slice(&mut cur, 32)
        .ok_or(OuterLabError::InvalidStatement)?
        .try_into()
        .unwrap();
    let proto_len = take_u16(&mut cur).ok_or(OuterLabError::InvalidStatement)? as usize;
    if proto_len > 64 {
        return Err(OuterLabError::InvalidStatement);
    }
    let protocol = take_slice(&mut cur, proto_len).ok_or(OuterLabError::InvalidStatement)?;
    let rhs_bytes: &[u8; RING71_WIRE_BYTES] = take_slice(&mut cur, RING71_WIRE_BYTES)
        .ok_or(OuterLabError::InvalidStatement)?
        .try_into()
        .unwrap();
    let mut rhs = Ring71Coeff::ZERO;
    if !Ring71Coeff::from_wire_bytes_into(rhs_bytes, &mut rhs) {
        return Err(OuterLabError::InvalidStatement);
    }
    let mut plan = OuterLabPlan {
        n0: 0,
        in_bound_sq: 0,
        n_rounds: 0,
        rounds: [OuterRoundPlan::default(); MAX_ROUNDS],
    };
    if !OuterLabPlan::read_from_into(&mut cur, &mut plan) {
        return Err(OuterLabError::InvalidStatement);
    }
    let raw_proof_off = proof_buf.len() - cur.len();
    let (offsets, final_off) = index_proof_rounds(&plan, cur)?;

    write_common_plan_layout(
        state,
        authority,
        proof_digest,
        proof_buf.len(),
        raw_proof_off,
        &crs_seed,
        &plan,
        &offsets,
        final_off,
    )?;

    // Canonical statement digest matching `dreggference-wire::outer_lab_statement_digest`.
    let mut stmt_h = TurboShake256::new(0x33);
    stmt_h
        .absorb(b"dreggference/olab-stmt/v1")
        .absorb(&proof_buf[..raw_proof_off]);
    let stmt_digest = stmt_h.digest32();

    state[OFF_MODE] = MODE_STANDALONE_OLAB;
    state[OFF_PHASE] = PHASE_INIT_LANE;
    state[OFF_STMT_DIGEST..OFF_STMT_DIGEST + 32].copy_from_slice(&stmt_digest);
    state[OFF_LANE_SEED..OFF_LANE_SEED + 32].copy_from_slice(&lane_seed);

    let tr = Transcript::outer_lab(protocol, &crs_seed, &lane_seed, rhs_bytes);
    write_transcript(state, &tr);
    write_ring_raw(state, OFF_RHS, &rhs);
    write_xof(state, OFF_LANE_RNG, &XofRng::from_seed(lane_seed));
    Ok(())
}

#[inline(never)]
fn precompute_eq_lo_into_state(state: &mut [u8], v_w: usize, r_pt: &[Ext5]) {
    // Little-endian order: `r_pt[0]` is bit 0 (`idx & 1`), matching `build_eq_table`!
    // Uses `v1 = val * r`, `v0 = val - v1` (1 mul per pair instead of 2, and `mul_s3` when `r in S_3`!).
    let lo_bits = v_w.min(8);
    state[OFF_EQ_LO_CACHE..OFF_EQ_LO_CACHE + 40].copy_from_slice(&Ext5::ONE.to_bytes());
    let mut cur_len = 1usize;
    for b in 0..lo_bits {
        let r = r_pt[b];
        let is_s3 = r.0[3] == Fp::ZERO && r.0[4] == Fp::ZERO;
        let r_s3 = [r.0[0], r.0[1], r.0[2]];
        for j in 0..cur_len {
            let o_src = OFF_EQ_LO_CACHE + j * 40;
            let val = Ext5::from_canonical_bytes(&state[o_src..o_src + 40]).unwrap();
            let v1 = if is_s3 { val.mul_s3(&r_s3) } else { val * r };
            let v0 = val - v1;
            let o1 = OFF_EQ_LO_CACHE + (j + cur_len) * 40;
            state[o_src..o_src + 40].copy_from_slice(&v0.to_bytes());
            state[o1..o1 + 40].copy_from_slice(&v1.to_bytes());
        }
        cur_len <<= 1;
    }
}

#[inline(never)]
fn init_open_transcript_and_traces(
    state: &mut [u8],
    expected_weight_commit_root: &[u8; 32],
    r_pt: &[Ext5],
    w_eval: Ext5,
    trace_y_slice: &[u8],
) -> Result<(), OuterLabError> {
    let mut tr = Transcript::new(b"dreggference-static-w-open-v1");
    tr.absorb(b"wopen/commit", expected_weight_commit_root);
    tr.absorb_ext(b"wopen/point", r_pt);
    tr.absorb(b"wopen/eval", &w_eval.to_bytes());

    let mut trace_elem = Ring71Coeff::ZERO;
    for m in 0..5 {
        let off = m * RING71_WIRE_BYTES;
        let arr: &[u8; RING71_WIRE_BYTES] = trace_y_slice[off..off + RING71_WIRE_BYTES]
            .try_into()
            .unwrap();
        if !Ring71Coeff::from_wire_bytes_into(arr, &mut trace_elem) {
            return Err(OuterLabError::InvalidStatement);
        }
        if trace_elem.trace() != w_eval.0[m] {
            return Err(OuterLabError::OpeningTraceMismatch);
        }
        tr.absorb(b"wopen/trace", arr);
    }

    let mut rhs = Ring71Coeff::ZERO;
    for m in 0..5 {
        let g = sample_deg2_71(&mut tr, b"wopen/gamma", &(m as u32).to_le_bytes());
        for k in 0..3 {
            set_u64(state, OFF_OPEN_GAMMAS + (m * 3 + k) * 8, g[k].value());
        }
        let off = m * RING71_WIRE_BYTES;
        let arr: &[u8; RING71_WIRE_BYTES] = trace_y_slice[off..off + RING71_WIRE_BYTES]
            .try_into()
            .unwrap();
        let _ = Ring71Coeff::from_wire_bytes_into(arr, &mut trace_elem);
        add_mul_deg2_into(&mut rhs, &trace_elem, &g);
    }

    write_transcript(state, &tr);
    write_ring_raw(state, OFF_RHS, &rhs);
    Ok(())
}

/// Initialize a Zero-Copy PDA static-weight opening verification chained directly from a
/// verified Batched `PTQ1_0` Sumcheck `(weight_commit_root, v_w, r_pt, w_eval)`.
#[inline(never)]
pub fn init_static_weight_opening(
    state: &mut [u8],
    authority: &[u8; 32],
    expected_weight_commit_root: &[u8; 32],
    v_w: usize,
    r_pt: &[Ext5],
    w_eval: Ext5,
    proof_digest: &[u8; 32],
    proof_buf: &[u8],
) -> Result<(), OuterLabError> {
    if v_w == 0 || v_w > MAX_SUMCHECK_VARS || r_pt.len() != v_w {
        return Err(OuterLabError::InvalidStatement);
    }
    let mut cur = proof_buf;
    let magic = take_slice(&mut cur, 4).ok_or(OuterLabError::InvalidStatement)?;
    if magic != WOPEN_STMT_MAGIC {
        return Err(OuterLabError::InvalidStatement);
    }
    let crs_seed: [u8; 32] = take_slice(&mut cur, 32)
        .ok_or(OuterLabError::InvalidStatement)?
        .try_into()
        .unwrap();
    let trace_y_slice =
        take_slice(&mut cur, 5 * RING71_WIRE_BYTES).ok_or(OuterLabError::InvalidStatement)?;
    let mut plan = OuterLabPlan {
        n0: 0,
        in_bound_sq: 0,
        n_rounds: 0,
        rounds: [OuterRoundPlan::default(); MAX_ROUNDS],
    };
    if !OuterLabPlan::read_from_into(&mut cur, &mut plan) {
        return Err(OuterLabError::InvalidStatement);
    }
    let expected_n0 = (1usize << v_w).div_ceil(DEG71);
    if plan.n0 != expected_n0 {
        return Err(OuterLabError::InvalidStatement);
    }
    let weights = take_slice(&mut cur, 2 << v_w).ok_or(OuterLabError::Shape)?;
    let raw_proof_off = proof_buf.len() - cur.len();
    let (offsets, final_off) = index_proof_rounds(&plan, cur)?;

    // Verify static weight commitment root against round 0's Ajtai commitment `t_msg`!
    let rp0 = plan.rounds[0];
    let t0_rings = if rp0.commit_t {
        rp0.rank_o
    } else {
        rp0.arity * rp0.rank_a
    };
    let t0_bytes = cur
        .get(offsets[0].t_off..offsets[0].t_off + t0_rings * RING71_WIRE_BYTES)
        .ok_or(OuterLabError::Shape)?;
    let actual_root = static_weight_commit_root(&crs_seed, &plan, t0_bytes, weights);
    if actual_root != *expected_weight_commit_root {
        return Err(OuterLabError::WrongStaticCommitment);
    }

    write_common_plan_layout(
        state,
        authority,
        proof_digest,
        proof_buf.len(),
        raw_proof_off,
        &crs_seed,
        &plan,
        &offsets,
        final_off,
    )?;

    state[OFF_MODE] = MODE_STATIC_WEIGHT_OPENING;
    state[OFF_TRANSCRIPT_VERSION] = 2;
    state[OFF_JL_P_VALS..OFF_JL_P_VALS + 40].fill(0);
    state[OFF_PHASE] = PHASE_INIT_LANE_FROM_EQ;
    state[OFF_V_W] = v_w as u8;
    state[OFF_STMT_DIGEST..OFF_STMT_DIGEST + 32].copy_from_slice(expected_weight_commit_root);
    state[OFF_W_EVAL..OFF_W_EVAL + 40].copy_from_slice(&w_eval.to_bytes());
    for (i, &r) in r_pt.iter().enumerate() {
        let o = OFF_R_PT + i * 40;
        state[o..o + 40].copy_from_slice(&r.to_bytes());
    }

    init_open_transcript_and_traces(
        state,
        expected_weight_commit_root,
        r_pt,
        w_eval,
        trace_y_slice,
    )?;
    precompute_eq_lo_into_state(state, v_w, r_pt);
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Zero-Copy Streaming Step Dispatcher

/// Execute one bounded deterministic verification step directly in-place on `state`
/// against the pinned immutable `proof_buf`. Returns `Ok(true)` once fully verified!
#[inline(never)]
pub fn step_zero_copy(
    state: &mut [u8],
    proof_digest: &[u8; 32],
    proof_buf: &[u8],
    work_budget: usize,
) -> Result<bool, OuterLabError> {
    if state.len() < FIXED_HEADER_LEN
        || state[OFF_MAGIC..OFF_MAGIC + 4] != ZCLB_STATE_MAGIC
        || state[OFF_TRANSCRIPT_VERSION] != if state[OFF_MODE] == MODE_STATIC_WEIGHT_OPENING { 2 } else { 1 }
    {
        return Err(OuterLabError::CorruptState);
    }
    let proof_len = get_u32(state, OFF_PROOF_LEN) as usize;
    if proof_buf.len() != proof_len {
        return Err(OuterLabError::ProofDigestMismatch);
    }
    if proof_digest != &state[OFF_PROOF_DIGEST..OFF_PROOF_DIGEST + 32] {
        return Err(OuterLabError::ProofDigestMismatch);
    }
    let raw_proof_off = get_u32(state, OFF_RAW_PROOF_OFF) as usize;
    let raw_proof = proof_buf
        .get(raw_proof_off..)
        .ok_or(OuterLabError::CorruptState)?;

    let budget = work_budget.max(1);
    let phase = state[OFF_PHASE];
    if phase == PHASE_VERIFIED {
        return Ok(true);
    }

    let done = match phase {
        PHASE_INIT_LANE => step_init_lane(state, budget)?,
        PHASE_INIT_LANE_FROM_EQ => step_init_lane_from_eq(state, proof_buf, budget)?,
        PHASE_INIT_AND_JL => step_init_and_jl(state, raw_proof)?,
        PHASE_JL_BETA => step_jl_beta(state, raw_proof)?,
        PHASE_JL_COMBINE => step_jl_combine(state, budget)?,
        PHASE_ROUND_FOLD_INIT => step_round_fold_init(state, raw_proof)?,
        PHASE_ROUND_FOLD_COLS => step_round_fold_cols(state, budget)?,
        PHASE_FINAL_INIT => step_final_init(state, raw_proof)?,
        PHASE_FINAL_UNPACK => step_final_unpack(state, raw_proof, budget)?,
        PHASE_FINAL_COLS => step_final_cols(state, budget)?,
        _ => return Err(OuterLabError::CorruptState),
    };

    let steps = get_u32(state, OFF_STEP_COUNT).saturating_add(1);
    set_u32(state, OFF_STEP_COUNT, steps);
    Ok(done)
}

#[inline(never)]
fn step_init_lane(state: &mut [u8], budget: usize) -> Result<bool, OuterLabError> {
    let n0 = get_u32(state, OFF_N0) as usize;
    let lane_off = get_u32(state, OFF_LANE_OFFSET) as usize;
    let mut next_ring = get_u32(state, OFF_NEXT_RING) as usize;
    let mut rng = read_xof(state, OFF_LANE_RNG)?;
    let mut ring = Ring71Coeff::ZERO;

    let step_rings = (budget * 16).min(n0.saturating_sub(next_ring));
    for _ in 0..step_rings {
        next_ring_coeff_into(&mut rng, &mut ring);
        write_ring_raw(state, lane_off + next_ring * RING71_RAW_BYTES, &ring);
        next_ring += 1;
    }

    set_u32(state, OFF_NEXT_RING, next_ring as u32);
    write_xof(state, OFF_LANE_RNG, &rng);

    if next_ring == n0 {
        // Zero any padding rings `n0 .. arity * bw` directly in-place.
        let lane_len = get_u32(state, OFF_LANE_LEN) as usize;
        if lane_len > n0 {
            let start = lane_off + n0 * RING71_RAW_BYTES;
            let end = lane_off + lane_len * RING71_RAW_BYTES;
            state[start..end].fill(0);
        }
        state[OFF_PHASE] = PHASE_INIT_AND_JL;
    }
    Ok(false)
}

#[inline(never)]
fn eval_eq_hi(state: &[u8], v_w: usize, lo_bits: usize, hi_idx: usize) -> Ext5 {
    let mut acc = Ext5::ONE;
    for b in lo_bits..v_w {
        let o = OFF_R_PT + b * 40;
        let r = Ext5::from_canonical_bytes(&state[o..o + 40]).unwrap();
        let bit = ((hi_idx >> (b - lo_bits)) & 1) == 1;
        let is_s3 = r.0[3] == Fp::ZERO && r.0[4] == Fp::ZERO;
        if is_s3 {
            let r_s3 = if bit {
                [r.0[0], r.0[1], r.0[2]]
            } else {
                [Fp::ONE - r.0[0], -r.0[1], -r.0[2]]
            };
            acc = acc.mul_s3(&r_s3);
        } else if bit {
            acc *= r;
        } else {
            acc *= Ext5::ONE - r;
        }
    }
    acc
}

#[inline(never)]
fn fold_5_limbs_from_scratch_into_lane(
    state: &mut [u8],
    lane_off: usize,
    ring_idx: usize,
    gammas: &[[Fp; 3]; 5],
) {
    let mut w_limb = [Fp::ZERO; DEG71];
    let mut dual_tmp = Ring71Coeff::ZERO;
    let mut acc = [0u128; DEG71];
    for m in 0..5 {
        let base = OFF_JL_BLK_WS + m * RING71_RAW_BYTES;
        for k in 0..DEG71 {
            w_limb[k] = Fp::from_canonical(get_u64(state, base + k * 8)).unwrap();
        }
        Ring71Coeff::coeff_dual_into(&w_limb, &mut dual_tmp);
        add_mul_deg2_acc(&mut acc, &dual_tmp, &gammas[m]);
    }
    for k in 0..DEG71 {
        dual_tmp.0[k] = Fp::from_u128(acc[k]);
    }
    write_ring_raw(state, lane_off + ring_idx * RING71_RAW_BYTES, &dual_tmp);
}

/// Streaming `lane_0[i] = sum_{m=0..4} open_gammas[m] * coeff_dual(eq_limb_m(r_pt, 70*i..70*i+70))`.
#[inline(never)]
fn step_init_lane_from_eq(
    state: &mut [u8],
    proof: &[u8],
    budget: usize,
) -> Result<bool, OuterLabError> {
    let n0 = get_u32(state, OFF_N0) as usize;
    let v_w = state[OFF_V_W] as usize;
    let total_weights = 1usize << v_w;
    let end = get_u32(state, OFF_RAW_PROOF_OFF) as usize;
    let start = end
        .checked_sub(total_weights * 2)
        .ok_or(OuterLabError::Shape)?;
    let weights = proof.get(start..end).ok_or(OuterLabError::Shape)?;
    // This scratch region is reused by JL only after the entire opening lane is built.
    let mut value = Ext5::from_canonical_bytes(&state[OFF_JL_P_VALS..OFF_JL_P_VALS + 40])
        .ok_or(OuterLabError::CorruptState)?;
    let lo_bits = v_w.min(8);
    let lo_mask = (1usize << lo_bits) - 1;
    let lane_off = get_u32(state, OFF_LANE_OFFSET) as usize;
    let mut next_ring = get_u32(state, OFF_NEXT_RING) as usize;

    let mut gammas = [[Fp::ZERO; 3]; 5];
    for m in 0..5 {
        for k in 0..3 {
            gammas[m][k] =
                Fp::from_canonical(get_u64(state, OFF_OPEN_GAMMAS + (m * 3 + k) * 8)).unwrap();
        }
    }

    let mut cached_hi_idx = usize::MAX;
    let mut cached_hi_val = Ext5::ONE;

    let step_rings = (budget * 4).min(n0.saturating_sub(next_ring));
    for _ in 0..step_rings {
        let base_idx = next_ring * DEG71;
        // Stage 5 limb vectors (5 * 560 = 2,800 B) directly in unused `OFF_JL_BLK_WS` (3,264 B)!
        for k in 0..DEG71 {
            let idx = base_idx + k;
            let ev = if idx < total_weights {
                let hi_idx = idx >> lo_bits;
                if hi_idx != cached_hi_idx {
                    cached_hi_val = eval_eq_hi(state, v_w, lo_bits, hi_idx);
                    cached_hi_idx = hi_idx;
                }
                let lo_off = OFF_EQ_LO_CACHE + (idx & lo_mask) * 40;
                let lo_val = Ext5::from_canonical_bytes(&state[lo_off..lo_off + 40]).unwrap();
                if v_w <= 8 {
                    lo_val
                } else {
                    cached_hi_val * lo_val
                }
            } else {
                Ext5::ZERO
            };
            if idx < total_weights {
                let w = i16::from_le_bytes([weights[2 * idx], weights[2 * idx + 1]]);
                if !(-128..=128).contains(&w) {
                    return Err(OuterLabError::InvalidStatement);
                }
                value += ev.mul_base(Fp::from_signed(i64::from(w)));
            }
            for m in 0..5 {
                set_u64(state, OFF_JL_BLK_WS + m * RING71_RAW_BYTES + k * 8, ev.0[m].value());
            }
        }
        fold_5_limbs_from_scratch_into_lane(state, lane_off, next_ring, &gammas);
        next_ring += 1;
    }

    set_u32(state, OFF_NEXT_RING, next_ring as u32);
    state[OFF_JL_P_VALS..OFF_JL_P_VALS + 40].copy_from_slice(&value.to_bytes());
    if next_ring == n0 {
        if state[OFF_W_EVAL..OFF_W_EVAL + 40] != value.to_bytes() {
            return Err(OuterLabError::OpeningTraceMismatch);
        }
        let lane_len = get_u32(state, OFF_LANE_LEN) as usize;
        if lane_len > n0 {
            let start = lane_off + n0 * RING71_RAW_BYTES;
            let end = lane_off + lane_len * RING71_RAW_BYTES;
            state[start..end].fill(0);
        }
        state[OFF_PHASE] = PHASE_INIT_AND_JL;
    }
    Ok(false)
}

#[inline(never)]
fn step_init_and_jl(state: &mut [u8], raw_proof: &[u8]) -> Result<bool, OuterLabError> {
    let rnd = state[OFF_ROUND] as usize;
    let n_rounds = state[OFF_N_ROUNDS] as usize;
    let rp = read_round_plan(state, rnd);
    let ro = read_round_offset(state, rnd);
    let target_len = rp.arity.checked_mul(rp.bw).ok_or(OuterLabError::Shape)?;
    let cur_len = get_u32(state, OFF_LANE_LEN) as usize;
    let lane_off = get_u32(state, OFF_LANE_OFFSET) as usize;
    if cur_len < target_len {
        let start = lane_off + cur_len * RING71_RAW_BYTES;
        let end = lane_off + target_len * RING71_RAW_BYTES;
        state[start..end].fill(0);
        set_u32(state, OFF_LANE_LEN, target_len as u32);
    }

    let mut tr = read_transcript(state)?;
    if rnd == 0 {
        let mut rounds = [OuterRoundPlan::default(); MAX_ROUNDS];
        for i in 0..n_rounds {
            rounds[i] = read_round_plan(state, i);
        }
        let plan = OuterLabPlan {
            n0: get_u32(state, OFF_N0) as usize,
            in_bound_sq: get_u128(state, OFF_IN_BOUND_SQ),
            n_rounds,
            rounds,
        };
        let mut plan_buf = [0u8; PLAN_TRANSCRIPT_MAX_BYTES];
        let plan_len = plan.write_transcript_bytes(&mut plan_buf);
        tr.absorb(b"olab/plan", &plan_buf[..plan_len]);
    }

    let mut tmp_ring = Ring71Coeff::ZERO;
    if rp.commit_t {
        tr.absorb(b"olab/u1-rnd", &round_label(rnd, rp.rank_o));
        for r in 0..rp.rank_o {
            let off = ro.t_off + r * RING71_WIRE_BYTES;
            read_wire_ring_at(raw_proof, off, &mut tmp_ring)?;
            tr.absorb(b"olab/u1", &raw_proof[off..off + RING71_WIRE_BYTES]);
        }
    } else {
        tr.absorb(b"olab/t-rnd", &round_label(rnd, rp.arity));
        for idx in 0..(rp.arity * rp.rank_a) {
            let off = ro.t_off + idx * RING71_WIRE_BYTES;
            read_wire_ring_at(raw_proof, off, &mut tmp_ring)?;
            tr.absorb(b"olab/t", &raw_proof[off..off + RING71_WIRE_BYTES]);
        }
    }

    tr.absorb(b"lab/jl", &round_label(rnd, 0));
    for i in 0..4 {
        set_u64(state, OFF_JL_SEED + i * 8, tr.next_u64());
    }

    let proj_bytes = raw_proof
        .get(ro.proj_off..ro.proj_off + ro.proj_len)
        .ok_or(OuterLabError::Shape)?;
    let norm_sq = unpack_wide_into_jl_p(proj_bytes, state)?;
    if norm_sq > rp.in_bound_sq.saturating_mul(256) {
        return Err(OuterLabError::JlProjectionBound);
    }

    tr.absorb(b"olab/jl-proj-rnd", &round_label(rnd, 0));
    tr.absorb(b"olab/jl-proj", proj_bytes);

    write_transcript(state, &tr);
    state[OFF_JL_COPY_IDX] = 0;
    state[OFF_PHASE] = PHASE_JL_BETA;
    Ok(false)
}

#[inline(never)]
fn step_jl_beta(state: &mut [u8], raw_proof: &[u8]) -> Result<bool, OuterLabError> {
    let rnd = state[OFF_ROUND] as usize;
    let ro = read_round_offset(state, rnd);
    let mut tr = read_transcript(state)?;
    let mut v = Ring71Coeff::ZERO;

    // 1 JL trace copy per step (~335k CU/tx, well under 1.0M CU!).
    let t = state[OFF_JL_COPY_IDX] as usize;
    if t >= JL_COPIES {
        return Err(OuterLabError::CorruptState);
    }
    let mut target = Fp::ZERO;
    for j in 0..JL_ROWS {
        let b = tr.challenge_fp();
        set_u64(state, OFF_JL_BETAS + (t * JL_ROWS + j) * 8, b.value());
        let pj = i64::from_le_bytes(
            state[OFF_JL_P_VALS + j * 8..OFF_JL_P_VALS + j * 8 + 8]
                .try_into()
                .unwrap(),
        );
        target += fp_from_signed(pj) * b;
    }
    read_wire_ring_at(raw_proof, ro.trace_off + t * RING71_WIRE_BYTES, &mut v)?;
    if v.trace() != target {
        return Err(OuterLabError::JlTraceMismatch);
    }
    let next_copy = t + 1;
    state[OFF_JL_COPY_IDX] = next_copy as u8;

    if next_copy == JL_COPIES {
        // Exact `6f918e3` transcript ordering: absorb ALL 3 `trace_elems` non-interleaved before `gammas`.
        for ti in 0..JL_COPIES {
            let off = ro.trace_off + ti * RING71_WIRE_BYTES;
            tr.absorb(b"olab/jl-tr-rnd", &round_label(rnd, ti));
            tr.absorb(b"olab/jl-tr", &raw_proof[off..off + RING71_WIRE_BYTES]);
        }
        let mut rhs = Ring71Coeff::ZERO;
        read_ring_raw(state, OFF_RHS, &mut rhs)?;
        for ti in 0..JL_COPIES {
            let off = ro.trace_off + ti * RING71_WIRE_BYTES;
            read_wire_ring_at(raw_proof, off, &mut v)?;
            let g = sample_deg2_71(&mut tr, b"olab/jl_gamma", &round_label(rnd, 0x100 + ti));
            for k in 0..3 {
                set_u64(state, OFF_JL_GAMMAS + (ti * 3 + k) * 8, g[k].value());
            }
            add_mul_deg2_into(&mut rhs, &v, &g);
        }
        write_ring_raw(state, OFF_RHS, &rhs);
        set_u32(state, OFF_JL_NEXT_BLK, 0);
        state[OFF_JL_NEXT_QUAD] = 0;
        set_u32(state, OFF_JL_RING_IDX, 0);
        state[OFF_JL_PENDING_LEN] = 0;
        state[OFF_PHASE] = PHASE_JL_COMBINE;
    }

    write_transcript(state, &tr);
    Ok(false)
}

#[inline(never)]
fn flush_jl_ring_into_lane(
    state: &mut [u8],
    lane_off: usize,
    ring_idx: usize,
    src_off: usize,
    gammas: &[[Fp; 3]; JL_COPIES],
) {
    let mut dual_tmp = Ring71Coeff::ZERO;
    let mut acc = [0u128; DEG71];
    let mut w_ring = [Fp::ZERO; DEG71];
    for t in 0..JL_COPIES {
        for k in 0..DEG71 {
            let v = get_u64(state, src_off + k * 24 + t * 8);
            w_ring[k] = Fp::from_canonical(v).unwrap();
        }
        Ring71Coeff::coeff_dual_into(&w_ring, &mut dual_tmp);
        add_mul_deg2_acc(&mut acc, &dual_tmp, &gammas[t]);
    }
    let mut delta = Ring71Coeff::ZERO;
    for k in 0..DEG71 {
        delta.0[k] = Fp::from_u128(acc[k]);
    }
    add_ring_raw(state, lane_off + ring_idx * RING71_RAW_BYTES, &delta);
}

#[inline(never)]
fn step_jl_combine(state: &mut [u8], budget: usize) -> Result<bool, OuterLabError> {
    let rnd = state[OFF_ROUND] as usize;
    let n_rounds = state[OFF_N_ROUNDS] as usize;
    let rp = read_round_plan(state, rnd);
    let total_rings = rp.arity * rp.bw;
    let total_coeffs = total_rings * DEG71;
    let total_blks = total_coeffs.div_ceil(JL_BLOCK_COEFFS);
    let lane_off = get_u32(state, OFF_LANE_OFFSET) as usize;

    let jl_seed = [
        get_u64(state, OFF_JL_SEED),
        get_u64(state, OFF_JL_SEED + 8),
        get_u64(state, OFF_JL_SEED + 16),
        get_u64(state, OFF_JL_SEED + 24),
    ];
    let mut gammas = [[Fp::ZERO; 3]; JL_COPIES];
    for t in 0..JL_COPIES {
        for k in 0..3 {
            gammas[t][k] =
                Fp::from_canonical(get_u64(state, OFF_JL_GAMMAS + (t * 3 + k) * 8)).unwrap();
        }
    }

    let mut next_blk = get_u32(state, OFF_JL_NEXT_BLK) as usize;
    let mut next_quad = state[OFF_JL_NEXT_QUAD] as usize;
    let mut ring_idx = get_u32(state, OFF_JL_RING_IDX) as usize;
    let mut pending_len = state[OFF_JL_PENDING_LEN] as usize;

    // `budget` units of 16 quads (budget=2 => 32 quads; budget=3 => 48 quads ~725k CU/tx!).
    let mut quads_left = budget.saturating_mul(16);
    while quads_left > 0 && next_blk < total_blks {
        let c_start = next_blk * JL_BLOCK_COEFFS;
        let n_coeffs = JL_BLOCK_COEFFS.min(total_coeffs - c_start);
        if next_quad == 0 {
            state[OFF_JL_BLK_WS..OFF_JL_BLK_WS + n_coeffs * 24].fill(0);
        }
        let take_q = quads_left.min(JL_QUADS - next_quad);
        jl_combine_quad_range_in_place(
            state,
            &jl_seed,
            next_blk,
            next_quad,
            next_quad + take_q,
            n_coeffs,
        );
        next_quad += take_q;
        quads_left -= take_q;

        if next_quad == JL_QUADS {
            let mut pos = 0usize;
            while pos < n_coeffs {
                let need = DEG71 - pending_len;
                let take = need.min(n_coeffs - pos);
                if pending_len == 0 && take == DEG71 {
                    flush_jl_ring_into_lane(
                        state,
                        lane_off,
                        ring_idx,
                        OFF_JL_BLK_WS + pos * 24,
                        &gammas,
                    );
                    ring_idx += 1;
                } else {
                    let src = OFF_JL_BLK_WS + pos * 24;
                    let dst = OFF_JL_PENDING + pending_len * 24;
                    state.copy_within(src..src + take * 24, dst);
                    pending_len += take;
                    if pending_len == DEG71 {
                        flush_jl_ring_into_lane(state, lane_off, ring_idx, OFF_JL_PENDING, &gammas);
                        ring_idx += 1;
                        pending_len = 0;
                    }
                }
                pos += take;
            }
            next_quad = 0;
            next_blk += 1;
        }
    }

    set_u32(state, OFF_JL_NEXT_BLK, next_blk as u32);
    state[OFF_JL_NEXT_QUAD] = next_quad as u8;
    set_u32(state, OFF_JL_RING_IDX, ring_idx as u32);
    state[OFF_JL_PENDING_LEN] = pending_len as u8;

    if next_blk == total_blks {
        if ring_idx != total_rings || pending_len != 0 {
            return Err(OuterLabError::CorruptState);
        }
        state[OFF_PHASE] = if rnd + 1 == n_rounds {
            PHASE_FINAL_INIT
        } else {
            PHASE_ROUND_FOLD_INIT
        };
    }
    Ok(false)
}

#[inline(never)]
fn fold_init_absorb_and_sample(
    state: &mut [u8],
    raw_proof: &[u8],
    rnd: usize,
    rp: &OuterRoundPlan,
    ro: &RoundOffsets,
) -> Result<(), OuterLabError> {
    let mut tr = read_transcript(state)?;
    let mut tmp_ring = Ring71Coeff::ZERO;

    if rp.commit_h {
        tr.absorb(b"olab/u2-rnd", &round_label(rnd, rp.rank_o));
        for r in 0..rp.rank_o {
            let off = ro.h_off + r * RING71_WIRE_BYTES;
            read_wire_ring_at(raw_proof, off, &mut tmp_ring)?;
            tr.absorb(b"olab/u2", &raw_proof[off..off + RING71_WIRE_BYTES]);
        }
    } else {
        tr.absorb(b"olab/h-rnd", &round_label(rnd, rp.num_h()));
        for r in 0..rp.num_h() {
            let off = ro.h_off + r * RING71_WIRE_BYTES;
            read_wire_ring_at(raw_proof, off, &mut tmp_ring)?;
            tr.absorb(b"olab/h", &raw_proof[off..off + RING71_WIRE_BYTES]);
        }
    }

    write_ring_raw(state, OFF_CS, &Ring71Coeff::one());
    for b in 1..rp.arity {
        sample_chal71_28_9_into(&mut tr, b"olab/fold", &round_label(rnd, b), &mut tmp_ring);
        write_ring_raw(state, OFF_CS + b * RING71_RAW_BYTES, &tmp_ring);
    }

    // Store `alpha` in `OFF_RHS_F` (unused during non-final rounds) and `alpha_ntt` in `OFF_A_ACC`!
    sample_uniform71_into(&mut tr, &round_label(rnd, 0x200), &mut tmp_ring);
    write_ring_raw(state, OFF_RHS_F, &tmp_ring);
    write_transcript(state, &tr);

    let mut alpha_ntt = [Fp::ZERO; NTT71_LEN];
    crt_forward_into(&tmp_ring.0, &mut alpha_ntt);
    write_ntt_raw(state, OFF_A_ACC, &alpha_ntt);
    Ok(())
}

#[inline(never)]
fn fold_init_rhs_base(
    state: &mut [u8],
    raw_proof: &[u8],
    rp: &OuterRoundPlan,
    ro: &RoundOffsets,
) -> Result<(), OuterLabError> {
    if rp.commit_h {
        state.copy_within(OFF_RHS..OFF_RHS + RING71_RAW_BYTES, OFF_RHS_NEXT);
    } else {
        let mut rhs = Ring71Coeff::ZERO;
        let mut rhs_next = Ring71Coeff::ZERO;
        read_ring_raw(state, OFF_RHS, &mut rhs)?;
        eval_folded_rhs_from_proof(state, raw_proof, ro.h_off, rp.arity, &rhs, &mut rhs_next)?;
        write_ring_raw(state, OFF_RHS_NEXT, &rhs_next);
    }
    Ok(())
}

/// Multiply `cur` (stored in `OFF_RHS_F`) by `alpha_ntt` (stored in `OFF_A_ACC`), saving `cur_ntt` into `dst_ntt_off`!
#[inline(never)]
fn fold_init_store_and_advance_cur(state: &mut [u8], dst_ntt_off: usize) -> Result<(), OuterLabError> {
    let mut cur = Ring71Coeff::ZERO;
    read_ring_raw(state, OFF_RHS_F, &mut cur)?;
    let mut cur_ntt = [Fp::ZERO; NTT71_LEN];
    crt_forward_into(&cur.0, &mut cur_ntt);
    write_ntt_raw(state, dst_ntt_off, &cur_ntt);
    for s in 0..NTT71_LEN {
        let a_s = Fp::from_canonical(get_u64(state, OFF_A_ACC + s * 8)).unwrap();
        cur_ntt[s] *= a_s;
    }
    crt_reduce_into(&cur_ntt, &mut cur.0);
    write_ring_raw(state, OFF_RHS_F, &cur);
    Ok(())
}

/// Compute `rhs_next += wire_ring(raw_proof[off]) * ntt_in_state(ntt_off)`.
#[inline(never)]
fn fold_init_add_wire_mul_ntt(
    state: &mut [u8],
    raw_proof: &[u8],
    wire_off: usize,
    ntt_off: usize,
) -> Result<(), OuterLabError> {
    let mut elem = Ring71Coeff::ZERO;
    read_wire_ring_at(raw_proof, wire_off, &mut elem)?;
    let mut tmp_ntt = [Fp::ZERO; NTT71_LEN];
    crt_forward_into(&elem.0, &mut tmp_ntt);
    for s in 0..NTT71_LEN {
        let w_s = Fp::from_canonical(get_u64(state, ntt_off + s * 8)).unwrap();
        tmp_ntt[s] *= w_s;
    }
    crt_reduce_into(&tmp_ntt, &mut elem.0);
    add_ring_raw(state, OFF_RHS_NEXT, &elem);
    Ok(())
}

#[inline(never)]
fn fold_init_neg_ca_for_r(
    state: &mut [u8],
    raw_proof: &[u8],
    rp: &OuterRoundPlan,
    ro: &RoundOffsets,
    r: usize,
) -> Result<(), OuterLabError> {
    let mut cur = Ring71Coeff::ZERO;
    read_ring_raw(state, OFF_RHS_F, &mut cur)?;
    if rp.commit_t {
        let neg_ca_off = get_u32(state, OFF_NEG_CA_OFFSET) as usize;
        let mut prod = Ring71Coeff::ZERO;
        let mut cs_b = Ring71Coeff::ZERO;
        cur.neg_into(&mut prod);
        write_ring_raw(state, neg_ca_off + r * RING71_RAW_BYTES, &prod);
        for b in 1..rp.arity {
            read_ring_raw(state, OFF_CS + b * RING71_RAW_BYTES, &mut cs_b)?;
            if !cur.mul_short_chal_into(&cs_b, &mut prod) {
                return Err(OuterLabError::CorruptState);
            }
            for c in &mut prod.0 {
                *c = -*c;
            }
            write_ring_raw(
                state,
                neg_ca_off + (b * rp.rank_a + r) * RING71_RAW_BYTES,
                &prod,
            );
        }
    } else {
        let mut t_fold = Ring71Coeff::ZERO;
        let mut tmp_ring = Ring71Coeff::ZERO;
        let mut cs_b = Ring71Coeff::ZERO;
        read_wire_ring_at(raw_proof, ro.t_off + r * RING71_WIRE_BYTES, &mut t_fold)?;
        for b in 1..rp.arity {
            read_wire_ring_at(
                raw_proof,
                ro.t_off + (b * rp.rank_a + r) * RING71_WIRE_BYTES,
                &mut tmp_ring,
            )?;
            read_ring_raw(state, OFF_CS + b * RING71_RAW_BYTES, &mut cs_b)?;
            Ring71Coeff::add_mul_short_chal_assign(&mut t_fold, &tmp_ring, &cs_b);
        }
        // Save `t_fold` in `OFF_LANE_ACC`? No, multiply directly using `OFF_ALPHA_A_NTT + r` after storing!
        write_ring_raw(state, OFF_JL_BLK_WS, &t_fold);
    }
    fold_init_store_and_advance_cur(state, OFF_ALPHA_A_NTT + r * RING71_NTT_BYTES)?;
    if !rp.commit_t {
        let mut t_fold = Ring71Coeff::ZERO;
        read_ring_raw(state, OFF_JL_BLK_WS, &mut t_fold)?;
        let mut tmp_ntt = [Fp::ZERO; NTT71_LEN];
        crt_forward_into(&t_fold.0, &mut tmp_ntt);
        let ntt_off = OFF_ALPHA_A_NTT + r * RING71_NTT_BYTES;
        for s in 0..NTT71_LEN {
            let w_s = Fp::from_canonical(get_u64(state, ntt_off + s * 8)).unwrap();
            tmp_ntt[s] *= w_s;
        }
        crt_reduce_into(&tmp_ntt, &mut t_fold.0);
        add_ring_raw(state, OFF_RHS_NEXT, &t_fold);
    }
    Ok(())
}

#[inline(never)]
fn fold_init_neg_hc(state: &mut [u8], arity: usize) -> Result<(), OuterLabError> {
    let neg_hc_off = get_u32(state, OFF_NEG_HC_OFFSET) as usize;
    let one = Ring71Coeff::one();
    let mut h_idx = 0usize;
    let mut cs_a = Ring71Coeff::ZERO;
    let mut cs_b = Ring71Coeff::ZERO;
    let mut prod = Ring71Coeff::ZERO;
    for a in 1..arity {
        read_ring_raw(state, OFF_CS + a * RING71_RAW_BYTES, &mut cs_a)?;
        if !cs_a.mul_short_chal_into(&cs_a, &mut prod) {
            return Err(OuterLabError::CorruptState);
        }
        prod.0[0] -= one.0[0];
        for c in &mut prod.0 {
            *c = -*c;
        }
        write_ring_raw(state, neg_hc_off + h_idx * RING71_RAW_BYTES, &prod);
        h_idx += 1;
    }
    for a in 0..arity {
        if a > 0 {
            read_ring_raw(state, OFF_CS + a * RING71_RAW_BYTES, &mut cs_a)?;
        }
        for b in (a + 1)..arity {
            read_ring_raw(state, OFF_CS + b * RING71_RAW_BYTES, &mut cs_b)?;
            if a == 0 {
                cs_b.neg_into(&mut prod);
            } else {
                if !cs_a.mul_short_chal_into(&cs_b, &mut prod) {
                    return Err(OuterLabError::CorruptState);
                }
                for c in &mut prod.0 {
                    *c = -*c;
                }
            }
            write_ring_raw(state, neg_hc_off + h_idx * RING71_RAW_BYTES, &prod);
            h_idx += 1;
        }
    }
    Ok(())
}

#[inline(never)]
fn step_round_fold_init(state: &mut [u8], raw_proof: &[u8]) -> Result<bool, OuterLabError> {
    let rnd = state[OFF_ROUND] as usize;
    let n_rounds = state[OFF_N_ROUNDS] as usize;
    if rnd + 1 >= n_rounds {
        return Err(OuterLabError::CorruptState);
    }
    let rp = read_round_plan(state, rnd);
    let ro = read_round_offset(state, rnd);
    let stage = state[OFF_FOLD_INIT_STAGE];
    let mut idx = get_u32(state, OFF_NEXT_COL) as usize;

    // Fine-grained row-chunked fold initialization so EVERY tx stays < 700k CU even at rank=16!
    match stage {
        0 => {
            fold_init_absorb_and_sample(state, raw_proof, rnd, &rp, &ro)?;
            state[OFF_FOLD_INIT_STAGE] = 1;
            set_u32(state, OFF_NEXT_COL, 0);
        }
        1 => {
            fold_init_rhs_base(state, raw_proof, &rp, &ro)?;
            state[OFF_FOLD_INIT_STAGE] = 2;
            set_u32(state, OFF_NEXT_COL, 0);
        }
        2 => {
            let end = (idx + 2).min(rp.rank_a);
            for r in idx..end {
                fold_init_neg_ca_for_r(state, raw_proof, &rp, &ro, r)?;
            }
            idx = end;
            if idx == rp.rank_a {
                state[OFF_FOLD_INIT_STAGE] = 3;
                set_u32(state, OFF_NEXT_COL, 0);
            } else {
                set_u32(state, OFF_NEXT_COL, idx as u32);
            }
        }
        3 => {
            if rp.commit_t {
                let end = (idx + 2).min(rp.rank_o);
                for r in idx..end {
                    let ntt_off = OFF_ALPHA_BT_NTT + r * RING71_NTT_BYTES;
                    fold_init_store_and_advance_cur(state, ntt_off)?;
                    fold_init_add_wire_mul_ntt(
                        state,
                        raw_proof,
                        ro.t_off + r * RING71_WIRE_BYTES,
                        ntt_off,
                    )?;
                }
                idx = end;
                if idx == rp.rank_o {
                    state[OFF_FOLD_INIT_STAGE] = 4;
                    set_u32(state, OFF_NEXT_COL, 0);
                } else {
                    set_u32(state, OFF_NEXT_COL, idx as u32);
                }
            } else {
                state[OFF_FOLD_INIT_STAGE] = 4;
                set_u32(state, OFF_NEXT_COL, 0);
            }
        }
        4 => {
            if rp.commit_h && idx < rp.rank_o {
                let end = (idx + 2).min(rp.rank_o);
                for r in idx..end {
                    let ntt_off = OFF_ALPHA_BH_NTT + r * RING71_NTT_BYTES;
                    fold_init_store_and_advance_cur(state, ntt_off)?;
                    fold_init_add_wire_mul_ntt(
                        state,
                        raw_proof,
                        ro.h_off + r * RING71_WIRE_BYTES,
                        ntt_off,
                    )?;
                }
                idx = end;
                set_u32(state, OFF_NEXT_COL, idx as u32);
                if idx < rp.rank_o {
                    return Ok(false);
                }
            }
            if rp.commit_h {
                fold_init_neg_hc(state, rp.arity)?;
            }
            let mut crs_seed = [0u8; 32];
            crs_seed.copy_from_slice(&state[OFF_CRS_SEED..OFF_CRS_SEED + 32]);
            derive_round_crs_rngs_into_state(state, crs_seed, n_rounds, rnd);

            state[OFF_FOLD_INIT_STAGE] = 0;
            set_u32(state, OFF_NEXT_COL, 0);
            set_u32(state, OFF_LANE_NEXT_LEN, rp.n_out() as u32);
            state[OFF_PHASE] = PHASE_ROUND_FOLD_COLS;
        }
        _ => return Err(OuterLabError::CorruptState),
    }
    Ok(false)
}

/// Accumulate `sum_{row < count} rng[row].next_ring() * cached_ntt[row]` directly into
/// `state[OFF_LANE_ACC]` and reduce into `out_ring` (only 1 NTT array + 1 Ring on stack!).
#[inline(never)]
fn fold_accumulate_crs_rows(
    state: &mut [u8],
    rng_base: usize,
    ntt_base: usize,
    count: usize,
    out_ring: &mut Ring71Coeff,
) -> Result<(), OuterLabError> {
    state[OFF_LANE_ACC..OFF_LANE_ACC + RING71_NTT_BYTES].fill(0);
    let mut tmp_ntt = [Fp::ZERO; NTT71_LEN];
    let mut mat_elem = Ring71Coeff::ZERO;
    for r in 0..count {
        let rng_off = rng_base + r * XOF_SLOT_BYTES;
        let mut rng = read_xof(state, rng_off)?;
        next_ring_coeff_into(&mut rng, &mut mat_elem);
        write_xof(state, rng_off, &rng);
        crt_forward_into(&mat_elem.0, &mut tmp_ntt);
        let w_off = ntt_base + r * RING71_NTT_BYTES;
        for s in 0..NTT71_LEN {
            let w_s = Fp::from_canonical(get_u64(state, w_off + s * 8)).unwrap();
            let cur = Fp::from_canonical(get_u64(state, OFF_LANE_ACC + s * 8)).unwrap();
            set_u64(state, OFF_LANE_ACC + s * 8, (cur + tmp_ntt[s] * w_s).value());
        }
    }
    read_ntt_raw(state, OFF_LANE_ACC, &mut tmp_ntt)?;
    crt_reduce_into(&tmp_ntt, &mut out_ring.0);
    Ok(())
}

#[inline(never)]
fn fold_col_z(
    state: &mut [u8],
    lane_off: usize,
    lane_next_off: usize,
    idx: usize,
    bw: usize,
    arity: usize,
    rank_a: usize,
) -> Result<(), OuterLabError> {
    let mut out_ring = Ring71Coeff::ZERO;
    fold_accumulate_crs_rows(state, OFF_A_RNGS, OFF_ALPHA_A_NTT, rank_a, &mut out_ring)?;
    let mut tmp_ring = Ring71Coeff::ZERO;
    let mut cs_b = Ring71Coeff::ZERO;
    read_ring_raw(state, lane_off + idx * RING71_RAW_BYTES, &mut tmp_ring)?;
    out_ring.add_assign(&tmp_ring);
    for b in 1..arity {
        read_ring_raw(state, lane_off + (b * bw + idx) * RING71_RAW_BYTES, &mut tmp_ring)?;
        read_ring_raw(state, OFF_CS + b * RING71_RAW_BYTES, &mut cs_b)?;
        Ring71Coeff::add_mul_short_chal_assign(&mut out_ring, &tmp_ring, &cs_b);
    }
    write_ring_raw(state, lane_next_off + idx * RING71_RAW_BYTES, &out_ring);
    Ok(())
}

#[inline(never)]
fn fold_col_outer(
    state: &mut [u8],
    lane_next_off: usize,
    idx: usize,
    rng_base: usize,
    ntt_base: usize,
    rank_o: usize,
    neg_off: usize,
    radix_d: Fp,
) -> Result<(), OuterLabError> {
    let mut out_ring = Ring71Coeff::ZERO;
    fold_accumulate_crs_rows(state, rng_base, ntt_base, rank_o, &mut out_ring)?;
    let mut tmp_ring = Ring71Coeff::ZERO;
    read_ring_raw(state, neg_off, &mut tmp_ring)?;
    out_ring.add_scaled_assign(&tmp_ring, radix_d);
    write_ring_raw(state, lane_next_off + idx * RING71_RAW_BYTES, &out_ring);
    Ok(())
}

#[inline(never)]
fn step_round_fold_cols(state: &mut [u8], budget: usize) -> Result<bool, OuterLabError> {
    let rnd = state[OFF_ROUND] as usize;
    let rp = read_round_plan(state, rnd);
    let bw = rp.bw;
    let len_t = rp.len_t_digits();
    let n_out = rp.n_out();

    let lane_off = get_u32(state, OFF_LANE_OFFSET) as usize;
    let lane_next_off = get_u32(state, OFF_LANE_NEXT_OFFSET) as usize;
    let neg_ca_off = get_u32(state, OFF_NEG_CA_OFFSET) as usize;
    let neg_hc_off = get_u32(state, OFF_NEG_HC_OFFSET) as usize;

    let mut next_col = get_u32(state, OFF_NEXT_COL) as usize;
    let run_cols = budget.min(n_out.saturating_sub(next_col));

    for _ in 0..run_cols {
        let idx = next_col;
        if idx < bw {
            fold_col_z(state, lane_off, lane_next_off, idx, bw, rp.arity, rp.rank_a)?;
        } else if idx < bw + len_t {
            let col = idx - bw;
            let ring_idx = col / rp.digits;
            let d = col % rp.digits;
            let radix_d = Fp::new(1u64 << (rp.digit_bits as usize * d));
            fold_col_outer(
                state,
                lane_next_off,
                idx,
                OFF_BT_RNGS,
                OFF_ALPHA_BT_NTT,
                rp.rank_o,
                neg_ca_off + ring_idx * RING71_RAW_BYTES,
                radix_d,
            )?;
        } else {
            let col = idx - bw - len_t;
            let ring_idx = col / rp.digits;
            let d = col % rp.digits;
            let radix_d = Fp::new(1u64 << (rp.digit_bits as usize * d));
            fold_col_outer(
                state,
                lane_next_off,
                idx,
                OFF_BH_RNGS,
                OFF_ALPHA_BH_NTT,
                rp.rank_o,
                neg_hc_off + ring_idx * RING71_RAW_BYTES,
                radix_d,
            )?;
        }
        next_col += 1;
    }

    set_u32(state, OFF_NEXT_COL, next_col as u32);
    if next_col == n_out {
        state.copy_within(OFF_RHS_NEXT..OFF_RHS_NEXT + RING71_RAW_BYTES, OFF_RHS);
        let copy_bytes = n_out * RING71_RAW_BYTES;
        state.copy_within(lane_next_off..lane_next_off + copy_bytes, lane_off);
        set_u32(state, OFF_LANE_LEN, n_out as u32);
        state[OFF_ROUND] = (rnd + 1) as u8;
        state[OFF_PHASE] = PHASE_INIT_AND_JL;
    }
    Ok(false)
}

#[inline(never)]
fn step_final_init(state: &mut [u8], raw_proof: &[u8]) -> Result<bool, OuterLabError> {
    let rnd = state[OFF_ROUND] as usize;
    let n_rounds = state[OFF_N_ROUNDS] as usize;
    let rp = read_round_plan(state, rnd);
    let ro = read_round_offset(state, rnd);
    if rp.commit_t || rp.commit_h || rnd + 1 != n_rounds {
        return Err(OuterLabError::Shape);
    }

    let stage = state[OFF_FOLD_INIT_STAGE];
    if stage == 0 {
        let mut tr = read_transcript(state)?;
        let mut tmp_ring = Ring71Coeff::ZERO;
        tr.absorb(b"olab/h-rnd", &round_label(rnd, rp.num_h()));
        for r in 0..rp.num_h() {
            let off = ro.h_off + r * RING71_WIRE_BYTES;
            read_wire_ring_at(raw_proof, off, &mut tmp_ring)?;
            tr.absorb(b"olab/h", &raw_proof[off..off + RING71_WIRE_BYTES]);
        }

        write_ring_raw(state, OFF_CS, &Ring71Coeff::one());
        for b in 1..rp.arity {
            sample_chal71_28_9_into(&mut tr, b"olab/fold", &round_label(rnd, b), &mut tmp_ring);
            write_ring_raw(state, OFF_CS + b * RING71_RAW_BYTES, &tmp_ring);
        }
        write_transcript(state, &tr);
        state[OFF_FOLD_INIT_STAGE] = 1;
        return Ok(false);
    }
    if stage == 1 {
        let mut rhs = Ring71Coeff::ZERO;
        read_ring_raw(state, OFF_RHS, &mut rhs)?;
        let mut rhs_f = Ring71Coeff::ZERO;
        eval_folded_rhs_from_proof(state, raw_proof, ro.h_off, rp.arity, &rhs, &mut rhs_f)?;
        write_ring_raw(state, OFF_RHS_F, &rhs_f);
        state[OFF_FOLD_INIT_STAGE] = 2;
        return Ok(false);
    }

    // Stage 2: compute `expected_t[0..rank_a]` in `OFF_ALPHA_BT_NTT` + init streaming `FinalUnpack`!
    let mut tmp_ring = Ring71Coeff::ZERO;
    let mut cs_b = Ring71Coeff::ZERO;
    let mut acc = Ring71Coeff::ZERO;
    for r in 0..rp.rank_a {
        read_wire_ring_at(raw_proof, ro.t_off + r * RING71_WIRE_BYTES, &mut acc)?;
        for b in 1..rp.arity {
            read_wire_ring_at(
                raw_proof,
                ro.t_off + (b * rp.rank_a + r) * RING71_WIRE_BYTES,
                &mut tmp_ring,
            )?;
            read_ring_raw(state, OFF_CS + b * RING71_RAW_BYTES, &mut cs_b)?;
            Ring71Coeff::add_mul_short_chal_assign(&mut acc, &tmp_ring, &cs_b);
        }
        write_ring_raw(state, OFF_ALPHA_BT_NTT + r * RING71_RAW_BYTES, &acc);
    }

    let final_off = get_u32(state, OFF_FINAL_OFF) as usize;
    let final_bytes = raw_proof.get(final_off..).ok_or(OuterLabError::Shape)?;
    let (&mode, body) = final_bytes.split_first().ok_or(OuterLabError::Shape)?;
    let count = rp.bw.checked_mul(DEG71).ok_or(OuterLabError::Shape)?;

    if mode == 0x80 {
        let (&width, flat_body) = body.split_first().ok_or(OuterLabError::Shape)?;
        if !(2..=WIDE_MAX_BITS as u8).contains(&width)
            || flat_body.len()
                != count
                    .checked_mul(width as usize)
                    .ok_or(OuterLabError::Shape)?
                    .div_ceil(8)
        {
            return Err(OuterLabError::Shape);
        }
        state[OFF_UNPACK_MODE] = 0x80;
        state[OFF_UNPACK_WIDTH] = width;
        set_u32(state, OFF_UNPACK_BYTE_POS, 2);
    } else if mode <= 61 {
        if count
            .checked_mul(mode as usize + 1)
            .ok_or(OuterLabError::Shape)?
            .div_ceil(8)
            > body.len()
        {
            return Err(OuterLabError::Shape);
        }
        state[OFF_UNPACK_MODE] = mode;
        state[OFF_UNPACK_WIDTH] = 0;
        set_u32(state, OFF_UNPACK_BYTE_POS, 1);
    } else {
        return Err(OuterLabError::Shape);
    }

    state[OFF_FOLD_INIT_STAGE] = 0;
    set_u32(state, OFF_UNPACK_ELEM, 0);
    set_u128(state, OFF_UNPACK_NORM_SQ, 0);
    set_u128(state, OFF_UNPACK_BIT_ACC, 0);
    set_u32(state, OFF_UNPACK_BIT_N, 0);
    set_u64(state, OFF_UNPACK_MAX_ABS, 0);
    set_u64(state, OFF_UNPACK_MAX_U, 0);
    state[OFF_UNPACK_GR_QSUM..OFF_UNPACK_GR_QSUM + 62 * 8].fill(0);
    state[OFF_PHASE] = PHASE_FINAL_UNPACK;
    Ok(false)
}

/// Chunked, zero-heap, bit-exact `unpack_l2_witness` streaming directly into `z_coeffs`
/// (reusing the `lane_next` region in the Zero-Copy PDA!).
#[inline(never)]
fn step_final_unpack(
    state: &mut [u8],
    raw_proof: &[u8],
    budget: usize,
) -> Result<bool, OuterLabError> {
    let rnd = state[OFF_ROUND] as usize;
    let n_rounds = state[OFF_N_ROUNDS] as usize;
    let rp = read_round_plan(state, rnd);
    let count = rp.bw.checked_mul(DEG71).ok_or(OuterLabError::Shape)?;
    let final_off = get_u32(state, OFF_FINAL_OFF) as usize;
    let final_bytes = raw_proof.get(final_off..).ok_or(OuterLabError::Shape)?;
    let z_base = get_u32(state, OFF_LANE_NEXT_OFFSET) as usize;

    let mode = state[OFF_UNPACK_MODE];
    let width = state[OFF_UNPACK_WIDTH] as u32;
    let mut elem = get_u32(state, OFF_UNPACK_ELEM) as usize;
    let mut norm_sq = get_u128(state, OFF_UNPACK_NORM_SQ);
    let mut acc = get_u128(state, OFF_UNPACK_BIT_ACC);
    let mut n = get_u32(state, OFF_UNPACK_BIT_N);
    let mut byte_pos = get_u32(state, OFF_UNPACK_BYTE_POS) as usize;
    let mut max_abs = get_u64(state, OFF_UNPACK_MAX_ABS);
    let mut max_u = get_u64(state, OFF_UNPACK_MAX_U);

    let mut qsum = [0u64; 62];
    for kk in 0..62 {
        qsum[kk] = get_u64(state, OFF_UNPACK_GR_QSUM + kk * 8);
    }

    // Process `budget * 500` coefficients per step (~180k-450k CU/tx!).
    let step_elems = (budget * 500).min(count.saturating_sub(elem));

    if mode == 0x80 {
        let mask = if width == 64 {
            u128::from(u64::MAX)
        } else {
            (1u128 << width) - 1
        };
        let shift = 128 - width;
        for _ in 0..step_elems {
            while n < width {
                if byte_pos >= final_bytes.len() {
                    return Err(OuterLabError::Shape);
                }
                acc |= (final_bytes[byte_pos] as u128) << n;
                byte_pos += 1;
                n += 8;
            }
            let v = (((acc & mask) << shift) as i128 >> shift) as i64;
            acc >>= width;
            n -= width;
            let u = zigzag_encode(v).ok_or(OuterLabError::Shape)?;
            let a = v.unsigned_abs();
            if a > max_abs {
                max_abs = a;
            }
            if u > max_u {
                max_u = u;
            }
            norm_sq = norm_sq.saturating_add((a as u128).saturating_mul(a as u128));
            let bl = (64 - u.leading_zeros() as usize).min(62);
            for kk in 0..bl {
                qsum[kk] = qsum[kk].saturating_add(u >> kk);
            }
            let z_off = z_base + (elem / DEG71) * RING71_RAW_BYTES + (elem % DEG71) * 8;
            set_u64(state, z_off, fp_from_signed(v).value());
            elem += 1;
        }
    } else {
        let k = mode as u32;
        let mask = if k == 0 { 0 } else { (1u128 << k) - 1 };
        let max_q = (1u64 << (63 - k)) - 1;
        for _ in 0..step_elems {
            let rem = if k > 0 {
                while n < k {
                    if byte_pos >= final_bytes.len() {
                        return Err(OuterLabError::Shape);
                    }
                    acc |= (final_bytes[byte_pos] as u128) << n;
                    byte_pos += 1;
                    n += 8;
                }
                let r = (acc & mask) as u64;
                acc >>= k;
                n -= k;
                r
            } else {
                0
            };
            let mut q = 0u64;
            loop {
                if n == 0 {
                    if byte_pos >= final_bytes.len() {
                        return Err(OuterLabError::Shape);
                    }
                    acc = final_bytes[byte_pos] as u128;
                    byte_pos += 1;
                    n = 8;
                }
                if acc == 0 {
                    q = q.checked_add(n as u64).ok_or(OuterLabError::Shape)?;
                    if q > max_q {
                        return Err(OuterLabError::Shape);
                    }
                    n = 0;
                } else {
                    let tz = acc.trailing_zeros();
                    q = q.checked_add(tz as u64).ok_or(OuterLabError::Shape)?;
                    if q > max_q {
                        return Err(OuterLabError::Shape);
                    }
                    acc >>= tz + 1;
                    n -= tz + 1;
                    break;
                }
            }
            let u = (q << k) | rem;
            let v = zigzag_decode(u);
            let a = v.unsigned_abs();
            if a >= (1u64 << 62) {
                return Err(OuterLabError::Shape);
            }
            if a > max_abs {
                max_abs = a;
            }
            if u > max_u {
                max_u = u;
            }
            norm_sq = norm_sq.saturating_add((a as u128).saturating_mul(a as u128));
            let bl = (64 - u.leading_zeros() as usize).min(62);
            for kk in 0..bl {
                qsum[kk] = qsum[kk].saturating_add(u >> kk);
            }
            let z_off = z_base + (elem / DEG71) * RING71_RAW_BYTES + (elem % DEG71) * 8;
            set_u64(state, z_off, fp_from_signed(v).value());
            elem += 1;
        }
    }

    set_u32(state, OFF_UNPACK_ELEM, elem as u32);
    set_u128(state, OFF_UNPACK_NORM_SQ, norm_sq);
    set_u128(state, OFF_UNPACK_BIT_ACC, acc);
    set_u32(state, OFF_UNPACK_BIT_N, n);
    set_u32(state, OFF_UNPACK_BYTE_POS, byte_pos as u32);
    set_u64(state, OFF_UNPACK_MAX_ABS, max_abs);
    set_u64(state, OFF_UNPACK_MAX_U, max_u);
    for kk in 0..62 {
        set_u64(state, OFF_UNPACK_GR_QSUM + kk * 8, qsum[kk]);
    }

    if elem == count {
        // Strict canonical termination + optimality check!
        if acc != 0 || byte_pos != final_bytes.len() {
            return Err(OuterLabError::Shape);
        }
        let k_max = (64 - max_u.leading_zeros()).min(61) as usize;
        let mut best_k = 0u8;
        let mut best_bits = u64::MAX;
        for kk in 0..=k_max {
            let base = (count as u64).saturating_mul(kk as u64 + 1);
            let total = qsum[kk].saturating_add(base);
            if total < best_bits {
                best_bits = total;
                best_k = kk as u8;
            }
        }
        let gr_len = 1 + (best_bits as usize).div_ceil(8);
        let flat_width = final_width(max_abs);
        if flat_width > WIDE_MAX_BITS {
            return Err(OuterLabError::Shape);
        }
        let flat_len = 1 + (count * flat_width as usize).div_ceil(8);
        if mode == 0x80 {
            if flat_width != width || final_bytes.len() - 1 != flat_len || flat_len + 1 >= gr_len {
                return Err(OuterLabError::Shape);
            }
        } else if best_k != mode || final_bytes.len() != gr_len || flat_len + 1 < gr_len {
            return Err(OuterLabError::Shape);
        }
        if norm_sq > rp.out_bound_sq {
            return Err(OuterLabError::FinalL2Bound);
        }

        // Prepare `FinalCols`: derive final round CRS RNGs and zero `lane_acc` + `a_acc`.
        let mut crs_seed = [0u8; 32];
        crs_seed.copy_from_slice(&state[OFF_CRS_SEED..OFF_CRS_SEED + 32]);
        derive_round_crs_rngs_into_state(state, crs_seed, n_rounds, rnd);
        state[OFF_LANE_ACC..OFF_LANE_ACC + RING71_NTT_BYTES].fill(0);
        state[OFF_A_ACC..OFF_A_ACC + rp.rank_a * RING71_NTT_BYTES].fill(0);
        set_u32(state, OFF_NEXT_COL, 0);
        state[OFF_PHASE] = PHASE_FINAL_COLS;
    }
    Ok(false)
}

#[inline(never)]
fn final_col_process_one(
    state: &mut [u8],
    lane_off: usize,
    z_base: usize,
    j: usize,
    bw: usize,
    arity: usize,
    rank_a: usize,
) -> Result<(), OuterLabError> {
    let mut tmp_coeff = Ring71Coeff::ZERO;
    let mut tmp_ntt = [Fp::ZERO; NTT71_LEN];

    // 1. Compute `z_ntt` and store in unused `OFF_ALPHA_BH_NTT` slot!
    read_ring_raw(state, z_base + j * RING71_RAW_BYTES, &mut tmp_coeff)?;
    crt_forward_into(&tmp_coeff.0, &mut tmp_ntt);
    write_ntt_raw(state, OFF_ALPHA_BH_NTT, &tmp_ntt);

    // 2. Fold `lf[j]` in power basis (ZERO NTTs), transform to `tmp_ntt`, and accumulate into `OFF_LANE_ACC`!
    {
        let mut tmp_coeff2 = Ring71Coeff::ZERO;
        let mut cs_b = Ring71Coeff::ZERO;
        read_ring_raw(state, lane_off + j * RING71_RAW_BYTES, &mut tmp_coeff)?;
        for b in 1..arity {
            read_ring_raw(state, lane_off + (b * bw + j) * RING71_RAW_BYTES, &mut tmp_coeff2)?;
            read_ring_raw(state, OFF_CS + b * RING71_RAW_BYTES, &mut cs_b)?;
            Ring71Coeff::add_mul_short_chal_assign(&mut tmp_coeff, &tmp_coeff2, &cs_b);
        }
    }
    crt_forward_into(&tmp_coeff.0, &mut tmp_ntt);
    for s in 0..NTT71_LEN {
        let z_s = Fp::from_canonical(get_u64(state, OFF_ALPHA_BH_NTT + s * 8)).unwrap();
        let cur = Fp::from_canonical(get_u64(state, OFF_LANE_ACC + s * 8)).unwrap();
        set_u64(state, OFF_LANE_ACC + s * 8, (cur + tmp_ntt[s] * z_s).value());
    }

    // 3. Accumulate `a_acc[r] += A[r, j] * z_ntt` directly in-place in PDA!
    for r in 0..rank_a {
        let rng_off = OFF_A_RNGS + r * XOF_SLOT_BYTES;
        let mut rng = read_xof(state, rng_off)?;
        next_ring_coeff_into(&mut rng, &mut tmp_coeff);
        write_xof(state, rng_off, &rng);
        crt_forward_into(&tmp_coeff.0, &mut tmp_ntt);

        let acc_off = OFF_A_ACC + r * RING71_NTT_BYTES;
        for s in 0..NTT71_LEN {
            let z_s = Fp::from_canonical(get_u64(state, OFF_ALPHA_BH_NTT + s * 8)).unwrap();
            let cur = Fp::from_canonical(get_u64(state, acc_off + s * 8)).unwrap();
            set_u64(state, acc_off + s * 8, (cur + tmp_ntt[s] * z_s).value());
        }
    }
    Ok(())
}

#[inline(never)]
fn finish_final_checks(state: &mut [u8], rank_a: usize) -> Result<(), OuterLabError> {
    let mut acc_ntt = [Fp::ZERO; NTT71_LEN];
    let mut got = Ring71Coeff::ZERO;
    let mut expected = Ring71Coeff::ZERO;

    read_ntt_raw(state, OFF_LANE_ACC, &mut acc_ntt)?;
    crt_reduce_into(&acc_ntt, &mut got.0);
    read_ring_raw(state, OFF_RHS_F, &mut expected)?;
    if got != expected {
        return Err(OuterLabError::LinearLane);
    }
    for r in 0..rank_a {
        read_ntt_raw(state, OFF_A_ACC + r * RING71_NTT_BYTES, &mut acc_ntt)?;
        crt_reduce_into(&acc_ntt, &mut got.0);
        read_ring_raw(state, OFF_ALPHA_BT_NTT + r * RING71_RAW_BYTES, &mut expected)?;
        if got != expected {
            return Err(OuterLabError::AjtaiCommitment);
        }
    }
    state[OFF_PHASE] = PHASE_VERIFIED;
    state[OFF_VERIFIED] = 1;
    Ok(())
}

#[inline(never)]
fn step_final_cols(state: &mut [u8], budget: usize) -> Result<bool, OuterLabError> {
    let rnd = state[OFF_ROUND] as usize;
    let rp = read_round_plan(state, rnd);
    let bw = rp.bw;
    let lane_off = get_u32(state, OFF_LANE_OFFSET) as usize;
    let z_base = get_u32(state, OFF_LANE_NEXT_OFFSET) as usize;

    let mut next_col = get_u32(state, OFF_NEXT_COL) as usize;
    if next_col == bw {
        finish_final_checks(state, rp.rank_a)?;
        return Ok(true);
    }
    let remaining = bw.checked_sub(next_col).ok_or(OuterLabError::CorruptState)?;
    let run_cols = budget.min(remaining);

    for _ in 0..run_cols {
        final_col_process_one(state, lane_off, z_base, next_col, bw, rp.arity, rp.rank_a)?;
        next_col += 1;
    }

    set_u32(state, OFF_NEXT_COL, next_col as u32);
    Ok(false)
}

// ---------------------------------------------------------------------------------------------
// Slice cursor helpers

fn take_slice<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    if cur.len() < n {
        return None;
    }
    let (h, t) = cur.split_at(n);
    *cur = t;
    Some(h)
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
    Some(u16::from_le_bytes(take_slice(cur, 2)?.try_into().ok()?))
}

fn take_u32(cur: &mut &[u8]) -> Option<u32> {
    Some(u32::from_le_bytes(take_slice(cur, 4)?.try_into().ok()?))
}

fn take_u128(cur: &mut &[u8]) -> Option<u128> {
    Some(u128::from_le_bytes(take_slice(cur, 16)?.try_into().ok()?))
}

/// Unused helper guard: keep `ring_mul_into` cleanly available for callers.
#[allow(dead_code)]
fn _keep_ring_mul(
    a: &Ring71Coeff,
    b: &Ring71Coeff,
    x: &mut [Fp; NTT71_LEN],
    y: &mut [Fp; NTT71_LEN],
    o: &mut Ring71Coeff,
) {
    ring_mul_into(a, b, x, y, o);
}

#[cfg(test)]
mod transcript_tests {
    use super::*;

    #[test]
    fn eight_round_transcript_encodes_the_final_bound() {
        let mut plan = OuterLabPlan {
            n0: 8,
            in_bound_sq: 1,
            n_rounds: MAX_ROUNDS,
            rounds: [OuterRoundPlan::default(); MAX_ROUNDS],
        };
        plan.rounds[MAX_ROUNDS - 1].out_bound_sq = 17;
        let mut encoded = [0; PLAN_TRANSCRIPT_MAX_BYTES];
        assert_eq!(plan.write_transcript_bytes(&mut encoded), 464);
        assert_eq!(encoded[448..], 17u128.to_le_bytes());
    }
}

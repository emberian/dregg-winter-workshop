// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Stateful, chunkable `#![no_std]` `Ring71 + OuterLab` verifier (`OuterLabVerifyState`),
//! byte-exact with `dsig-v2/crates/dsig-lattice-pcs/src/outer_lab.rs` (`6f918e3`).
//!
//! Designed to execute inside Solana SBF's `4 KiB` stack-frame and `1.4M CU/tx` budgets by
//! boxing phase state and splitting every verification phase into `#[inline(never)]` step
//! handlers over an immutable `ProofBuffer` slice (`OuterLabStatement || raw OuterLabProof bytes`).

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

use crate::codec::{unpack_l2_witness, unpack_wide, WIDE_MAX_BITS};
use crate::fp::{Fp, P};
use crate::keccak::{keccak_p12, State, Transcript, XofRng, DOMAIN_RNG};
use crate::ring71::{
    add_mul_deg2_acc, crt_forward_into, crt_reduce_into, exact_decomp_params, fp_from_signed,
    mul_deg2_71, sample_chal71_28_9, sample_deg2_71, sample_uniform71, sis_rank_ring71, CHAL71_L1,
    DEG71, NTT71_LEN, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt,
};

pub const JL_ROWS: usize = 256;
pub const JL_COPIES: usize = 3;
const JL_BLOCK_COEFFS: usize = 136;
const JL_QUADS: usize = JL_ROWS / 4;

pub const OLAB_STMT_MAGIC: [u8; 4] = *b"OLAB";
pub const OLAB_STATE_MAGIC: [u8; 4] = *b"OLVS";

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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterLabPlan {
    pub n0: usize,
    pub in_bound_sq: u128,
    pub rounds: Vec<OuterRoundPlan>,
}

const fn ceil_sqrt(x: u128) -> u128 {
    let r = x.isqrt();
    if r * r == x {
        r
    } else {
        r + 1
    }
}

const fn jl_proven_sq(b_sq: u128) -> Option<u128> {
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

pub fn outer_lab_sis_bound_sq(z_proven_sq: u128, in_bound_sq: u128, arity: usize) -> Option<u128> {
    let u_in_sq = jl_proven_sq(in_bound_sq)?;
    let l1 = CHAL71_L1 as u128;
    let l_sq_sum = 1u128.checked_add((arity as u128 - 1).checked_mul(l1 * l1)?)?;
    let fold_in_sq = l_sq_sum.checked_mul(u_in_sq)?;
    let b_fold = ceil_sqrt(fold_in_sq);
    let b_z = ceil_sqrt(z_proven_sq);
    let beta = b_z.checked_add(b_fold)?;
    beta.checked_mul(beta)
}

#[inline(never)]
fn eval_schedule(
    n0: usize,
    in_bound_sq: u128,
    spec: &[(usize, bool, bool, u32)],
) -> Option<OuterLabPlan> {
    const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
    const MAX_BOUND_SQ: u128 = 1u128 << 115;

    let mut rounds = Vec::with_capacity(spec.len());
    let mut n = n0.max(1);
    let mut b_in_sq = in_bound_sq.max(1);

    for (idx, &(arity, commit_t, commit_h, digit_bits)) in spec.iter().enumerate() {
        let is_last = idx + 1 == spec.len();
        if !(2..=16).contains(&arity) || (is_last && (commit_t || commit_h)) {
            return None;
        }
        let bw = n.div_ceil(arity);
        let grow = honest_fold_grow_sq(n, arity);
        let b_z_sq = b_in_sq.checked_mul(grow)?;
        if b_in_sq >= MAX_BOUND_SQ || b_z_sq >= MAX_BOUND_SQ {
            return None;
        }
        let num_h = arity * (arity + 1) / 2 - 1;
        let (digits, coeff_sq_1) = if commit_t || commit_h {
            if !(2..=32).contains(&digit_bits) { return None; }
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
            let raw_th_sq = (th_rings as u128)
                .checked_mul(DEG71 as u128)?
                .checked_mul(coeff_sq_1)?;
            let b_th_sq = if th_dig_rings >= 60 {
                raw_th_sq.checked_mul(55)?.div_ceil(100)
            } else {
                raw_th_sq
            };
            out_bound_sq = b_z_sq.checked_add(b_th_sq)?;
            if out_bound_sq >= MAX_BOUND_SQ {
                return None;
            }
            let z_proven_sq = if is_last {
                out_bound_sq
            } else {
                jl_proven_sq(out_bound_sq)?
            };
            beta_a_sq = outer_lab_sis_bound_sq(z_proven_sq, b_in_sq, arity)?;
            if beta_a_sq >= MAX_BETA_SQ {
                return None;
            }
            let new_ra = sis_rank_ring71(beta_a_sq, 1);
            let (new_ro, new_bo_sq) = if commit_t || commit_h {
                let bo_sq = z_proven_sq.checked_mul(4)?;
                if bo_sq >= MAX_BETA_SQ {
                    return None;
                }
                (sis_rank_ring71(bo_sq, 1), bo_sq)
            } else {
                (0, 0)
            };
            beta_o_sq = new_bo_sq;
            if new_ra == rank_a && new_ro == rank_o {
                converged = true;
                break;
            }
            rank_a = new_ra;
            rank_o = new_ro;
        }
        if !converged {
            return None;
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
        rounds.push(rp);
    }
    Some(OuterLabPlan {
        n0,
        in_bound_sq,
        rounds,
    })
}

pub fn estimate_outer_lab_bytes(plan: &OuterLabPlan) -> usize {
    let mut bytes = 0usize;
    for rp in &plan.rounds {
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
    let last = plan.rounds.last().expect("non-empty plan");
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
                    .is_none_or(|(b, bp)| (est, p.rounds.len()) < (*b, bp.rounds.len()))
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
        if n0 >= 4000 {
            for r0 in [8usize, 12, 16] {
                for b0 in [11u32, 13, 16] {
                    for r1 in [6usize, 8] {
                        for b1 in [13u32, 16] {
                            for r2 in [3usize, 4] {
                                for b2 in [16u32, 21] {
                                    for r3 in [2usize, 3] {
                                        consider(&[
                                            (r0, true, true, b0),
                                            (r1, true, true, b1),
                                            (r2, true, false, b2),
                                            (r3, false, false, 0),
                                        ]);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        best.map(|(_, p)| p)
    }

    pub fn transcript_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 + self.rounds.len() * 54);
        out.extend_from_slice(&(self.n0 as u64).to_le_bytes());
        out.extend_from_slice(&self.in_bound_sq.to_le_bytes());
        out.extend_from_slice(&(self.rounds.len() as u64).to_le_bytes());
        for rp in &self.rounds {
            out.extend_from_slice(&(rp.arity as u32).to_le_bytes());
            out.extend_from_slice(&(rp.bw as u32).to_le_bytes());
            out.extend_from_slice(&(rp.rank_a as u32).to_le_bytes());
            out.push(rp.commit_t as u8);
            out.push(rp.commit_h as u8);
            out.extend_from_slice(&(rp.rank_o as u32).to_le_bytes());
            out.extend_from_slice(&rp.digit_bits.to_le_bytes());
            out.extend_from_slice(&rp.in_bound_sq.to_le_bytes());
            out.extend_from_slice(&rp.out_bound_sq.to_le_bytes());
        }
        out
    }

    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&(self.n0 as u32).to_le_bytes());
        out.extend_from_slice(&self.in_bound_sq.to_le_bytes());
        out.push(self.rounds.len() as u8);
        for rp in &self.rounds {
            out.extend_from_slice(&(rp.n_in as u32).to_le_bytes());
            out.extend_from_slice(&(rp.arity as u32).to_le_bytes());
            out.extend_from_slice(&(rp.bw as u32).to_le_bytes());
            out.extend_from_slice(&(rp.rank_a as u32).to_le_bytes());
            out.push(rp.commit_t as u8);
            out.push(rp.commit_h as u8);
            out.extend_from_slice(&(rp.rank_o as u32).to_le_bytes());
            out.extend_from_slice(&rp.digit_bits.to_le_bytes());
            out.extend_from_slice(&(rp.digits as u32).to_le_bytes());
            out.extend_from_slice(&rp.in_bound_sq.to_le_bytes());
            out.extend_from_slice(&rp.out_bound_sq.to_le_bytes());
            out.extend_from_slice(&rp.beta_a_sq.to_le_bytes());
            out.extend_from_slice(&rp.beta_o_sq.to_le_bytes());
        }
    }

    #[inline(never)]
    pub fn read_from(cur: &mut &[u8]) -> Option<Self> {
        let n0 = take_u32(cur)? as usize;
        let in_bound_sq = take_u128(cur)?;
        let n_rounds = take_u8(cur)? as usize;
        if n_rounds == 0 || n_rounds > 8 {
            return None;
        }
        let mut rounds = Vec::with_capacity(n_rounds);
        for _ in 0..n_rounds {
            let n_in = take_u32(cur)? as usize;
            let arity = take_u32(cur)? as usize;
            let bw = take_u32(cur)? as usize;
            let rank_a = take_u32(cur)? as usize;
            let commit_t = take_bool(cur)?;
            let commit_h = take_bool(cur)?;
            let rank_o = take_u32(cur)? as usize;
            let digit_bits = take_u32(cur)?;
            let digits = take_u32(cur)? as usize;
            let r_in = take_u128(cur)?;
            let r_out = take_u128(cur)?;
            let beta_a_sq = take_u128(cur)?;
            let beta_o_sq = take_u128(cur)?;
            if arity < 2 || bw == 0 || rank_a == 0 {
                return None;
            }
            if (commit_t || commit_h)
                && (digits == 0 || rank_o == 0 || digit_bits == 0 || digit_bits > 32)
            {
                return None;
            }
            rounds.push(OuterRoundPlan {
                n_in,
                arity,
                bw,
                rank_a,
                commit_t,
                commit_h,
                rank_o,
                digit_bits,
                digits,
                in_bound_sq: r_in,
                out_bound_sq: r_out,
                beta_a_sq,
                beta_o_sq,
            });
        }
        let mut spec = [(0usize, false, false, 0u32); 8];
        for (i, rp) in rounds.iter().enumerate() {
            spec[i] = (rp.arity, rp.commit_t, rp.commit_h, rp.digit_bits);
        }
        let canonical = eval_schedule(n0, in_bound_sq, &spec[..n_rounds])?;
        let candidate = Self {
            n0,
            in_bound_sq,
            rounds,
        };
        if candidate != canonical {
            return None;
        }
        Some(candidate)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterLabStatement {
    pub crs_seed: [u8; 32],
    pub lane_seed: [u8; 32],
    pub protocol: Vec<u8>,
    pub rhs: Ring71Coeff,
    pub plan: OuterLabPlan,
}

impl OuterLabStatement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out =
            Vec::with_capacity(4 + 32 + 32 + 2 + self.protocol.len() + RING71_WIRE_BYTES + 128);
        out.extend_from_slice(&OLAB_STMT_MAGIC);
        out.extend_from_slice(&self.crs_seed);
        out.extend_from_slice(&self.lane_seed);
        out.extend_from_slice(&(self.protocol.len() as u16).to_le_bytes());
        out.extend_from_slice(&self.protocol);
        out.extend_from_slice(&self.rhs.to_wire_bytes());
        self.plan.write_to(&mut out);
        out
    }

    #[inline(never)]
    pub fn parse_prefix(buf: &[u8]) -> Result<(Box<Self>, &[u8]), OuterLabError> {
        let mut cur = buf;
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
        let protocol = take_slice(&mut cur, proto_len)
            .ok_or(OuterLabError::InvalidStatement)?
            .to_vec();
        let rhs_bytes: &[u8; RING71_WIRE_BYTES] = take_slice(&mut cur, RING71_WIRE_BYTES)
            .ok_or(OuterLabError::InvalidStatement)?
            .try_into()
            .unwrap();
        let rhs = Ring71Coeff::from_wire_bytes(rhs_bytes).ok_or(OuterLabError::InvalidStatement)?;
        let plan = OuterLabPlan::read_from(&mut cur).ok_or(OuterLabError::InvalidStatement)?;
        Ok((
            Box::new(Self {
                crs_seed,
                lane_seed,
                protocol,
                rhs,
                plan,
            }),
            cur,
        ))
    }

    pub fn pack_with_proof(&self, raw_proof_bytes: &[u8]) -> Vec<u8> {
        let mut out = self.to_bytes();
        out.extend_from_slice(raw_proof_bytes);
        out
    }
}

/// Canonical 32-byte digest of the [`OuterLabStatement`] prefix inside a `Ring71 + OuterLab`
/// proof buffer (`TurboSHAKE256(0x33, "dreggference/olab-stmt/v1" || stmt_bytes)`), used to
/// cryptographically bind `VerifyRing71Step` to `PromptJob::settled_root` in `EagerPqVfhe` mode.
pub fn outer_lab_statement_digest(payload: &[u8]) -> Option<[u8; 32]> {
    let (stmt, _) = OuterLabStatement::parse_prefix(payload).ok()?;
    let stmt_bytes = stmt.to_bytes();
    let mut h = crate::keccak::TurboShake256::new(0x33);
    h.absorb(b"dreggference/olab-stmt/v1").absorb(&stmt_bytes);
    Some(h.digest32())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RoundOffsets {
    t_off: usize,
    proj_off: usize,
    proj_len: usize,
    trace_off: usize,
    h_off: usize,
    h_rings: usize,
}

#[inline(never)]
fn index_proof_rounds(
    plan: &OuterLabPlan,
    proof_bytes: &[u8],
) -> Result<(Vec<RoundOffsets>, usize), OuterLabError> {
    let mut off = 0usize;
    let mut out = Vec::with_capacity(plan.rounds.len());
    for rp in &plan.rounds {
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
        out.push(RoundOffsets {
            t_off,
            proj_off,
            proj_len,
            trace_off,
            h_off,
            h_rings,
        });
    }
    Ok((out, off))
}

#[inline(never)]
fn read_ring_at(buf: &[u8], off: usize) -> Result<Ring71Coeff, OuterLabError> {
    let slice = buf
        .get(off..off + RING71_WIRE_BYTES)
        .ok_or(OuterLabError::Shape)?;
    let arr: &[u8; RING71_WIRE_BYTES] = slice.try_into().unwrap();
    Ring71Coeff::from_wire_bytes(arr).ok_or(OuterLabError::Shape)
}

#[inline]
fn round_label(rnd: usize, sub: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
    out[4..].copy_from_slice(&(sub as u32).to_le_bytes());
    out
}

#[inline]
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
fn boxed_zero_betas() -> Box<[[Fp; JL_ROWS]; JL_COPIES]> {
    let v: Vec<[Fp; JL_ROWS]> = vec![[Fp::ZERO; JL_ROWS]; JL_COPIES];
    v.into_boxed_slice().try_into().unwrap()
}

#[inline(never)]
fn boxed_zero_blk_ws() -> Box<[[Fp; JL_COPIES]; JL_BLOCK_COEFFS]> {
    let v: Vec<[Fp; JL_COPIES]> = vec![[Fp::ZERO; JL_COPIES]; JL_BLOCK_COEFFS];
    v.into_boxed_slice().try_into().unwrap()
}

#[inline(never)]
fn boxed_zero_p_vals() -> Box<[i64; JL_ROWS]> {
    let v: Vec<i64> = vec![0i64; JL_ROWS];
    v.into_boxed_slice().try_into().unwrap()
}

#[inline(never)]
fn jl_combine_quad_range(
    seed: &[u64; 4],
    blk: usize,
    q_start: usize,
    q_end: usize,
    n_coeffs: usize,
    betas: &[[Fp; JL_ROWS]; JL_COPIES],
    out_ws: &mut [[Fp; JL_COPIES]; JL_BLOCK_COEFFS],
) {
    // Each byte selects one signed contribution from each of four rows.
    // Both table entries are canonical, so dst + lo + hi < 3P fits u64.
    let pair_table = |row: usize| {
        let mut table = [[Fp::ZERO; JL_COPIES]; 16];
        for (c, beta) in betas.iter().enumerate() {
            let a = [beta[row], -beta[row], Fp::ZERO, Fp::ZERO];
            let b = [beta[row + 1], -beta[row + 1], Fp::ZERO, Fp::ZERO];
            for (nibble, entry) in table.iter_mut().enumerate() {
                entry[c] = a[nibble & 3] + b[nibble >> 2];
            }
        }
        table
    };
    for q in q_start..q_end {
        let lo = pair_table(4 * q);
        let hi = pair_table(4 * q + 2);
        let mut st = jl_quad_state(seed, blk, q);
        keccak_p12(&mut st);
        for (rows, &word) in out_ws[..n_coeffs].chunks_mut(8).zip(&st) {
            for (dst, byte) in rows.iter_mut().zip(word.to_le_bytes()) {
                let l = &lo[(byte & 15) as usize];
                let h = &hi[(byte >> 4) as usize];
                for c in 0..JL_COPIES {
                    dst[c] = Fp::new(dst[c].value().wrapping_add(l[c].value()).wrapping_add(h[c].value()));
                }
            }
        }
    }
}

#[inline(never)]
fn derive_round_crs_rngs(
    crs_seed: [u8; 32],
    plan: &OuterLabPlan,
    target_rnd: usize,
) -> (Vec<XofRng>, Vec<XofRng>, Vec<XofRng>) {
    let mut rng = XofRng::from_seed(crs_seed);
    let mut tmp = [0u8; 32];
    for (rnd, rp) in plan.rounds.iter().enumerate() {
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
            let mut a_rngs = Vec::with_capacity(rp.rank_a);
            for _ in 0..rp.rank_a {
                rng.fill(&mut tmp);
                a_rngs.push(XofRng::from_seed(tmp));
            }
            let mut bt_rngs = Vec::new();
            if rp.commit_t {
                bt_rngs.reserve(rp.rank_o);
                for _ in 0..rp.rank_o {
                    rng.fill(&mut tmp);
                    bt_rngs.push(XofRng::from_seed(tmp));
                }
            }
            let mut bh_rngs = Vec::new();
            if rp.commit_h {
                bh_rngs.reserve(rp.rank_o);
                for _ in 0..rp.rank_o {
                    rng.fill(&mut tmp);
                    bh_rngs.push(XofRng::from_seed(tmp));
                }
            }
            return (a_rngs, bt_rngs, bh_rngs);
        }
    }
    (Vec::new(), Vec::new(), Vec::new())
}

#[inline(never)]
fn next_ring_coeff_into(rng: &mut XofRng, out: &mut Ring71Coeff) {
    for slot in &mut out.0 {
        *slot = rng.fp();
    }
}

#[inline(never)]
fn eval_folded_rhs_coeff(rhs: &Ring71Coeff, h: &[Ring71Coeff], cs: &[Ring71Coeff]) -> Ring71Coeff {
    let arity = cs.len();
    let mut acc = *rhs;
    let mut idx = 0usize;
    // `(c_a^2 - 1) * h = c_a * (c_a * h) - h` using zero-NTT sparse short-challenge products!
    for a in 1..arity {
        let ch = h[idx].mul_short_chal(&cs[a]);
        let c2h = ch.mul_short_chal(&cs[a]);
        let diff = c2h.sub(&h[idx]);
        acc.add_assign(&diff);
        idx += 1;
    }
    // `c_a * c_b * h = c_a * (c_b * h)` using zero-NTT sparse short-challenge products!
    for a in 0..arity {
        for b in (a + 1)..arity {
            let term = if a == 0 {
                h[idx].mul_short_chal(&cs[b])
            } else {
                h[idx].mul_short_chal(&cs[b]).mul_short_chal(&cs[a])
            };
            acc.add_assign(&term);
            idx += 1;
        }
    }
    acc
}

/// Boxed phase payloads so `size_of::<VerifyPhase>()` stays tiny (stack-safe on Solana SBF).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitLaneState {
    pub next_ring: usize,
    pub lane_rng: XofRng,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JlBetaState {
    pub jl_seed: [u64; 4],
    pub copy_idx: usize,
    pub p_vals: Box<[i64; JL_ROWS]>,
    pub betas: Box<[[Fp; JL_ROWS]; JL_COPIES]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JlCombineState {
    pub jl_seed: [u64; 4],
    pub next_blk: usize,
    pub next_quad: usize,
    pub ring_idx: usize,
    pub pending_len: usize,
    pub pending: Vec<[Fp; JL_COPIES]>,
    pub blk_ws: Box<[[Fp; JL_COPIES]; JL_BLOCK_COEFFS]>,
    pub betas: Box<[[Fp; JL_ROWS]; JL_COPIES]>,
    pub gammas: [[Fp; 3]; JL_COPIES],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundFoldColsState {
    pub next_col: usize,
    pub rhs_next: Ring71Coeff,
    pub cs: Vec<Ring71Coeff>,
    pub alpha_a: Vec<Ring71Coeff>,
    pub alpha_bt: Vec<Ring71Coeff>,
    pub alpha_bh: Vec<Ring71Coeff>,
    pub neg_ca: Vec<Ring71Coeff>,
    pub neg_hc: Vec<Ring71Coeff>,
    pub a_rngs: Vec<XofRng>,
    pub bt_rngs: Vec<XofRng>,
    pub bh_rngs: Vec<XofRng>,
    pub lane_next: Vec<Ring71Coeff>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinalUnpackState {
    pub cs: Vec<Ring71Coeff>,
    pub rhs_f: Ring71Coeff,
    pub expected_t: Vec<Ring71Coeff>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinalColsState {
    pub next_col: usize,
    pub cs: Vec<Ring71Coeff>,
    pub rhs_f: Ring71Coeff,
    pub expected_t: Vec<Ring71Coeff>,
    pub z_coeffs: Vec<Ring71Coeff>,
    pub a_rngs: Vec<XofRng>,
    pub lane_acc: Box<Ring71Acc>,
    pub a_acc: Vec<Ring71Acc>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyPhase {
    InitLane(Box<InitLaneState>),
    InitAndJl,
    JlBeta(Box<JlBetaState>),
    JlCombine(Box<JlCombineState>),
    RoundFoldInit,
    RoundFoldCols(Box<RoundFoldColsState>),
    FinalInit,
    FinalUnpack(Box<FinalUnpackState>),
    FinalCols(Box<FinalColsState>),
    Verified,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterLabVerifyState {
    pub round: usize,
    pub transcript: Box<Transcript>,
    pub rhs: Box<Ring71Coeff>,
    pub lane: Vec<Ring71Coeff>,
    pub phase: VerifyPhase,
}

impl OuterLabVerifyState {
    #[inline(never)]
    pub fn init(proof_buf: &[u8]) -> Result<Box<Self>, OuterLabError> {
        let (stmt, raw_proof) = OuterLabStatement::parse_prefix(proof_buf)?;
        let _ = index_proof_rounds(&stmt.plan, raw_proof)?;
        let rp0 = stmt.plan.rounds[0];
        let total_lane = rp0.arity.checked_mul(rp0.bw).ok_or(OuterLabError::Shape)?;
        let mut lane = Vec::new();
        lane.try_reserve_exact(total_lane)
            .map_err(|_| OuterLabError::Shape)?;
        lane.resize(total_lane, Ring71Coeff::ZERO);
        Ok(Box::new(Self {
            round: 0,
            transcript: Box::new(Transcript::outer_lab(&stmt.protocol, &stmt.crs_seed, &stmt.lane_seed, &stmt.rhs.to_wire_bytes())),
            rhs: Box::new(stmt.rhs),
            lane,
            phase: VerifyPhase::InitLane(Box::new(InitLaneState {
                next_ring: 0,
                lane_rng: XofRng::from_seed(stmt.lane_seed),
            })),
        }))
    }

    pub fn is_verified(&self) -> bool {
        matches!(self.phase, VerifyPhase::Verified)
    }

    /// Execute one bounded deterministic verification step over `proof_buf`.
    #[inline(never)]
    pub fn step(&mut self, proof_buf: &[u8], work_budget: usize) -> Result<bool, OuterLabError> {
        let budget = work_budget.max(1);
        let (stmt, raw_proof) = OuterLabStatement::parse_prefix(proof_buf)?;
        let (offsets, final_off) = index_proof_rounds(&stmt.plan, raw_proof)?;
        if self.round >= stmt.plan.rounds.len() && !self.is_verified() {
            return Err(OuterLabError::CorruptState);
        }

        match &mut self.phase {
            VerifyPhase::Verified => Ok(true),
            VerifyPhase::InitLane(_) => self.step_init_lane(&stmt, budget),
            VerifyPhase::InitAndJl => self.step_init_and_jl(&stmt, raw_proof, &offsets),
            VerifyPhase::JlBeta(_) => self.step_jl_beta(raw_proof, &offsets),
            VerifyPhase::JlCombine(_) => self.step_jl_combine(&stmt, budget),
            VerifyPhase::RoundFoldInit => self.step_round_fold_init(&stmt, raw_proof, &offsets),
            VerifyPhase::RoundFoldCols(_) => self.step_round_fold_cols(&stmt, budget),
            VerifyPhase::FinalInit => self.step_final_init(&stmt, raw_proof, &offsets),
            VerifyPhase::FinalUnpack(_) => self.step_final_unpack(&stmt, raw_proof, final_off),
            VerifyPhase::FinalCols(_) => self.step_final_cols(&stmt, budget),
        }
    }

    #[inline(never)]
    fn step_init_lane(
        &mut self,
        stmt: &OuterLabStatement,
        budget: usize,
    ) -> Result<bool, OuterLabError> {
        let VerifyPhase::InitLane(st) = &mut self.phase else {
            return Err(OuterLabError::CorruptState);
        };
        let step_rings = (budget * 4).min(stmt.plan.n0 - st.next_ring);
        for _ in 0..step_rings {
            let idx = st.next_ring;
            next_ring_coeff_into(&mut st.lane_rng, &mut self.lane[idx]);
            st.next_ring += 1;
        }
        if st.next_ring == stmt.plan.n0 {
            self.phase = VerifyPhase::InitAndJl;
        }
        Ok(false)
    }

    #[inline(never)]
    fn step_init_and_jl(
        &mut self,
        stmt: &OuterLabStatement,
        raw_proof: &[u8],
        offsets: &[RoundOffsets],
    ) -> Result<bool, OuterLabError> {
        let rnd = self.round;
        let rp = stmt.plan.rounds[rnd];
        let ro = offsets[rnd];
        let target_len = rp.arity.checked_mul(rp.bw).ok_or(OuterLabError::Shape)?;
        if self.lane.len() < target_len {
            self.lane.resize(target_len, Ring71Coeff::ZERO);
        }

        if rnd == 0 {
            self.transcript
                .absorb(b"olab/plan", &stmt.plan.transcript_bytes());
        }

        if rp.commit_t {
            self.transcript
                .absorb(b"olab/u1-rnd", &round_label(rnd, rp.rank_o));
            for r in 0..rp.rank_o {
                let off = ro.t_off + r * RING71_WIRE_BYTES;
                let _ = read_ring_at(raw_proof, off)?;
                self.transcript
                    .absorb(b"olab/u1", &raw_proof[off..off + RING71_WIRE_BYTES]);
            }
        } else {
            self.transcript
                .absorb(b"olab/t-rnd", &round_label(rnd, rp.arity));
            for idx in 0..(rp.arity * rp.rank_a) {
                let off = ro.t_off + idx * RING71_WIRE_BYTES;
                let _ = read_ring_at(raw_proof, off)?;
                self.transcript
                    .absorb(b"olab/t", &raw_proof[off..off + RING71_WIRE_BYTES]);
            }
        }

        self.transcript.absorb(b"lab/jl", &round_label(rnd, 0));
        let jl_seed = [
            self.transcript.next_u64(),
            self.transcript.next_u64(),
            self.transcript.next_u64(),
            self.transcript.next_u64(),
        ];

        let proj_bytes = &raw_proof[ro.proj_off..ro.proj_off + ro.proj_len];
        let p = unpack_wide(proj_bytes, JL_ROWS).ok_or(OuterLabError::Shape)?;
        let norm_sq = p.iter().fold(0u128, |acc, &v| {
            let a = (v as i128).unsigned_abs();
            acc.saturating_add(a.saturating_mul(a))
        });
        if norm_sq > rp.in_bound_sq.saturating_mul(256) {
            return Err(OuterLabError::JlProjectionBound);
        }

        self.transcript
            .absorb(b"olab/jl-proj-rnd", &round_label(rnd, 0));
        self.transcript.absorb(b"olab/jl-proj", proj_bytes);

        let mut p_vals = boxed_zero_p_vals();
        p_vals.copy_from_slice(&p);

        self.phase = VerifyPhase::JlBeta(Box::new(JlBetaState {
            jl_seed,
            copy_idx: 0,
            p_vals,
            betas: boxed_zero_betas(),
        }));
        Ok(false)
    }

    #[inline(never)]
    fn step_jl_beta(
        &mut self,
        raw_proof: &[u8],
        offsets: &[RoundOffsets],
    ) -> Result<bool, OuterLabError> {
        let VerifyPhase::JlBeta(st) = &mut self.phase else {
            return Err(OuterLabError::CorruptState);
        };
        let rnd = self.round;
        let ro = offsets[rnd];
        let t = st.copy_idx;
        for j in 0..JL_ROWS {
            st.betas[t][j] = self.transcript.challenge_fp();
        }
        let v = Box::new(read_ring_at(raw_proof, ro.trace_off + t * RING71_WIRE_BYTES)?);
        let mut target = Fp::ZERO;
        for j in 0..JL_ROWS {
            target += fp_from_signed(st.p_vals[j]) * st.betas[t][j];
        }
        if v.trace() != target {
            return Err(OuterLabError::JlTraceMismatch);
        }
        st.copy_idx += 1;

        if st.copy_idx == JL_COPIES {
            let gammas = finalize_jl_traces(&mut self.transcript, &mut self.rhs, rnd, ro, raw_proof)?;
            let jl_seed = st.jl_seed;
            let betas = core::mem::replace(&mut st.betas, boxed_zero_betas());
            self.phase = VerifyPhase::JlCombine(Box::new(JlCombineState {
                jl_seed,
                next_blk: 0,
                next_quad: 0,
                ring_idx: 0,
                pending_len: 0,
                pending: Vec::new(),
                blk_ws: boxed_zero_blk_ws(),
                betas,
                gammas,
            }));
        }
        Ok(false)
    }

    #[inline(never)]
    fn step_jl_combine(
        &mut self,
        stmt: &OuterLabStatement,
        budget: usize,
    ) -> Result<bool, OuterLabError> {
        let VerifyPhase::JlCombine(st) = &mut self.phase else {
            return Err(OuterLabError::CorruptState);
        };
        let rnd = self.round;
        let rp = stmt.plan.rounds[rnd];
        let total_rings = rp.arity * rp.bw;
        let total_coeffs = total_rings * DEG71;
        let total_blks = total_coeffs.div_ceil(JL_BLOCK_COEFFS);
        let mut dual_tmp = Box::new(Ring71Coeff::ZERO);
        let mut acc = Box::new([0u128; DEG71]);

        // A budget of four processes one complete 64-quad JL block.
        let mut quads_left = budget.saturating_mul(16);
        while quads_left > 0 && st.next_blk < total_blks {
            let blk = st.next_blk;
            let c_start = blk * JL_BLOCK_COEFFS;
            let n_coeffs = JL_BLOCK_COEFFS.min(total_coeffs - c_start);
            if st.next_quad == 0 {
                for slot in st.blk_ws.iter_mut().take(n_coeffs) {
                    *slot = [Fp::ZERO; JL_COPIES];
                }
            }
            let take_q = quads_left.min(JL_QUADS - st.next_quad);
            jl_combine_quad_range(
                &st.jl_seed,
                blk,
                st.next_quad,
                st.next_quad + take_q,
                n_coeffs,
                &st.betas,
                &mut st.blk_ws,
            );
            st.next_quad += take_q;
            quads_left -= take_q;

            if st.next_quad == JL_QUADS {
                let mut pos = 0usize;
                while pos < n_coeffs {
                    let need = DEG71 - st.pending_len;
                    let take = need.min(n_coeffs - pos);
                    if st.pending_len == 0 && take == DEG71 {
                        for slot in acc.iter_mut() {
                            *slot = 0;
                        }
                        for t in 0..JL_COPIES {
                            let mut w_ring = [Fp::ZERO; DEG71];
                            for k in 0..DEG71 {
                                w_ring[k] = st.blk_ws[pos + k][t];
                            }
                            Ring71Coeff::coeff_dual_into(&w_ring, &mut dual_tmp);
                            add_mul_deg2_acc(&mut acc, &dual_tmp, &st.gammas[t]);
                        }
                        for k in 0..DEG71 {
                            self.lane[st.ring_idx].0[k] += Fp::from_u128(acc[k]);
                        }
                        st.ring_idx += 1;
                    } else {
                        st.pending.extend_from_slice(&st.blk_ws[pos..pos + take]);
                        st.pending_len += take;
                        if st.pending_len == DEG71 {
                            for slot in acc.iter_mut() {
                                *slot = 0;
                            }
                            for t in 0..JL_COPIES {
                                let mut w_ring = [Fp::ZERO; DEG71];
                                for k in 0..DEG71 {
                                    w_ring[k] = st.pending[k][t];
                                }
                                Ring71Coeff::coeff_dual_into(&w_ring, &mut dual_tmp);
                                add_mul_deg2_acc(&mut acc, &dual_tmp, &st.gammas[t]);
                            }
                            for k in 0..DEG71 {
                                self.lane[st.ring_idx].0[k] += Fp::from_u128(acc[k]);
                            }
                            st.ring_idx += 1;
                            st.pending.clear();
                            st.pending_len = 0;
                        }
                    }
                    pos += take;
                }
                for slot in st.blk_ws.iter_mut() {
                    *slot = [Fp::ZERO; JL_COPIES];
                }
                st.next_quad = 0;
                st.next_blk += 1;
            }
        }

        if st.next_blk == total_blks {
            if st.ring_idx != total_rings || st.pending_len != 0 {
                return Err(OuterLabError::CorruptState);
            }
            let is_last = rnd + 1 == stmt.plan.rounds.len();
            self.phase = if is_last {
                VerifyPhase::FinalInit
            } else {
                VerifyPhase::RoundFoldInit
            };
        }
        Ok(false)
    }

    #[inline(never)]
    fn step_round_fold_init(
        &mut self,
        stmt: &OuterLabStatement,
        raw_proof: &[u8],
        offsets: &[RoundOffsets],
    ) -> Result<bool, OuterLabError> {
        let rnd = self.round;
        let rp = stmt.plan.rounds[rnd];
        let ro = offsets[rnd];
        if rnd + 1 >= stmt.plan.rounds.len() {
            return Err(OuterLabError::CorruptState);
        }

        let mut h_elems = Vec::with_capacity(ro.h_rings);
        if rp.commit_h {
            self.transcript
                .absorb(b"olab/u2-rnd", &round_label(rnd, rp.rank_o));
            for r in 0..rp.rank_o {
                let e = read_ring_at(raw_proof, ro.h_off + r * RING71_WIRE_BYTES)?;
                self.transcript.absorb(b"olab/u2", &e.to_wire_bytes());
                h_elems.push(e);
            }
        } else {
            self.transcript
                .absorb(b"olab/h-rnd", &round_label(rnd, rp.num_h()));
            for r in 0..rp.num_h() {
                let e = read_ring_at(raw_proof, ro.h_off + r * RING71_WIRE_BYTES)?;
                self.transcript.absorb(b"olab/h", &e.to_wire_bytes());
                h_elems.push(e);
            }
        }

        let mut cs = Vec::with_capacity(rp.arity);
        cs.push(Ring71Coeff::one());
        for b in 1..rp.arity {
            cs.push(sample_chal71_28_9(
                &mut self.transcript,
                b"olab/fold",
                &round_label(rnd, b),
            ));
        }
        let alpha = Box::new(sample_uniform71(
            &mut self.transcript,
            &round_label(rnd, 0x200),
        ));

        let (rhs_next, alpha_a, alpha_bt, alpha_bh) =
            compute_round_alphas(rp, ro, raw_proof, &self.rhs, &h_elems, &cs, &alpha)?;
        let (neg_ca, neg_hc) = build_neg_tables(rp, &cs, &alpha_a);

        let (a_rngs, bt_rngs, bh_rngs) = derive_round_crs_rngs(stmt.crs_seed, &stmt.plan, rnd);
        let lane_next = vec![Ring71Coeff::ZERO; rp.n_out()];

        self.phase = VerifyPhase::RoundFoldCols(Box::new(RoundFoldColsState {
            next_col: 0,
            rhs_next: *rhs_next,
            cs,
            alpha_a,
            alpha_bt,
            alpha_bh,
            neg_ca,
            neg_hc,
            a_rngs,
            bt_rngs,
            bh_rngs,
            lane_next,
        }));
        Ok(false)
    }

    #[inline(never)]
    fn step_round_fold_cols(
        &mut self,
        stmt: &OuterLabStatement,
        budget: usize,
    ) -> Result<bool, OuterLabError> {
        let VerifyPhase::RoundFoldCols(st) = &mut self.phase else {
            return Err(OuterLabError::CorruptState);
        };
        let rnd = self.round;
        let rp = stmt.plan.rounds[rnd];
        let bw = rp.bw;
        let len_t = rp.len_t_digits();
        let n_out = rp.n_out();

        let radix: Vec<Fp> = if rp.digits > 0 {
            (0..rp.digits)
                .map(|d| Fp::new(1u64 << (rp.digit_bits as usize * d)))
                .collect()
        } else {
            Vec::new()
        };

        let mut acc_ntt = Box::new([Fp::ZERO; NTT71_LEN]);
        let mut tmp_ntt = Box::new([Fp::ZERO; NTT71_LEN]);
        let mut w_ntt = Box::new([Fp::ZERO; NTT71_LEN]);
        let mut mat_elem = Box::new(Ring71Coeff::ZERO);

        let run_cols = (budget / 2).max(1).min(n_out - st.next_col);
        for _ in 0..run_cols {
            let idx = st.next_col;
            if idx < bw {
                crt_forward_into(&self.lane[idx].0, &mut acc_ntt);
                for b in 1..rp.arity {
                    crt_forward_into(&st.cs[b].0, &mut w_ntt);
                    crt_forward_into(&self.lane[b * bw + idx].0, &mut tmp_ntt);
                    for s in 0..NTT71_LEN {
                        acc_ntt[s] += w_ntt[s] * tmp_ntt[s];
                    }
                }
                for r in 0..rp.rank_a {
                    next_ring_coeff_into(&mut st.a_rngs[r], &mut mat_elem);
                    crt_forward_into(&mat_elem.0, &mut tmp_ntt);
                    crt_forward_into(&st.alpha_a[r].0, &mut w_ntt);
                    for s in 0..NTT71_LEN {
                        acc_ntt[s] += tmp_ntt[s] * w_ntt[s];
                    }
                }
                crt_reduce_into(&acc_ntt, &mut st.lane_next[idx].0);
            } else if idx < bw + len_t {
                let col = idx - bw;
                let ring_idx = col / rp.digits;
                let d = col % rp.digits;
                for s in 0..NTT71_LEN {
                    acc_ntt[s] = Fp::ZERO;
                }
                for o in 0..rp.rank_o {
                    next_ring_coeff_into(&mut st.bt_rngs[o], &mut mat_elem);
                    crt_forward_into(&mat_elem.0, &mut tmp_ntt);
                    crt_forward_into(&st.alpha_bt[o].0, &mut w_ntt);
                    for s in 0..NTT71_LEN {
                        acc_ntt[s] += tmp_ntt[s] * w_ntt[s];
                    }
                }
                crt_reduce_into(&acc_ntt, &mut st.lane_next[idx].0);
                let sc = st.neg_ca[ring_idx].scale_fp(radix[d]);
                st.lane_next[idx].add_assign(&sc);
            } else {
                let col = idx - bw - len_t;
                let ring_idx = col / rp.digits;
                let d = col % rp.digits;
                for s in 0..NTT71_LEN {
                    acc_ntt[s] = Fp::ZERO;
                }
                for o in 0..rp.rank_o {
                    next_ring_coeff_into(&mut st.bh_rngs[o], &mut mat_elem);
                    crt_forward_into(&mat_elem.0, &mut tmp_ntt);
                    crt_forward_into(&st.alpha_bh[o].0, &mut w_ntt);
                    for s in 0..NTT71_LEN {
                        acc_ntt[s] += tmp_ntt[s] * w_ntt[s];
                    }
                }
                crt_reduce_into(&acc_ntt, &mut st.lane_next[idx].0);
                let sc = st.neg_hc[ring_idx].scale_fp(radix[d]);
                st.lane_next[idx].add_assign(&sc);
            }
            st.next_col += 1;
        }

        if st.next_col == n_out {
            *self.rhs = st.rhs_next;
            self.lane = core::mem::take(&mut st.lane_next);
            self.round += 1;
            self.phase = VerifyPhase::InitAndJl;
        }
        Ok(false)
    }

    #[inline(never)]
    fn step_final_init(
        &mut self,
        stmt: &OuterLabStatement,
        raw_proof: &[u8],
        offsets: &[RoundOffsets],
    ) -> Result<bool, OuterLabError> {
        let rnd = self.round;
        let rp = stmt.plan.rounds[rnd];
        let ro = offsets[rnd];
        if rp.commit_t || rp.commit_h || rnd + 1 != stmt.plan.rounds.len() {
            return Err(OuterLabError::Shape);
        }

        self.transcript
            .absorb(b"olab/h-rnd", &round_label(rnd, rp.num_h()));
        let mut hs = Vec::with_capacity(rp.num_h());
        for r in 0..rp.num_h() {
            let off = ro.h_off + r * RING71_WIRE_BYTES;
            let e = read_ring_at(raw_proof, off)?;
            self.transcript
                .absorb(b"olab/h", &raw_proof[off..off + RING71_WIRE_BYTES]);
            hs.push(e);
        }

        let mut cs = Vec::with_capacity(rp.arity);
        cs.push(Ring71Coeff::one());
        for b in 1..rp.arity {
            cs.push(sample_chal71_28_9(
                &mut self.transcript,
                b"olab/fold",
                &round_label(rnd, b),
            ));
        }

        let rhs_f = eval_folded_rhs_coeff(&self.rhs, &hs, &cs);

        // Compute `expected_t[r] = t_0[r] + sum_{b>=1} c_b * t_b[r]` using zero-NTT sparse short products!
        let mut expected_t = Vec::with_capacity(rp.rank_a);
        for r in 0..rp.rank_a {
            let mut acc = read_ring_at(raw_proof, ro.t_off + r * RING71_WIRE_BYTES)?;
            for b in 1..rp.arity {
                let tb = read_ring_at(
                    raw_proof,
                    ro.t_off + (b * rp.rank_a + r) * RING71_WIRE_BYTES,
                )?;
                let prod = tb.mul_short_chal(&cs[b]);
                acc.add_assign(&prod);
            }
            expected_t.push(acc);
        }

        self.phase = VerifyPhase::FinalUnpack(Box::new(FinalUnpackState {
            cs,
            rhs_f,
            expected_t,
        }));
        Ok(false)
    }

    #[inline(never)]
    fn step_final_unpack(
        &mut self,
        stmt: &OuterLabStatement,
        raw_proof: &[u8],
        final_off: usize,
    ) -> Result<bool, OuterLabError> {
        let VerifyPhase::FinalUnpack(st) = &mut self.phase else {
            return Err(OuterLabError::CorruptState);
        };
        let rnd = self.round;
        let rp = stmt.plan.rounds[rnd];
        let count = rp.bw.checked_mul(DEG71).ok_or(OuterLabError::Shape)?;
        let final_bytes = &raw_proof[final_off..];
        let flat = unpack_l2_witness(final_bytes, count).ok_or(OuterLabError::Shape)?;
        let norm_sq = flat.iter().fold(0u128, |acc, &v| {
            let a = (v as i128).unsigned_abs();
            acc.saturating_add(a.saturating_mul(a))
        });
        if norm_sq > rp.out_bound_sq {
            return Err(OuterLabError::FinalL2Bound);
        }

        let mut z_coeffs = Vec::with_capacity(rp.bw);
        for j in 0..rp.bw {
            let chunk: &[i64; DEG71] = flat[j * DEG71..(j + 1) * DEG71].try_into().unwrap();
            z_coeffs.push(Ring71Coeff::from_signed(chunk));
        }

        let (a_rngs, _, _) = derive_round_crs_rngs(stmt.crs_seed, &stmt.plan, rnd);
        let cs = core::mem::take(&mut st.cs);
        let rhs_f = st.rhs_f;
        let expected_t = core::mem::take(&mut st.expected_t);

        self.phase = VerifyPhase::FinalCols(Box::new(FinalColsState {
            next_col: 0,
            cs,
            rhs_f,
            expected_t,
            z_coeffs,
            a_rngs,
            lane_acc: Box::new(Ring71Acc::ZERO),
            a_acc: vec![Ring71Acc::ZERO; rp.rank_a],
        }));
        Ok(false)
    }

    #[inline(never)]
    fn step_final_cols(
        &mut self,
        stmt: &OuterLabStatement,
        budget: usize,
    ) -> Result<bool, OuterLabError> {
        let VerifyPhase::FinalCols(st) = &mut self.phase else {
            return Err(OuterLabError::CorruptState);
        };
        let rnd = self.round;
        let rp = stmt.plan.rounds[rnd];
        let bw = rp.bw;

        let mut z_ntt = Box::new(Ring71Ntt::ZERO);
        let mut lf_ntt = Box::new(Ring71Ntt::ZERO);
        let mut tmp_ntt = Box::new(Ring71Ntt::ZERO);
        let mut tmp_coeff = Box::new(Ring71Coeff::ZERO);

        // The last column also runs the inverse CRTs. Leave it its own step.
        let remaining = bw
            .checked_sub(st.next_col)
            .ok_or(OuterLabError::CorruptState)?;
        let run_cols = if remaining <= 1 {
            remaining
        } else {
            budget.min(remaining - 1)
        };
        for _ in 0..run_cols {
            let j = st.next_col;
            // Fold `lf[j] = lane[j] + sum_{b>=1} cs[b] * lane[b*bw + j]` with zero-NTT sparse products!
            *tmp_coeff = self.lane[j];
            for b in 1..rp.arity {
                let prod = self.lane[b * bw + j].mul_short_chal(&st.cs[b]);
                tmp_coeff.add_assign(&prod);
            }
            crt_forward_into(&tmp_coeff.0, &mut lf_ntt.0);

            crt_forward_into(&st.z_coeffs[j].0, &mut z_ntt.0);
            st.lane_acc.add_mul_assign(&lf_ntt, &z_ntt);

            for r in 0..rp.rank_a {
                next_ring_coeff_into(&mut st.a_rngs[r], &mut tmp_coeff);
                crt_forward_into(&tmp_coeff.0, &mut tmp_ntt.0);
                st.a_acc[r].add_mul_assign(&tmp_ntt, &z_ntt);
            }
            st.next_col += 1;
        }

        if st.next_col == bw {
            crt_reduce_into(&st.lane_acc.0, &mut tmp_coeff.0);
            if *tmp_coeff != st.rhs_f {
                return Err(OuterLabError::LinearLane);
            }
            for r in 0..rp.rank_a {
                crt_reduce_into(&st.a_acc[r].0, &mut tmp_coeff.0);
                if *tmp_coeff != st.expected_t[r] {
                    return Err(OuterLabError::AjtaiCommitment);
                }
            }
            self.phase = VerifyPhase::Verified;
            return Ok(true);
        }
        Ok(false)
    }

    pub fn verify_all(proof_buf: &[u8]) -> Result<(), OuterLabError> {
        let mut st = Self::init(proof_buf)?;
        while !st.step(proof_buf, 4)? {}
        Ok(())
    }

    #[inline(never)]
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1024 + self.lane.len() * RING71_WIRE_BYTES);
        out.extend_from_slice(&OLAB_STATE_MAGIC);
        out.push(self.round as u8);
        out.extend_from_slice(&self.transcript.to_bytes());
        out.extend_from_slice(&self.rhs.to_wire_bytes());
        write_ring_vec(&mut out, &self.lane);
        match &self.phase {
            VerifyPhase::InitLane(st) => {
                out.push(0);
                out.extend_from_slice(&(st.next_ring as u32).to_le_bytes());
                out.extend_from_slice(&st.lane_rng.to_bytes());
            }
            VerifyPhase::InitAndJl => out.push(1),
            VerifyPhase::JlBeta(st) => {
                out.push(8);
                for &w in &st.jl_seed {
                    out.extend_from_slice(&w.to_le_bytes());
                }
                out.push(st.copy_idx as u8);
                for &v in st.p_vals.iter() {
                    out.extend_from_slice(&v.to_le_bytes());
                }
                for t in 0..st.copy_idx {
                    for j in 0..JL_ROWS {
                        out.extend_from_slice(&st.betas[t][j].to_bytes());
                    }
                }
            }
            VerifyPhase::JlCombine(st) => {
                out.push(2);
                for &w in &st.jl_seed {
                    out.extend_from_slice(&w.to_le_bytes());
                }
                out.extend_from_slice(&(st.next_blk as u32).to_le_bytes());
                out.push(st.next_quad as u8);
                out.extend_from_slice(&(st.ring_idx as u32).to_le_bytes());
                out.push(st.pending_len as u8);
                for row in &st.pending {
                    for f in row {
                        out.extend_from_slice(&f.to_bytes());
                    }
                }
                if st.next_quad > 0 {
                    for row in st.blk_ws.iter() {
                        for f in row {
                            out.extend_from_slice(&f.to_bytes());
                        }
                    }
                }
                for t in 0..JL_COPIES {
                    for j in 0..JL_ROWS {
                        out.extend_from_slice(&st.betas[t][j].to_bytes());
                    }
                }
                for t in 0..JL_COPIES {
                    for k in 0..3 {
                        out.extend_from_slice(&st.gammas[t][k].to_bytes());
                    }
                }
            }
            VerifyPhase::RoundFoldInit => out.push(3),
            VerifyPhase::RoundFoldCols(st) => {
                out.push(4);
                out.extend_from_slice(&(st.next_col as u32).to_le_bytes());
                out.extend_from_slice(&st.rhs_next.to_wire_bytes());
                write_ring_vec(&mut out, &st.cs);
                write_ring_vec(&mut out, &st.alpha_a);
                write_ring_vec(&mut out, &st.alpha_bt);
                write_ring_vec(&mut out, &st.alpha_bh);
                write_ring_vec(&mut out, &st.neg_ca);
                write_ring_vec(&mut out, &st.neg_hc);
                write_xof_vec(&mut out, &st.a_rngs);
                write_xof_vec(&mut out, &st.bt_rngs);
                write_xof_vec(&mut out, &st.bh_rngs);
                write_ring_vec(&mut out, &st.lane_next);
            }
            VerifyPhase::FinalInit => out.push(5),
            VerifyPhase::FinalUnpack(st) => {
                out.push(9);
                write_ring_vec(&mut out, &st.cs);
                out.extend_from_slice(&st.rhs_f.to_wire_bytes());
                write_ring_vec(&mut out, &st.expected_t);
            }
            VerifyPhase::FinalCols(st) => {
                out.push(6);
                out.extend_from_slice(&(st.next_col as u32).to_le_bytes());
                write_ring_vec(&mut out, &st.cs);
                out.extend_from_slice(&st.rhs_f.to_wire_bytes());
                write_ring_vec(&mut out, &st.expected_t);
                write_ring_vec(&mut out, &st.z_coeffs);
                write_xof_vec(&mut out, &st.a_rngs);
                write_acc(&mut out, &st.lane_acc);
                out.extend_from_slice(&(st.a_acc.len() as u32).to_le_bytes());
                for acc in &st.a_acc {
                    write_acc(&mut out, acc);
                }
            }
            VerifyPhase::Verified => out.push(7),
        }
        out
    }

    #[inline(never)]
    pub fn from_bytes(bytes: &[u8]) -> Result<Box<Self>, OuterLabError> {
        let mut cur = bytes;
        let magic = take_slice(&mut cur, 4).ok_or(OuterLabError::CorruptState)?;
        if magic != OLAB_STATE_MAGIC {
            return Err(OuterLabError::CorruptState);
        }
        let round = take_u8(&mut cur).ok_or(OuterLabError::CorruptState)? as usize;
        let transcript = read_transcript(&mut cur)?;
        let rhs = read_ring_box(&mut cur)?;
        let lane = read_ring_vec(&mut cur).ok_or(OuterLabError::CorruptState)?;
        let tag = take_u8(&mut cur).ok_or(OuterLabError::CorruptState)?;
        let phase = match tag {
            0 => VerifyPhase::InitLane(read_init_lane(&mut cur)?),
            1 => VerifyPhase::InitAndJl,
            8 => VerifyPhase::JlBeta(read_jl_beta(&mut cur)?),
            2 => VerifyPhase::JlCombine(read_jl_combine(&mut cur)?),
            3 => VerifyPhase::RoundFoldInit,
            4 => VerifyPhase::RoundFoldCols(read_round_fold_cols(&mut cur)?),
            5 => VerifyPhase::FinalInit,
            9 => VerifyPhase::FinalUnpack(read_final_unpack(&mut cur)?),
            6 => VerifyPhase::FinalCols(read_final_cols(&mut cur)?),
            7 => VerifyPhase::Verified,
            _ => return Err(OuterLabError::CorruptState),
        };
        if !cur.is_empty() {
            return Err(OuterLabError::CorruptState);
        }
        Ok(Box::new(Self {
            round,
            transcript,
            rhs,
            lane,
            phase,
        }))
    }
}

#[inline(never)]
fn read_transcript(cur: &mut &[u8]) -> Result<Box<Transcript>, OuterLabError> {
    let tr_bytes: &[u8; Transcript::SERIALIZED_LEN] =
        take_slice(cur, Transcript::SERIALIZED_LEN)
            .ok_or(OuterLabError::CorruptState)?
            .try_into()
            .unwrap();
    Ok(Box::new(
        Transcript::from_bytes(tr_bytes).ok_or(OuterLabError::CorruptState)?,
    ))
}

#[inline(never)]
fn read_ring_box(cur: &mut &[u8]) -> Result<Box<Ring71Coeff>, OuterLabError> {
    let rhs_bytes: &[u8; RING71_WIRE_BYTES] = take_slice(cur, RING71_WIRE_BYTES)
        .ok_or(OuterLabError::CorruptState)?
        .try_into()
        .unwrap();
    Ok(Box::new(
        Ring71Coeff::from_wire_bytes(rhs_bytes).ok_or(OuterLabError::CorruptState)?,
    ))
}

#[inline(never)]
fn read_init_lane(cur: &mut &[u8]) -> Result<Box<InitLaneState>, OuterLabError> {
    let next_ring = take_u32(cur).ok_or(OuterLabError::CorruptState)? as usize;
    let rng_b: &[u8; XofRng::SERIALIZED_LEN] = take_slice(cur, XofRng::SERIALIZED_LEN)
        .ok_or(OuterLabError::CorruptState)?
        .try_into()
        .unwrap();
    let lane_rng = XofRng::from_bytes(rng_b).ok_or(OuterLabError::CorruptState)?;
    Ok(Box::new(InitLaneState {
        next_ring,
        lane_rng,
    }))
}

#[inline(never)]
fn finalize_jl_traces(
    transcript: &mut Transcript,
    rhs: &mut Ring71Coeff,
    rnd: usize,
    ro: RoundOffsets,
    raw_proof: &[u8],
) -> Result<[[Fp; 3]; JL_COPIES], OuterLabError> {
    // Exact `6f918e3` transcript ordering: absorb ALL 3 `trace_elems` non-interleaved before `gammas`.
    for ti in 0..JL_COPIES {
        let off = ro.trace_off + ti * RING71_WIRE_BYTES;
        transcript.absorb(b"olab/jl-tr-rnd", &round_label(rnd, ti));
        transcript.absorb(b"olab/jl-tr", &raw_proof[off..off + RING71_WIRE_BYTES]);
    }
    let mut gammas = [[Fp::ZERO; 3]; JL_COPIES];
    for ti in 0..JL_COPIES {
        let off = ro.trace_off + ti * RING71_WIRE_BYTES;
        let elem = read_ring_at(raw_proof, off)?;
        let g = sample_deg2_71(transcript, b"olab/jl_gamma", &round_label(rnd, 0x100 + ti));
        gammas[ti] = g;
        let prod = mul_deg2_71(&elem, &g);
        rhs.add_assign(&prod);
    }
    Ok(gammas)
}

#[inline(never)]
fn read_jl_beta(cur: &mut &[u8]) -> Result<Box<JlBetaState>, OuterLabError> {
    let mut jl_seed = [0u64; 4];
    for s in &mut jl_seed {
        *s = take_u64(cur).ok_or(OuterLabError::CorruptState)?;
    }
    let copy_idx = take_u8(cur).ok_or(OuterLabError::CorruptState)? as usize;
    if copy_idx >= JL_COPIES {
        return Err(OuterLabError::CorruptState);
    }
    let mut p_vals = boxed_zero_p_vals();
    for slot in p_vals.iter_mut() {
        *slot = i64::from_le_bytes(
            take_slice(cur, 8)
                .ok_or(OuterLabError::CorruptState)?
                .try_into()
                .unwrap(),
        );
    }
    let mut betas = boxed_zero_betas();
    for t in 0..copy_idx {
        for j in 0..JL_ROWS {
            betas[t][j] = take_fp(cur).ok_or(OuterLabError::CorruptState)?;
        }
    }
    Ok(Box::new(JlBetaState {
        jl_seed,
        copy_idx,
        p_vals,
        betas,
    }))
}

#[inline(never)]
fn read_jl_combine(cur: &mut &[u8]) -> Result<Box<JlCombineState>, OuterLabError> {
    let mut jl_seed = [0u64; 4];
    for s in &mut jl_seed {
        *s = take_u64(cur).ok_or(OuterLabError::CorruptState)?;
    }
    let next_blk = take_u32(cur).ok_or(OuterLabError::CorruptState)? as usize;
    let next_quad = take_u8(cur).ok_or(OuterLabError::CorruptState)? as usize;
    if next_quad >= JL_QUADS {
        return Err(OuterLabError::CorruptState);
    }
    let ring_idx = take_u32(cur).ok_or(OuterLabError::CorruptState)? as usize;
    let pending_len = take_u8(cur).ok_or(OuterLabError::CorruptState)? as usize;
    if pending_len >= DEG71 {
        return Err(OuterLabError::CorruptState);
    }
    let mut pending = Vec::with_capacity(pending_len);
    for _ in 0..pending_len {
        let mut row = [Fp::ZERO; JL_COPIES];
        for f in &mut row {
            *f = take_fp(cur).ok_or(OuterLabError::CorruptState)?;
        }
        pending.push(row);
    }
    let mut blk_ws = boxed_zero_blk_ws();
    if next_quad > 0 {
        for row in blk_ws.iter_mut() {
            for f in row {
                *f = take_fp(cur).ok_or(OuterLabError::CorruptState)?;
            }
        }
    }
    let mut betas = boxed_zero_betas();
    for t in 0..JL_COPIES {
        for j in 0..JL_ROWS {
            betas[t][j] = take_fp(cur).ok_or(OuterLabError::CorruptState)?;
        }
    }
    let mut gammas = [[Fp::ZERO; 3]; JL_COPIES];
    for t in 0..JL_COPIES {
        for k in 0..3 {
            gammas[t][k] = take_fp(cur).ok_or(OuterLabError::CorruptState)?;
        }
    }
    Ok(Box::new(JlCombineState {
        jl_seed,
        next_blk,
        next_quad,
        ring_idx,
        pending_len,
        pending,
        blk_ws,
        betas,
        gammas,
    }))
}

#[inline(never)]
fn read_round_fold_cols(cur: &mut &[u8]) -> Result<Box<RoundFoldColsState>, OuterLabError> {
    let next_col = take_u32(cur).ok_or(OuterLabError::CorruptState)? as usize;
    let rhs_next = *read_ring_box(cur)?;
    let cs = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let alpha_a = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let alpha_bt = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let alpha_bh = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let neg_ca = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let neg_hc = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let a_rngs = read_xof_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let bt_rngs = read_xof_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let bh_rngs = read_xof_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let lane_next = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    Ok(Box::new(RoundFoldColsState {
        next_col,
        rhs_next,
        cs,
        alpha_a,
        alpha_bt,
        alpha_bh,
        neg_ca,
        neg_hc,
        a_rngs,
        bt_rngs,
        bh_rngs,
        lane_next,
    }))
}

#[inline(never)]
fn read_final_unpack(cur: &mut &[u8]) -> Result<Box<FinalUnpackState>, OuterLabError> {
    let cs = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let rhs_f = read_ring_box(cur)?;
    let expected_t = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    Ok(Box::new(FinalUnpackState {
        cs,
        rhs_f: *rhs_f,
        expected_t,
    }))
}

#[inline(never)]
fn read_final_cols(cur: &mut &[u8]) -> Result<Box<FinalColsState>, OuterLabError> {
    let next_col = take_u32(cur).ok_or(OuterLabError::CorruptState)? as usize;
    let cs = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let rhs_f = read_ring_box(cur)?;
    let expected_t = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let z_coeffs = read_ring_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let a_rngs = read_xof_vec(cur).ok_or(OuterLabError::CorruptState)?;
    let mut lane_acc = Box::new(Ring71Acc::ZERO);
    read_acc_into(cur, &mut lane_acc).ok_or(OuterLabError::CorruptState)?;
    let n_acc = take_u32(cur).ok_or(OuterLabError::CorruptState)? as usize;
    if n_acc > cur.len() / (NTT71_LEN * 8) {
        return Err(OuterLabError::CorruptState);
    }
    let mut a_acc = vec![Ring71Acc::ZERO; n_acc];
    for slot in &mut a_acc {
        read_acc_into(cur, slot).ok_or(OuterLabError::CorruptState)?;
    }
    Ok(Box::new(FinalColsState {
        next_col,
        cs,
        rhs_f: *rhs_f,
        expected_t,
        z_coeffs,
        a_rngs,
        lane_acc,
        a_acc,
    }))
}

type RoundAlphas = (
    Box<Ring71Coeff>,
    Vec<Ring71Coeff>,
    Vec<Ring71Coeff>,
    Vec<Ring71Coeff>,
);

#[inline(never)]
fn compute_round_alphas(
    rp: OuterRoundPlan,
    ro: RoundOffsets,
    raw_proof: &[u8],
    rhs: &Ring71Coeff,
    h_elems: &[Ring71Coeff],
    cs: &[Ring71Coeff],
    alpha: &Ring71Coeff,
) -> Result<RoundAlphas, OuterLabError> {
    let mut cur = Box::new(*alpha);
    let mut rhs_next = Box::new(if rp.commit_h {
        *rhs
    } else {
        eval_folded_rhs_coeff(rhs, h_elems, cs)
    });
    let mut alpha_a = Vec::with_capacity(rp.rank_a);
    for _ in 0..rp.rank_a {
        alpha_a.push(*cur);
        *cur = cur.mul(alpha);
    }
    if !rp.commit_t {
        for r in 0..rp.rank_a {
            let mut t_fold = Box::new(read_ring_at(raw_proof, ro.t_off + r * RING71_WIRE_BYTES)?);
            for b in 1..rp.arity {
                let tb = read_ring_at(
                    raw_proof,
                    ro.t_off + (b * rp.rank_a + r) * RING71_WIRE_BYTES,
                )?;
                let prod = cs[b].mul(&tb);
                t_fold.add_assign(&prod);
            }
            let prod = alpha_a[r].mul(&t_fold);
            rhs_next.add_assign(&prod);
        }
    }
    let mut alpha_bt = Vec::new();
    if rp.commit_t {
        alpha_bt.reserve(rp.rank_o);
        for r in 0..rp.rank_o {
            let w = *cur;
            *cur = cur.mul(alpha);
            let u1r = read_ring_at(raw_proof, ro.t_off + r * RING71_WIRE_BYTES)?;
            let prod = w.mul(&u1r);
            rhs_next.add_assign(&prod);
            alpha_bt.push(w);
        }
    }
    let mut alpha_bh = Vec::new();
    if rp.commit_h {
        alpha_bh.reserve(rp.rank_o);
        for r in 0..rp.rank_o {
            let w = *cur;
            *cur = cur.mul(alpha);
            let prod = w.mul(&h_elems[r]);
            rhs_next.add_assign(&prod);
            alpha_bh.push(w);
        }
    }
    Ok((rhs_next, alpha_a, alpha_bt, alpha_bh))
}

#[inline(never)]
fn build_neg_tables(
    rp: OuterRoundPlan,
    cs: &[Ring71Coeff],
    alpha_a: &[Ring71Coeff],
) -> (Vec<Ring71Coeff>, Vec<Ring71Coeff>) {
    let mut neg_ca = Vec::new();
    if rp.commit_t {
        neg_ca.reserve(rp.arity * rp.rank_a);
        for b in 0..rp.arity {
            for r in 0..rp.rank_a {
                let prod = if b == 0 {
                    alpha_a[r]
                } else {
                    cs[b].mul(&alpha_a[r])
                };
                neg_ca.push(Ring71Coeff::ZERO.sub(&prod));
            }
        }
    }
    let mut neg_hc = Vec::new();
    if rp.commit_h {
        neg_hc.reserve(rp.num_h());
        let one = Ring71Coeff::one();
        for a in 1..rp.arity {
            let ca2_m1 = cs[a].mul(&cs[a]).sub(&one);
            neg_hc.push(Ring71Coeff::ZERO.sub(&ca2_m1));
        }
        for a in 0..rp.arity {
            for b in (a + 1)..rp.arity {
                let cab = if a == 0 { cs[b] } else { cs[a].mul(&cs[b]) };
                neg_hc.push(Ring71Coeff::ZERO.sub(&cab));
            }
        }
    }
    (neg_ca, neg_hc)
}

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

fn take_u64(cur: &mut &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(take_slice(cur, 8)?.try_into().ok()?))
}

fn take_u128(cur: &mut &[u8]) -> Option<u128> {
    Some(u128::from_le_bytes(take_slice(cur, 16)?.try_into().ok()?))
}

fn take_fp(cur: &mut &[u8]) -> Option<Fp> {
    let b: [u8; 8] = take_slice(cur, 8)?.try_into().ok()?;
    Fp::from_bytes(&b)
}

#[inline(never)]
fn write_ring_vec(out: &mut Vec<u8>, v: &[Ring71Coeff]) {
    out.extend_from_slice(&(v.len() as u32).to_le_bytes());
    let start = out.len();
    out.resize(start + v.len() * DEG71 * 8, 0);
    for (ring_bytes, ring) in out[start..].chunks_exact_mut(DEG71 * 8).zip(v) {
        for (bytes, coeff) in ring_bytes.chunks_exact_mut(8).zip(&ring.0) {
            bytes.copy_from_slice(&coeff.to_bytes());
        }
    }
}

#[inline(never)]
fn read_ring_vec(cur: &mut &[u8]) -> Option<Vec<Ring71Coeff>> {
    let n = take_u32(cur)? as usize;
    let bytes = take_slice(cur, n.checked_mul(DEG71 * 8)?)?;
    let mut out = Vec::with_capacity(n);
    for ring_bytes in bytes.chunks_exact(DEG71 * 8) {
        let mut ring = Ring71Coeff::ZERO;
        for (dst, bytes) in ring.0.iter_mut().zip(ring_bytes.chunks_exact(8)) {
            *dst = Fp::from_bytes(bytes.try_into().ok()?)?;
        }
        out.push(ring);
    }
    Some(out)
}

#[inline(never)]
fn write_xof_vec(out: &mut Vec<u8>, v: &[XofRng]) {
    out.extend_from_slice(&(v.len() as u32).to_le_bytes());
    for x in v {
        out.extend_from_slice(&x.to_bytes());
    }
}

#[inline(never)]
fn read_xof_vec(cur: &mut &[u8]) -> Option<Vec<XofRng>> {
    let n = take_u32(cur)? as usize;
    if n > cur.len() / (XofRng::SERIALIZED_LEN) {
        return None;
    }
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let b: &[u8; XofRng::SERIALIZED_LEN] =
            take_slice(cur, XofRng::SERIALIZED_LEN)?.try_into().ok()?;
        out.push(XofRng::from_bytes(b)?);
    }
    Some(out)
}

#[inline(never)]
fn write_acc(out: &mut Vec<u8>, acc: &Ring71Acc) {
    for &f in &acc.0 {
        out.extend_from_slice(&f.to_bytes());
    }
}

#[inline(never)]
fn read_acc_into(cur: &mut &[u8], out: &mut Ring71Acc) -> Option<()> {
    for slot in &mut out.0 {
        *slot = take_fp(cur)?;
    }
    Some(())
}

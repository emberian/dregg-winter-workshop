//! Zero-allocator `#![no_std]` stateful cursor verifier for `Ring71 OuterLab`
//! (`R = Z_{p61}[X] / Phi_71(X) = GF(p61^70)`) — the `SLBZ` v2 lattice folding core —
//! designed for Solana `SBPFv3` (`pinocchio::no_allocator!()`, `< 3.5 KiB` stack per frame,
//! `<= 1.4M CU` per crank).
//!
//! Verifies the exact `OuterLabProof::to_bytes()` wire format produced by
//! `crate::outer_lab::prove_outer_lab_seeded` across `1..=4` rounds and both
//! [`SecurityTier::Everyday80`] (`delta_0 <= 1.0045`, `1 x 256` JL rows, `C_{28,9}` with 64 fold
//! nonces, `86.1b` CL21 quantum / `97.8b` classical Core-SVP) and
//! [`SecurityTier::Standard128`] (`delta_0 <= 1.003409`, `2 x 256 = 512` JL rows, `C_{30,11}` with
//! 32 fold nonces, `128.2b` CL21 quantum / `145.7b` classical Core-SVP).
//!
//! All Module-SIS ranks (`rank_a`, `rank_o`) and exact worst-case `LEASH`-safe `l_2` bounds are
//! recomputed on-chain from `(tier, n0, in_bound_sq, schedule)` using
//! [`crate::ring71::sis_rank_ring71_for_tier`] and [`crate::ring71::exact_decomp_params`], so a
//! prover cannot weaken ranks or downgrade security tiers.

use dsig_field::fp::{Fp, P};
use dsig_field::keccak::{DOMAIN_RNG, RATE, State, keccak_p12};
use dsig_field::transcript::{Transcript, WordChannel};

mod witness;
use crate::golomb_rice::{WIDE_MAX_BITS, unpack_wide_into};
use crate::ring71::{
    CHAL71_L2_SQ, CHAL71_STD128_L2_SQ, DEG71, NTT71_LEN, RING71_WIRE_BYTES, Ring71Coeff,
    SecurityTier, add_mul_deg2_acc, exact_decomp_params, fp_from_signed, mul_deg2_71,
    sample_chal71_for_tier, sample_deg2_71, sample_uniform71, sis_rank_ring71_for_tier,
};

/// Canonical 4-byte wire magic prefix for seeded `Ring71 OuterLab` (`OLB1`) proof payloads.
pub const OLB_MAGIC: [u8; 4] = *b"OLB1";
/// Maximum `OuterLab` folding rounds supported on-chain.
pub const OLB_MAX_ROUNDS: usize = 4;
/// Exact maximum byte length of `OuterLabPlan::transcript_bytes()` across `1..=OLB_MAX_ROUNDS`:
/// `32 B` header (`n0`, `in_bound_sq`, `rounds.len()`) + `54 B` per round + `1 B` non-default tier tag.
pub const OLB_PLAN_BYTES_MAX: usize = 32 + OLB_MAX_ROUNDS * 54 + 1;
const _: () = assert!(OLB_PLAN_BYTES_MAX == 249);
/// Maximum block arity per round supported on-chain.
pub const OLB_MAX_ARITY: usize = 16;
/// Maximum inner/outer Module-SIS rank supported on-chain (covers `Standard128` cleanly).
pub const OLB_MAX_RANK: usize = 24;
/// Rows per independent JL projection block.
pub const OLB_JL_ROWS: usize = 256;
/// Maximum independent JL projection blocks (`1` for `Everyday80`, `2` for `Standard128`).
pub const OLB_JL_MAX_REPS: usize = 2;
/// Maximum total JL rows (`512`).
pub const OLB_JL_MAX_ROWS: usize = OLB_JL_ROWS * OLB_JL_MAX_REPS;
/// Independent trace batches binding each JL projection (`p^-3 < 2^-182`).
pub const OLB_JL_COPIES: usize = 3;
/// Coefficients per `4`-row JL TurboSHAKE256 tile (`17 * 8 = 136`).
const OLB_JL_BLOCK_COEFFS: usize = 136;
/// Number of 4-row quads per 256-row JL block (`64`).
const OLB_JL_QUADS: usize = OLB_JL_ROWS / 4;

/// Fixed byte length of `OLB1` header excluding the `4 * num_rounds` schedule tail.
pub const OLB_HEADER_FIXED_BYTES: usize = 4 + 1 + 1 + 2 + 4 + 16 + 32 + 32 + 32 + RING71_WIRE_BYTES;

/// Domain tag for seeded `Ring71 OuterLab` Fiat-Shamir transcripts (shared with host prover).
pub const OLB_SEEDED_TRANSCRIPT_DOMAIN: &[u8] = b"dsig/outer-lab-seeded/v1";
/// Domain tag for deterministic initial lane expansion from `(lane_seed, statement_digest)`.
pub const OLB_SEEDED_LANE_DOMAIN: &[u8] = b"olab/seeded-lane/v1";

/// Cursor steps executed sequentially by [`olab_verify_crank_step`].
pub const OLAB_STEP_INIT: u8 = 0;
pub const OLAB_STEP_INIT_LANE: u8 = 1;
pub const OLAB_STEP_ROUND_PREP: u8 = 2;
pub const OLAB_STEP_JL_COMBINE: u8 = 3;
pub const OLAB_STEP_FOLD_PREP: u8 = 4;
pub const OLAB_STEP_FOLD_LANE: u8 = 5;
pub const OLAB_STEP_ACCUM_A: u8 = 6;
pub const OLAB_STEP_INIT_BT: u8 = 7;
pub const OLAB_STEP_ACCUM_BT: u8 = 8;
pub const OLAB_STEP_INIT_BH: u8 = 9;
pub const OLAB_STEP_ACCUM_BH: u8 = 10;
pub const OLAB_STEP_FINAL_UNPACK: u8 = 11;
pub const OLAB_STEP_FINAL_LHS: u8 = 12;
pub const OLAB_STEP_FINAL_COMMIT: u8 = 13;
pub const OLAB_STEP_DONE: u8 = 14;

/// Default work chunks per crank tuned to stay comfortably under `1.4M CU` on Solana `SBPFv3`.
pub const OLAB_LANE_INIT_CHUNK: usize = 19;
pub const OLAB_FOLD_LANE_CHUNK: usize = 16;
pub const OLAB_MAT_COL_CHUNK: usize = 16;
pub const OLAB_DIGIT_INIT_CHUNK: usize = 32;
pub const OLAB_FINAL_COL_CHUNK: usize = 16;

/// Verification errors returned by the zero-alloc `Ring71 OuterLab` verifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OlabError {
    Shape,
    TierDowngrade,
    NonCanonicalField,
    JlProjectionBound,
    JlTraceMismatch,
    FinalL2Bound,
    LinearLane,
    AjtaiCommitment,
    ScratchTooSmall,
}

// ---------------------------------------------------------------------------------------------
// Small zero-alloc counter-mode `XofRng` (184 B state, bit-exact with `dsig_field::rng::XofRng`)

/// Single-block counter-mode TurboSHAKE256 stream bit-for-bit identical to
/// `dsig_field::rng::XofRng::from_seed`, using `184 B` POD state and `200 B` stack.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct SmallXofPod {
    pub seed_words: [u64; 4],
    pub counter: u64,
    pub used: u32,
    pub _pad: u32,
    pub buf: [u8; RATE],
}

impl SmallXofPod {
    pub const fn zeroed() -> Self {
        Self {
            seed_words: [0; 4],
            counter: 0,
            used: RATE as u32,
            _pad: 0,
            buf: [0; RATE],
        }
    }

    #[inline(never)]
    pub fn reset(&mut self, seed: &[u8; 32]) {
        let mut i = 0usize;
        while i < 4 {
            let o = 8 * i;
            self.seed_words[i] = u64::from_le_bytes([
                seed[o], seed[o + 1], seed[o + 2], seed[o + 3],
                seed[o + 4], seed[o + 5], seed[o + 6], seed[o + 7],
            ]);
            i += 1;
        }
        self.counter = 0;
        self.used = RATE as u32;
    }

    #[inline(never)]
    fn refill(&mut self) {
        let mut s: State = [0u64; 25];
        s[0] = self.seed_words[0];
        s[1] = self.seed_words[1];
        s[2] = self.seed_words[2];
        s[3] = self.seed_words[3];
        s[4] = self.counter;
        s[5] = DOMAIN_RNG as u64;
        s[16] = 0x8000_0000_0000_0000;
        keccak_p12(&mut s);
        let mut i = 0usize;
        while i < 17 {
            let b = s[i].to_le_bytes();
            let o = 8 * i;
            self.buf[o..o + 8].copy_from_slice(&b);
            i += 1;
        }
        self.counter += 1;
        self.used = 0;
    }

    #[inline(never)]
    pub fn fill(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if (self.used as usize) >= RATE {
                self.refill();
            }
            let avail = RATE - (self.used as usize);
            let take = avail.min(out.len());
            let u = self.used as usize;
            out[..take].copy_from_slice(&self.buf[u..u + take]);
            self.used += take as u32;
            out = &mut out[take..];
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let u = self.used as usize;
        if u + 8 <= RATE {
            let v = u64::from_le_bytes([
                self.buf[u], self.buf[u + 1], self.buf[u + 2], self.buf[u + 3],
                self.buf[u + 4], self.buf[u + 5], self.buf[u + 6], self.buf[u + 7],
            ]);
            self.used = (u + 8) as u32;
            return v;
        }
        let mut b = [0u8; 8];
        self.fill(&mut b);
        u64::from_le_bytes(b)
    }

    #[inline]
    pub fn fp(&mut self) -> Fp {
        loop {
            let v = self.next_u64() & ((1u64 << 61) - 1);
            if v < P {
                return Fp::from_canonical(v).unwrap();
            }
        }
    }

    #[inline(never)]
    pub fn ring71_ntt_into(&mut self, out_n: &mut [u64; NTT71_LEN], ctmp: &mut [u64; DEG71]) {
        let mut i = 0usize;
        while i < DEG71 {
            ctmp[i] = self.fp().value();
            i += 1;
        }
        crt_forward_raw(ctmp, out_n);
    }
}

/// POD snapshot of a 12-round `dsig_field::Transcript` (`344 B`, 8-byte aligned).
#[derive(Clone, Copy)]
#[repr(C)]
pub struct TranscriptPod {
    pub state: [u64; 25],
    pub pos: u32,
    pub used: u32,
    pub buffer: [u8; RATE],
}

impl TranscriptPod {
    pub const fn zeroed() -> Self {
        Self {
            state: [0; 25],
            pos: 0,
            used: RATE as u32,
            buffer: [0; RATE],
        }
    }

    #[inline(never)]
    pub fn save(&mut self, tr: &Transcript) {
        let (st, pos, buf, used) = tr.raw_parts();
        self.state = st;
        self.pos = pos as u32;
        self.used = used as u32;
        self.buffer = buf;
    }

    #[inline(never)]
    pub fn load(&self) -> Option<Transcript> {
        Transcript::from_raw_parts(self.state, self.pos as usize, self.buffer, self.used as usize)
    }
}

// ---------------------------------------------------------------------------------------------
// Deterministic schedule evaluation & `OLB1` wire header (recomputes exact SIS ranks on-chain!)

/// One round's validated plan (POD, 8-byte aligned, no `u128` fields for strict alignment parity).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct OlabRoundPlanPod {
    pub n_in: u32,
    pub arity: u32,
    pub bw: u32,
    pub rank_a: u32,
    pub rank_o: u32,
    pub digit_bits: u32,
    pub digits: u32,
    pub flags: u32, // bit 0 = commit_t, bit 1 = commit_h
    pub in_bound_sq_lo: u64,
    pub in_bound_sq_hi: u64,
    pub out_bound_sq_lo: u64,
    pub out_bound_sq_hi: u64,
}

impl OlabRoundPlanPod {
    pub const fn zeroed() -> Self {
        Self {
            n_in: 0,
            arity: 0,
            bw: 0,
            rank_a: 0,
            rank_o: 0,
            digit_bits: 0,
            digits: 0,
            flags: 0,
            in_bound_sq_lo: 0,
            in_bound_sq_hi: 0,
            out_bound_sq_lo: 0,
            out_bound_sq_hi: 0,
        }
    }

    #[inline(always)]
    pub const fn commit_t(&self) -> bool {
        (self.flags & 1) != 0
    }

    #[inline(always)]
    pub const fn commit_h(&self) -> bool {
        (self.flags & 2) != 0
    }

    #[inline(always)]
    pub const fn in_bound_sq(&self) -> u128 {
        (self.in_bound_sq_lo as u128) | ((self.in_bound_sq_hi as u128) << 64)
    }

    #[inline(always)]
    pub const fn out_bound_sq(&self) -> u128 {
        (self.out_bound_sq_lo as u128) | ((self.out_bound_sq_hi as u128) << 64)
    }

    #[inline(always)]
    pub const fn num_h(&self) -> usize {
        let a = self.arity as usize;
        a * (a + 1) / 2 - 1
    }

    #[inline(always)]
    pub const fn len_t_digits(&self) -> usize {
        if self.commit_t() {
            (self.arity as usize) * (self.rank_a as usize) * (self.digits as usize)
        } else {
            0
        }
    }

    #[inline(always)]
    pub const fn len_h_digits(&self) -> usize {
        if self.commit_h() {
            self.num_h() * (self.digits as usize)
        } else {
            0
        }
    }

    #[inline(always)]
    pub const fn n_out(&self) -> usize {
        (self.bw as usize) + self.len_t_digits() + self.len_h_digits()
    }
}

/// Validated `OLB1` header with on-chain-recomputed Module-SIS ranks and `l_2` bounds.
#[derive(Clone, Copy)]
pub struct OlbHeader {
    pub tier: SecurityTier,
    pub num_rounds: usize,
    pub n0: usize,
    pub in_bound_sq: u128,
    pub crs_seed: [u8; 32],
    pub lane_seed: [u8; 32],
    pub statement_digest: [u8; 32],
    pub rhs: Ring71Coeff,
    pub rounds: [OlabRoundPlanPod; OLB_MAX_ROUNDS],
    pub max_lane_rings: usize,
}

const fn ceil_sqrt_u128(x: u128) -> u128 {
    let r = x.isqrt();
    if r * r == x { r } else { r + 1 }
}

const fn jl_proven_sq_u128(b_sq: u128) -> Option<u128> {
    match b_sq.checked_mul(256) {
        Some(v) => Some(v.div_ceil(30)),
        None => None,
    }
}

const fn honest_fold_grow_sq_nostd(n_in: usize, arity: usize, tier: SecurityTier) -> u128 {
    let base = if n_in < 64 {
        512
    } else {
        match arity {
            2 => 160,
            3 => 192,
            4 => 216,
            _ => 240,
        }
    };
    match tier {
        SecurityTier::Everyday80 => base,
        SecurityTier::Standard128 => (base * CHAL71_STD128_L2_SQ as u128).div_ceil(CHAL71_L2_SQ as u128),
    }
}

const fn outer_lab_sis_bound_sq_nostd(
    z_proven_sq: u128,
    in_bound_sq: u128,
    arity: usize,
    tier: SecurityTier,
) -> Option<u128> {
    let Some(u_in_sq) = jl_proven_sq_u128(in_bound_sq) else { return None };
    let op2 = tier.chal71_op2_ceil() as u128;
    let Some(t1) = (arity as u128 - 1).checked_mul(op2 * op2) else { return None };
    let Some(l_sq_sum) = 1u128.checked_add(t1) else { return None };
    let Some(fold_in_sq) = l_sq_sum.checked_mul(u_in_sq) else { return None };
    let b_fold = ceil_sqrt_u128(fold_in_sq);
    let b_z = ceil_sqrt_u128(z_proven_sq);
    let Some(beta) = b_z.checked_add(b_fold) else { return None };
    beta.checked_mul(beta)
}

/// Evaluate and validate an `OuterLab` schedule strictly on-chain (`const`-compatible integer math,
/// bit-exact with `outer_lab::eval_schedule_for_tier`).
#[inline(never)]
pub fn eval_schedule_nostd(
    n0: usize,
    in_bound_sq: u128,
    spec: &[(usize, bool, bool, u32)],
    tier: SecurityTier,
) -> Option<([OlabRoundPlanPod; OLB_MAX_ROUNDS], usize)> {
    const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
    const MAX_BOUND_SQ: u128 = 1u128 << 115;

    if spec.is_empty() || spec.len() > OLB_MAX_ROUNDS || n0 == 0 || in_bound_sq == 0 {
        return None;
    }
    let mut rounds = [OlabRoundPlanPod::zeroed(); OLB_MAX_ROUNDS];
    let mut max_lane_rings = 0usize;
    let mut n = n0;
    let mut b_in_sq = in_bound_sq;
    let mut idx = 0usize;
    while idx < spec.len() {
        let (arity, commit_t, commit_h, digit_bits) = spec[idx];
        let is_last = idx + 1 == spec.len();
        if arity < 2 || arity > OLB_MAX_ARITY || (is_last && (commit_t || commit_h)) {
            return None;
        }
        if (commit_t || commit_h) && !(2..=30).contains(&digit_bits) {
            return None;
        }
        let bw = n.div_ceil(arity);
        let grow = honest_fold_grow_sq_nostd(n, arity, tier);
        let b_z_sq = b_in_sq.checked_mul(grow)?;
        if b_in_sq >= MAX_BOUND_SQ || b_z_sq >= MAX_BOUND_SQ {
            return None;
        }
        let num_h = arity * (arity + 1) / 2 - 1;
        let (digits, coeff_sq_1) = if commit_t || commit_h {
            exact_decomp_params(digit_bits)
        } else {
            (0, 0)
        };

        let mut rank_a = 4usize;
        let mut rank_o = 0usize;
        let mut out_bound_sq = b_z_sq;
        let mut converged = false;
        let mut it = 0usize;
        while it < 8 {
            let t_rings = if commit_t { arity * rank_a } else { 0 };
            let h_rings = if commit_h { num_h } else { 0 };
            let th_rings = t_rings + h_rings;
            let b_th_sq = (th_rings as u128).checked_mul(DEG71 as u128)?.checked_mul(coeff_sq_1)?;
            out_bound_sq = b_z_sq.checked_add(b_th_sq)?;
            if out_bound_sq >= MAX_BOUND_SQ {
                return None;
            }
            let z_proven_sq = if is_last { out_bound_sq } else { jl_proven_sq_u128(out_bound_sq)? };
            let beta_a_sq = outer_lab_sis_bound_sq_nostd(z_proven_sq, b_in_sq, arity, tier)?;
            if beta_a_sq >= MAX_BETA_SQ {
                return None;
            }
            let new_ra = sis_rank_ring71_for_tier(beta_a_sq, 1, tier);
            let new_ro = if commit_t || commit_h {
                let bo_sq = z_proven_sq.checked_mul(4)?;
                if bo_sq >= MAX_BETA_SQ {
                    return None;
                }
                sis_rank_ring71_for_tier(bo_sq, 1, tier)
            } else {
                0
            };
            if new_ra == rank_a && new_ro == rank_o {
                converged = true;
                break;
            }
            rank_a = new_ra;
            rank_o = new_ro;
            it += 1;
        }
        if !converged || rank_a > OLB_MAX_RANK || rank_o > OLB_MAX_RANK {
            return None;
        }
        let padded = arity.checked_mul(bw)?;
        // Padded lane lengths and column cursors have to fit u32 too.
        u32::try_from(padded).ok()?;
        if padded > max_lane_rings {
            max_lane_rings = padded;
        }
        let rp = OlabRoundPlanPod {
            n_in: n as u32,
            arity: arity as u32,
            bw: bw as u32,
            rank_a: rank_a as u32,
            rank_o: rank_o as u32,
            digit_bits: if commit_t || commit_h { digit_bits } else { 0 },
            digits: digits as u32,
            flags: (commit_t as u32) | ((commit_h as u32) << 1),
            in_bound_sq_lo: b_in_sq as u64,
            in_bound_sq_hi: (b_in_sq >> 64) as u64,
            out_bound_sq_lo: out_bound_sq as u64,
            out_bound_sq_hi: (out_bound_sq >> 64) as u64,
        };
        n = rp.n_out();
        b_in_sq = out_bound_sq;
        rounds[idx] = rp;
        idx += 1;
    }
    Some((rounds, max_lane_rings))
}

/// Parse an `OLB1` header and recompute exact on-chain Module-SIS ranks and `l_2` bounds.
/// Returns `(header, header_byte_len)`.
#[inline(never)]
pub fn parse_olb_header(payload: &[u8]) -> Result<(OlbHeader, usize), OlabError> {
    if payload.len() < OLB_HEADER_FIXED_BYTES + 4 || payload[0..4] != OLB_MAGIC {
        return Err(OlabError::Shape);
    }
    let tier = SecurityTier::from_u8(payload[4]).ok_or(OlabError::Shape)?;
    let num_rounds = payload[5] as usize;
    if num_rounds == 0 || num_rounds > OLB_MAX_ROUNDS || payload[6] != 0 || payload[7] != 0 {
        return Err(OlabError::Shape);
    }
    let hdr_len = OLB_HEADER_FIXED_BYTES + 4 * num_rounds;
    if payload.len() <= hdr_len {
        return Err(OlabError::Shape);
    }
    let n0 = u32::from_le_bytes([payload[8], payload[9], payload[10], payload[11]]) as usize;
    let lo = u64::from_le_bytes([
        payload[12], payload[13], payload[14], payload[15],
        payload[16], payload[17], payload[18], payload[19],
    ]);
    let hi = u64::from_le_bytes([
        payload[20], payload[21], payload[22], payload[23],
        payload[24], payload[25], payload[26], payload[27],
    ]);
    let in_bound_sq = (lo as u128) | ((hi as u128) << 64);

    let mut crs_seed = [0u8; 32];
    let mut lane_seed = [0u8; 32];
    let mut statement_digest = [0u8; 32];
    crs_seed.copy_from_slice(&payload[28..60]);
    lane_seed.copy_from_slice(&payload[60..92]);
    statement_digest.copy_from_slice(&payload[92..124]);

    let rhs_bytes: &[u8; RING71_WIRE_BYTES] = payload[124..124 + RING71_WIRE_BYTES]
        .try_into()
        .map_err(|_| OlabError::Shape)?;
    let rhs = Ring71Coeff::from_wire_bytes(rhs_bytes).ok_or(OlabError::NonCanonicalField)?;

    let mut spec = [(0usize, false, false, 0u32); OLB_MAX_ROUNDS];
    let mut r = 0usize;
    while r < num_rounds {
        let o = OLB_HEADER_FIXED_BYTES + 4 * r;
        let arity = payload[o] as usize;
        let ct = payload[o + 1];
        let ch = payload[o + 2];
        let db = payload[o + 3] as u32;
        if ct > 1 || ch > 1 {
            return Err(OlabError::Shape);
        }
        spec[r] = (arity, ct == 1, ch == 1, db);
        r += 1;
    }

    let (rounds, max_lane_rings) =
        eval_schedule_nostd(n0, in_bound_sq, &spec[..num_rounds], tier).ok_or(OlabError::Shape)?;

    Ok((
        OlbHeader {
            tier,
            num_rounds,
            n0,
            in_bound_sq,
            crs_seed,
            lane_seed,
            statement_digest,
            rhs,
            rounds,
            max_lane_rings,
        },
        hdr_len,
    ))
}

/// Encode `OuterLabPlan::transcript_bytes()` bit-for-bit into `out` without allocating.
#[inline(never)]
pub fn encode_plan_transcript_bytes(
    tier: SecurityTier,
    n0: usize,
    in_bound_sq: u128,
    rounds: &[OlabRoundPlanPod],
    out: &mut [u8; OLB_PLAN_BYTES_MAX],
) -> usize {
    let mut pos = 0usize;
    out[pos..pos + 8].copy_from_slice(&(n0 as u64).to_le_bytes());
    pos += 8;
    out[pos..pos + 16].copy_from_slice(&in_bound_sq.to_le_bytes());
    pos += 16;
    out[pos..pos + 8].copy_from_slice(&(rounds.len() as u64).to_le_bytes());
    pos += 8;
    let mut i = 0usize;
    while i < rounds.len() {
        let rp = &rounds[i];
        out[pos..pos + 4].copy_from_slice(&rp.arity.to_le_bytes());
        pos += 4;
        out[pos..pos + 4].copy_from_slice(&rp.bw.to_le_bytes());
        pos += 4;
        out[pos..pos + 4].copy_from_slice(&rp.rank_a.to_le_bytes());
        pos += 4;
        out[pos] = rp.commit_t() as u8;
        pos += 1;
        out[pos] = rp.commit_h() as u8;
        pos += 1;
        out[pos..pos + 4].copy_from_slice(&rp.rank_o.to_le_bytes());
        pos += 4;
        out[pos..pos + 4].copy_from_slice(&rp.digit_bits.to_le_bytes());
        pos += 4;
        out[pos..pos + 16].copy_from_slice(&rp.in_bound_sq().to_le_bytes());
        pos += 16;
        out[pos..pos + 16].copy_from_slice(&rp.out_bound_sq().to_le_bytes());
        pos += 16;
        i += 1;
    }
    if tier != SecurityTier::Everyday80 {
        out[pos] = tier as u8;
        pos += 1;
    }
    pos
}

/// Exact scratch tail bytes needed in `StageBuffer` for `max_lane_rings` (`Ring71Ntt` elements).
#[inline]
pub const fn olab_lane_tail_bytes(max_lane_rings: usize) -> usize {
    max_lane_rings * NTT71_LEN * 8
}

// ---------------------------------------------------------------------------------------------
// Zero-alloc persistent cursor state (`OlabState`, POD inside `StageBuffer`)

/// Scratch registers inside [`OlabState`] so every SBF step keeps `< 1.5 KiB` stack (zero by-value
/// `1,152 B` `Ring71Ntt` / `Ring71Acc` stack copies).
#[repr(C)]
pub struct OlabScratch {
    pub n0: [u64; NTT71_LEN],
    pub n1: [u64; NTT71_LEN],
    pub n2: [u64; NTT71_LEN],
    pub n3: [u64; NTT71_LEN],
    pub c0: [u64; DEG71],
    pub c1: [u64; DEG71],
}

/// Persistent zero-alloc cursor state for `Ring71 OuterLab` verification (8-byte aligned POD).
#[repr(C)]
pub struct OlabState {
    pub step: u8,
    pub cur_round: u8,
    pub num_rounds: u8,
    pub tier: u8,
    pub jl_reps: u8,
    pub _pad0: [u8; 3],
    pub proof_cursor: u32,
    pub col_cursor: u32,
    pub row_cursor: u32,
    pub n0: u32,
    pub round_t_off: u32,
    pub round_h_off: u32,
    pub header_len: u32,
    pub max_lane_rings: u32,
    pub jl_ring_idx: u32,
    pub jl_coeff_in_ring: u32,
    pub in_bound_sq_lo: u64,
    pub in_bound_sq_hi: u64,
    pub crs_seed: [u8; 32],
    pub lane_seed: [u8; 32],
    pub statement_digest: [u8; 32],
    pub rounds: [OlabRoundPlanPod; OLB_MAX_ROUNDS],
    pub tr: TranscriptPod,
    pub stream_rng: SmallXofPod,
    pub crs_master: SmallXofPod,
    pub rhs: [u64; DEG71],
    pub jl_seeds: [[u64; 4]; OLB_JL_MAX_REPS],
    pub betas: [[u64; OLB_JL_MAX_ROWS]; OLB_JL_COPIES],
    pub gammas: [[u64; 3]; OLB_JL_COPIES],
    pub cs: [[u64; NTT71_LEN]; OLB_MAX_ARITY],
    /// Reused across phases: `alpha_a`, then `alpha_bt`, then `alpha_bh`; during `ROUND_PREP`,
    /// first `512` `u64`s hold decoded JL `p[0..512]`; during `JL_COMBINE`, holds block accumulators.
    pub work_rings: [[u64; NTT71_LEN]; OLB_MAX_RANK],
    pub alpha_base: [u64; NTT71_LEN],
    pub alpha_cur: [u64; NTT71_LEN],
    pub final_lhs: [u64; NTT71_LEN],
    pub row_seeds: [[u8; 32]; OLB_MAX_RANK],
    pub jl_ring_acc: [[u64; DEG71]; OLB_JL_COPIES],
    pub scr: OlabScratch,
}

/// Exact byte length of [`OlabState`].
pub const OLAB_STATE_BYTES: usize = core::mem::size_of::<OlabState>();

impl OlabState {
    pub fn from_bytes_mut(buf: &mut [u8]) -> Option<&mut Self> {
        if buf.len() < OLAB_STATE_BYTES
            || (buf.as_mut_ptr() as usize) % core::mem::align_of::<Self>() != 0
        {
            return None;
        }
        // SAFETY: `OlabState` is `#[repr(C)]` containing strictly `u64`/`u32`/`u8` POD fields.
        Some(unsafe { &mut *(buf.as_mut_ptr() as *mut Self) })
    }

    #[inline(always)]
    fn in_bound_sq(&self) -> u128 {
        (self.in_bound_sq_lo as u128) | ((self.in_bound_sq_hi as u128) << 64)
    }

    #[inline(always)]
    fn tier_enum(&self) -> Option<SecurityTier> {
        SecurityTier::from_u8(self.tier)
    }
}

#[inline(always)]
fn round_label(rnd: usize, sub: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
    out[4..].copy_from_slice(&(sub as u32).to_le_bytes());
    out
}

#[inline(always)]
fn round_word(rnd: usize, sub: usize) -> u64 {
    u64::from_le_bytes(round_label(rnd, sub))
}

#[inline(never)]
fn crt_forward_raw(c: &[u64; DEG71], out: &mut [u64; NTT71_LEN]) {
    let mut cf = [Fp::ZERO; DEG71];
    let mut i = 0usize;
    while i < DEG71 {
        cf[i] = Fp::from_canonical(c[i]).unwrap();
        i += 1;
    }
    let ev = crate::ring71::crt_forward(&cf);
    let mut s = 0usize;
    while s < NTT71_LEN {
        out[s] = ev[s].value();
        s += 1;
    }
}

#[inline(never)]
fn crt_reduce_raw(v: &[u64; NTT71_LEN], out: &mut [u64; DEG71]) {
    let mut vf = [Fp::ZERO; NTT71_LEN];
    let mut s = 0usize;
    while s < NTT71_LEN {
        vf[s] = Fp::from_canonical(v[s]).unwrap();
        s += 1;
    }
    let c = crate::ring71::crt_reduce(&vf);
    let mut i = 0usize;
    while i < DEG71 {
        out[i] = c.0[i].value();
        i += 1;
    }
}

/// All operands here are canonical (wire decoding rejects noncanonical
/// words). Even the largest multiply-add is <= P*(P-1) < 2^122.
#[inline(always)]
fn mul_add_raw(a: u64, b: u64, c: u64) -> u64 {
    debug_assert!(a < P && b < P && c < P);
    #[cfg(target_os = "solana")]
    let product = ((crate::ring71::mul_high_limbs(a, b) as u128) << 64)
        | a.wrapping_mul(b) as u128;
    #[cfg(not(target_os = "solana"))]
    let product = a as u128 * b as u128;
    dsig_field::fp::reduce122(product + c as u128)
}

#[inline(never)]
fn ntt_mul_raw(a: &[u64; NTT71_LEN], b: &[u64; NTT71_LEN], out: &mut [u64; NTT71_LEN]) {
    let mut s = 0usize;
    while s < NTT71_LEN {
        out[s] = mul_add_raw(a[s], b[s], 0);
        s += 1;
    }
}

#[inline(never)]
fn ntt_mul_add_raw(acc: &mut [u64; NTT71_LEN], a: &[u64; NTT71_LEN], b: &[u64; NTT71_LEN]) {
    let mut s = 0usize;
    while s < NTT71_LEN {
        acc[s] = mul_add_raw(a[s], b[s], acc[s]);
        s += 1;
    }
}

#[inline(never)]
fn ntt_mul_red_raw(
    a: &[u64; NTT71_LEN],
    b: &[u64; NTT71_LEN],
    out: &mut [u64; NTT71_LEN],
    ctmp: &mut [u64; DEG71],
) {
    ntt_mul_raw(a, b, out);
    crt_reduce_raw(out, ctmp);
    crt_forward_raw(ctmp, out);
}

#[inline(never)]
fn ntt_sub_raw(a: &[u64; NTT71_LEN], b: &[u64; NTT71_LEN], out: &mut [u64; NTT71_LEN]) {
    let mut s = 0usize;
    while s < NTT71_LEN {
        let av = Fp::from_canonical(a[s]).unwrap();
        let bv = Fp::from_canonical(b[s]).unwrap();
        out[s] = (av - bv).value();
        s += 1;
    }
}

#[inline(never)]
fn ntt_neg_scale_raw(a: &[u64; NTT71_LEN], scale: Fp, out: &mut [u64; NTT71_LEN]) {
    let mut s = 0usize;
    while s < NTT71_LEN {
        out[s] = mul_add_raw(a[s], (Fp::ZERO - scale).value(), 0);
        s += 1;
    }
}

#[inline(never)]
fn coeff_add_assign_raw(dst: &mut [u64; DEG71], add: &[u64; DEG71]) {
    let mut i = 0usize;
    while i < DEG71 {
        let dv = Fp::from_canonical(dst[i]).unwrap();
        let av = Fp::from_canonical(add[i]).unwrap();
        dst[i] = (dv + av).value();
        i += 1;
    }
}

#[inline(never)]
fn coeff_mul_deg2_add_raw(dst: &mut [u64; DEG71], c: &[u64; DEG71], g: &[u64; 3]) {
    let mut cf = [Fp::ZERO; DEG71];
    let mut i = 0usize;
    while i < DEG71 {
        cf[i] = Fp::from_canonical(c[i]).unwrap();
        i += 1;
    }
    let gf = [
        Fp::from_canonical(g[0]).unwrap(),
        Fp::from_canonical(g[1]).unwrap(),
        Fp::from_canonical(g[2]).unwrap(),
    ];
    let p = mul_deg2_71(&Ring71Coeff(cf), &gf);
    let mut j = 0usize;
    while j < DEG71 {
        let dv = Fp::from_canonical(dst[j]).unwrap();
        dst[j] = (dv + p.0[j]).value();
        j += 1;
    }
}

#[inline(never)]
fn coeff_trace_raw(c: &[u64; DEG71]) -> Fp {
    let mut sum = 0u128;
    let mut i = 0usize;
    while i < DEG71 {
        sum += c[i] as u128;
        i += 1;
    }
    Fp::from_canonical(c[0]).unwrap() * Fp::new(71) - Fp::from_u128(sum)
}

#[inline(never)]
fn take_ring_wire_checked<'a>(
    proof: &'a [u8],
    cursor: &mut usize,
) -> Result<&'a [u8; RING71_WIRE_BYTES], OlabError> {
    let end = cursor.checked_add(RING71_WIRE_BYTES).ok_or(OlabError::Shape)?;
    if end > proof.len() {
        return Err(OlabError::Shape);
    }
    let arr: &'a [u8; RING71_WIRE_BYTES] =
        proof[*cursor..end].try_into().map_err(|_| OlabError::Shape)?;
    let _ = Ring71Coeff::from_wire_bytes(arr).ok_or(OlabError::NonCanonicalField)?;
    *cursor = end;
    Ok(arr)
}

#[inline(never)]
fn read_lane_raw(lane_bytes: &[u8], idx: usize, out: &mut [u64; NTT71_LEN]) {
    let base = idx * NTT71_LEN * 8;
    let lane = &lane_bytes[base..base + NTT71_LEN * 8];
    for (w, &bytes) in out.iter_mut().zip(lane.as_chunks::<8>().0) {
        *w = u64::from_le_bytes(bytes);
    }
}

#[inline(never)]
fn write_lane_raw(lane_bytes: &mut [u8], idx: usize, val: &[u64; NTT71_LEN]) {
    let base = idx * NTT71_LEN * 8;
    let lane = &mut lane_bytes[base..base + NTT71_LEN * 8];
    for (bytes, &w) in lane.as_chunks_mut::<8>().0.iter_mut().zip(val) {
        *bytes = w.to_le_bytes();
    }
}

#[inline(never)]
fn add_lane_raw(lane_bytes: &mut [u8], idx: usize, delta: &[u64; NTT71_LEN]) {
    let base = idx * NTT71_LEN * 8;
    let lane = &mut lane_bytes[base..base + NTT71_LEN * 8];
    for (bytes, &d) in lane.as_chunks_mut::<8>().0.iter_mut().zip(delta) {
        let sum = u64::from_le_bytes(*bytes) + d;
        *bytes = (if sum >= P { sum - P } else { sum }).to_le_bytes();
    }
}

#[inline(never)]
fn zero_lane_range(lane_bytes: &mut [u8], start: usize, end: usize) {
    let lo = start * NTT71_LEN * 8;
    let hi = end * NTT71_LEN * 8;
    lane_bytes[lo..hi].fill(0);
}

#[inline(never)]
fn take_ring_wire_raw(proof: &[u8], cursor: &mut usize, out: &mut [u64; DEG71]) -> Result<(), OlabError> {
    let end = cursor.checked_add(RING71_WIRE_BYTES).ok_or(OlabError::Shape)?;
    if end > proof.len() {
        return Err(OlabError::Shape);
    }
    let arr: &[u8; RING71_WIRE_BYTES] = proof[*cursor..end].try_into().map_err(|_| OlabError::Shape)?;
    let elem = Ring71Coeff::from_wire_bytes(arr).ok_or(OlabError::NonCanonicalField)?;
    let mut i = 0usize;
    while i < DEG71 {
        out[i] = elem.0[i].value();
        i += 1;
    }
    *cursor = end;
    Ok(())
}

#[inline(never)]
fn take_ring_wire_ntt_raw(
    proof: &[u8],
    cursor: &mut usize,
    out_n: &mut [u64; NTT71_LEN],
    ctmp: &mut [u64; DEG71],
) -> Result<(), OlabError> {
    take_ring_wire_raw(proof, cursor, ctmp)?;
    crt_forward_raw(ctmp, out_n);
    Ok(())
}

/// Preserve the native transcript order but bound the number of 560-byte
/// ring messages hashed per crank. The caller emits the prefix once.
#[inline(never)]
fn absorb_rings(
    tr: &mut Transcript,
    proof: &[u8],
    cursor: &mut usize,
    col: &mut u32,
    label: &[u8],
    count: usize,
) -> Result<bool, OlabError> {
    let end = count.min(*col as usize + 12);
    while (*col as usize) < end {
        tr.absorb_bytes(label, take_ring_wire_checked(proof, cursor)?);
        *col += 1;
    }
    if end == count {
        *col = 0;
        Ok(true)
    } else {
        Ok(false)
    }
}

/// The h messages start with the nontrivial diagonal c_i²−1, then
/// unordered pairs c_i c_j. Emit their degree <=138 evaluations in n0.
/// Digit initialization only needs to scale this by a field element.
/// Multiplication by another ring must first normalize the polynomial.
#[inline(never)]
fn h_coefficient(
    ring_idx: usize,
    arity: usize,
    cs: &[[u64; NTT71_LEN]; OLB_MAX_ARITY],
    scr: &mut OlabScratch,
) {
    if ring_idx < arity - 1 {
        ntt_mul_raw(&cs[ring_idx + 1], &cs[ring_idx + 1], &mut scr.n1);
        ntt_sub_raw(&scr.n1, &cs[0], &mut scr.n0);
        return;
    }
    let mut rem = ring_idx - (arity - 1);
    for a in 0..arity {
        let cnt = arity - 1 - a;
        if rem < cnt {
            let b = a + 1 + rem;
            if a == 0 {
                scr.n0 = cs[b];
            } else {
                ntt_mul_raw(&cs[a], &cs[b], &mut scr.n0);
            }
            return;
        }
        rem -= cnt;
    }
    unreachable!()
}

/// Sum up to six h products and preserve an unfinished sum in final_lhs.
#[inline(never)]
fn eval_folded_rhs(st: &mut OlabState, proof: &[u8]) -> Result<bool, OlabError> {
    let rp = st.rounds[st.cur_round as usize];
    let arity = rp.arity as usize;
    let start = st.col_cursor as usize;
    let end = rp.num_h().min(start + 6);
    let mut off = st.round_h_off as usize + start * RING71_WIRE_BYTES;
    for i in start..end {
        h_coefficient(i, arity, &st.cs, &mut st.scr);
        if !(arity - 1..2 * (arity - 1)).contains(&i) {
            crt_reduce_raw(&st.scr.n0, &mut st.scr.c0);
            crt_forward_raw(&st.scr.c0, &mut st.scr.n0);
        }
        take_ring_wire_ntt_raw(proof, &mut off, &mut st.scr.n1, &mut st.scr.c0)?;
        ntt_mul_add_raw(&mut st.final_lhs, &st.scr.n0, &st.scr.n1);
    }
    if end < rp.num_h() {
        st.col_cursor = end as u32;
        return Ok(false);
    }
    crt_reduce_raw(&st.final_lhs, &mut st.scr.c0);
    coeff_add_assign_raw(&mut st.rhs, &st.scr.c0);
    st.final_lhs.fill(0);
    st.col_cursor = 0;
    Ok(true)
}

#[inline(never)]
fn advance_alpha_pow_into(
    alpha_cur: &mut [u64; NTT71_LEN],
    alpha_base: &[u64; NTT71_LEN],
    out_w: &mut [u64; NTT71_LEN],
    scr_n: &mut [u64; NTT71_LEN],
    ctmp: &mut [u64; DEG71],
) {
    *out_w = *alpha_cur;
    ntt_mul_red_raw(out_w, alpha_base, scr_n, ctmp);
    *alpha_cur = *scr_n;
}

#[inline(never)]
fn finish_nonfinal_round(st: &mut OlabState, lane_bytes: &mut [u8]) {
    let rnd = st.cur_round as usize;
    let n_out = st.rounds[rnd].n_out();
    let next_rnd = rnd + 1;
    let next_padded = (st.rounds[next_rnd].arity as usize) * (st.rounds[next_rnd].bw as usize);
    if next_padded > n_out {
        zero_lane_range(lane_bytes, n_out, next_padded);
    }
    st.cur_round = next_rnd as u8;
    st.col_cursor = 0;
    st.row_cursor = 0;
    st.step = OLAB_STEP_ROUND_PREP;
}

#[inline(never)]
fn step_init(
    st: &mut OlabState,
    expected_tier: SecurityTier,
    payload: &[u8],
    lane_bytes: &[u8],
) -> Result<(), OlabError> {
    let (hdr, hdr_len) = parse_olb_header(payload)?;
    if hdr.tier != expected_tier {
        if (hdr.tier as u8) < (expected_tier as u8) {
            return Err(OlabError::TierDowngrade);
        }
        return Err(OlabError::Shape);
    }
    if lane_bytes.len() < olab_lane_tail_bytes(hdr.max_lane_rings) {
        return Err(OlabError::ScratchTooSmall);
    }
    st.cur_round = 0;
    st.num_rounds = hdr.num_rounds as u8;
    st.tier = hdr.tier as u8;
    st.jl_reps = hdr.tier.jl_reps() as u8;
    st.proof_cursor = hdr_len as u32;
    st.col_cursor = 0;
    st.row_cursor = 0;
    st.n0 = hdr.n0 as u32;
    st.round_t_off = 0;
    st.round_h_off = 0;
    st.header_len = hdr_len as u32;
    st.max_lane_rings = hdr.max_lane_rings as u32;
    st.jl_ring_idx = 0;
    st.jl_coeff_in_ring = 0;
    st.in_bound_sq_lo = hdr.in_bound_sq as u64;
    st.in_bound_sq_hi = (hdr.in_bound_sq >> 64) as u64;
    st.crs_seed = hdr.crs_seed;
    st.lane_seed = hdr.lane_seed;
    st.statement_digest = hdr.statement_digest;
    st.rounds = hdr.rounds;
    let mut ri = 0usize;
    while ri < DEG71 {
        st.rhs[ri] = hdr.rhs.0[ri].value();
        ri += 1;
    }

    let mut tr = Transcript::new(OLB_SEEDED_TRANSCRIPT_DOMAIN);
    tr.absorb(b"olab/seeded/crs", &hdr.crs_seed);
    tr.absorb(b"olab/seeded/lane", &hdr.lane_seed);
    tr.absorb(b"olab/seeded/stmt", &hdr.statement_digest);
    tr.absorb(b"olab/seeded/rhs", &hdr.rhs.to_wire_bytes());
    st.tr.save(&tr);

    st.crs_master.reset(&hdr.crs_seed);

    let mut ltr = Transcript::new(OLB_SEEDED_LANE_DOMAIN);
    ltr.absorb(b"lane-seed", &hdr.lane_seed);
    ltr.absorb(b"stmt", &hdr.statement_digest);
    let lane_xof_seed = ltr.challenge_bytes32();
    st.stream_rng.reset(&lane_xof_seed);

    st.step = OLAB_STEP_INIT_LANE;
    Ok(())
}

#[inline(never)]
fn step_init_lane(st: &mut OlabState, lane_bytes: &mut [u8]) {
    let n0 = st.n0 as usize;
    let start = st.col_cursor as usize;
    let end = (start + OLAB_LANE_INIT_CHUNK).min(n0);
    let mut i = start;
    while i < end {
        st.stream_rng.ring71_ntt_into(&mut st.scr.n0, &mut st.scr.c0);
        write_lane_raw(lane_bytes, i, &st.scr.n0);
        i += 1;
    }
    st.col_cursor = end as u32;
    if end == n0 {
        let padded0 = (st.rounds[0].arity as usize) * (st.rounds[0].bw as usize);
        if padded0 > n0 {
            zero_lane_range(lane_bytes, n0, padded0);
        }
        st.col_cursor = 0;
        st.step = OLAB_STEP_ROUND_PREP;
    }
}

#[inline(never)]
fn step_round_prep(st: &mut OlabState, payload: &[u8]) -> Result<(), OlabError> {
    let tier = st.tier_enum().ok_or(OlabError::Shape)?;
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let jl_reps = st.jl_reps as usize;
    let rows = OLB_JL_ROWS * jl_reps;
    let mut tr = st.tr.load().ok_or(OlabError::Shape)?;
    let mut cursor = st.proof_cursor as usize;

    if st.row_cursor == 0 {
        if st.col_cursor == 0 {
            st.round_t_off = cursor as u32;
        }
        if rnd == 0 && st.col_cursor == 0 {
            let mut plan_buf = [0u8; OLB_PLAN_BYTES_MAX];
            let plen = encode_plan_transcript_bytes(
                tier,
                st.n0 as usize,
                st.in_bound_sq(),
                &st.rounds[..st.num_rounds as usize],
                &mut plan_buf,
            );
            tr.absorb_bytes(b"olab/plan", &plan_buf[..plen]);
        }
        let (prefix, label, n, count): (&[u8], &[u8], _, _) = if rp.commit_t() {
            (b"olab/u1-rnd", b"olab/u1", rp.rank_o as usize, rp.rank_o as usize)
        } else {
            (b"olab/t-rnd", b"olab/t", rp.arity as usize, rp.arity as usize * rp.rank_a as usize)
        };
        if st.col_cursor == 0 {
            tr.absorb_words(prefix, &[round_word(rnd, n)]);
        }
        if !absorb_rings(&mut tr, payload, &mut cursor, &mut st.col_cursor, label, count)? {
            st.tr.save(&tr);
            st.proof_cursor = cursor as u32;
            return Ok(());
        }

        let mut rep = 0usize;
        while rep < jl_reps {
            tr.absorb_words(b"lab/jl", &[round_word(rnd, rep)]);
            st.jl_seeds[rep] = [tr.draw_word(), tr.draw_word(), tr.draw_word(), tr.draw_word()];
            rep += 1;
        }

        if cursor >= payload.len() {
            return Err(OlabError::Shape);
        }
        let width = payload[cursor] as usize;
        if !(2..=WIDE_MAX_BITS as usize).contains(&width) {
            return Err(OlabError::Shape);
        }
        let proj_len = 1 + (rows * width).div_ceil(8);
        let proj_end = cursor.checked_add(proj_len).ok_or(OlabError::Shape)?;
        if proj_end > payload.len() {
            return Err(OlabError::Shape);
        }
        let proj_bytes = &payload[cursor..proj_end];
        cursor = proj_end;

        let p_ptr = st.work_rings.as_mut_ptr() as *mut i64;
        let p_buf: &mut [i64] = unsafe { core::slice::from_raw_parts_mut(p_ptr, rows) };
        unpack_wide_into(proj_bytes, p_buf).ok_or(OlabError::Shape)?;

        let jl_bound_sq = rp.in_bound_sq().saturating_mul(OLB_JL_ROWS as u128);
        let mut blk_r = 0usize;
        while blk_r < jl_reps {
            let mut sq = 0u128;
            let base = blk_r * OLB_JL_ROWS;
            let mut j = 0usize;
            while j < OLB_JL_ROWS {
                let abs = p_buf[base + j].unsigned_abs() as u128;
                sq = sq.saturating_add(abs.saturating_mul(abs));
                j += 1;
            }
            if sq > jl_bound_sq {
                return Err(OlabError::JlProjectionBound);
            }
            blk_r += 1;
        }

        tr.absorb_words(b"olab/jl-proj-rnd", &[round_word(rnd, 0)]);
        tr.absorb_bytes(b"olab/jl-proj", proj_bytes);

        st.tr.save(&tr);
        st.proof_cursor = cursor as u32;
        st.row_cursor = 1;
        return Ok(());
    }

    // Sub-steps 1..=3: draw `betas[t][0..rows]` and verify trace equation for copy `t = row_cursor - 1`.
    let t = (st.row_cursor - 1) as usize;
    if t >= OLB_JL_COPIES {
        return Err(OlabError::Shape);
    }
    let p_ptr = st.work_rings.as_ptr() as *const i64;
    let p_buf: &[i64] = unsafe { core::slice::from_raw_parts(p_ptr, rows) };

    let mut j = 0usize;
    while j < rows {
        st.betas[t][j] = tr.challenge::<Fp>().value();
        j += 1;
    }
    take_ring_wire_raw(payload, &mut cursor, &mut st.jl_ring_acc[t])?;
    let mut target = Fp::ZERO;
    let mut j2 = 0usize;
    while j2 < rows {
        let bj = Fp::from_canonical(st.betas[t][j2]).unwrap();
        target += fp_from_signed(p_buf[j2]) * bj;
        j2 += 1;
    }
    if coeff_trace_raw(&st.jl_ring_acc[t]) != target {
        return Err(OlabError::JlTraceMismatch);
    }

    if t + 1 < OLB_JL_COPIES {
        st.tr.save(&tr);
        st.proof_cursor = cursor as u32;
        st.row_cursor = (t + 2) as u32;
        return Ok(());
    }

    // All 3 copies checked: absorb `jl-tr` for `0..3` in exact transcript order, draw `gammas`, update `rhs`.
    let tr_start = cursor - OLB_JL_COPIES * RING71_WIRE_BYTES;
    let mut t3 = 0usize;
    while t3 < OLB_JL_COPIES {
        let w_off = tr_start + t3 * RING71_WIRE_BYTES;
        tr.absorb_words(b"olab/jl-tr-rnd", &[round_word(rnd, t3)]);
        tr.absorb_bytes(b"olab/jl-tr", &payload[w_off..w_off + RING71_WIRE_BYTES]);
        t3 += 1;
    }
    let mut t4 = 0usize;
    while t4 < OLB_JL_COPIES {
        let g = sample_deg2_71(&mut tr, b"olab/jl_gamma", &round_label(rnd, 0x100 + t4));
        st.gammas[t4] = [g[0].value(), g[1].value(), g[2].value()];
        coeff_mul_deg2_add_raw(&mut st.rhs, &st.jl_ring_acc[t4], &st.gammas[t4]);
        t4 += 1;
    }
    st.tr.save(&tr);
    st.proof_cursor = cursor as u32;
    st.jl_ring_acc = [[0; DEG71]; OLB_JL_COPIES];
    st.col_cursor = 0;
    st.row_cursor = 0;
    st.jl_ring_idx = 0;
    st.jl_coeff_in_ring = 0;
    st.step = OLAB_STEP_JL_COMBINE;
    Ok(())
}

// The packed two-bit digit alphabet is +1, -1, 0, 0. Build the
// four nontrivial sums once per pair. P is a valid representative of
// zero here: the lazy bound below includes the endpoints.
#[inline(always)]
fn jl_nibble(a: u64, b: u64) -> [u64; 16] {
    let plus = if a + b >= P { a + b - P } else { a + b };
    let diff = if a < b { a + P - b } else { a - b };
    [plus, P - diff, b, b, diff, P - plus, P - b, P - b,
     a, P - a, 0, 0, a, P - a, 0, 0]
}

#[inline(never)]
fn jl_build_nibble_lut(
    betas: &[[u64; OLB_JL_MAX_ROWS]; OLB_JL_COPIES],
    row0: usize,
    lo: &mut [[u64; OLB_JL_COPIES]; 16],
    hi: &mut [[u64; OLB_JL_COPIES]; 16],
) {
    for c in 0..OLB_JL_COPIES {
        let r = &betas[c][row0..row0 + 4];
        let l = jl_nibble(r[0], r[1]);
        let h = jl_nibble(r[2], r[3]);
        for i in 0..16 {
            lo[i][c] = l[i];
            hi[i][c] = h[i];
        }
    }
}

// Fold the top three bits into the low 61. For u64 input this leaves
// at most (2^61 - 1) + 7*(2^54 - 1) < 2P. Three quads add at most
// six more P before the next fold, and 8P fits in u64.
#[inline(always)]
fn jl_fold(x: u64) -> u64 {
    x - (x >> 61) * P
}

#[inline(always)]
fn jl_canonical(x: u64) -> u64 {
    let y = jl_fold(x);
    if y < P { y } else { y - P }
}

#[inline(never)]
fn flush_jl_ring(
    jl_ring_acc: &[[u64; DEG71]; OLB_JL_COPIES],
    gammas: &[[u64; 3]; OLB_JL_COPIES],
    scr: &mut OlabScratch,
    lane_bytes: &mut [u8],
    ring_idx: usize,
) {
    let mut acc = [0u128; DEG71];
    let mut c = 0usize;
    while c < OLB_JL_COPIES {
        let mut w = [Fp::ZERO; DEG71];
        let mut i = 0usize;
        while i < DEG71 {
            w[i] = Fp::from_canonical(jl_ring_acc[c][i]).unwrap();
            i += 1;
        }
        let dual = Ring71Coeff::coeff_dual(&w);
        let g = [
            Fp::from_canonical(gammas[c][0]).unwrap(),
            Fp::from_canonical(gammas[c][1]).unwrap(),
            Fp::from_canonical(gammas[c][2]).unwrap(),
        ];
        add_mul_deg2_acc(&mut acc, &dual, &g);
        c += 1;
    }
    let mut i = 0usize;
    while i < DEG71 {
        scr.c0[i] = Fp::from_u128(acc[i]).value();
        i += 1;
    }
    crt_forward_raw(&scr.c0, &mut scr.n0);
    add_lane_raw(lane_bytes, ring_idx, &scr.n0);
}

/// A full block also flushes at most two rings. Allow 80 quads
/// across a single flush and 68 when both sides of a boundary finish.
#[inline(never)]
fn step_jl_combine(st: &mut OlabState, lane_bytes: &mut [u8]) {
    let left = OLB_JL_QUADS * st.jl_reps as usize - st.row_cursor as usize;
    jl_block(st, lane_bytes, 80);
    if left < 80 && st.step == OLAB_STEP_JL_COMBINE {
        let budget = if st.jl_reps == 1 && left + OLB_JL_QUADS <= 80 {
            // Crossing two block ends would require four ring transforms.
            if left > 4 { OLB_JL_QUADS - 1 } else { OLB_JL_QUADS }
        } else {
            80 - left
        };
        jl_block(st, lane_bytes, budget);
    }
}

#[inline(never)]
fn jl_block(st: &mut OlabState, lane_bytes: &mut [u8], budget: usize) {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let total_coeffs = (rp.arity as usize) * (rp.bw as usize) * DEG71;
    let total_blocks = total_coeffs.div_ceil(OLB_JL_BLOCK_COEFFS);
    let jl_reps = st.jl_reps as usize;
    let total_quads = jl_reps * OLB_JL_QUADS;
    let blk = st.col_cursor as usize;
    if blk >= total_blocks {
        st.col_cursor = 0;
        st.row_cursor = 0;
        st.step = OLAB_STEP_FOLD_PREP;
        return;
    }

    let c_start = blk * OLB_JL_BLOCK_COEFFS;
    let n_coeffs = OLB_JL_BLOCK_COEFFS.min(total_coeffs - c_start);

    let q_start = st.row_cursor as usize;
    let q_end = (q_start + budget).min(total_quads);
    // No high limbs, sub-accumulator, or raw pointers. Each step begins
    // and ends on a lazy reduction boundary, including the rep split.
    let acc = &mut st.work_rings.as_flattened_mut()[..OLB_JL_BLOCK_COEFFS * 3];
    if q_start == 0 {
        acc.fill(0);
    }
    let mut lo_lut = [[0u64; OLB_JL_COPIES]; 16];
    let mut hi_lut = [[0u64; OLB_JL_COPIES]; 16];
    let mut q = q_start;
    while q < q_end {
        let batch_end = (q + 3).min(q_end);
        while q < batch_end {
            let rep = q / OLB_JL_QUADS;
            let quad = q % OLB_JL_QUADS;
            jl_build_nibble_lut(&st.betas, rep * OLB_JL_ROWS + 4 * quad, &mut lo_lut, &mut hi_lut);
            let mut ks: State = [0u64; 25];
            ks[..4].copy_from_slice(&st.jl_seeds[rep]);
            ks[4] = (blk as u64) | ((quad as u64) << 32);
            ks[5] = DOMAIN_RNG as u64;
            ks[16] = 1u64 << 63;
            keccak_p12(&mut ks);
            for (dst, word) in acc.as_chunks_mut::<24>().0.iter_mut().zip(&ks) {
                for (triple, b) in dst.as_chunks_mut::<3>().0.iter_mut().zip(word.to_le_bytes()) {
                    let lo = &lo_lut[(b & 15) as usize];
                    let hi = &hi_lut[(b >> 4) as usize];
                    triple[0] += lo[0] + hi[0];
                    triple[1] += lo[1] + hi[1];
                    triple[2] += lo[2] + hi[2];
                }
            }
            q += 1;
        }
        if q < total_quads {
            for a in acc.iter_mut() {
                *a = jl_fold(*a);
            }
        }
    }

    if q_end < total_quads {
        st.row_cursor = q_end as u32;
        return;
    }

    // All `jl_reps * 64` quads for block `blk` finished: flush coefficients into `jl_ring_acc` / `lane`.
    let mut k = 0usize;
    while k < n_coeffs {
        let ci = st.jl_coeff_in_ring as usize;
        for c in 0..OLB_JL_COPIES {
            st.jl_ring_acc[c][ci] = jl_canonical(acc[3 * k + c]);
        }
        let next_ci = ci + 1;
        if next_ci == DEG71 {
            flush_jl_ring(&st.jl_ring_acc, &st.gammas, &mut st.scr, lane_bytes, st.jl_ring_idx as usize);
            st.jl_ring_idx += 1;
            st.jl_coeff_in_ring = 0;
        } else {
            st.jl_coeff_in_ring = next_ci as u32;
        }
        k += 1;
    }

    st.row_cursor = 0;
    st.col_cursor = (blk + 1) as u32;
    if blk + 1 == total_blocks {
        st.col_cursor = 0;
        st.step = OLAB_STEP_FOLD_PREP;
    }
}

#[inline(never)]
fn sample_chal71_ntt_raw(
    tr: &mut Transcript,
    rnd: usize,
    b: usize,
    tier: SecurityTier,
    out_n: &mut [u64; NTT71_LEN],
    ctmp: &mut [u64; DEG71],
) {
    let c = sample_chal71_for_tier(tr, b"olab/fold", &round_label(rnd, b), tier);
    let mut i = 0usize;
    while i < DEG71 {
        ctmp[i] = c.0[i].value();
        i += 1;
    }
    crt_forward_raw(ctmp, out_n);
}

#[inline(never)]
fn sample_uniform71_ntt_raw(
    tr: &mut Transcript,
    rnd: usize,
    out_n: &mut [u64; NTT71_LEN],
    ctmp: &mut [u64; DEG71],
) {
    let c = sample_uniform71(tr, &round_label(rnd, 0x200));
    let mut i = 0usize;
    while i < DEG71 {
        ctmp[i] = c.0[i].value();
        i += 1;
    }
    crt_forward_raw(ctmp, out_n);
}

/// Prepare one fold without requiring all messages, challenges or
/// rank rows to fit one instruction. row_cursor selects the phase, and
/// col_cursor advances within it. Only the first two phases draw coins.
#[inline(never)]
fn step_fold_prep(st: &mut OlabState, payload: &[u8]) -> Result<(), OlabError> {
    let tier = st.tier_enum().ok_or(OlabError::Shape)?;
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let is_last = rnd + 1 == st.num_rounds as usize;
    let arity = rp.arity as usize;
    let ra = rp.rank_a as usize;
    // Small schedules fit the fused path; larger ones resume at boundaries.
    let fused = arity == 2 && (is_last || (rp.commit_h() && rp.commit_t() && ra <= 6 && rp.rank_o <= 6));
    if st.row_cursor == 0 {
        let mut tr = st.tr.load().ok_or(OlabError::Shape)?;
        let mut cursor = st.proof_cursor as usize;
        let (prefix, label, count): (&[u8], &[u8], _) = if rp.commit_h() {
            (b"olab/u2-rnd", b"olab/u2", rp.rank_o as usize)
        } else {
            (b"olab/h-rnd", b"olab/h", rp.num_h())
        };
        if st.col_cursor == 0 {
            st.round_h_off = cursor as u32;
            tr.absorb_words(prefix, &[round_word(rnd, count)]);
        }
        if !absorb_rings(&mut tr, payload, &mut cursor, &mut st.col_cursor, label, count)? {
            st.tr.save(&tr);
            st.proof_cursor = cursor as u32;
            return Ok(());
        }
        let nonce = *payload.get(cursor).ok_or(OlabError::Shape)?;
        if nonce >= tier.fold_max_trials() {
            return Err(OlabError::Shape);
        }
        let mut fn_buf = [0u8; 5];
        fn_buf[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
        fn_buf[4] = nonce;
        tr.absorb_bytes(b"olab/fold-nonce", &fn_buf);
        st.tr.save(&tr);
        st.proof_cursor = (cursor + 1) as u32;
        st.cs[0].fill(1);
        st.col_cursor = 1;
        st.row_cursor = 1;
        if !fused { return Ok(()); }
    }
    if st.row_cursor == 1 {
        let mut tr = st.tr.load().ok_or(OlabError::Shape)?;
        let start = st.col_cursor as usize;
        let end = arity.min(start + 4);
        for b in start..end {
            sample_chal71_ntt_raw(&mut tr, rnd, b, tier, &mut st.cs[b], &mut st.scr.c0);
        }
        if end < arity {
            st.tr.save(&tr);
            st.col_cursor = end as u32;
            return Ok(());
        }
        for seed in &mut st.row_seeds[..ra] {
            st.crs_master.fill(seed);
        }
        if !is_last {
            sample_uniform71_ntt_raw(&mut tr, rnd, &mut st.alpha_base, &mut st.scr.c0);
            st.alpha_cur = st.alpha_base;
        }
        st.tr.save(&tr);
        st.final_lhs.fill(0);
        st.col_cursor = 0;
        st.row_cursor = 2;
        if !fused { return Ok(()); }
    }
    if st.row_cursor == 2 {
        if !rp.commit_h() && !eval_folded_rhs(st, payload)? {
            return Ok(());
        }
        st.row_cursor = 3;
        if !rp.commit_h() && !is_last { return Ok(()); }
    }
    if !is_last && st.row_cursor == 3 {
        let start = st.col_cursor as usize;
        let end = ra.min(start + 8);
        for r in start..end {
            advance_alpha_pow_into(
                &mut st.alpha_cur,
                &st.alpha_base,
                &mut st.work_rings[r],
                &mut st.scr.n0,
                &mut st.scr.c0,
            );
        }
        if end < ra {
            st.col_cursor = end as u32;
            return Ok(());
        }
        st.col_cursor = 0;
        st.row_cursor = 4;
        if !rp.commit_t() { return Ok(()); }
    }
    if !is_last && !rp.commit_t() {
        // Finish one row at a time. At most 16 ring messages are
        // transformed and one intermediate polynomial normalized.
        let r = st.col_cursor as usize;
        let mut off = st.round_t_off as usize + r * RING71_WIRE_BYTES;
        take_ring_wire_ntt_raw(payload, &mut off, &mut st.scr.n0, &mut st.scr.c0)?;
        for b in 1..arity {
            let mut ob = st.round_t_off as usize + (b * ra + r) * RING71_WIRE_BYTES;
            take_ring_wire_ntt_raw(payload, &mut ob, &mut st.scr.n1, &mut st.scr.c0)?;
            ntt_mul_add_raw(&mut st.scr.n0, &st.cs[b], &st.scr.n1);
        }
        crt_reduce_raw(&st.scr.n0, &mut st.scr.c0);
        crt_forward_raw(&st.scr.c0, &mut st.scr.n1);
        ntt_mul_add_raw(&mut st.final_lhs, &st.work_rings[r], &st.scr.n1);
        st.col_cursor += 1;
        if st.col_cursor < rp.rank_a { return Ok(()); }
        crt_reduce_raw(&st.final_lhs, &mut st.scr.c0);
        coeff_add_assign_raw(&mut st.rhs, &st.scr.c0);
        st.final_lhs.fill(0);
    }
    st.col_cursor = 0;
    st.row_cursor = 0;
    st.step = OLAB_STEP_FOLD_LANE;
    Ok(())
}

#[inline(never)]
fn step_fold_lane(st: &mut OlabState, lane_bytes: &mut [u8]) {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let is_last = rnd + 1 == st.num_rounds as usize;
    let arity = rp.arity as usize;
    let bw = rp.bw as usize;
    let start = st.col_cursor as usize;
    // The last round must normalize before multiplying by z. Earlier
    // folds can share the final matrix row's reduction below.
    let per_column = (if is_last { 78 } else { 0 }) + 18 * (arity - 1) + 4;
    let chunk = OLAB_FOLD_LANE_CHUNK.min(1200 / per_column);
    let end = (start + chunk).min(bw);

    let mut j = start;
    while j < end {
        read_lane_raw(lane_bytes, j, &mut st.scr.n0);
        let mut b = 1usize;
        while b < arity {
            read_lane_raw(lane_bytes, b * bw + j, &mut st.scr.n1);
            ntt_mul_add_raw(&mut st.scr.n0, &st.cs[b], &st.scr.n1);
            b += 1;
        }
        if is_last {
            crt_reduce_raw(&st.scr.n0, &mut st.scr.c0);
            crt_forward_raw(&st.scr.c0, &mut st.scr.n0);
        }
        write_lane_raw(lane_bytes, j, &st.scr.n0);
        j += 1;
    }

    st.col_cursor = end as u32;
    if end == bw {
        st.col_cursor = 0;
        st.row_cursor = 0;
        if is_last {
            st.scr.n2[..witness::WORDS].fill(0);
            st.step = OLAB_STEP_FINAL_UNPACK;
        } else {
            st.stream_rng.reset(&st.row_seeds[0]);
            st.step = OLAB_STEP_ACCUM_A;
        }
    }
}

/// The initial fold, t/h digit weights and all matrix contributions
/// are *sums* of products of reduced degree-69 polynomials. The 144
/// evaluation slots therefore determine the complete degree <=138
/// polynomial until the next fold. Normalize once per output column,
/// immediately after its last addition, before any further product.
/// Intermediate cranks persist field elements in the same lane slots.
#[inline(never)]
fn accumulate_row(
    st: &mut OlabState,
    lanes: &mut [u8],
    base: usize,
    width: usize,
    rank: usize,
) -> usize {
    let row = st.row_cursor as usize;
    let last = row + 1 == rank;
    let chunk = if last { 8 } else { OLAB_MAT_COL_CHUNK };
    let start = st.col_cursor as usize;
    let end = (start + chunk).min(width);
    for j in start..end {
        st.stream_rng.ring71_ntt_into(&mut st.scr.n0, &mut st.scr.c0);
        read_lane_raw(lanes, base + j, &mut st.scr.n1);
        ntt_mul_add_raw(&mut st.scr.n1, &st.work_rings[row], &st.scr.n0);
        if last {
            crt_reduce_raw(&st.scr.n1, &mut st.scr.c0);
            crt_forward_raw(&st.scr.c0, &mut st.scr.n1);
        }
        write_lane_raw(lanes, base + j, &st.scr.n1);
    }
    st.col_cursor = end as u32;
    end
}

#[inline(never)]
fn step_accum_a(st: &mut OlabState, lane_bytes: &mut [u8]) {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let bw = rp.bw as usize;
    let ra = rp.rank_a as usize;
    let row = st.row_cursor as usize;
    let end = accumulate_row(st, lane_bytes, 0, bw, ra);
    if end == bw {
        let next_row = row + 1;
        st.col_cursor = 0;
        if next_row < ra {
            st.row_cursor = next_row as u32;
            let seed = st.row_seeds[next_row];
            st.stream_rng.reset(&seed);
        } else {
            st.row_cursor = 0;
            if rp.commit_t() {
                st.step = OLAB_STEP_INIT_BT;
            } else if rp.commit_h() {
                st.step = OLAB_STEP_INIT_BH;
            } else {
                finish_nonfinal_round(st, lane_bytes);
            }
        }
    }
}

#[inline(never)]
fn step_init_bt(st: &mut OlabState, payload: &[u8], lane_bytes: &mut [u8]) -> Result<(), OlabError> {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let bw = rp.bw as usize;
    let ra = rp.rank_a as usize;
    let ro = rp.rank_o as usize;
    let digits = rp.digits as usize;
    let dbits = rp.digit_bits as usize;
    let len_t = rp.len_t_digits();
    let start = st.col_cursor as usize;

    if start < len_t {
        let end = (start + OLAB_DIGIT_INIT_CHUNK).min(len_t);
        let mut col = start;
        while col < end {
            let ring_idx = col / digits;
            let d = col % digits;
            let b = ring_idx / ra;
            let r = ring_idx % ra;
            let radix = Fp::new(1u64 << (dbits * d));
            if b == 0 {
                ntt_neg_scale_raw(&st.work_rings[r], radix, &mut st.scr.n0);
            } else {
                if col == start || d == 0 {
                    ntt_mul_raw(&st.cs[b], &st.work_rings[r], &mut st.scr.n1);
                }
                ntt_neg_scale_raw(&st.scr.n1, radix, &mut st.scr.n0);
            }
            write_lane_raw(lane_bytes, bw + col, &st.scr.n0);
            col += 1;
        }
        st.col_cursor = end as u32;
        if end == len_t {
            st.row_cursor = 0;
            st.final_lhs = [0; NTT71_LEN];
        }
        return Ok(());
    }

    // Epilogue: chunked `o in row_cursor..ro` (`<= 4` rows/crank -> `< 900k CU` even for Standard128!).
    let o_start = st.row_cursor as usize;
    let o_end = (o_start + 4).min(ro);
    let mut u1_off = (st.round_t_off as usize) + o_start * RING71_WIRE_BYTES;
    let mut o = o_start;
    while o < o_end {
        advance_alpha_pow_into(
            &mut st.alpha_cur,
            &st.alpha_base,
            &mut st.work_rings[o],
            &mut st.scr.n0,
            &mut st.scr.c0,
        );
        take_ring_wire_ntt_raw(payload, &mut u1_off, &mut st.scr.n1, &mut st.scr.c0)?;
        ntt_mul_add_raw(&mut st.final_lhs, &st.work_rings[o], &st.scr.n1);
        st.crs_master.fill(&mut st.row_seeds[o]);
        o += 1;
    }
    st.row_cursor = o_end as u32;
    if o_end == ro {
        crt_reduce_raw(&st.final_lhs, &mut st.scr.c0);
        coeff_add_assign_raw(&mut st.rhs, &st.scr.c0);
        st.final_lhs = [0; NTT71_LEN];
        let seed0 = st.row_seeds[0];
        st.stream_rng.reset(&seed0);
        st.row_cursor = 0;
        st.col_cursor = 0;
        st.step = OLAB_STEP_ACCUM_BT;
    }
    Ok(())
}

#[inline(never)]
fn step_accum_bt(st: &mut OlabState, lane_bytes: &mut [u8]) {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let bw = rp.bw as usize;
    let ro = rp.rank_o as usize;
    let len_t = rp.len_t_digits();
    let row = st.row_cursor as usize;
    let end = accumulate_row(st, lane_bytes, bw, len_t, ro);
    if end == len_t {
        let next_row = row + 1;
        st.col_cursor = 0;
        if next_row < ro {
            st.row_cursor = next_row as u32;
            let seed = st.row_seeds[next_row];
            st.stream_rng.reset(&seed);
        } else {
            st.row_cursor = 0;
            if rp.commit_h() {
                st.step = OLAB_STEP_INIT_BH;
            } else {
                finish_nonfinal_round(st, lane_bytes);
            }
        }
    }
}

#[inline(never)]
fn step_init_bh(st: &mut OlabState, payload: &[u8], lane_bytes: &mut [u8]) -> Result<(), OlabError> {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let bw = rp.bw as usize;
    let arity = rp.arity as usize;
    let ro = rp.rank_o as usize;
    let digits = rp.digits as usize;
    let dbits = rp.digit_bits as usize;
    let base_off = bw + rp.len_t_digits();
    let len_h = rp.len_h_digits();
    let start = st.col_cursor as usize;

    if start < len_h {
        let end = (start + OLAB_DIGIT_INIT_CHUNK).min(len_h);
        let mut col = start;
        while col < end {
            let ring_idx = col / digits;
            let d = col % digits;
            let radix = Fp::new(1u64 << (dbits * d));
            if col == start || d == 0 {
                h_coefficient(ring_idx, arity, &st.cs, &mut st.scr);
            }
            ntt_neg_scale_raw(&st.scr.n0, radix, &mut st.scr.n1);
            write_lane_raw(lane_bytes, base_off + col, &st.scr.n1);
            col += 1;
        }
        st.col_cursor = end as u32;
        if end == len_h {
            st.row_cursor = 0;
            st.final_lhs = [0; NTT71_LEN];
        }
        return Ok(());
    }

    let o_start = st.row_cursor as usize;
    let o_end = (o_start + 4).min(ro);
    let mut u2_off = (st.round_h_off as usize) + o_start * RING71_WIRE_BYTES;
    let mut o = o_start;
    while o < o_end {
        advance_alpha_pow_into(
            &mut st.alpha_cur,
            &st.alpha_base,
            &mut st.work_rings[o],
            &mut st.scr.n0,
            &mut st.scr.c0,
        );
        take_ring_wire_ntt_raw(payload, &mut u2_off, &mut st.scr.n1, &mut st.scr.c0)?;
        ntt_mul_add_raw(&mut st.final_lhs, &st.work_rings[o], &st.scr.n1);
        st.crs_master.fill(&mut st.row_seeds[o]);
        o += 1;
    }
    st.row_cursor = o_end as u32;
    if o_end == ro {
        crt_reduce_raw(&st.final_lhs, &mut st.scr.c0);
        coeff_add_assign_raw(&mut st.rhs, &st.scr.c0);
        st.final_lhs = [0; NTT71_LEN];
        let seed0 = st.row_seeds[0];
        st.stream_rng.reset(&seed0);
        st.row_cursor = 0;
        st.col_cursor = 0;
        st.step = OLAB_STEP_ACCUM_BH;
    }
    Ok(())
}

#[inline(never)]
fn step_accum_bh(st: &mut OlabState, lane_bytes: &mut [u8]) {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let base_off = (rp.bw as usize) + rp.len_t_digits();
    let ro = rp.rank_o as usize;
    let len_h = rp.len_h_digits();
    let row = st.row_cursor as usize;
    let end = accumulate_row(st, lane_bytes, base_off, len_h, ro);
    if end == len_h {
        let next_row = row + 1;
        st.col_cursor = 0;
        if next_row < ro {
            st.row_cursor = next_row as u32;
            let seed = st.row_seeds[next_row];
            st.stream_rng.reset(&seed);
        } else {
            finish_nonfinal_round(st, lane_bytes);
        }
    }
}

#[inline(never)]
fn step_final_unpack(st: &mut OlabState, payload: &[u8], lane_bytes: &mut [u8]) -> Result<(), OlabError> {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let bw = rp.bw as usize;
    let count = bw.checked_mul(DEG71).ok_or(OlabError::Shape)?;
    let fw_bytes = payload.get(st.proof_cursor as usize..).ok_or(OlabError::Shape)?;

    let z_off = bw * NTT71_LEN * 8;
    let z_end = z_off + count * 8;
    if z_end > lane_bytes.len() || (lane_bytes.as_mut_ptr() as usize + z_off) % 8 != 0 {
        return Err(OlabError::ScratchTooSmall);
    }
    let z_slice: &mut [i64] = unsafe {
        core::slice::from_raw_parts_mut(lane_bytes.as_mut_ptr().add(z_off) as *mut i64, count)
    };
    if !witness::step(&mut st.scr.n2, fw_bytes, z_slice, rp.out_bound_sq())? {
        return Ok(());
    }
    st.final_lhs = [0; NTT71_LEN];
    st.col_cursor = 0;
    st.step = OLAB_STEP_FINAL_LHS;
    Ok(())
}

#[inline(never)]
fn step_final_lhs(st: &mut OlabState, lane_bytes: &mut [u8]) -> Result<(), OlabError> {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let bw = rp.bw as usize;
    let z_off = bw * NTT71_LEN * 8;
    let start = st.col_cursor as usize;
    let end = (start + OLAB_FINAL_COL_CHUNK).min(bw);

    let mut j = start;
    while j < end {
        let p_base = z_off + j * DEG71 * 8;
        let z = &lane_bytes[p_base..p_base + DEG71 * 8];
        for (c, &bytes) in st.scr.c0.iter_mut().zip(z.as_chunks::<8>().0) {
            *c = fp_from_signed(i64::from_le_bytes(bytes)).value();
        }
        crt_forward_raw(&st.scr.c0, &mut st.scr.n0);
        read_lane_raw(lane_bytes, j, &mut st.scr.n1);
        ntt_mul_add_raw(&mut st.final_lhs, &st.scr.n1, &st.scr.n0);
        // Overwrite `lane[j]` with `z_ntt` so `FINAL_COMMIT` reuses it with 0 extra NTTs!
        write_lane_raw(lane_bytes, j, &st.scr.n0);
        j += 1;
    }

    st.col_cursor = end as u32;
    if end == bw {
        crt_reduce_raw(&st.final_lhs, &mut st.scr.c0);
        if st.scr.c0 != st.rhs {
            return Err(OlabError::LinearLane);
        }
        st.final_lhs = [0; NTT71_LEN];
        let seed0 = st.row_seeds[0];
        st.stream_rng.reset(&seed0);
        st.row_cursor = 0;
        st.col_cursor = 0;
        st.step = OLAB_STEP_FINAL_COMMIT;
    }
    Ok(())
}

#[inline(never)]
fn step_final_commit(st: &mut OlabState, payload: &[u8], lane_bytes: &[u8]) -> Result<bool, OlabError> {
    let rnd = st.cur_round as usize;
    let rp = st.rounds[rnd];
    let arity = rp.arity as usize;
    let bw = rp.bw as usize;
    let ra = rp.rank_a as usize;
    let row = st.row_cursor as usize;
    let start = st.col_cursor as usize;
    // Reserve the end of a row for verifying its commitment.
    let tail = (15usize.saturating_sub(arity)).max(1);
    let end = if bw - start <= tail {
        bw
    } else {
        (start + OLAB_FINAL_COL_CHUNK).min(bw - 1)
    };

    let mut j = start;
    while j < end {
        st.stream_rng.ring71_ntt_into(&mut st.scr.n0, &mut st.scr.c0);
        read_lane_raw(lane_bytes, j, &mut st.scr.n1);
        ntt_mul_add_raw(&mut st.final_lhs, &st.scr.n0, &st.scr.n1);
        j += 1;
    }

    st.col_cursor = end as u32;
    if end == bw {
        let t_base = st.round_t_off as usize;
        let mut o0 = t_base + row * RING71_WIRE_BYTES;
        take_ring_wire_ntt_raw(payload, &mut o0, &mut st.scr.n0, &mut st.scr.c0)?;
        let mut b = 1usize;
        while b < arity {
            let mut ob = t_base + (b * ra + row) * RING71_WIRE_BYTES;
            take_ring_wire_ntt_raw(payload, &mut ob, &mut st.scr.n1, &mut st.scr.c0)?;
            ntt_mul_add_raw(&mut st.scr.n0, &st.cs[b], &st.scr.n1);
            b += 1;
        }
        // Compare the difference after a single linear CRT reduction.
        ntt_sub_raw(&st.scr.n0, &st.final_lhs, &mut st.scr.n1);
        crt_reduce_raw(&st.scr.n1, &mut st.scr.c0);
        if st.scr.c0 != [0; DEG71] {
            return Err(OlabError::AjtaiCommitment);
        }
        st.final_lhs = [0; NTT71_LEN];
        st.col_cursor = 0;
        let next_row = row + 1;
        if next_row < ra {
            st.row_cursor = next_row as u32;
            let seed = st.row_seeds[next_row];
            st.stream_rng.reset(&seed);
        } else {
            st.step = OLAB_STEP_DONE;
            return Ok(true);
        }
    }
    Ok(false)
}

/// Advance the zero-alloc `Ring71 OuterLab` cursor verifier by ONE bounded step (`<= 1.4M CU`).
/// Returns `Ok(true)` once all rounds, JL norm/trace checks, Golomb-Rice final `l_2` norm, linear
/// lane identity, and final Module-SIS Ajtai commitment verify completely.
#[inline(never)]
pub fn olab_verify_crank_step(
    st: &mut OlabState,
    expected_tier: SecurityTier,
    payload: &[u8],
    lane_bytes: &mut [u8],
) -> Result<bool, OlabError> {
    match st.step {
        OLAB_STEP_INIT => {
            step_init(st, expected_tier, payload, lane_bytes)?;
            if st.n0 <= 16 {
                step_init_lane(st, lane_bytes);
            }
            Ok(false)
        }
        OLAB_STEP_INIT_LANE => {
            step_init_lane(st, lane_bytes);
            Ok(false)
        }
        OLAB_STEP_ROUND_PREP => {
            if st.row_cursor == 1 {
                // The projection is already absorbed. Fuse the beta
                // traces while retaining a bounded final gamma pass.
                step_round_prep(st, payload)?;
                if st.jl_reps == 1 {
                    step_round_prep(st, payload)?;
                }
            }
            step_round_prep(st, payload)?;
            Ok(false)
        }
        OLAB_STEP_JL_COMBINE => {
            step_jl_combine(st, lane_bytes);
            Ok(false)
        }
        OLAB_STEP_FOLD_PREP => {
            step_fold_prep(st, payload)?;
            Ok(false)
        }
        OLAB_STEP_FOLD_LANE => {
            step_fold_lane(st, lane_bytes);
            Ok(false)
        }
        OLAB_STEP_ACCUM_A => {
            step_accum_a(st, lane_bytes);
            Ok(false)
        }
        OLAB_STEP_INIT_BT => {
            step_init_bt(st, payload, lane_bytes)?;
            Ok(false)
        }
        OLAB_STEP_ACCUM_BT => {
            step_accum_bt(st, lane_bytes);
            Ok(false)
        }
        OLAB_STEP_INIT_BH => {
            step_init_bh(st, payload, lane_bytes)?;
            Ok(false)
        }
        OLAB_STEP_ACCUM_BH => {
            step_accum_bh(st, lane_bytes);
            Ok(false)
        }
        OLAB_STEP_FINAL_UNPACK => {
            step_final_unpack(st, payload, lane_bytes)?;
            Ok(false)
        }
        OLAB_STEP_FINAL_LHS => {
            step_final_lhs(st, lane_bytes)?;
            Ok(false)
        }
        OLAB_STEP_FINAL_COMMIT => step_final_commit(st, payload, lane_bytes),
        OLAB_STEP_DONE => Ok(true),
        _ => Err(OlabError::Shape),
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;
    use dsig_field::rng::SplitMix64;

    use super::*;
    use crate::outer_lab::{OuterLabPlan, prove_outer_lab_seeded, verify_outer_lab_seeded};

    fn run_nostd_verify(expected_tier: SecurityTier, olb1: &[u8]) -> Result<usize, OlabError> {
        let (hdr, _) = parse_olb_header(olb1)?;
        let mut state_buf = vec![0u64; OLAB_STATE_BYTES.div_ceil(8)];
        let state_bytes: &mut [u8] = unsafe {
            core::slice::from_raw_parts_mut(state_buf.as_mut_ptr() as *mut u8, OLAB_STATE_BYTES)
        };
        let st = OlabState::from_bytes_mut(state_bytes).unwrap();
        let lane_u64s = olab_lane_tail_bytes(hdr.max_lane_rings).div_ceil(8);
        let mut lane_buf = vec![0u64; lane_u64s];
        let lane_bytes: &mut [u8] = unsafe {
            core::slice::from_raw_parts_mut(lane_buf.as_mut_ptr() as *mut u8, lane_u64s * 8)
        };
        let mut steps = 0usize;
        loop {
            steps += 1;
            if olab_verify_crank_step(st, expected_tier, olb1, lane_bytes)? {
                return Ok(steps);
            }
            assert!(steps <= 5_000, "outer_lab_nostd exceeded 5,000 steps");
        }
    }

    #[test]
    fn cursor_rejects_lane_padding_past_u32() {
        let spec = [(2, false, false, 0)];
        let tier = SecurityTier::Everyday80;
        assert!(eval_schedule_nostd(u32::MAX as usize, 100, &spec, tier).is_none());
        assert!(eval_schedule_nostd(u32::MAX as usize - 1, 100, &spec, tier).is_some());
    }

    #[test]
    fn nostd_cursor_matches_host_seeded_across_tiers_and_multiround_outer_commit() {
        // Test 1-round (`n0 = 16`), 2-round (`n0 = 64`), and 3-round outer-committed `u_1`/`u_2` (`n0 = 400`)
        // on BOTH `Everyday80` and `Standard128` (`2 x 256`-row JL, `C_{30,11}`, `delta_0 <= 1.003409`)!
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            for (n0, coeff_bound) in [(16usize, 32i64), (64, 32), (400, 32)] {
                let mut rng = SplitMix64::new(0x1337_0000 + (tier as u64) * 1000 + n0 as u64);
                let witness: Vec<Ring71Coeff> = (0..n0)
                    .map(|_| {
                        Ring71Coeff::from_signed(&core::array::from_fn(|_| {
                            (rng.next_u64() % (2 * coeff_bound as u64 + 1)) as i64 - coeff_bound
                        }))
                    })
                    .collect();
                let true_sq: u128 = witness
                    .iter()
                    .flat_map(|e| e.centered())
                    .map(|v| (v as i128 * v as i128) as u128)
                    .sum();
                let plan = OuterLabPlan::build_for_tier(n0, true_sq.max(1), tier).unwrap();
                let crs_seed = [0x42u8 ^ (tier as u8); 32];
                let lane_seed = [0x99u8 ^ (n0 as u8); 32];
                let stmt_digest = [0x5Au8; 32];

                let (rhs, proof, olb1) =
                    prove_outer_lab_seeded(&plan, crs_seed, lane_seed, stmt_digest, witness)
                        .expect("seeded outer_lab prover");
                verify_outer_lab_seeded(&plan, crs_seed, lane_seed, stmt_digest, rhs, &proof)
                    .expect("host seeded verifier");

                let steps = run_nostd_verify(tier, &olb1)
                    .unwrap_or_else(|e| panic!("nostd verify failed for {tier:?} n0={n0}: {e:?}"));
                assert!(steps >= 5);

                // Negative tooth 1: Everyday80 proof offered to Standard128 gate -> TierDowngrade!
                if tier == SecurityTier::Everyday80 {
                    assert_eq!(
                        run_nostd_verify(SecurityTier::Standard128, &olb1),
                        Err(OlabError::TierDowngrade)
                    );
                }
                // Negative tooth 2: flip a bit in `statement_digest` -> rejected!
                let mut bad_stmt = olb1.clone();
                bad_stmt[92] ^= 0x01;
                assert!(run_nostd_verify(tier, &bad_stmt).is_err());

                // Negative tooth 3: tamper final witness byte -> rejected!
                let mut bad_fw = olb1.clone();
                let last = bad_fw.len() - 1;
                bad_fw[last] ^= 0x01;
                assert!(run_nostd_verify(tier, &bad_fw).is_err());
            }
        }
    }

    #[test]
    fn nostd_four_round_plan_transcript_and_verify_succeed_at_249_bytes() {
        // Explicit 4-round schedule exercises the full 248 B (Everyday80) / 249 B (Standard128)
        // plan transcript encoding without out-of-bounds panic.
        let n0 = 256usize;
        let spec = [
            (4usize, true, true, 16u32),
            (4, true, true, 16),
            (4, true, false, 16),
            (2, false, false, 0),
        ];
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let mut rng = SplitMix64::new(0x4444_0000 + tier as u64);
            let witness: Vec<Ring71Coeff> = (0..n0)
                .map(|_| {
                    Ring71Coeff::from_signed(&core::array::from_fn(|_| {
                        (rng.next_u64() % 17) as i64 - 8
                    }))
                })
                .collect();
            let true_sq: u128 = witness
                .iter()
                .flat_map(|e| e.centered())
                .map(|v| (v as i128 * v as i128) as u128)
                .sum();
            let plan = OuterLabPlan::from_schedule_for_tier(n0, true_sq.max(1), &spec, tier)
                .expect("4-round schedule");
            assert_eq!(plan.rounds.len(), 4);
            let expected_len = if tier == SecurityTier::Everyday80 {
                OLB_PLAN_BYTES_MAX - 1
            } else {
                OLB_PLAN_BYTES_MAX
            };
            let host_bytes = plan.transcript_bytes();
            assert_eq!(host_bytes.len(), expected_len);

            let crs_seed = [0x61u8 ^ (tier as u8); 32];
            let lane_seed = [0x62u8 ^ (tier as u8); 32];
            let stmt_digest = [0x63u8; 32];
            let (rhs, proof, olb1) =
                prove_outer_lab_seeded(&plan, crs_seed, lane_seed, stmt_digest, witness)
                    .expect("4-round seeded prover");
            verify_outer_lab_seeded(&plan, crs_seed, lane_seed, stmt_digest, rhs, &proof)
                .expect("4-round host verifier");

            let (hdr, _) = parse_olb_header(&olb1).expect("4-round header");
            assert_eq!(hdr.num_rounds, 4);
            let mut nostd_buf = [0u8; OLB_PLAN_BYTES_MAX];
            let nostd_len = encode_plan_transcript_bytes(
                hdr.tier,
                hdr.n0,
                hdr.in_bound_sq,
                &hdr.rounds[..hdr.num_rounds],
                &mut nostd_buf,
            );
            assert_eq!(&nostd_buf[..nostd_len], host_bytes.as_slice());

            let steps = run_nostd_verify(tier, &olb1)
                .unwrap_or_else(|e| panic!("4-round nostd verify failed for {tier:?}: {e:?}"));
            assert!(steps >= 8);
        }
    }
}

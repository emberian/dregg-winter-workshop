//! Homomorphic micro-folding (`MicroPaymentFolder` over `Ring71` + `PikkuMicroAccumulator` over
//! `R_{q_49}`) for folding `K` (`2..=64`) sequential or cross-user anonymous payment / capability
//! instances (`t_acc' = t_acc + c * t_i` with **0 Keccak hashes per algebraic fold step**) into
//! ONE succinct `Standard128` `OuterLab` settlement proof.
//!
//! # Construction
//!
//! 1. **Zero-hash homomorphic payment accumulation (`StreamingRing71Accumulator` / `PikkuMicroAccumulator`)**:
//!    - Over `Ring71 = GF(p61^70)`: each payment / capability tick `i` commits a short witness
//!      vector `w_i` (`||w_i||_2^2 <= B_in^2`) as `t_i = A w_i` (pure NTT dot product, 0 hashes)
//!      with linear payment/conservation claim `<l_i, w_i> = y_i`. Asymmetric `Cyclo` folding
//!      (`c_0 = 1`, `c_i <- C_{30, 11}` for `Standard128` with `||c||_op <= 124`, or `C_{28, 9}`
//!      for `Everyday80` with `||c||_op <= 113`) updates `t_acc' = t_acc + c_i * t_i`,
//!      `y_acc' = y_acc + c_i * y_i`, `w_acc' = w_acc + c_i * w_i` with strictly additive norm
//!      growth `B_acc(K) <= B_in * (1 + (K - 1) * ||c||_op)` and **0 Keccak hashes per fold step**.
//!    - Over `R_{q_49} = Z_{q_49}[X] / (X^256 + 1)`: [`PikkuMicroAccumulator`] folds sparse-ternary
//!      `C_{80,0}` challenges (`||c||_op <= 18.0`, exact Q16 spectral bound) directly via
//!      [`crate::radix8_ajtai::negacyclic_add_sparse_ternary_q49`] (0 hashes, 0 NTTs, `~10-20 us`/tick).
//! 2. **Sound batch settlement into ONE `Standard128` `OuterLab` proof (`MicroPaymentFolder`)**:
//!    - Pre-fold per-instance Johnson–Lindenstrauss `l_2`-norm certificates (`||p_i||_2^2 <= 256 B_in^2`
//!      checked over exact integers + `JL_COPIES = 3` trace equations folded with degree-2
//!      `gamma_t in S_3`, `|S_3| = p61^3 > 2^{182}`).
//!    - Supports both [`PaymentFoldMode::SharedLane`] (0 cross terms; sequential ticks / homogeneous
//!      pool spends) and [`PaymentFoldMode::HeterogeneousLanes`] (`K(K-1)/2` symmetric off-diagonal
//!      cross terms; cross-user heterogeneous capability claims).
//!    - Batches `A w_fold == t_fold` and `<l_fold, w_fold> == y_fold` via uniform
//!      `alpha in GF(p61^70)` into ONE succinct `Standard128` [`OuterLabProof`].

use alloc::vec::Vec;

use dsig_field::fp::{Fp, P};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;

use crate::jl::{
    JL_COPIES, JL_ROWS, JlMatrix, ProveError, TailError, WIDE_MAX_BITS, ceil_sqrt, jl_proven_sq,
    norm_sq_i128, pack_wide, unpack_wide,
};
use crate::outer_lab::{
    OuterJlMsg, OuterLabCrs, OuterLabPlan, OuterLabProof, Ring71Commit, prove_outer_lab,
    verify_outer_lab,
};
use crate::pikkufold::{CHAL256_OP_BOUND, Chal256};
use crate::radix8_ajtai::{DEG256, negacyclic_add_sparse_ternary_q49};
use crate::ring71::{
    CHAL71_L2_SQ, CHAL71_STD128_L2_SQ, DEG71, NTT71_LEN, RING71_WIRE_BYTES, Ring71Acc,
    Ring71Coeff, Ring71Ntt, SecurityTier, add_mul_deg2_acc, dot71, dot71_acc, mul_deg2_71,
    sample_chal71_for_tier, sample_deg2_71, sample_uniform71, sis_rank_ring71_for_tier,
};

/// Wire magic tag for canonical [`MicroPaymentSettlementProof`] serialization.
pub const MICRO_PAYMENT_FOLD_MAGIC: &[u8; 4] = b"MPF1";
/// Minimum number of payment / capability instances per fold batch.
pub const MIN_MICRO_PAYMENTS: usize = 2;
/// Maximum number of payment / capability instances per fold batch.
pub const MAX_MICRO_PAYMENTS: usize = 64;

/// Linear-functional structure across `K` folded payment / capability instances.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PaymentFoldMode {
    /// All `K` payments share the same linear conservation/policy functional `l` (0 cross terms).
    SharedLane,
    /// Cross-user heterogeneous linear functionals `l_0..l_{K-1}` (`K(K-1)/2` cross terms).
    HeterogeneousLanes,
    /// Experiment only. Each mixed term precedes its own short challenge.
    /// Adaptive challenges and multi-round extraction still require analysis.
    #[cfg(test)]
    SequentialMixed,
}

impl PaymentFoldMode {
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            Self::SharedLane => 0,
            Self::HeterogeneousLanes => 1,
            #[cfg(test)]
            Self::SequentialMixed => 2,
        }
    }

    #[inline]
    pub const fn cross_term_count(self, k: usize) -> usize {
        match self {
            Self::SharedLane => 0,
            Self::HeterogeneousLanes => k * k.saturating_sub(1) / 2,
            #[cfg(test)]
            Self::SequentialMixed => k.saturating_sub(1),
        }
    }
}

/// Errors returned during micro-payment settlement proving.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MicroPaymentProveError {
    Shape,
    InputJlBound { instance: usize },
    FoldedNormBound { norm_sq: u128, bound_sq: u128 },
    OuterLab(ProveError),
}

/// Errors returned during micro-payment settlement verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MicroPaymentVerifyError {
    Shape,
    JlProjectionBound { instance: usize },
    JlTraceMismatch { instance: usize, copy: usize },
    OuterLab(TailError),
}

/// Exact integer `l_2^2` norm of a `Ring71` witness vector.
pub fn payment_witness_l2_sq(w: &[Ring71Coeff]) -> u128 {
    w.iter()
        .flat_map(|e| e.centered())
        .fold(0u128, |acc, v| acc.saturating_add((v as i128 * v as i128) as u128))
}

/// Honest `l_2^2` fold growth bound for `K in 2..=64` instances folded with `c_0 = 1` and
/// `c_1..c_{K-1}` from `tier`'s short challenge set (`C_{30, 11}` for `Standard128`, `C_{28, 9}`
/// for `Everyday80`).
pub const fn micro_fold_honest_bound_sq(
    k: usize,
    witness_len: usize,
    in_bound_sq: u128,
    tier: SecurityTier,
) -> Option<u128> {
    if k < MIN_MICRO_PAYMENTS || k > MAX_MICRO_PAYMENTS {
        return None;
    }
    let base_extra: u128 = if witness_len < 64 { 384 } else { 256 };
    let per_extra: u128 = match tier {
        SecurityTier::Everyday80 => base_extra,
        SecurityTier::Standard128 => {
            (base_extra * CHAL71_STD128_L2_SQ as u128).div_ceil(CHAL71_L2_SQ as u128)
        }
    };
    let factor = match ((k - 1) as u128).checked_mul(per_extra) {
        Some(v) => match 1u128.checked_add(v) {
            Some(f) => f,
            None => return None,
        },
        None => return None,
    };
    in_bound_sq.checked_mul(factor)
}

/// Conditional Module-SIS squared lift norm `beta_fold^2` for folding `K` JL-controlled payment
/// instances under `tier`.
pub fn micro_fold_sis_bound_sq(
    k: usize,
    in_bound_sq: u128,
    fold_bound_sq: u128,
    tier: SecurityTier,
) -> Option<u128> {
    if !(MIN_MICRO_PAYMENTS..=MAX_MICRO_PAYMENTS).contains(&k) {
        return None;
    }
    let u_in = ceil_sqrt(jl_proven_sq(in_bound_sq)?);
    let b_ext = ceil_sqrt(jl_proven_sq(fold_bound_sq)?);
    let op2 = tier.chal71_op2_ceil() as u128;
    let weight = 1u128.checked_add(((k - 1) as u128).checked_mul(op2)?)?;
    let beta = b_ext.checked_add(weight.checked_mul(u_in)?)?;
    beta.checked_mul(beta)
}

/// Complete certified plan for homomorphically folding `K in 2..=64` anonymous payments into ONE
/// succinct `OuterLab` settlement proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MicroPaymentPlan {
    pub tier: SecurityTier,
    pub num_payments: usize,
    pub witness_len: usize,
    pub mode: PaymentFoldMode,
    pub in_bound_sq: u128,
    pub fold_bound_sq: u128,
    pub beta_fold_sq: u128,
    pub commit_rank: usize,
    pub outer_plan: OuterLabPlan,
}

impl MicroPaymentPlan {
    /// Build a `Standard128` (`delta_0 <= 1.003409`, `>= 128.2b` quantum Core-SVP) folding plan.
    pub fn build_standard_128(
        num_payments: usize,
        witness_len: usize,
        mode: PaymentFoldMode,
        in_bound_sq: u128,
    ) -> Option<Self> {
        Self::build_for_tier(num_payments, witness_len, mode, in_bound_sq, SecurityTier::Standard128)
    }

    /// Build a folding plan for an explicit [`SecurityTier`].
    pub fn build_for_tier(
        num_payments: usize,
        witness_len: usize,
        mode: PaymentFoldMode,
        in_bound_sq: u128,
        tier: SecurityTier,
    ) -> Option<Self> {
        const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
        if !(MIN_MICRO_PAYMENTS..=MAX_MICRO_PAYMENTS).contains(&num_payments) || witness_len == 0 {
            return None;
        }
        let b_in = in_bound_sq.max(1);
        let fold_bound_sq = micro_fold_honest_bound_sq(num_payments, witness_len, b_in, tier)?;
        let beta_fold_sq = micro_fold_sis_bound_sq(num_payments, b_in, fold_bound_sq, tier)?;
        if beta_fold_sq >= MAX_BETA_SQ {
            return None;
        }
        let commit_rank = sis_rank_ring71_for_tier(beta_fold_sq, 1, tier);
        let outer_plan = OuterLabPlan::build_for_tier(witness_len, fold_bound_sq, tier)?;
        Some(Self {
            tier,
            num_payments,
            witness_len,
            mode,
            in_bound_sq: b_in,
            fold_bound_sq,
            beta_fold_sq,
            commit_rank,
            outer_plan,
        })
    }

    pub fn transcript_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(80);
        out.extend_from_slice(MICRO_PAYMENT_FOLD_MAGIC);
        out.push(self.tier as u8);
        out.extend_from_slice(&(self.num_payments as u32).to_le_bytes());
        out.extend_from_slice(&(self.witness_len as u32).to_le_bytes());
        out.push(self.mode.tag());
        out.extend_from_slice(&(self.commit_rank as u32).to_le_bytes());
        out.extend_from_slice(&self.in_bound_sq.to_le_bytes());
        out.extend_from_slice(&self.fold_bound_sq.to_le_bytes());
        out.extend_from_slice(&self.beta_fold_sq.to_le_bytes());
        out.extend_from_slice(&self.outer_plan.transcript_bytes());
        out
    }
}

/// Shared Ajtai commitment matrix `A` (`commit_rank x witness_len`) and `OuterLab` settlement CRS.
pub struct MicroPaymentCrs {
    pub a_mat: Vec<Vec<Ring71Ntt>>,
    pub outer_crs: OuterLabCrs,
}

fn sample_ring71_matrix(rng: &mut XofRng, rows: usize, cols: usize) -> Vec<Vec<Ring71Ntt>> {
    let seeds: Vec<[u8; 32]> = (0..rows)
        .map(|_| {
            let mut s = [0u8; 32];
            rng.fill(&mut s);
            s
        })
        .collect();
    if rows * cols < 1024 {
        (0..rows)
            .map(|r| {
                let mut rrng = XofRng::from_seed(seeds[r]);
                (0..cols)
                    .map(|_| Ring71Coeff(core::array::from_fn(|_| rrng.fp())).to_ntt())
                    .collect()
            })
            .collect()
    } else {
        par::map_range(rows, 1, |r| {
            let mut rrng = XofRng::from_seed(seeds[r]);
            (0..cols)
                .map(|_| Ring71Coeff(core::array::from_fn(|_| rrng.fp())).to_ntt())
                .collect()
        })
    }
}

impl MicroPaymentCrs {
    /// Deterministic transparent CRS derivation from a 32-byte public seed.
    pub fn setup(plan: &MicroPaymentPlan, seed: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(seed);
        let a_mat = sample_ring71_matrix(&mut rng, plan.commit_rank, plan.witness_len);
        let mut outer_seed = [0u8; 32];
        rng.fill(&mut outer_seed);
        let outer_crs = OuterLabCrs::setup(&plan.outer_plan, outer_seed);
        Self { a_mat, outer_crs }
    }

    /// Compute the zero-hash Ajtai commitment `t = A w` in `Ring71` (also returns `w_ntt` for
    /// immediate reuse in folding).
    pub fn commit_with_ntt(&self, witness: &[Ring71Coeff]) -> (Ring71Commit, Vec<Ring71Ntt>) {
        assert_eq!(witness.len(), self.a_mat[0].len());
        let w_ntt: Vec<Ring71Ntt> = witness.iter().map(Ring71Coeff::to_ntt).collect();
        let commit = self.commit_ntt(&w_ntt);
        (commit, w_ntt)
    }

    /// Zero-hash Ajtai commitment `t = A w` directly from NTT-form witness.
    pub fn commit_ntt(&self, w_ntt: &[Ring71Ntt]) -> Ring71Commit {
        assert!(!self.a_mat.is_empty() && self.a_mat.iter().all(|row| row.len() == w_ntt.len()),
            "NTT witness must match every CRS row");
        if self.a_mat.len() * w_ntt.len() < 1024 {
            self.a_mat.iter().map(|row| dot71(row, w_ntt)).collect()
        } else {
            par::map_range(self.a_mat.len(), 1, |r| dot71(&self.a_mat[r], w_ntt))
        }
    }

    /// Compute the Ajtai commitment `t = A w`.
    pub fn commit(&self, witness: &[Ring71Coeff]) -> Ring71Commit {
        self.commit_with_ntt(witness).0
    }

    pub fn absorb_into(&self, tr: &mut Transcript) {
        let rows = self.a_mat.len();
        let cols = self.a_mat.first().map_or(0, Vec::len);
        let mut hdr = [0u8; 16];
        hdr[..8].copy_from_slice(&(rows as u64).to_le_bytes());
        hdr[8..].copy_from_slice(&(cols as u64).to_le_bytes());
        tr.absorb(b"mpfold/crs/a-hdr", &hdr);
        let mut buf = [0u8; NTT71_LEN * 8];
        for row in &self.a_mat {
            for elem in row {
                for (i, fp) in elem.0.iter().enumerate() {
                    buf[i * 8..(i + 1) * 8].copy_from_slice(&fp.value().to_le_bytes());
                }
                tr.absorb(b"mpfold/crs/a", &buf);
            }
        }
        self.outer_crs.absorb_into(tr);
    }
}

/// One public anonymous payment / capability instance `(t_i = A w_i, <l_i, w_i> = y_i)`.
#[derive(Clone, Debug)]
pub struct MicroPaymentInstance {
    pub commit: Ring71Commit,
    pub lane: Vec<Ring71Ntt>,
    pub rhs: Ring71Coeff,
}

/// Zero-hash streaming `Ring71` accumulator: folds incoming payments one tick at a time via
/// `t_acc' = t_acc + c * t_i`, `y_acc' = y_acc + c * y_i`, `w_acc' = w_acc + c * w_i` with **0
/// Keccak hashes per fold step** and strictly additive `l_2` norm growth.
#[derive(Clone, Debug)]
pub struct StreamingRing71Accumulator {
    pub tier: SecurityTier,
    pub count: usize,
    pub commit_ntt: Vec<Ring71Ntt>,
    pub lane: Vec<Ring71Ntt>,
    pub rhs_ntt: Ring71Ntt,
    pub witness_ntt: Vec<Ring71Ntt>,
    pub norm_bound: u128,
}

impl StreamingRing71Accumulator {
    /// Seed the accumulator with payment `0` (unscaled `c_0 = 1`).
    pub fn init(
        tier: SecurityTier,
        inst0: &MicroPaymentInstance,
        witness0_ntt: Vec<Ring71Ntt>,
        in_norm_bound: u128,
    ) -> Self {
        Self {
            tier,
            count: 1,
            commit_ntt: inst0.commit.iter().map(Ring71Coeff::to_ntt).collect(),
            lane: inst0.lane.clone(),
            rhs_ntt: inst0.rhs.to_ntt(),
            witness_ntt: witness0_ntt,
            norm_bound: in_norm_bound,
        }
    }

    /// Fold one incoming payment `(fresh_commit, fresh_rhs, fresh_witness_ntt)` with short
    /// challenge `c_ntt` (`c in C_{30,11}` or `C_{28,9}`): **0 hashes**, pure NTT multiply-add!
    pub fn fold_step_zero_hash(
        &mut self,
        fresh_commit: &[Ring71Coeff],
        fresh_rhs: &Ring71Coeff,
        fresh_witness_ntt: &[Ring71Ntt],
        c_ntt: &Ring71Ntt,
        fresh_norm_bound: u128,
    ) {
        debug_assert_eq!(self.commit_ntt.len(), fresh_commit.len());
        debug_assert_eq!(self.witness_ntt.len(), fresh_witness_ntt.len());
        for (acc, f) in self.commit_ntt.iter_mut().zip(fresh_commit) {
            let mut a = Ring71Acc(acc.0);
            a.add_assign(&c_ntt.mul(&f.to_ntt()));
            *acc = a.reduce().to_ntt();
        }
        {
            let mut a = Ring71Acc(self.rhs_ntt.0);
            a.add_assign(&c_ntt.mul(&fresh_rhs.to_ntt()));
            self.rhs_ntt = a.reduce().to_ntt();
        }
        for (w_acc, w_f) in self.witness_ntt.iter_mut().zip(fresh_witness_ntt) {
            let mut a = Ring71Acc(w_acc.0);
            a.add_assign(&c_ntt.mul(w_f));
            *w_acc = a.reduce().to_ntt();
        }
        let op2 = self.tier.chal71_op2_ceil() as u128;
        self.norm_bound = self.norm_bound.saturating_add(op2.saturating_mul(fresh_norm_bound));
        self.count += 1;
    }

    /// Materialize the accumulated commitment, rhs, and witness in coefficient form.
    pub fn materialize(&self) -> (Ring71Commit, Ring71Coeff, Vec<Ring71Coeff>) {
        let commit = self.commit_ntt.iter().map(|e| Ring71Acc(e.0).reduce()).collect();
        let rhs = Ring71Acc(self.rhs_ntt.0).reduce();
        let witness = self.witness_ntt.iter().map(|e| Ring71Acc(e.0).reduce()).collect();
        (commit, rhs, witness)
    }
}

/// Zero-hash `#![no_std]`-style `R_{q_49} = Z_{q_49}[X] / (X^256 + 1)` micro-accumulator using
/// `PikkuFold` sparse-ternary `C_{80,0}` challenges (`||c||_op <= 18.0`, exact Q16 spectral check):
/// updates `t_acc' = t_acc + c * t_i` and `u_acc' = u_acc + c * u_i` with **0 hashes and 0 NTTs**.
#[derive(Clone, Debug)]
pub struct PikkuMicroAccumulator {
    pub count: usize,
    pub cm_acc: Vec<[u64; DEG256]>,
    pub u_acc: [u64; DEG256],
    pub norm_bound: u128,
}

impl PikkuMicroAccumulator {
    pub fn init(cm0: Vec<[u64; DEG256]>, u0: [u64; DEG256], b0: u128) -> Self {
        Self { count: 1, cm_acc: cm0, u_acc: u0, norm_bound: b0 }
    }

    /// Fold one `R_{q_49}` payment commitment + evaluation under a verified `||c||_op <= 18.0`
    /// `Chal256` challenge: **0 hashes, 0 NTTs**, strictly additive norm growth `B' = B + 18 * b_i`.
    pub fn fold_step_zero_hash(
        &mut self,
        fresh_cm: &[[u64; DEG256]],
        fresh_u: &[u64; DEG256],
        chal: &Chal256,
        fresh_bound: u128,
    ) {
        debug_assert_eq!(self.cm_acc.len(), fresh_cm.len());
        for (acc, rhs) in self.cm_acc.iter_mut().zip(fresh_cm) {
            negacyclic_add_sparse_ternary_q49(acc, rhs, &chal.indices, &chal.pos);
        }
        negacyclic_add_sparse_ternary_q49(&mut self.u_acc, fresh_u, &chal.indices, &chal.pos);
        self.norm_bound = self
            .norm_bound
            .saturating_add((CHAL256_OP_BOUND as u128).saturating_mul(fresh_bound));
        self.count += 1;
    }
}

/// Succinct `Standard128` settlement proof folding `K in 2..=64` payment instances into ONE
/// `OuterLabProof`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MicroPaymentSettlementProof {
    pub jl_msgs: Vec<OuterJlMsg>,
    pub cross_terms: Vec<Ring71Coeff>,
    pub outer_proof: OuterLabProof,
}

impl MicroPaymentSettlementProof {
    pub fn fold_overhead_bytes(&self) -> usize {
        let jl_bytes: usize = self
            .jl_msgs
            .iter()
            .map(|j| j.projection.len() + JL_COPIES * RING71_WIRE_BYTES)
            .sum();
        4 + jl_bytes + self.cross_terms.len() * RING71_WIRE_BYTES
    }

    pub fn wire_bytes(&self) -> usize {
        self.fold_overhead_bytes() + self.outer_proof.wire_bytes()
    }

    /// Canonical wire serialization (`MPF1`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.extend_from_slice(MICRO_PAYMENT_FOLD_MAGIC);
        for j in &self.jl_msgs {
            out.extend_from_slice(&j.projection);
            for e in &j.trace_elems {
                out.extend_from_slice(&e.to_wire_bytes());
            }
        }
        for h in &self.cross_terms {
            out.extend_from_slice(&h.to_wire_bytes());
        }
        out.extend_from_slice(&self.outer_proof.to_bytes());
        debug_assert_eq!(out.len(), self.wire_bytes());
        out
    }

    /// Canonical wire deserialization with strict length and tag checks.
    pub fn from_bytes(plan: &MicroPaymentPlan, mut bytes: &[u8]) -> Option<Self> {
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = b.split_at_checked(n)?;
            *b = tail;
            Some(head)
        }
        fn take_ring(b: &mut &[u8]) -> Option<Ring71Coeff> {
            Ring71Coeff::from_wire_bytes(take(b, RING71_WIRE_BYTES)?.try_into().ok()?)
        }

        if take(&mut bytes, 4)? != MICRO_PAYMENT_FOLD_MAGIC {
            return None;
        }
        let mut jl_msgs = Vec::with_capacity(plan.num_payments);
        for _ in 0..plan.num_payments {
            let width = *bytes.first()? as usize;
            if !(2..=WIDE_MAX_BITS as usize).contains(&width) {
                return None;
            }
            let proj_len = 1 + (JL_ROWS * width).div_ceil(8);
            let projection = take(&mut bytes, proj_len)?.to_vec();
            let trace_elems = [take_ring(&mut bytes)?, take_ring(&mut bytes)?, take_ring(&mut bytes)?];
            jl_msgs.push(OuterJlMsg { projection, trace_elems });
        }
        let cross_len = plan.mode.cross_term_count(plan.num_payments);
        let mut cross_terms = Vec::with_capacity(cross_len);
        for _ in 0..cross_len {
            cross_terms.push(take_ring(&mut bytes)?);
        }
        let outer_proof = OuterLabProof::from_bytes(&plan.outer_plan, bytes)?;
        Some(Self { jl_msgs, cross_terms, outer_proof })
    }
}

#[inline]
fn label_pair(a: usize, b: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(a as u32).to_le_bytes());
    out[4..].copy_from_slice(&(b as u32).to_le_bytes());
    out
}

fn lane_of_functional71(w: &[Fp]) -> Vec<Ring71Ntt> {
    let n = w.len() / DEG71;
    (0..n)
        .map(|i| {
            let chunk: &[Fp; DEG71] = w[i * DEG71..(i + 1) * DEG71].try_into().unwrap();
            Ring71Coeff::coeff_dual(chunk).to_ntt()
        })
        .collect()
}

fn combine_jl_dual_lane(ws: &[Vec<Fp>; JL_COPIES], gammas: &[[Fp; 3]; JL_COPIES], n: usize) -> Vec<Ring71Ntt> {
    (0..n)
        .map(|i| {
            let mut acc = [0u128; DEG71];
            for t in 0..JL_COPIES {
                let chunk: &[Fp; DEG71] = ws[t][i * DEG71..(i + 1) * DEG71].try_into().unwrap();
                let c = Ring71Coeff::coeff_dual(chunk);
                add_mul_deg2_acc(&mut acc, &c, &gammas[t]);
            }
            Ring71Coeff(acc.map(Fp::from_u128)).to_ntt()
        })
        .collect()
}

fn absorb_payment_statement(
    tr: &mut Transcript,
    crs: &MicroPaymentCrs,
    plan: &MicroPaymentPlan,
    instances: &[MicroPaymentInstance],
) {
    tr.absorb(b"mpfold/plan", &plan.transcript_bytes());
    crs.absorb_into(tr);
    for (idx, inst) in instances.iter().enumerate() {
        tr.absorb(b"mpfold/inst-idx", &label_pair(idx, inst.commit.len()));
        for c in &inst.commit {
            tr.absorb(b"mpfold/commit", &c.to_wire_bytes());
        }
        tr.absorb(b"mpfold/rhs", &inst.rhs.to_wire_bytes());
    }
    let lane_count = match plan.mode {
        PaymentFoldMode::SharedLane => 1,
        PaymentFoldMode::HeterogeneousLanes => instances.len(),
        #[cfg(test)]
        PaymentFoldMode::SequentialMixed => instances.len(),
    };
    let mut buf = [0u8; NTT71_LEN * 8];
    for (idx, inst) in instances.iter().take(lane_count).enumerate() {
        tr.absorb(b"mpfold/lane-idx", &label_pair(idx, inst.lane.len()));
        for e in &inst.lane {
            for (i, fp) in e.0.iter().enumerate() {
                buf[i * 8..(i + 1) * 8].copy_from_slice(&fp.value().to_le_bytes());
            }
            tr.absorb(b"mpfold/lane", &buf);
        }
    }
}

fn validate_payment_instances(
    plan: &MicroPaymentPlan,
    instances: &[MicroPaymentInstance],
) -> Result<(), MicroPaymentVerifyError> {
    if instances.len() != plan.num_payments {
        return Err(MicroPaymentVerifyError::Shape);
    }
    for inst in instances {
        if inst.commit.len() != plan.commit_rank || inst.lane.len() != plan.witness_len {
            return Err(MicroPaymentVerifyError::Shape);
        }
    }
    if plan.mode == PaymentFoldMode::SharedLane {
        let base = &instances[0].lane;
        for inst in &instances[1..] {
            if inst.lane != *base {
                return Err(MicroPaymentVerifyError::Shape);
            }
        }
    }
    Ok(())
}

fn sample_fold_challenges(tr: &mut Transcript, k: usize, tier: SecurityTier) -> Vec<Ring71Ntt> {
    let mut cs = Vec::with_capacity(k);
    cs.push(Ring71Coeff::one().to_ntt());
    for a in 1..k {
        cs.push(sample_chal71_for_tier(tr, b"mpfold/chal", &label_pair(a, k), tier).to_ntt());
    }
    cs
}

// The caller has bound every instance and completed the shared JL checks.
// At step i, <L+c*l_i,W+c*w_i> = Y+c*h_i+c²*y_i. Only the fresh witness
// is scaled, so the original additive norm budget still applies. The caller
// computes T_0 + sum c_i*T_i using fold_commits once the coins are known.
// The mode byte isolates the transcript even at K=2 (identical wire shape).
#[cfg(test)]
fn sequential_mixed(
    tr: &mut Transcript,
    tier: SecurityTier,
    instances: &[MicroPaymentInstance],
    jl: &[Ring71Ntt],
    corrected: &[Ring71Coeff],
    mut mixed: impl FnMut(usize, &[Ring71Ntt], &[Ring71Ntt], &Ring71Ntt) -> Ring71Coeff,
) -> (Vec<Ring71Ntt>, Ring71Coeff, Vec<Ring71Ntt>) {
    let lane = |i: usize| instances[i].lane.iter().zip(jl).map(|(a, b)| a.add(b)).collect::<Vec<_>>();
    let mut l = lane(0);
    let mut y = corrected[0];
    let mut cs = vec![Ring71Coeff::one().to_ntt()];
    for i in 1..instances.len() {
        let fresh = lane(i);
        let h = mixed(i, &l, &fresh, &cs[i - 1]);
        let label = label_pair(i, instances.len());
        tr.absorb(b"mpfold/seq/step", &label);
        tr.absorb(b"mpfold/seq/mixed", &h.to_wire_bytes());
        let c = sample_chal71_for_tier(tr, b"mpfold/seq/chal", &label, tier);
        let cn = c.to_ntt();
        for (a, b) in l.iter_mut().zip(&fresh) {
            *a = a.add(&cn.mul(b).reduce().to_ntt());
        }
        y = y.add(&c.mul(&h.add(&c.mul(&corrected[i]))));
        cs.push(cn);
    }
    (l, y, cs)
}

fn fold_witnesses_ntt(ws_ntt: &[Vec<Ring71Ntt>], cs: &[Ring71Ntt]) -> Vec<Ring71Coeff> {
    let n = ws_ntt[0].len();
    let k = cs.len();
    (0..n)
        .map(|j| {
            let mut acc = [0u128; NTT71_LEN];
            for a in 1..k {
                let ca = &cs[a];
                let wa = &ws_ntt[a][j];
                for s in 0..NTT71_LEN {
                    acc[s] += ca.0[s].value() as u128 * wa.0[s].value() as u128;
                }
            }
            let mut sum_acc = Ring71Acc(acc.map(Fp::from_u128));
            sum_acc.add_assign(&Ring71Acc(ws_ntt[0][j].0));
            sum_acc.reduce()
        })
        .collect()
}

fn fold_commits(instances: &[MicroPaymentInstance], cs: &[Ring71Ntt], rank: usize) -> Ring71Commit {
    let k = cs.len();
    (0..rank)
        .map(|r| {
            let mut acc = Ring71Acc(instances[0].commit[r].to_ntt().0);
            for a in 1..k {
                acc.add_assign(&cs[a].mul(&instances[a].commit[r].to_ntt()));
            }
            acc.reduce()
        })
        .collect()
}

fn batch_folded_relation(
    a_mat: &[Vec<Ring71Ntt>],
    l_fold: &[Ring71Ntt],
    y_fold: &Ring71Coeff,
    t_fold: &Ring71Commit,
    alpha: &Ring71Ntt,
) -> (Vec<Ring71Ntt>, Ring71Coeff) {
    let rank = a_mat.len();
    let n = l_fold.len();
    let mut cur = *alpha;
    let mut weights = Vec::with_capacity(rank);
    let mut rhs_acc = Ring71Acc(y_fold.to_ntt().0);
    for r in 0..rank {
        weights.push(cur);
        rhs_acc.add_assign(&cur.mul(&t_fold[r].to_ntt()));
        cur = cur.mul(alpha).reduce().to_ntt();
    }
    let rhs_out = rhs_acc.reduce();
    let lane_out = (0..n)
        .map(|j| {
            let mut acc = [0u128; NTT71_LEN];
            for r in 0..rank {
                let ar = &a_mat[r][j];
                let wr = &weights[r];
                for s in 0..NTT71_LEN {
                    acc[s] += ar.0[s].value() as u128 * wr.0[s].value() as u128;
                }
            }
            let mut out = Ring71Acc(acc.map(Fp::from_u128));
            out.add_assign(&Ring71Acc(l_fold[j].0));
            out.reduce().to_ntt()
        })
        .collect();
    (lane_out, rhs_out)
}

/// Homomorphic micro-payment folder & `Standard128` batch settlement prover/verifier.
pub struct MicroPaymentFolder;

impl MicroPaymentFolder {
    /// Fold `K in 2..=64` committed payment / capability instances with pre-fold JL `l_2` norm
    /// control into ONE succinct `OuterLab` settlement proof.
    pub fn settle(
        crs: &MicroPaymentCrs,
        plan: &MicroPaymentPlan,
        tr: &mut Transcript,
        instances: &[MicroPaymentInstance],
        witnesses: &[Vec<Ring71Coeff>],
    ) -> Result<MicroPaymentSettlementProof, MicroPaymentProveError> {
        if validate_payment_instances(plan, instances).is_err() || witnesses.len() != plan.num_payments {
            return Err(MicroPaymentProveError::Shape);
        }
        if witnesses.iter().any(|w| w.len() != plan.witness_len) {
            return Err(MicroPaymentProveError::Shape);
        }
        let k = plan.num_payments;
        let n = plan.witness_len;
        let coeffs = n * DEG71;

        absorb_payment_statement(tr, crs, plan, instances);

        // Stage 1: shared JL matrix `Pi`, integer projection checks `||p_i||_2^2 <= 256 * B_in^2`.
        let pi = JlMatrix::sample(tr, 0, coeffs);
        let mut projections = Vec::with_capacity(k);
        for (i, w) in witnesses.iter().enumerate() {
            let s: Vec<i64> = w.iter().flat_map(|e| e.centered()).collect();
            let p = pi.project(&s);
            if norm_sq_i128(&p) > plan.in_bound_sq.saturating_mul(256) {
                return Err(MicroPaymentProveError::InputJlBound { instance: i });
            }
            let p64: Vec<i64> = p
                .iter()
                .map(|&v| i64::try_from(v).map_err(|_| MicroPaymentProveError::InputJlBound { instance: i }))
                .collect::<Result<_, _>>()?;
            let packed = pack_wide(&p64).ok_or(MicroPaymentProveError::InputJlBound { instance: i })?;
            tr.absorb(b"mpfold/jl-proj-idx", &label_pair(i, packed.len()));
            tr.absorb(b"mpfold/jl-proj", &packed);
            projections.push(packed);
        }

        let betas: Vec<Vec<Fp>> = (0..JL_COPIES)
            .map(|_| (0..JL_ROWS).map(|_| tr.challenge_fp()).collect())
            .collect();
        let ws_vec = pi.combine_all(&betas);
        let jl_lanes: [Vec<Ring71Ntt>; JL_COPIES] = core::array::from_fn(|t| lane_of_functional71(&ws_vec[t]));
        let ws_ntt: Vec<Vec<Ring71Ntt>> = witnesses
            .iter()
            .map(|w| w.iter().map(Ring71Coeff::to_ntt).collect())
            .collect();

        let mut jl_msgs = Vec::with_capacity(k);
        for (i, projection) in projections.into_iter().enumerate() {
            let trace_elems: [Ring71Coeff; JL_COPIES] = core::array::from_fn(|t| dot71(&jl_lanes[t], &ws_ntt[i]));
            for (t, v) in trace_elems.iter().enumerate() {
                tr.absorb(b"mpfold/jl-tr-idx", &label_pair(i, t));
                tr.absorb(b"mpfold/jl-tr", &v.to_wire_bytes());
            }
            jl_msgs.push(OuterJlMsg { projection, trace_elems });
        }

        let gammas: [[Fp; 3]; JL_COPIES] =
            core::array::from_fn(|t| sample_deg2_71(tr, b"mpfold/jl-gamma", &label_pair(t, k)));
        let ws_arr: [Vec<Fp>; JL_COPIES] = ws_vec.try_into().unwrap();
        let jl_comb_lane = combine_jl_dual_lane(&ws_arr, &gammas, n);

        let y_aug: Vec<Ring71Coeff> = (0..k)
            .map(|i| {
                let mut y = instances[i].rhs;
                for t in 0..JL_COPIES {
                    y = y.add(&mul_deg2_71(&jl_msgs[i].trace_elems[t], &gammas[t]));
                }
                y
            })
            .collect();

        let (cross_terms, l_fold, y_fold, cs) = match plan.mode {
            #[cfg(test)]
            PaymentFoldMode::SequentialMixed => {
                let mut terms = Vec::with_capacity(k - 1);
                let mut w = vec![Ring71Ntt::ZERO; n];
                let (lane, rhs, coins) = sequential_mixed(tr, plan.tier, instances, &jl_comb_lane, &y_aug,
                    |i, l, fresh, prev| {
                        // Include the previous witness once its coin is fixed (c_0 = 1).
                        for (a, b) in w.iter_mut().zip(&ws_ntt[i - 1]) {
                            *a = a.add(&prev.mul(b).reduce().to_ntt());
                        }
                        let h = dot71(l, &ws_ntt[i]).add(&dot71(fresh, &w));
                        terms.push(h);
                        h
                    });
                (terms, lane, rhs, coins)
            }
            PaymentFoldMode::SharedLane => {
                let l_aug: Vec<Ring71Ntt> = (0..n).map(|j| instances[0].lane[j].add(&jl_comb_lane[j])).collect();
                let cs = sample_fold_challenges(tr, k, plan.tier);
                let mut y_acc = Ring71Acc(y_aug[0].to_ntt().0);
                for a in 1..k {
                    y_acc.add_assign(&cs[a].mul(&y_aug[a].to_ntt()));
                }
                (Vec::new(), l_aug, y_acc.reduce(), cs)
            }
            PaymentFoldMode::HeterogeneousLanes => {
                let l_aug: Vec<Vec<Ring71Ntt>> = (0..k)
                    .map(|i| (0..n).map(|j| instances[i].lane[j].add(&jl_comb_lane[j])).collect())
                    .collect();
                let mut cross = Vec::with_capacity(k * (k - 1) / 2);
                for a in 0..k {
                    for b in (a + 1)..k {
                        let mut acc = dot71_acc(&l_aug[a], &ws_ntt[b]);
                        acc.add_assign(&dot71_acc(&l_aug[b], &ws_ntt[a]));
                        let hab = acc.reduce();
                        tr.absorb(b"mpfold/cross-idx", &label_pair(a, b));
                        tr.absorb(b"mpfold/cross", &hab.to_wire_bytes());
                        cross.push(hab);
                    }
                }
                let cs = sample_fold_challenges(tr, k, plan.tier);
                let l_fold: Vec<Ring71Ntt> = (0..n)
                    .map(|j| {
                        let mut acc = [0u128; NTT71_LEN];
                        for a in 1..k {
                            let ca = &cs[a];
                            let la = &l_aug[a][j];
                            for s in 0..NTT71_LEN {
                                acc[s] += ca.0[s].value() as u128 * la.0[s].value() as u128;
                            }
                        }
                        let mut sum_acc = Ring71Acc(acc.map(Fp::from_u128));
                        sum_acc.add_assign(&Ring71Acc(l_aug[0][j].0));
                        sum_acc.reduce().to_ntt()
                    })
                    .collect();
                let mut y_acc = Ring71Acc(y_aug[0].to_ntt().0);
                for a in 1..k {
                    let ca2 = cs[a].mul(&cs[a]).reduce().to_ntt();
                    y_acc.add_assign(&ca2.mul(&y_aug[a].to_ntt()));
                }
                let mut idx = 0usize;
                for a in 0..k {
                    for b in (a + 1)..k {
                        let cab = if a == 0 { cs[b] } else { cs[a].mul(&cs[b]).reduce().to_ntt() };
                        y_acc.add_assign(&cab.mul(&cross[idx].to_ntt()));
                        idx += 1;
                    }
                }
                (cross, l_fold, y_acc.reduce(), cs)
            }
        };

        let w_fold = fold_witnesses_ntt(&ws_ntt, &cs);
        let w_fold_sq = payment_witness_l2_sq(&w_fold);
        if w_fold_sq > plan.fold_bound_sq {
            return Err(MicroPaymentProveError::FoldedNormBound { norm_sq: w_fold_sq, bound_sq: plan.fold_bound_sq });
        }
        let t_fold = fold_commits(instances, &cs, plan.commit_rank);

        let alpha = sample_uniform71(tr, b"mpfold/alpha").to_ntt();
        let (lane_out, rhs_out) = batch_folded_relation(&crs.a_mat, &l_fold, &y_fold, &t_fold, &alpha);
        let outer_proof = prove_outer_lab(&crs.outer_crs, &plan.outer_plan, tr, w_fold, lane_out, rhs_out, None)
            .map_err(MicroPaymentProveError::OuterLab)?;

        Ok(MicroPaymentSettlementProof { jl_msgs, cross_terms, outer_proof })
    }

    /// Verify a [`MicroPaymentSettlementProof`] for `K` payment instances.
    pub fn verify_settlement(
        crs: &MicroPaymentCrs,
        plan: &MicroPaymentPlan,
        tr: &mut Transcript,
        instances: &[MicroPaymentInstance],
        proof: &MicroPaymentSettlementProof,
    ) -> Result<(), MicroPaymentVerifyError> {
        validate_payment_instances(plan, instances)?;
        if crs.a_mat.len() != plan.commit_rank
            || crs.a_mat.iter().any(|r| r.len() != plan.witness_len)
            || proof.jl_msgs.len() != plan.num_payments
            || proof.cross_terms.len() != plan.mode.cross_term_count(plan.num_payments)
        {
            return Err(MicroPaymentVerifyError::Shape);
        }
        let k = plan.num_payments;
        let n = plan.witness_len;
        let coeffs = n.checked_mul(DEG71).ok_or(MicroPaymentVerifyError::Shape)?;

        absorb_payment_statement(tr, crs, plan, instances);

        let pi = JlMatrix::sample(tr, 0, coeffs);
        let mut unpacked_ps = Vec::with_capacity(k);
        for (i, jm) in proof.jl_msgs.iter().enumerate() {
            let p = unpack_wide(&jm.projection, JL_ROWS).ok_or(MicroPaymentVerifyError::Shape)?;
            let p128: Vec<i128> = p.iter().map(|&v| v as i128).collect();
            if norm_sq_i128(&p128) > plan.in_bound_sq.saturating_mul(256) {
                return Err(MicroPaymentVerifyError::JlProjectionBound { instance: i });
            }
            tr.absorb(b"mpfold/jl-proj-idx", &label_pair(i, jm.projection.len()));
            tr.absorb(b"mpfold/jl-proj", &jm.projection);
            unpacked_ps.push(p);
        }

        let betas: Vec<Vec<Fp>> = (0..JL_COPIES)
            .map(|_| (0..JL_ROWS).map(|_| tr.challenge_fp()).collect())
            .collect();

        for (i, (jm, p)) in proof.jl_msgs.iter().zip(&unpacked_ps).enumerate() {
            for t in 0..JL_COPIES {
                let want = p.iter().zip(&betas[t]).fold(Fp::ZERO, |acc, (&pv, &b)| {
                    acc + b * crate::ring71::fp_from_signed(pv)
                });
                if jm.trace_elems[t].trace() != want {
                    return Err(MicroPaymentVerifyError::JlTraceMismatch { instance: i, copy: t });
                }
                tr.absorb(b"mpfold/jl-tr-idx", &label_pair(i, t));
                tr.absorb(b"mpfold/jl-tr", &jm.trace_elems[t].to_wire_bytes());
            }
        }

        let gammas: [[Fp; 3]; JL_COPIES] =
            core::array::from_fn(|t| sample_deg2_71(tr, b"mpfold/jl-gamma", &label_pair(t, k)));
        let ws_vec = pi.combine_all(&betas);
        let ws_arr: [Vec<Fp>; JL_COPIES] = ws_vec.try_into().unwrap();
        let jl_comb_lane = combine_jl_dual_lane(&ws_arr, &gammas, n);

        let y_aug: Vec<Ring71Coeff> = (0..k)
            .map(|i| {
                let mut y = instances[i].rhs;
                for t in 0..JL_COPIES {
                    y = y.add(&mul_deg2_71(&proof.jl_msgs[i].trace_elems[t], &gammas[t]));
                }
                y
            })
            .collect();

        let (l_fold, y_fold, cs) = match plan.mode {
            #[cfg(test)]
            PaymentFoldMode::SequentialMixed => sequential_mixed(
                tr, plan.tier, instances, &jl_comb_lane, &y_aug, |i, _, _, _| proof.cross_terms[i - 1],
            ),
            PaymentFoldMode::SharedLane => {
                let l_aug: Vec<Ring71Ntt> = (0..n).map(|j| instances[0].lane[j].add(&jl_comb_lane[j])).collect();
                let cs = sample_fold_challenges(tr, k, plan.tier);
                let mut y_acc = Ring71Acc(y_aug[0].to_ntt().0);
                for a in 1..k {
                    y_acc.add_assign(&cs[a].mul(&y_aug[a].to_ntt()));
                }
                (l_aug, y_acc.reduce(), cs)
            }
            PaymentFoldMode::HeterogeneousLanes => {
                let mut idx = 0usize;
                for a in 0..k {
                    for b in (a + 1)..k {
                        tr.absorb(b"mpfold/cross-idx", &label_pair(a, b));
                        tr.absorb(b"mpfold/cross", &proof.cross_terms[idx].to_wire_bytes());
                        idx += 1;
                    }
                }
                let cs = sample_fold_challenges(tr, k, plan.tier);
                let l_aug: Vec<Vec<Ring71Ntt>> = (0..k)
                    .map(|i| (0..n).map(|j| instances[i].lane[j].add(&jl_comb_lane[j])).collect())
                    .collect();
                let l_fold: Vec<Ring71Ntt> = (0..n)
                    .map(|j| {
                        let mut acc = [0u128; NTT71_LEN];
                        for a in 1..k {
                            let ca = &cs[a];
                            let la = &l_aug[a][j];
                            for s in 0..NTT71_LEN {
                                acc[s] += ca.0[s].value() as u128 * la.0[s].value() as u128;
                            }
                        }
                        let mut sum_acc = Ring71Acc(acc.map(Fp::from_u128));
                        sum_acc.add_assign(&Ring71Acc(l_aug[0][j].0));
                        sum_acc.reduce().to_ntt()
                    })
                    .collect();
                let mut y_acc = Ring71Acc(y_aug[0].to_ntt().0);
                for a in 1..k {
                    let ca2 = cs[a].mul(&cs[a]).reduce().to_ntt();
                    y_acc.add_assign(&ca2.mul(&y_aug[a].to_ntt()));
                }
                let mut c_idx = 0usize;
                for a in 0..k {
                    for b in (a + 1)..k {
                        let cab = if a == 0 { cs[b] } else { cs[a].mul(&cs[b]).reduce().to_ntt() };
                        y_acc.add_assign(&cab.mul(&proof.cross_terms[c_idx].to_ntt()));
                        c_idx += 1;
                    }
                }
                (l_fold, y_acc.reduce(), cs)
            }
        };

        let t_fold = fold_commits(instances, &cs, plan.commit_rank);
        let alpha = sample_uniform71(tr, b"mpfold/alpha").to_ntt();
        let (lane_out, rhs_out) = batch_folded_relation(&crs.a_mat, &l_fold, &y_fold, &t_fold, &alpha);
        verify_outer_lab(&crs.outer_crs, &plan.outer_plan, tr, lane_out, rhs_out, &proof.outer_proof, None)
            .map_err(MicroPaymentVerifyError::OuterLab)
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::pikkufold::SoftwareSha256;
    use crate::radix8_ajtai::Q49;
    use dsig_field::rng::SplitMix64;
    use std::time::Instant;

    #[test]
    fn ntt_commit_requires_exact_width_on_both_dispatch_paths() {
        let plan = MicroPaymentPlan::build_standard_128(
            2, 16, PaymentFoldMode::SequentialMixed, (16 * DEG71 * 16) as u128,
        ).unwrap();
        let mut crs = MicroPaymentCrs::setup(&plan, [3; 32]);
        for width in [8, 513] {
            crs.a_mat = vec![vec![Ring71Ntt::ZERO; width]; 2];
            let w = vec![Ring71Ntt::ZERO; width + 1];
            assert_eq!(crs.commit_ntt(&w[..width]), vec![Ring71Coeff::ZERO; 2]);
            for bad in [width - 1, width + 1] {
                assert!(std::panic::catch_unwind(|| crs.commit_ntt(&w[..bad])).is_err());
            }
        }
    }

    fn short_witness(rng: &mut SplitMix64, len: usize) -> Vec<Ring71Coeff> {
        (0..len)
            .map(|_| {
                Ring71Coeff(core::array::from_fn(|_| {
                    let v = (rng.next_u64() % 9) as i64 - 4; // balanced digits in [-4, 4]
                    crate::ring71::fp_from_signed(v)
                }))
            })
            .collect()
    }

    fn random_lane(rng: &mut SplitMix64, len: usize) -> Vec<Ring71Ntt> {
        (0..len)
            .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt())
            .collect()
    }

    // Same random-lane control as dsig-compress/examples/lattice_cross.rs.
    // Counts MPF1 bodies only. Standard128 sizes the inputs to this experiment,
    // without establishing the adaptive protocol's security or any hiding.
    #[test]
    fn sequential_mixed_against_pairwise() {
        for k in [2, 16, 64] {
            let n = 16;
            let plan = |mode| MicroPaymentPlan::build_standard_128(k, n, mode, (n * DEG71 * 16) as u128).unwrap();
            let pair = plan(PaymentFoldMode::HeterogeneousLanes);
            let seq = plan(PaymentFoldMode::SequentialMixed);
            assert_eq!(pair.fold_bound_sq, seq.fold_bound_sq);
            assert_eq!(pair.outer_plan, seq.outer_plan);
            let crs = MicroPaymentCrs::setup(&seq, [0x42; 32]);
            let mut rng = SplitMix64::new(0x5011_CAFE);
            // Match the two unused affine basis vectors in the random control.
            let _basis = [random_lane(&mut rng, n), random_lane(&mut rng, n)];
            let lanes: Vec<_> = (0..k).map(|_| random_lane(&mut rng, n)).collect();
            let witnesses: Vec<_> = (0..k).map(|_| short_witness(&mut rng, n)).collect();
            let inst: Vec<_> = lanes.into_iter().zip(&witnesses).map(|(lane, w)| {
                let (commit, wn) = crs.commit_with_ntt(w);
                MicroPaymentInstance { commit, rhs: dot71(&lane, &wn), lane }
            }).collect();
            let transcript = || Transcript::new(b"lattice-cross-test");
            let run = |p: &MicroPaymentPlan| {
                let mut t = transcript();
                let start = Instant::now();
                let proof = MicroPaymentFolder::settle(&crs, p, &mut t, &inst, &witnesses).unwrap();
                let prove = start.elapsed();
                let wire = proof.to_bytes();
                assert_eq!(wire.len(), proof.wire_bytes());
                let start = Instant::now();
                let decoded = MicroPaymentSettlementProof::from_bytes(p, &wire).unwrap();
                let mut v = transcript();
                MicroPaymentFolder::verify_settlement(&crs, p, &mut v, &inst, &decoded).unwrap();
                eprintln!("K={k} {:?} prove={prove:?} decode+verify={:?}", p.mode, start.elapsed());
                assert_eq!(decoded, proof);
                assert!(MicroPaymentSettlementProof::from_bytes(p, &wire[..wire.len() - 1]).is_none());
                assert_eq!(t.challenge_bytes32(), v.challenge_bytes32());
                decoded
            };
            let control = run(&pair);
            let proof = run(&seq);
            let cross = proof.cross_terms.len() * RING71_WIRE_BYTES;
            assert_eq!(proof.cross_terms.len(), k - 1);
            eprintln!("K={k} pair={} B sequential={} B (magic=4 JL={} mixed={cross} outer={})",
                control.wire_bytes(), proof.wire_bytes(), proof.fold_overhead_bytes() - cross - 4,
                proof.outer_proof.wire_bytes());
            let reject = |p: &MicroPaymentPlan, inputs: &[MicroPaymentInstance], body: &MicroPaymentSettlementProof| {
                assert!(MicroPaymentFolder::verify_settlement(&crs, p, &mut transcript(), inputs, body).is_err());
            };
            reject(&pair, &inst, &proof);
            reject(&seq, &inst, &control);
            for i in [0, k - 2] {
                let mut bad = proof.clone();
                bad.cross_terms[i].0[0] += Fp::ONE;
                reject(&seq, &inst, &bad);
            }
            let mut bad = proof.clone();
            bad.jl_msgs[0].trace_elems[0].0[0] += Fp::ONE;
            reject(&seq, &inst, &bad);
            let mut wrong = inst.clone();
            wrong[k - 1].rhs.0[0] += Fp::ONE;
            reject(&seq, &wrong, &proof);
            let mut reordered = inst.clone();
            reordered.swap(0, k - 1);
            reject(&seq, &reordered, &proof);
        }
    }

    #[test]
    fn micro_payment_folder_standard128_k2_to_k64_streaming_and_tampers() {
        let mut rng = SplitMix64::new(0x5011_CAFE);
        let witness_len = 16usize; // 1,120 Fp61 limbs per payment / capability instance
        let in_bound_sq = (witness_len * DEG71 * 16) as u128; // exact bound for [-4, 4] digits

        for (k, mode) in [
            (2usize, PaymentFoldMode::SharedLane),
            (8usize, PaymentFoldMode::HeterogeneousLanes),
            (16usize, PaymentFoldMode::SharedLane),
            (64usize, PaymentFoldMode::SharedLane),
        ] {
            let plan = MicroPaymentPlan::build_standard_128(k, witness_len, mode, in_bound_sq)
                .unwrap_or_else(|| panic!("Standard128 plan k={k} mode={mode:?}"));
            let crs = MicroPaymentCrs::setup(&plan, [0x42; 32]);
            let shared_lane = random_lane(&mut rng, witness_len);

            let mut witnesses = Vec::with_capacity(k);
            let mut instances = Vec::with_capacity(k);
            let mut ws_ntt = Vec::with_capacity(k);
            let t_commit = Instant::now();
            for _ in 0..k {
                let w = short_witness(&mut rng, witness_len);
                let (commit, w_ntt) = crs.commit_with_ntt(&w);
                let lane = match mode {
                    PaymentFoldMode::SharedLane => shared_lane.clone(),
                    PaymentFoldMode::HeterogeneousLanes => random_lane(&mut rng, witness_len),
                    PaymentFoldMode::SequentialMixed => unreachable!(),
                };
                let rhs = dot71(&lane, &w_ntt);
                witnesses.push(w);
                ws_ntt.push(w_ntt);
                instances.push(MicroPaymentInstance { commit, lane, rhs });
            }
            let dt_commit = t_commit.elapsed();

            // Benchmark pure zero-hash streaming Ring71 fold steps (0 Keccak hashes in fold loop!).
            if mode == PaymentFoldMode::SharedLane {
                let mut tr_c = Transcript::new(b"stream-chals");
                let chals: Vec<Ring71Ntt> = (1..k)
                    .map(|i| sample_chal71_for_tier(&mut tr_c, b"s", &(i as u64).to_le_bytes(), plan.tier).to_ntt())
                    .collect();
                let t_fold = Instant::now();
                let mut acc = StreamingRing71Accumulator::init(
                    plan.tier,
                    &instances[0],
                    ws_ntt[0].clone(),
                    ceil_sqrt(in_bound_sq),
                );
                for i in 1..k {
                    acc.fold_step_zero_hash(
                        &instances[i].commit,
                        &instances[i].rhs,
                        &ws_ntt[i],
                        &chals[i - 1],
                        ceil_sqrt(in_bound_sq),
                    );
                }
                let dt_fold = t_fold.elapsed();
                let (cm_acc, rhs_acc, w_acc) = acc.materialize();
                assert_eq!(crs.commit(&w_acc), cm_acc, "zero-hash homomorphic commitment match");
                let w_acc_ntt: Vec<Ring71Ntt> = w_acc.iter().map(Ring71Coeff::to_ntt).collect();
                assert_eq!(dot71(&shared_lane, &w_acc_ntt), rhs_acc, "homomorphic rhs match");
                assert_eq!(acc.count, k);
                eprintln!(
                    "[bench] StreamingRing71Accumulator Standard128 K={k:2} (rank={} n={}) | commit/pay={:.3}ms zero-hash-fold/pay={:.3}ms",
                    plan.commit_rank,
                    witness_len,
                    dt_commit.as_secs_f64() * 1e3 / k as f64,
                    dt_fold.as_secs_f64() * 1e3 / (k - 1) as f64,
                );
            }

            // Full Standard128 settlement proof + wire roundtrip + batch verification!
            let mut tr_p = Transcript::new(b"micro-pay-settle");
            let t_settle = Instant::now();
            let proof = MicroPaymentFolder::settle(&crs, &plan, &mut tr_p, &instances, &witnesses)
                .expect("honest settlement");
            let dt_settle = t_settle.elapsed();

            let wire = proof.to_bytes();
            assert_eq!(wire.len(), proof.wire_bytes());
            assert_eq!(MicroPaymentSettlementProof::from_bytes(&plan, &wire).as_ref(), Some(&proof));
            assert_eq!(MicroPaymentSettlementProof::from_bytes(&plan, &wire[..wire.len() - 1]), None);

            let mut tr_v = Transcript::new(b"micro-pay-settle");
            let t_ver = Instant::now();
            MicroPaymentFolder::verify_settlement(&crs, &plan, &mut tr_v, &instances, &proof)
                .expect("honest verify");
            let dt_ver = t_ver.elapsed();

            eprintln!(
                "[bench] MicroPaymentFolder Standard128 K={k:2} {mode:?} | settle={:.2}ms ({:.3}ms/pay) verify={:.2}ms ({:.3}ms/pay) size={} B ({:.2} KiB, outer={} B)",
                dt_settle.as_secs_f64() * 1e3,
                dt_settle.as_secs_f64() * 1e3 / k as f64,
                dt_ver.as_secs_f64() * 1e3,
                dt_ver.as_secs_f64() * 1e3 / k as f64,
                wire.len(),
                wire.len() as f64 / 1024.0,
                proof.outer_proof.wire_bytes(),
            );

            // Tamper resistance on first batch.
            if k == 8 {
                let mut bad_inst = instances.clone();
                bad_inst[3].rhs.0[0] += Fp::ONE;
                assert!(MicroPaymentFolder::verify_settlement(&crs, &plan, &mut Transcript::new(b"micro-pay-settle"), &bad_inst, &proof).is_err());

                let mut bad_tr = proof.clone();
                bad_tr.jl_msgs[2].trace_elems[0].0[0] += Fp::ONE;
                assert_eq!(
                    MicroPaymentFolder::verify_settlement(&crs, &plan, &mut Transcript::new(b"micro-pay-settle"), &instances, &bad_tr),
                    Err(MicroPaymentVerifyError::JlTraceMismatch { instance: 2, copy: 0 })
                );

                let mut bad_cross = proof.clone();
                bad_cross.cross_terms[0].0[0] += Fp::ONE;
                assert!(MicroPaymentFolder::verify_settlement(&crs, &plan, &mut Transcript::new(b"micro-pay-settle"), &instances, &bad_cross).is_err());
            }
        }
    }

    #[test]
    fn pikku_micro_accumulator_rq49_64_zero_hash_folds() {
        let mut rng = SplitMix64::new(0x4949_A110);
        let kappa = 6usize; // Standard128 PikkuFold Ajtai rank over R_{q_49}
        let rand_ring = |rng: &mut SplitMix64| -> [u64; DEG256] {
            core::array::from_fn(|_| rng.next_u64() % Q49)
        };
        let cm0: Vec<[u64; DEG256]> = (0..kappa).map(|_| rand_ring(&mut rng)).collect();
        let u0 = rand_ring(&mut rng);
        let payments: Vec<(Vec<[u64; DEG256]>, [u64; DEG256], Chal256)> = (1..64usize)
            .map(|i| {
                let cm: Vec<[u64; DEG256]> = (0..kappa).map(|_| rand_ring(&mut rng)).collect();
                let u = rand_ring(&mut rng);
                let mut seed = [0u8; 32];
                seed[..8].copy_from_slice(&(i as u64).to_le_bytes());
                let (_, chal) = Chal256::sample_rejected_op18::<SoftwareSha256>(&seed).expect("op18 chal");
                assert!(chal.check_op_norm_le_18_q16());
                (cm, u, chal)
            })
            .collect();

        let t0 = Instant::now();
        let mut acc = PikkuMicroAccumulator::init(cm0, u0, 100);
        for (cm, u, chal) in &payments {
            acc.fold_step_zero_hash(cm, u, chal, 100);
        }
        let dt = t0.elapsed();
        assert_eq!(acc.count, 64);
        assert_eq!(acc.norm_bound, 100 + 63 * 18 * 100);
        eprintln!(
            "[bench] PikkuMicroAccumulator R_q49 Standard128 kappa=6 K=64 | total={:.3}ms ({:.4}ms/pay, 0 hashes/step)",
            dt.as_secs_f64() * 1e3,
            dt.as_secs_f64() * 1e3 / 63.0,
        );
    }
}

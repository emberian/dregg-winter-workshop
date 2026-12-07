//! Experimental multi-instance `Ring71` folding with short `C_{28, 9}` challenges and Johnson–Lindenstrauss
//! `l_2`-norm control before calling [`crate::outer_lab`].
//!
//! Combines two recent lattice-folding techniques natively over the field ring
//! `Ring71 = Z_{p61}[X] / Phi_71(X) = GF(p61^70)`:
//!
//! 1. **Cyclo-style asymmetric `c_0 = 1` folding (`ePrint 2026/359`)**:
//!    Folds `K` (`2 <= K <= 16`) committed linear instances `(t_i = A w_i, <l_i, w_i> = y_i)`
//!    using `c_0 = 1` and `c_1, ..., c_{K-1} <- C_{28, 9}` (`||c||_1 = 46`, `||c||_2^2 = 64`,
//!    `Phi_71` power-basis operator-norm ceiling `CHAL71_OP2_CEIL = 113 >= 46 + 8*sqrt(70)`,
//!    `|C_{28, 9}| = 2^130.33`). Because `c_0 = 1` leaves instance `0` unscaled, sequential
//!    accumulation grows the accumulator norm strictly **additively** (`+ 113 B_in` per step)
//!    rather than multiplicatively (`113^T`).
//! 2. **Pre-fold JL `l_2`-norm checks (`ePrint 2026/721` + `[BS23]` Lemma 2.2)**:
//!    Before folding, each input witness `w_i` is projected with a shared `256 x (70 n)` ternary
//!    JL matrix `Pi` (`p_i = Pi cf(w_i)`), checked directly over the integers (`||p_i||_2^2 <= 256 B_i^2`),
//!    and bound to `w_i` via `JL_COPIES = 3` trace identities `Tr(v_{i,t}) = <beta_t, p_i>` folded
//!    into `l_i` with degree-2 `gamma_t in S_3` (`|S_3| = p61^3 > 2^182`). Given short openings for every input commitment and the folded opening, the residual
//!    norm is at most `B_ext + (1 + (K - 1) * 113) * U_in` (`Dsig.Crypto.Ring71Fold.multi_fold_residual_bound`). Extraction of those individual short openings remains open.
//! 3. **Exact field-ring folding into ONE `OuterLab` proof**:
//!    - [`FoldMode::SharedLane`]: `K` instances share `l`, folding linearly with **0** cross terms
//!      (Schwartz–Zippel error `<= 1 / |C_{28, 9}| = 2^-130.33`).
//!    - [`FoldMode::HeterogeneousLanes`]: each instance has its own `l_i`, sending only the
//!      `K(K - 1)/2` symmetric off-diagonal cross terms `h_{a,b} = <l'_a, w_b> + <l'_b, w_a>`
//!      (diagonal `<l'_a, w_a> = y'_a` is public; degree-2 multivariate Schwartz–Zippel error
//!      `<= 2 / |C_{28, 9}| = 2^-129.33` for every `K >= 2`).
//!    The folded commitment `A w_fold = t_fold` and linear claim `<l_fold, w_fold> = y_fold` are
//!    batched with one uniform `alpha in GF(p61^70)` (`< 2^-4200`) and handed to a single
//!    [`crate::outer_lab::prove_outer_lab`] / [`crate::outer_lab::verify_outer_lab`] invocation.

use alloc::vec::Vec;

#[cfg(feature = "std")]
use std::time::Instant;

use dsig_field::fp::{Fp, P};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;

use crate::outer_lab::{
    OuterJlMsg, OuterLabCrs, OuterLabPlan, OuterLabProof, Ring71Commit, prove_outer_lab,
    verify_outer_lab,
};
use crate::ring71::{
    CHAL71_L2_SQ, CHAL71_OP2_CEIL, CHAL71_STD128_L2_SQ, DEG71, NTT71_LEN, RING71_WIRE_BYTES,
    Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, add_mul_deg2_acc, dot71, dot71_acc,
    fp_from_signed, mul_deg2_71, sample_chal71_for_tier, sample_deg2_71, sample_uniform71,
    sis_rank_ring71_for_tier,
};
use crate::jl::{
    JL_COPIES, JL_ROWS, JlMatrix, ProveError, TailError, WIDE_MAX_BITS, ceil_sqrt, jl_proven_sq,
    norm_sq_i128, pack_wide, unpack_wide,
};

/// Minimum number of folded instances.
pub const MIN_FOLD_INSTANCES: usize = 2;
/// Maximum number of folded instances supported by [`FoldPlan`].
pub const MAX_FOLD_INSTANCES: usize = 16;

/// Linear-functional structure across the `K` folded instances.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldMode {
    /// All `K` instances share the same linear lane `l` (0 cross terms; degree-1 SZ bound `2^-130.33`).
    SharedLane,
    /// Each instance `i < K` has its own linear lane `l_i` (`K(K-1)/2` off-diagonal cross terms;
    /// degree-2 multivariate SZ bound `2^-129.33`).
    HeterogeneousLanes,
}

impl FoldMode {
    pub const fn tag(self) -> u8 {
        match self {
            Self::SharedLane => 0,
            Self::HeterogeneousLanes => 1,
        }
    }

    pub const fn cross_term_count(self, k: usize) -> usize {
        match self {
            Self::SharedLane => 0,
            Self::HeterogeneousLanes => k * k.saturating_sub(1) / 2,
        }
    }
}

/// Errors returned during multi-instance folding verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldError {
    Shape,
    /// Instance `i`'s JL projection failed `||p_i||_2^2 <= 256 * in_bound_sq`.
    JlProjectionBound { instance: usize },
    /// Instance `i`'s trace element `t` failed `Tr(v_{i,t}) == <beta_t, p_i>`.
    JlTraceMismatch { instance: usize, copy: usize },
    /// Underlying `OuterLab` verification rejected the folded instance.
    OuterLab(TailError),
}

/// Errors returned during honest multi-instance proving.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldProveError {
    Shape,
    /// Instance `i`'s witness exceeded its pre-fold JL projection bound.
    InputJlBound { instance: usize },
    /// Folded witness exceeded the plan's honest `fold_bound_sq`.
    FoldedNormBound { norm_sq: u128, bound_sq: u128 },
    /// Underlying `OuterLab` prover error.
    OuterLab(ProveError),
}

/// Exact integer `l_2^2` norm of a `Ring71` witness vector (sum of squares of centered coeffs).
pub fn witness_l2_sq(w: &[Ring71Coeff]) -> u128 {
    w.iter()
        .flat_map(|e| e.centered())
        .fold(0u128, |acc, v| acc.saturating_add((v as i128 * v as i128) as u128))
}

/// Honest `l_2^2` fold growth bound for `w_fold = w_0 + sum_{a=1}^{K-1} c_a w_a` with
/// `c_a` drawn from `tier`'s short challenge set (`C_{28, 9}` for `Everyday80`, `C_{30, 11}` for
/// `Standard128`). Keeps `Everyday80` identical and scales `Standard128` by `||c||_2^2`.
pub const fn fold_honest_bound_sq_for_tier(
    k: usize,
    witness_len: usize,
    in_bound_sq: u128,
    tier: SecurityTier,
) -> Option<u128> {
    if k < MIN_FOLD_INSTANCES || k > MAX_FOLD_INSTANCES {
        return None;
    }
    let base_extra: u128 = if witness_len < 64 { 384 } else { 256 };
    let per_extra: u128 = match tier {
        SecurityTier::Everyday80 => base_extra,
        SecurityTier::Standard128 => (base_extra * CHAL71_STD128_L2_SQ as u128).div_ceil(CHAL71_L2_SQ as u128),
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

/// Default (`Everyday80`) honest `l_2^2` fold growth bound.
pub const fn fold_honest_bound_sq(k: usize, witness_len: usize, in_bound_sq: u128) -> Option<u128> {
    fold_honest_bound_sq_for_tier(k, witness_len, in_bound_sq, SecurityTier::Everyday80)
}

/// Conditional Module-SIS squared lift norm `beta_fold^2` for folding `K` JL-controlled
/// instances in `Z[X] / Phi_71(X)` under `tier`'s challenge operator-norm ceiling.
pub fn multi_fold_sis_bound_sq_for_tier(
    k: usize,
    in_bound_sq: u128,
    fold_bound_sq: u128,
    tier: SecurityTier,
) -> Option<u128> {
    if k < MIN_FOLD_INSTANCES {
        return None;
    }
    let u_in = ceil_sqrt(jl_proven_sq(in_bound_sq)?);
    let b_ext = ceil_sqrt(jl_proven_sq(fold_bound_sq)?);
    let op2 = tier.chal71_op2_ceil() as u128;
    let weight = 1u128.checked_add(((k - 1) as u128).checked_mul(op2)?)?;
    let beta = b_ext.checked_add(weight.checked_mul(u_in)?)?;
    beta.checked_mul(beta)
}

/// Default (`Everyday80`, `CHAL71_OP2_CEIL = 113`) conditional Module-SIS squared lift norm.
pub fn multi_fold_sis_bound_sq(k: usize, in_bound_sq: u128, fold_bound_sq: u128) -> Option<u128> {
    multi_fold_sis_bound_sq_for_tier(k, in_bound_sq, fold_bound_sq, SecurityTier::Everyday80)
}

/// Cyclo-style sequential additive norm growth bound after `steps` folds of `w_acc <- w_acc + c w_in`
/// with `c in C_{28, 9}` (`CHAL71_OP2_CEIL = 113`): `b_acc0 + steps * 113 * b_in`.
/// Matches `Dsig.Crypto.Ring71Fold.cyclo_additive_norm_growth`.
pub const fn cyclo_sequential_bound(b_acc0: u128, b_in: u128, steps: usize) -> Option<u128> {
    let step_inc = match (CHAL71_OP2_CEIL as u128).checked_mul(b_in) {
        Some(v) => v,
        None => return None,
    };
    let total_inc = match (steps as u128).checked_mul(step_inc) {
        Some(v) => v,
        None => return None,
    };
    b_acc0.checked_add(total_inc)
}

/// Complete, kernel-matched plan for folding `K` `Ring71` instances into ONE `OuterLab` proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldPlan {
    pub tier: SecurityTier,
    pub num_instances: usize,
    pub witness_len: usize,
    pub mode: FoldMode,
    /// Honest squared `l_2` bound `B_in^2` enforced on every input instance via pre-fold JL.
    pub in_bound_sq: u128,
    /// Honest squared `l_2` bound `B_fold^2` passed into `OuterLab` for `w_fold`.
    pub fold_bound_sq: u128,
    /// Conditional Module-SIS squared lift norm `beta_fold^2` for commitment matrix `A`.
    pub beta_fold_sq: u128,
    /// Ajtai commitment rank `rank_A` meeting `tier`'s Core-SVP `delta_0` bound.
    pub commit_rank: usize,
    /// Single `OuterLabPlan` proving the folded witness `w_fold`.
    pub outer_plan: OuterLabPlan,
}

impl FoldPlan {
    /// Build an [`SecurityTier::Everyday80`] (`delta_0 <= 1.0045`) multi-instance folding plan.
    pub fn build(
        num_instances: usize,
        witness_len: usize,
        mode: FoldMode,
        in_bound_sq: u128,
    ) -> Option<Self> {
        Self::build_for_tier(num_instances, witness_len, mode, in_bound_sq, SecurityTier::Everyday80)
    }

    /// Build a multi-instance folding plan targeting `tier` (`Everyday80`: `delta_0 <= 1.0045` & `C_{28, 9}`;
    /// `Standard128`: `delta_0 <= 1.003409` & `C_{30, 11}`).
    pub fn build_for_tier(
        num_instances: usize,
        witness_len: usize,
        mode: FoldMode,
        in_bound_sq: u128,
        tier: SecurityTier,
    ) -> Option<Self> {
        const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
        if !(MIN_FOLD_INSTANCES..=MAX_FOLD_INSTANCES).contains(&num_instances) || witness_len == 0 {
            return None;
        }
        let b_in = in_bound_sq.max(1);
        let fold_bound_sq = fold_honest_bound_sq_for_tier(num_instances, witness_len, b_in, tier)?;
        let beta_fold_sq = multi_fold_sis_bound_sq_for_tier(num_instances, b_in, fold_bound_sq, tier)?;
        if beta_fold_sq >= MAX_BETA_SQ {
            return None;
        }
        let commit_rank = sis_rank_ring71_for_tier(beta_fold_sq, 1, tier);
        let outer_plan = OuterLabPlan::build_for_tier(witness_len, fold_bound_sq, tier)?;
        Some(Self {
            tier,
            num_instances,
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
        let mut out = Vec::with_capacity(73);
        out.extend_from_slice(&(self.num_instances as u32).to_le_bytes());
        out.extend_from_slice(&(self.witness_len as u32).to_le_bytes());
        out.push(self.mode.tag());
        out.extend_from_slice(&(self.commit_rank as u32).to_le_bytes());
        out.extend_from_slice(&self.in_bound_sq.to_le_bytes());
        out.extend_from_slice(&self.fold_bound_sq.to_le_bytes());
        out.extend_from_slice(&self.beta_fold_sq.to_le_bytes());
        out.extend_from_slice(&self.outer_plan.transcript_bytes());
        if self.tier != SecurityTier::Everyday80 {
            out.push(self.tier as u8);
        }
        out
    }
}

/// Shared CRS for multi-instance `Ring71` commitments (`A`) and the single `OuterLab` proof.
pub struct FoldCrs {
    /// Commitment matrix `A` (`commit_rank` rows x `witness_len` cols).
    pub a_mat: Vec<Vec<Ring71Ntt>>,
    /// CRS for the single `OuterLab` proof over the folded witness.
    pub outer_crs: OuterLabCrs,
}

fn sample_ring71_mat(rng: &mut XofRng, rows: usize, cols: usize) -> Vec<Vec<Ring71Ntt>> {
    let seeds: Vec<[u8; 32]> = (0..rows)
        .map(|_| {
            let mut s = [0u8; 32];
            rng.fill(&mut s);
            s
        })
        .collect();
    par::map_range(rows, 1, |r| {
        let mut rrng = XofRng::from_seed(seeds[r]);
        (0..cols)
            .map(|_| Ring71Coeff(core::array::from_fn(|_| rrng.fp())).to_ntt())
            .collect()
    })
}

fn commit_mat(mat: &[Vec<Ring71Ntt>], v_ntt: &[Ring71Ntt]) -> Ring71Commit {
    par::map_range(mat.len(), 1, |r| dot71(&mat[r][..v_ntt.len()], v_ntt))
}

impl FoldCrs {
    pub fn setup(plan: &FoldPlan, seed: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(seed);
        let a_mat = sample_ring71_mat(&mut rng, plan.commit_rank, plan.witness_len);
        let mut outer_seed = [0u8; 32];
        rng.fill(&mut outer_seed);
        let outer_crs = OuterLabCrs::setup(&plan.outer_plan, outer_seed);
        Self { a_mat, outer_crs }
    }

    /// Compute the Ajtai commitment `t = A w` in `Ring71`.
    pub fn commit(&self, witness: &[Ring71Coeff]) -> Ring71Commit {
        assert_eq!(witness.len(), self.a_mat[0].len());
        let w_ntt: Vec<Ring71Ntt> = par::map_range(witness.len(), 32, |i| witness[i].to_ntt());
        commit_mat(&self.a_mat, &w_ntt)
    }

    /// Absorb canonical length-prefixed encodings of `a_mat` and `outer_crs`.
    pub fn absorb_into(&self, tr: &mut Transcript) {
        let rows = self.a_mat.len();
        let cols = self.a_mat.first().map_or(0, Vec::len);
        let mut hdr = [0u8; 16];
        hdr[..8].copy_from_slice(&(rows as u64).to_le_bytes());
        hdr[8..].copy_from_slice(&(cols as u64).to_le_bytes());
        tr.absorb(b"fold71/crs/a-hdr", &hdr);
        let mut buf = [0u8; NTT71_LEN * 8];
        for row in &self.a_mat {
            tr.absorb(b"fold71/crs/a-row-len", &(row.len() as u64).to_le_bytes());
            for elem in row {
                for (i, fp) in elem.0.iter().enumerate() {
                    buf[i * 8..(i + 1) * 8].copy_from_slice(&fp.value().to_le_bytes());
                }
                tr.absorb(b"fold71/crs/a", &buf);
            }
        }
        self.outer_crs.absorb_into(tr);
    }
}

/// Public statement of one `Ring71` instance `(t_i = A w_i, <l_i, w_i> = y_i)`.
#[derive(Clone, Debug)]
pub struct FoldInstance {
    pub commit: Ring71Commit,
    pub lane: Vec<Ring71Ntt>,
    pub rhs: Ring71Coeff,
}

/// Intermediate folded `Ring71` instance output right before `OuterLab` (or for sequential Cyclo steps).
#[derive(Clone, Debug)]
pub struct FoldedState {
    pub commit: Ring71Commit,
    pub lane: Vec<Ring71Ntt>,
    pub rhs: Ring71Coeff,
    pub witness: Vec<Ring71Coeff>,
}

/// Proof of the `K -> 1` fold + JL `l_2`-norm control + single `OuterLab` proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldRing71Proof {
    /// Per-instance pre-fold JL `l_2`-norm certificates (`len == K`).
    pub jl_msgs: Vec<OuterJlMsg>,
    /// Symmetric off-diagonal cross terms `h_{a,b} = <l'_a, w_b> + <l'_b, w_a>` (`0` for `SharedLane`).
    pub cross_terms: Vec<Ring71Coeff>,
    /// Single `OuterLab` proof establishing the folded witness `w_fold`.
    pub outer_proof: OuterLabProof,
}

impl FoldRing71Proof {
    /// Bytes spent strictly on folding + pre-fold JL norm control (excluding `outer_proof`).
    pub fn fold_overhead_bytes(&self) -> usize {
        let jl_bytes: usize = self
            .jl_msgs
            .iter()
            .map(|j| j.projection.len() + JL_COPIES * RING71_WIRE_BYTES)
            .sum();
        jl_bytes + self.cross_terms.len() * RING71_WIRE_BYTES
    }

    /// Total wire bytes of the folded proof (`fold_overhead_bytes + outer_proof.wire_bytes()`).
    pub fn wire_bytes(&self) -> usize {
        self.fold_overhead_bytes() + self.outer_proof.wire_bytes()
    }

    /// Canonical wire serialization.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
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

    /// Canonical wire deserialization with strict length and format checks.
    pub fn from_bytes(plan: &FoldPlan, mut bytes: &[u8]) -> Option<Self> {
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = b.split_at_checked(n)?;
            *b = tail;
            Some(head)
        }
        fn take_ring(b: &mut &[u8]) -> Option<Ring71Coeff> {
            Ring71Coeff::from_wire_bytes(take(b, RING71_WIRE_BYTES)?.try_into().ok()?)
        }

        let mut jl_msgs = Vec::with_capacity(plan.num_instances);
        for _ in 0..plan.num_instances {
            let width = *bytes.first()? as usize;
            if !(2..=WIDE_MAX_BITS as usize).contains(&width) {
                return None;
            }
            let proj_len = 1 + (JL_ROWS * width).div_ceil(8);
            let projection = take(&mut bytes, proj_len)?.to_vec();
            let trace_elems = [
                take_ring(&mut bytes)?,
                take_ring(&mut bytes)?,
                take_ring(&mut bytes)?,
            ];
            jl_msgs.push(OuterJlMsg { projection, trace_elems });
        }
        let cross_len = plan.mode.cross_term_count(plan.num_instances);
        let mut cross_terms = Vec::with_capacity(cross_len);
        for _ in 0..cross_len {
            cross_terms.push(take_ring(&mut bytes)?);
        }
        let outer_proof = OuterLabProof::from_bytes(&plan.outer_plan, bytes)?;
        Some(Self { jl_msgs, cross_terms, outer_proof })
    }
}

fn label_pair(a: usize, b: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(a as u32).to_le_bytes());
    out[4..].copy_from_slice(&(b as u32).to_le_bytes());
    out
}

fn lane_of_functional71(w: &[Fp]) -> Vec<Ring71Ntt> {
    debug_assert_eq!(w.len() % DEG71, 0);
    let n = w.len() / DEG71;
    par::map_range(n, 32, |i| {
        let chunk: &[Fp; DEG71] = w[i * DEG71..(i + 1) * DEG71].try_into().unwrap();
        Ring71Coeff::coeff_dual(chunk).to_ntt()
    })
}

fn absorb_statement(tr: &mut Transcript, crs: &FoldCrs, plan: &FoldPlan, instances: &[FoldInstance]) {
    tr.absorb(b"fold71/plan", &plan.transcript_bytes());
    crs.absorb_into(tr);
    for (idx, inst) in instances.iter().enumerate() {
        tr.absorb(b"fold71/inst-idx", &label_pair(idx, inst.commit.len()));
        for c in &inst.commit {
            tr.absorb(b"fold71/commit", &c.to_wire_bytes());
        }
        tr.absorb(b"fold71/rhs", &inst.rhs.to_wire_bytes());
    }
    // Bind linear lanes into the transcript (in SharedLane mode only lane 0 is absorbed).
    let lane_count = match plan.mode {
        FoldMode::SharedLane => 1,
        FoldMode::HeterogeneousLanes => instances.len(),
    };
    for (idx, inst) in instances.iter().take(lane_count).enumerate() {
        tr.absorb(b"fold71/lane-idx", &label_pair(idx, inst.lane.len()));
        for e in &inst.lane {
            let bytes: Vec<u8> = e.0.iter().flat_map(|fp| fp.value().to_le_bytes()).collect();
            tr.absorb(b"fold71/lane", &bytes);
        }
    }
}

fn validate_instances(plan: &FoldPlan, instances: &[FoldInstance]) -> Result<(), FoldError> {
    if instances.len() != plan.num_instances {
        return Err(FoldError::Shape);
    }
    for inst in instances {
        if inst.commit.len() != plan.commit_rank || inst.lane.len() != plan.witness_len {
            return Err(FoldError::Shape);
        }
    }
    if plan.mode == FoldMode::SharedLane {
        let base = &instances[0].lane;
        for inst in &instances[1..] {
            if inst.lane != *base {
                return Err(FoldError::Shape);
            }
        }
    }
    Ok(())
}

/// Combine the `3` JL functional vectors `ws[0..3]` with degree-2 challenges `gammas[0..3]`
/// into one `Ring71Ntt` vector of length `n`.
fn combine_jl_dual_lane(ws: &[Vec<Fp>; JL_COPIES], gammas: &[[Fp; 3]; JL_COPIES], n: usize) -> Vec<Ring71Ntt> {
    par::map_range(n, 8, |i| {
        let mut acc = [0u128; DEG71];
        for t in 0..JL_COPIES {
            let chunk: &[Fp; DEG71] = ws[t][i * DEG71..(i + 1) * DEG71].try_into().unwrap();
            let c = Ring71Coeff::coeff_dual(chunk);
            add_mul_deg2_acc(&mut acc, &c, &gammas[t]);
        }
        Ring71Coeff(acc.map(Fp::from_u128)).to_ntt()
    })
}

fn sample_fold_challenges(tr: &mut Transcript, k: usize, tier: SecurityTier) -> Vec<Ring71Ntt> {
    let mut cs = Vec::with_capacity(k);
    cs.push(Ring71Coeff::one().to_ntt());
    for a in 1..k {
        cs.push(sample_chal71_for_tier(tr, b"fold71/chal", &label_pair(a, k), tier).to_ntt());
    }
    cs
}

/// Fold `K` witnesses `w_0, ..., w_{K-1}` using `c_0 = 1, c_1, ..., c_{K-1} in C_{28, 9}`:
/// `w_fold = w_0 + sum_{a=1}^{K-1} c_a w_a`.
pub fn fold_witnesses_ntt(ws_ntt: &[Vec<Ring71Ntt>], cs: &[Ring71Ntt]) -> Vec<Ring71Coeff> {
    let n = ws_ntt[0].len();
    let k = cs.len();
    par::map_range(n, 8, |j| {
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
}

/// Fold `K` commitments `t_0, ..., t_{K-1}` using `c_0 = 1, c_1, ..., c_{K-1}`:
/// `t_fold = t_0 + sum_{a=1}^{K-1} c_a t_a`.
pub fn fold_commits(instances: &[FoldInstance], cs: &[Ring71Ntt], rank: usize) -> Ring71Commit {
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

/// Perform ONE Cyclo-style sequential accumulation step:
/// folds an accumulator `(acc)` with a fresh low-norm instance `(fresh)` using `c_0 = 1` on `acc`
/// and `c_1 <- C_{28, 9}` on `fresh` (`w_new = w_acc + c_1 w_fresh`), keeping additive norm growth.
pub fn cyclo_fold_step_shared(
    acc: &FoldedState,
    fresh_commit: &Ring71Commit,
    fresh_rhs: &Ring71Coeff,
    fresh_witness: &[Ring71Coeff],
    c1: &Ring71Coeff,
) -> FoldedState {
    assert_eq!(acc.commit.len(), fresh_commit.len());
    assert_eq!(acc.witness.len(), fresh_witness.len());
    let c1_ntt = c1.to_ntt();
    let commit: Ring71Commit = acc
        .commit
        .iter()
        .zip(fresh_commit)
        .map(|(t0, t1)| {
            let mut a = Ring71Acc(t0.to_ntt().0);
            a.add_assign(&c1_ntt.mul(&t1.to_ntt()));
            a.reduce()
        })
        .collect();
    let rhs = {
        let mut a = Ring71Acc(acc.rhs.to_ntt().0);
        a.add_assign(&c1_ntt.mul(&fresh_rhs.to_ntt()));
        a.reduce()
    };
    let witness: Vec<Ring71Coeff> = par::map_range(acc.witness.len(), 16, |j| {
        let mut a = Ring71Acc(acc.witness[j].to_ntt().0);
        a.add_assign(&c1_ntt.mul(&fresh_witness[j].to_ntt()));
        a.reduce()
    });
    FoldedState { commit, lane: acc.lane.clone(), rhs, witness }
}

/// Batch the folded linear claim `<l_fold, w> = y_fold` together with the folded Ajtai commitment
/// `A w = t_fold` using powers of one uniform challenge `alpha in GF(p61^70)`.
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
    let lane_out = par::map_range(n, 8, |j| {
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
    });
    (lane_out, rhs_out)
}

/// Prover: fold `K` committed `Ring71` instances with pre-fold JL `l_2`-norm control and produce
/// ONE single `OuterLab` proof for the folded instance.
pub fn prove_folded_ring71(
    crs: &FoldCrs,
    plan: &FoldPlan,
    tr: &mut Transcript,
    instances: &[FoldInstance],
    witnesses: &[Vec<Ring71Coeff>],
) -> Result<FoldRing71Proof, FoldProveError> {
    if validate_instances(plan, instances).is_err() || witnesses.len() != plan.num_instances {
        return Err(FoldProveError::Shape);
    }
    for w in witnesses {
        if w.len() != plan.witness_len {
            return Err(FoldProveError::Shape);
        }
    }
    let k = plan.num_instances;
    let n = plan.witness_len;
    let coeffs = n * DEG71;

    absorb_statement(tr, crs, plan, instances);

    // Stage 1: shared JL matrix `Pi`, per-instance projections `p_i = Pi cf(w_i)` checked over Z.
    let pi = JlMatrix::sample(tr, 0, coeffs);
    let mut projections = Vec::with_capacity(k);
    for (i, w) in witnesses.iter().enumerate() {
        let s: Vec<i64> = w.iter().flat_map(|e| e.centered()).collect();
        let p = pi.project(&s);
        if norm_sq_i128(&p) > plan.in_bound_sq.saturating_mul(256) {
            return Err(FoldProveError::InputJlBound { instance: i });
        }
        let p64: Vec<i64> = p
            .iter()
            .map(|&v| i64::try_from(v).map_err(|_| FoldProveError::InputJlBound { instance: i }))
            .collect::<Result<_, _>>()?;
        let packed = pack_wide(&p64).ok_or(FoldProveError::InputJlBound { instance: i })?;
        tr.absorb(b"fold71/jl-proj-idx", &label_pair(i, packed.len()));
        tr.absorb(b"fold71/jl-proj", &packed);
        projections.push(packed);
    }

    // Sample `JL_COPIES = 3` batches of `256` `Fp61` trace weights AFTER absorbing all `p_i`.
    let betas: Vec<Vec<Fp>> = (0..JL_COPIES)
        .map(|_| (0..JL_ROWS).map(|_| tr.challenge_fp()).collect())
        .collect();
    let ws_vec = pi.combine_all(&betas);
    let jl_lanes: [Vec<Ring71Ntt>; JL_COPIES] = core::array::from_fn(|t| lane_of_functional71(&ws_vec[t]));
    let ws_ntt: Vec<Vec<Ring71Ntt>> = witnesses
        .iter()
        .map(|w| par::map_range(n, 32, |j| w[j].to_ntt()))
        .collect();

    let mut jl_msgs = Vec::with_capacity(k);
    for (i, projection) in projections.into_iter().enumerate() {
        let trace_elems: [Ring71Coeff; JL_COPIES] = core::array::from_fn(|t| dot71(&jl_lanes[t], &ws_ntt[i]));
        for (t, v) in trace_elems.iter().enumerate() {
            tr.absorb(b"fold71/jl-tr-idx", &label_pair(i, t));
            tr.absorb(b"fold71/jl-tr", &v.to_wire_bytes());
        }
        jl_msgs.push(OuterJlMsg { projection, trace_elems });
    }

    // Sample `JL_COPIES = 3` degree-2 batching challenges `gamma_t in S_3` AFTER all trace elements.
    let gammas: [[Fp; 3]; JL_COPIES] =
        core::array::from_fn(|t| sample_deg2_71(tr, b"fold71/jl-gamma", &label_pair(t, k)));
    let ws_arr: [Vec<Fp>; JL_COPIES] = ws_vec.try_into().unwrap();
    let jl_comb_lane = combine_jl_dual_lane(&ws_arr, &gammas, n);

    // Augmented right-hand sides `y'_i = y_i + sum_t gamma_t v_{i,t}` and lanes `l'_i = l_i + jl_comb_lane`.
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
        FoldMode::SharedLane => {
            // Single shared augmented lane `l' = l_0 + jl_comb_lane`; ZERO cross terms!
            let l_aug: Vec<Ring71Ntt> = par::map_range(n, 16, |j| instances[0].lane[j].add(&jl_comb_lane[j]));
            let cs = sample_fold_challenges(tr, k, plan.tier);
            let mut y_acc = Ring71Acc(y_aug[0].to_ntt().0);
            for a in 1..k {
                y_acc.add_assign(&cs[a].mul(&y_aug[a].to_ntt()));
            }
            (Vec::new(), l_aug, y_acc.reduce(), cs)
        }
        FoldMode::HeterogeneousLanes => {
            let l_aug: Vec<Vec<Ring71Ntt>> = (0..k)
                .map(|i| par::map_range(n, 16, |j| instances[i].lane[j].add(&jl_comb_lane[j])))
                .collect();
            let mut cross = Vec::with_capacity(k * (k - 1) / 2);
            for a in 0..k {
                for b in (a + 1)..k {
                    let mut acc = dot71_acc(&l_aug[a], &ws_ntt[b]);
                    acc.add_assign(&dot71_acc(&l_aug[b], &ws_ntt[a]));
                    let hab = acc.reduce();
                    tr.absorb(b"fold71/cross-idx", &label_pair(a, b));
                    tr.absorb(b"fold71/cross", &hab.to_wire_bytes());
                    cross.push(hab);
                }
            }
            let cs = sample_fold_challenges(tr, k, plan.tier);
            // `l_fold = l'_0 + sum_{a=1}^{K-1} c_a l'_a`.
            let l_fold: Vec<Ring71Ntt> = par::map_range(n, 8, |j| {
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
            });
            // `y_fold = y'_0 + sum_{a=1}^{K-1} c_a^2 y'_a + sum_{0 <= a < b < K} c_a c_b h_{a,b}`.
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

    // Fold witnesses and commitments.
    let w_fold = fold_witnesses_ntt(&ws_ntt, &cs);
    let w_fold_sq = witness_l2_sq(&w_fold);
    if w_fold_sq > plan.fold_bound_sq {
        return Err(FoldProveError::FoldedNormBound { norm_sq: w_fold_sq, bound_sq: plan.fold_bound_sq });
    }
    let t_fold = fold_commits(instances, &cs, plan.commit_rank);

    // Batch folded linear claim + folded Ajtai commitment into ONE `OuterLab` linear relation.
    let alpha = sample_uniform71(tr, b"fold71/alpha").to_ntt();
    let (lane_out, rhs_out) = batch_folded_relation(&crs.a_mat, &l_fold, &y_fold, &t_fold, &alpha);

    let outer_proof = prove_outer_lab(&crs.outer_crs, &plan.outer_plan, tr, w_fold, lane_out, rhs_out, None)
        .map_err(FoldProveError::OuterLab)?;

    Ok(FoldRing71Proof { jl_msgs, cross_terms, outer_proof })
}

/// Verifier: check pre-fold per-instance JL `l_2` bounds and 3-copy trace identities, replay the
/// `C_{28, 9}` fold, and verify the single `OuterLab` proof.
pub fn verify_folded_ring71(
    crs: &FoldCrs,
    plan: &FoldPlan,
    tr: &mut Transcript,
    instances: &[FoldInstance],
    proof: &FoldRing71Proof,
) -> Result<(), FoldError> {
    validate_instances(plan, instances)?;
    if crs.a_mat.len() != plan.commit_rank
        || crs.a_mat.iter().any(|r| r.len() != plan.witness_len)
        || proof.jl_msgs.len() != plan.num_instances
        || proof.cross_terms.len() != plan.mode.cross_term_count(plan.num_instances)
    {
        return Err(FoldError::Shape);
    }
    let k = plan.num_instances;
    let n = plan.witness_len;
    let coeffs = n.checked_mul(DEG71).ok_or(FoldError::Shape)?;

    absorb_statement(tr, crs, plan, instances);

    // Stage 1: unpack and verify all `K` integer JL projection bounds BEFORE drawing `betas`.
    let pi = JlMatrix::sample(tr, 0, coeffs);
    let mut unpacked_ps = Vec::with_capacity(k);
    for (i, jm) in proof.jl_msgs.iter().enumerate() {
        let p = unpack_wide(&jm.projection, JL_ROWS).ok_or(FoldError::Shape)?;
        let p128: Vec<i128> = p.iter().map(|&v| v as i128).collect();
        if norm_sq_i128(&p128) > plan.in_bound_sq.saturating_mul(256) {
            return Err(FoldError::JlProjectionBound { instance: i });
        }
        tr.absorb(b"fold71/jl-proj-idx", &label_pair(i, jm.projection.len()));
        tr.absorb(b"fold71/jl-proj", &jm.projection);
        unpacked_ps.push(p);
    }

    let betas: Vec<Vec<Fp>> = (0..JL_COPIES)
        .map(|_| (0..JL_ROWS).map(|_| tr.challenge_fp()).collect())
        .collect();
    for (i, (jm, p)) in proof.jl_msgs.iter().zip(&unpacked_ps).enumerate() {
        for t in 0..JL_COPIES {
            let target = p
                .iter()
                .zip(&betas[t])
                .fold(Fp::ZERO, |acc, (&pj, &bj)| acc + fp_from_signed(pj) * bj);
            if jm.trace_elems[t].trace() != target {
                return Err(FoldError::JlTraceMismatch { instance: i, copy: t });
            }
            tr.absorb(b"fold71/jl-tr-idx", &label_pair(i, t));
            tr.absorb(b"fold71/jl-tr", &jm.trace_elems[t].to_wire_bytes());
        }
    }

    let gammas: [[Fp; 3]; JL_COPIES] =
        core::array::from_fn(|t| sample_deg2_71(tr, b"fold71/jl-gamma", &label_pair(t, k)));
    let ws_arr: [Vec<Fp>; JL_COPIES] = pi.combine_all(&betas).try_into().unwrap();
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
        FoldMode::SharedLane => {
            let l_aug: Vec<Ring71Ntt> = par::map_range(n, 16, |j| instances[0].lane[j].add(&jl_comb_lane[j]));
            let cs = sample_fold_challenges(tr, k, plan.tier);
            let mut y_acc = Ring71Acc(y_aug[0].to_ntt().0);
            for a in 1..k {
                y_acc.add_assign(&cs[a].mul(&y_aug[a].to_ntt()));
            }
            (l_aug, y_acc.reduce(), cs)
        }
        FoldMode::HeterogeneousLanes => {
            let mut idx = 0usize;
            for a in 0..k {
                for b in (a + 1)..k {
                    tr.absorb(b"fold71/cross-idx", &label_pair(a, b));
                    tr.absorb(b"fold71/cross", &proof.cross_terms[idx].to_wire_bytes());
                    idx += 1;
                }
            }
            let cs = sample_fold_challenges(tr, k, plan.tier);
            let l_aug: Vec<Vec<Ring71Ntt>> = (0..k)
                .map(|i| par::map_range(n, 16, |j| instances[i].lane[j].add(&jl_comb_lane[j])))
                .collect();
            let l_fold: Vec<Ring71Ntt> = par::map_range(n, 8, |j| {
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
            });
            let mut y_acc = Ring71Acc(y_aug[0].to_ntt().0);
            for a in 1..k {
                let ca2 = cs[a].mul(&cs[a]).reduce().to_ntt();
                y_acc.add_assign(&ca2.mul(&y_aug[a].to_ntt()));
            }
            let mut cidx = 0usize;
            for a in 0..k {
                for b in (a + 1)..k {
                    let cab = if a == 0 { cs[b] } else { cs[a].mul(&cs[b]).reduce().to_ntt() };
                    y_acc.add_assign(&cab.mul(&proof.cross_terms[cidx].to_ntt()));
                    cidx += 1;
                }
            }
            (l_fold, y_acc.reduce(), cs)
        }
    };

    let t_fold = fold_commits(instances, &cs, plan.commit_rank);
    let alpha = sample_uniform71(tr, b"fold71/alpha").to_ntt();
    let (lane_out, rhs_out) = batch_folded_relation(&crs.a_mat, &l_fold, &y_fold, &t_fold, &alpha);

    verify_outer_lab(&crs.outer_crs, &plan.outer_plan, tr, lane_out, rhs_out, &proof.outer_proof, None)
        .map_err(FoldError::OuterLab)
}

/// Measured end-to-end folding performance, norm growth, and compression vs. `K` separate `OuterLab` proofs.
#[derive(Clone, Debug)]
pub struct FoldCompressionReport {
    pub num_instances: usize,
    pub witness_len: usize,
    pub mode: FoldMode,
    pub commit_rank: usize,
    pub max_input_l2: f64,
    pub folded_l2: f64,
    pub norm_growth_ratio: f64,
    pub fold_prove_us: u128,
    pub fold_verify_us: u128,
    pub separate_prove_us: u128,
    pub separate_verify_us: u128,
    pub fold_overhead_bytes: usize,
    pub folded_outer_bytes: usize,
    pub folded_total_bytes: usize,
    pub separate_total_bytes: usize,
    pub compression_ratio: f64,
}

/// Benchmark multi-instance `Ring71` folding + ONE `OuterLab` proof against `K` independent
/// `OuterLab` proofs on real random short witnesses of length `witness_len`.
#[cfg(feature = "std")]
pub fn benchmark_fold_vs_separate(
    num_instances: usize,
    witness_len: usize,
    mode: FoldMode,
    coeff_abs_bound: i64,
    seed: u64,
) -> FoldCompressionReport {
    assert!(coeff_abs_bound >= 1);
    let total_coeffs = (witness_len * DEG71) as u128;
    let in_bound_sq = total_coeffs * (coeff_abs_bound as u128) * (coeff_abs_bound as u128);
    let plan = FoldPlan::build(num_instances, witness_len, mode, in_bound_sq).expect("valid fold plan");
    let mut seed_bytes = [0u8; 32];
    seed_bytes[..8].copy_from_slice(&seed.to_le_bytes());
    let crs = FoldCrs::setup(&plan, seed_bytes);

    let mut rng = XofRng::from_seed(seed_bytes);
    let span = (2 * coeff_abs_bound + 1) as u64;
    let witnesses: Vec<Vec<Ring71Coeff>> = (0..num_instances)
        .map(|_| {
            (0..witness_len)
                .map(|_| {
                    let coeffs: [i64; DEG71] =
                        core::array::from_fn(|_| (rng.fp().value() % span) as i64 - coeff_abs_bound);
                    Ring71Coeff::from_signed(&coeffs)
                })
                .collect()
        })
        .collect();

    let shared_lane: Vec<Ring71Ntt> = (0..witness_len)
        .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt())
        .collect();

    let instances: Vec<FoldInstance> = witnesses
        .iter()
        .map(|w| {
            let lane = match mode {
                FoldMode::SharedLane => shared_lane.clone(),
                FoldMode::HeterogeneousLanes => (0..witness_len)
                    .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt())
                    .collect(),
            };
            let w_ntt: Vec<Ring71Ntt> = w.iter().map(Ring71Coeff::to_ntt).collect();
            let rhs = dot71(&lane, &w_ntt);
            let commit = crs.commit(w);
            FoldInstance { commit, lane, rhs }
        })
        .collect();

    let max_input_sq = witnesses.iter().map(|w| witness_l2_sq(w)).max().unwrap_or(0);

    // Measure folded prove & verify.
    let t0 = Instant::now();
    let mut tr_p = Transcript::new(b"fold71-bench");
    let folded_proof =
        prove_folded_ring71(&crs, &plan, &mut tr_p, &instances, &witnesses).expect("honest fold prove");
    let fold_prove_us = t0.elapsed().as_micros();

    let t1 = Instant::now();
    let mut tr_v = Transcript::new(b"fold71-bench");
    verify_folded_ring71(&crs, &plan, &mut tr_v, &instances, &folded_proof).expect("honest fold verify");
    let fold_verify_us = t1.elapsed().as_micros();

    // Recompute exact folded witness norm for the report using the same transcript challenges.
    let mut tr_norm = Transcript::new(b"fold71-bench");
    absorb_statement(&mut tr_norm, &crs, &plan, &instances);
    let _ = JlMatrix::sample(&mut tr_norm, 0, witness_len * DEG71);
    for (i, jm) in folded_proof.jl_msgs.iter().enumerate() {
        tr_norm.absorb(b"fold71/jl-proj-idx", &label_pair(i, jm.projection.len()));
        tr_norm.absorb(b"fold71/jl-proj", &jm.projection);
    }
    for _ in 0..JL_COPIES {
        for _ in 0..JL_ROWS {
            let _ = tr_norm.challenge_fp();
        }
    }
    for (i, jm) in folded_proof.jl_msgs.iter().enumerate() {
        for (t, e) in jm.trace_elems.iter().enumerate() {
            tr_norm.absorb(b"fold71/jl-tr-idx", &label_pair(i, t));
            tr_norm.absorb(b"fold71/jl-tr", &e.to_wire_bytes());
        }
    }
    for t in 0..JL_COPIES {
        let _ = sample_deg2_71(&mut tr_norm, b"fold71/jl-gamma", &label_pair(t, num_instances));
    }
    if mode == FoldMode::HeterogeneousLanes {
        let mut idx = 0usize;
        for a in 0..num_instances {
            for b in (a + 1)..num_instances {
                tr_norm.absorb(b"fold71/cross-idx", &label_pair(a, b));
                tr_norm.absorb(b"fold71/cross", &folded_proof.cross_terms[idx].to_wire_bytes());
                idx += 1;
            }
        }
    }
    let cs = sample_fold_challenges(&mut tr_norm, num_instances, plan.tier);
    let ws_ntt: Vec<Vec<Ring71Ntt>> = witnesses
        .iter()
        .map(|w| w.iter().map(Ring71Coeff::to_ntt).collect())
        .collect();
    let w_fold = fold_witnesses_ntt(&ws_ntt, &cs);
    let folded_sq = witness_l2_sq(&w_fold);

    // Measure `K` separate `OuterLab` proofs (each proving `<l_i, w_i> = y_i` directly).
    let sep_plan = OuterLabPlan::build(witness_len, in_bound_sq).expect("separate outer plan");
    let sep_crs = OuterLabCrs::setup(&sep_plan, seed_bytes);
    let mut sep_proofs = Vec::with_capacity(num_instances);
    let t2 = Instant::now();
    for (i, (inst, w)) in instances.iter().zip(&witnesses).enumerate() {
        let mut tr_s = Transcript::new(b"sep-olab-bench");
        tr_s.absorb(b"sep/idx", &(i as u32).to_le_bytes());
        let p = prove_outer_lab(&sep_crs, &sep_plan, &mut tr_s, w.clone(), inst.lane.clone(), inst.rhs, None)
            .expect("honest separate prove");
        sep_proofs.push(p);
    }
    let separate_prove_us = t2.elapsed().as_micros();

    let t3 = Instant::now();
    for (i, (inst, p)) in instances.iter().zip(&sep_proofs).enumerate() {
        let mut tr_s = Transcript::new(b"sep-olab-bench");
        tr_s.absorb(b"sep/idx", &(i as u32).to_le_bytes());
        verify_outer_lab(&sep_crs, &sep_plan, &mut tr_s, inst.lane.clone(), inst.rhs, p, None)
            .expect("honest separate verify");
    }
    let separate_verify_us = t3.elapsed().as_micros();

    let fold_overhead_bytes = folded_proof.fold_overhead_bytes();
    let folded_outer_bytes = folded_proof.outer_proof.wire_bytes();
    let folded_total_bytes = folded_proof.wire_bytes();
    let separate_total_bytes: usize = sep_proofs.iter().map(OuterLabProof::wire_bytes).sum();
    let max_input_l2 = (max_input_sq as f64).sqrt();
    let folded_l2 = (folded_sq as f64).sqrt();

    FoldCompressionReport {
        num_instances,
        witness_len,
        mode,
        commit_rank: plan.commit_rank,
        max_input_l2,
        folded_l2,
        norm_growth_ratio: folded_l2 / max_input_l2.max(1.0),
        fold_prove_us,
        fold_verify_us,
        separate_prove_us,
        separate_verify_us,
        fold_overhead_bytes,
        folded_outer_bytes,
        folded_total_bytes,
        separate_total_bytes,
        compression_ratio: separate_total_bytes as f64 / folded_total_bytes.max(1) as f64,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer_lab::{pack_l2_witness, unpack_l2_witness};

    fn make_fixture(
        k: usize,
        n: usize,
        mode: FoldMode,
        coeff_bound: i64,
        seed: u64,
    ) -> (FoldPlan, FoldCrs, Vec<FoldInstance>, Vec<Vec<Ring71Coeff>>) {
        let in_bound_sq = (n * DEG71) as u128 * (coeff_bound as u128) * (coeff_bound as u128);
        let plan = FoldPlan::build(k, n, mode, in_bound_sq).expect("valid plan");
        let mut seed_bytes = [0u8; 32];
        seed_bytes[..8].copy_from_slice(&seed.to_le_bytes());
        let crs = FoldCrs::setup(&plan, seed_bytes);
        let mut rng = XofRng::from_seed(seed_bytes);
        let span = (2 * coeff_bound + 1) as u64;
        let witnesses: Vec<Vec<Ring71Coeff>> = (0..k)
            .map(|_| {
                (0..n)
                    .map(|_| {
                        let cs: [i64; DEG71] =
                            core::array::from_fn(|_| (rng.fp().value() % span) as i64 - coeff_bound);
                        Ring71Coeff::from_signed(&cs)
                    })
                    .collect()
            })
            .collect();
        let shared_lane: Vec<Ring71Ntt> = (0..n)
            .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt())
            .collect();
        let instances: Vec<FoldInstance> = witnesses
            .iter()
            .map(|w| {
                let lane = match mode {
                    FoldMode::SharedLane => shared_lane.clone(),
                    FoldMode::HeterogeneousLanes => (0..n)
                        .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt())
                        .collect(),
                };
                let w_ntt: Vec<Ring71Ntt> = w.iter().map(Ring71Coeff::to_ntt).collect();
                let rhs = dot71(&lane, &w_ntt);
                let commit = crs.commit(w);
                FoldInstance { commit, lane, rhs }
            })
            .collect();
        (plan, crs, instances, witnesses)
    }

    #[test]
    fn fold_ring71_shared_and_heterogeneous_roundtrip_k2_to_k16() {
        for &mode in &[FoldMode::SharedLane, FoldMode::HeterogeneousLanes] {
            for &k in &[2usize, 4, 8, 16] {
                let (plan, crs, instances, witnesses) = make_fixture(k, 64, mode, 1, 0xF01D + k as u64);
                let mut tr_p = Transcript::new(b"fold71-test");
                let proof = prove_folded_ring71(&crs, &plan, &mut tr_p, &instances, &witnesses)
                    .expect("honest prove");
                assert_eq!(proof.cross_terms.len(), mode.cross_term_count(k));

                // Canonical wire roundtrip.
                let wire = proof.to_bytes();
                assert_eq!(wire.len(), proof.wire_bytes());
                let decoded = FoldRing71Proof::from_bytes(&plan, &wire).expect("wire decode");
                assert_eq!(decoded, proof);

                // Honest verification passes.
                let mut tr_v = Transcript::new(b"fold71-test");
                verify_folded_ring71(&crs, &plan, &mut tr_v, &instances, &decoded)
                    .expect("honest verify");
            }
        }
    }

    #[test]
    fn fold_ring71_compression_and_norm_growth_k2_to_k16() {
        // Measure real fold time, norm growth, and total proof compression at `n = 256` rings
        // (`17,920` `Fp61` coefficients per instance) for `K = 2, 4, 8, 16`.
        for &mode in &[FoldMode::SharedLane, FoldMode::HeterogeneousLanes] {
            for &k in &[2usize, 4, 8, 16] {
                let rep = benchmark_fold_vs_separate(k, 256, mode, 1, 0xBEEF + k as u64);
                println!(
                    "mode={:?} K={:2} n={} rankA={} | in_l2={:.1} folded_l2={:.1} growth={:.2}x | \
                     fold_ov={}B outer={}B total={}B vs sep={}B ({:.2}x compression) | \
                     prove={}us vs {}us verify={}us vs {}us",
                    rep.mode,
                    rep.num_instances,
                    rep.witness_len,
                    rep.commit_rank,
                    rep.max_input_l2,
                    rep.folded_l2,
                    rep.norm_growth_ratio,
                    rep.fold_overhead_bytes,
                    rep.folded_outer_bytes,
                    rep.folded_total_bytes,
                    rep.separate_total_bytes,
                    rep.compression_ratio,
                    rep.fold_prove_us,
                    rep.separate_prove_us,
                    rep.fold_verify_us,
                    rep.separate_verify_us,
                );
                // Real proof compression vs `K` separate `OuterLab` proofs.
                assert!(
                    rep.folded_total_bytes < rep.separate_total_bytes,
                    "expected compression for mode={:?} K={k}: folded={} >= separate={}",
                    mode,
                    rep.folded_total_bytes,
                    rep.separate_total_bytes
                );
                // Norm growth must stay well below the deterministic worst-case `(1 + (K-1)*113)`.
                let worst_case_ratio = (1 + (k - 1) * CHAL71_OP2_CEIL as usize) as f64;
                assert!(rep.norm_growth_ratio < worst_case_ratio);
                if k >= 8 && mode == FoldMode::SharedLane {
                    assert!(
                        rep.compression_ratio >= 2.5,
                        "expected >= 2.5x compression at K={k} n=256, got {:.2}x",
                        rep.compression_ratio
                    );
                }
            }
        }
        // Larger witness `n = 1024` (`71,680` `Fp61` coeffs per instance): fold overhead is O(1) in `n`!
        let rep16 = benchmark_fold_vs_separate(16, 1024, FoldMode::SharedLane, 1, 0xCAFE);
        println!(
            "mode={:?} K={:2} n={} rankA={} | in_l2={:.1} folded_l2={:.1} growth={:.2}x | \
             fold_ov={}B outer={}B total={}B vs sep={}B ({:.2}x compression) | \
             prove={}us vs {}us verify={}us vs {}us",
            rep16.mode,
            rep16.num_instances,
            rep16.witness_len,
            rep16.commit_rank,
            rep16.max_input_l2,
            rep16.folded_l2,
            rep16.norm_growth_ratio,
            rep16.fold_overhead_bytes,
            rep16.folded_outer_bytes,
            rep16.folded_total_bytes,
            rep16.separate_total_bytes,
            rep16.compression_ratio,
            rep16.fold_prove_us,
            rep16.separate_prove_us,
            rep16.fold_verify_us,
            rep16.separate_verify_us,
        );
        assert!(
            rep16.compression_ratio >= 5.0,
            "expected >= 5.0x compression at K=16 n=1024, got {:.2}x",
            rep16.compression_ratio
        );
    }

    #[test]
    fn cyclo_sequential_additive_norm_growth_beats_multiplicative() {
        use crate::ring71::sample_chal71_28_9;
        let n = 64usize;
        let steps = 8usize;
        let (plan, crs, instances, witnesses) = make_fixture(steps + 1, n, FoldMode::SharedLane, 1, 0xC1C10);
        let mut acc = FoldedState {
            commit: instances[0].commit.clone(),
            lane: instances[0].lane.clone(),
            rhs: instances[0].rhs,
            witness: witnesses[0].clone(),
        };
        let b0 = ceil_sqrt(witness_l2_sq(&acc.witness));
        let b_in = ceil_sqrt((n * DEG71) as u128);
        let mut tr = Transcript::new(b"cyclo-seq");
        for step in 1..=steps {
            let c1 = sample_chal71_28_9(&mut tr, b"cyclo/c", &(step as u32).to_le_bytes());
            acc = cyclo_fold_step_shared(
                &acc,
                &instances[step].commit,
                &instances[step].rhs,
                &witnesses[step],
                &c1,
            );
            // Algebraic invariance: `A w_acc == t_acc` and `<l, w_acc> == y_acc` after every step.
            assert_eq!(crs.commit(&acc.witness), acc.commit);
            let w_ntt: Vec<Ring71Ntt> = acc.witness.iter().map(Ring71Coeff::to_ntt).collect();
            assert_eq!(dot71(&acc.lane, &w_ntt), acc.rhs);

            // Cyclo additive norm bound holds strictly at every step.
            let acc_l2 = ceil_sqrt(witness_l2_sq(&acc.witness));
            let add_bound = cyclo_sequential_bound(b0, b_in, step).unwrap();
            assert!(acc_l2 <= add_bound, "step {step}: {acc_l2} > {add_bound}");
        }
        // Final norm is orders of magnitude below multiplicative `113^steps * b0`.
        let final_l2 = ceil_sqrt(witness_l2_sq(&acc.witness));
        let add_bound = cyclo_sequential_bound(b0, b_in, steps).unwrap();
        assert!(final_l2 <= add_bound);
        assert!(add_bound < b0 * (CHAL71_OP2_CEIL as u128).pow(3));
        assert!(plan.commit_rank >= 1);
    }

    #[test]
    fn rejects_forged_folded_norm_and_oversized_input_witness() {
        let (plan, crs, mut instances, mut witnesses) =
            make_fixture(4, 64, FoldMode::HeterogeneousLanes, 1, 0xBAD1);

        // 1. Oversized input witness exceeds the pre-fold JL projection bound.
        let mut bad_w = witnesses[2].clone();
        bad_w[0].0[0] += Fp::new(1 << 24);
        let bad_w_ntt: Vec<Ring71Ntt> = bad_w.iter().map(Ring71Coeff::to_ntt).collect();
        instances[2].commit = crs.commit(&bad_w);
        instances[2].rhs = dot71(&instances[2].lane, &bad_w_ntt);
        witnesses[2] = bad_w;
        let mut tr_bad = Transcript::new(b"fold71-neg");
        let err = prove_folded_ring71(&crs, &plan, &mut tr_bad, &instances, &witnesses)
            .expect_err("oversized input witness must fail pre-fold JL bound");
        assert_eq!(err, FoldProveError::InputJlBound { instance: 2 });

        // 2. Forging an oversized JL projection vector in a proof fails `JlProjectionBound`.
        let (plan, crs, instances, witnesses) =
            make_fixture(4, 64, FoldMode::HeterogeneousLanes, 1, 0xBAD2);
        let mut tr_p = Transcript::new(b"fold71-neg2");
        let honest = prove_folded_ring71(&crs, &plan, &mut tr_p, &instances, &witnesses).unwrap();

        let mut forged_jl_norm = honest.clone();
        let huge_p = vec![1i64 << 28; JL_ROWS];
        forged_jl_norm.jl_msgs[1].projection = pack_wide(&huge_p).unwrap();
        let mut tr_v = Transcript::new(b"fold71-neg2");
        assert_eq!(
            verify_folded_ring71(&crs, &plan, &mut tr_v, &instances, &forged_jl_norm),
            Err(FoldError::JlProjectionBound { instance: 1 })
        );

        // 3. Forging a small fake JL projection (matching bound but not trace) changes `betas` and
        //    fails `JlTraceMismatch` immediately.
        let mut forged_jl_val = honest.clone();
        let mut p_mut = unpack_wide(&forged_jl_val.jl_msgs[3].projection, JL_ROWS).unwrap();
        p_mut[0] ^= 1;
        forged_jl_val.jl_msgs[3].projection = pack_wide(&p_mut).unwrap();
        let mut tr_v = Transcript::new(b"fold71-neg2");
        assert!(matches!(
            verify_folded_ring71(&crs, &plan, &mut tr_v, &instances, &forged_jl_val),
            Err(FoldError::JlTraceMismatch { .. })
        ));

        // 4. Forging the folded final `OuterLab` witness to exceed `out_bound_sq` fails `FinalL2Bound`.
        let mut forged_final = honest.clone();
        let last_bw = plan.outer_plan.rounds.last().unwrap().bw;
        let mut flat = unpack_l2_witness(&forged_final.outer_proof.final_witness, last_bw * DEG71).unwrap();
        flat[0] = 1i64 << 55;
        forged_final.outer_proof.final_witness = pack_l2_witness(&flat).unwrap();
        let mut tr_v = Transcript::new(b"fold71-neg2");
        assert_eq!(
            verify_folded_ring71(&crs, &plan, &mut tr_v, &instances, &forged_final),
            Err(FoldError::OuterLab(TailError::FinalL2Bound))
        );
    }

    #[test]
    fn rejects_cross_instance_tampering_and_wire_corruption() {
        let (plan, crs, instances, witnesses) =
            make_fixture(4, 64, FoldMode::HeterogeneousLanes, 1, 0xBAD3);
        let mut tr_p = Transcript::new(b"fold71-tamper");
        let honest = prove_folded_ring71(&crs, &plan, &mut tr_p, &instances, &witnesses).unwrap();

        // 1. Tamper with one instance's commitment `t_2`.
        let mut bad_commit_insts = instances.clone();
        bad_commit_insts[2].commit[0].0[0] += Fp::ONE;
        let mut tr_v = Transcript::new(b"fold71-tamper");
        assert!(verify_folded_ring71(&crs, &plan, &mut tr_v, &bad_commit_insts, &honest).is_err());

        // 2. Tamper with one instance's linear claim `y_1`.
        let mut bad_rhs_insts = instances.clone();
        bad_rhs_insts[1].rhs.0[0] += Fp::ONE;
        let mut tr_v = Transcript::new(b"fold71-tamper");
        assert!(verify_folded_ring71(&crs, &plan, &mut tr_v, &bad_rhs_insts, &honest).is_err());

        // 3. Swap two instances' commitments (cross-instance mix-and-match).
        let mut swapped_insts = instances.clone();
        let c0 = swapped_insts[0].commit.clone();
        swapped_insts[0].commit = swapped_insts[3].commit.clone();
        swapped_insts[3].commit = c0;
        let mut tr_v = Transcript::new(b"fold71-tamper");
        assert!(verify_folded_ring71(&crs, &plan, &mut tr_v, &swapped_insts, &honest).is_err());

        // 4. Tamper with a single symmetric cross term `h_{0,1}` (caught by `OuterLab`).
        let mut bad_cross = honest.clone();
        bad_cross.cross_terms[0].0[0] += Fp::ONE;
        let mut tr_v = Transcript::new(b"fold71-tamper");
        assert!(matches!(
            verify_folded_ring71(&crs, &plan, &mut tr_v, &instances, &bad_cross),
            Err(FoldError::OuterLab(_))
        ));

        // 5. Tamper with a JL trace element (flipping coord 0 changes trace by 70 != 0).
        let mut bad_tr = honest.clone();
        bad_tr.jl_msgs[0].trace_elems[2].0[0] += Fp::ONE;
        let mut tr_v = Transcript::new(b"fold71-tamper");
        assert_eq!(
            verify_folded_ring71(&crs, &plan, &mut tr_v, &instances, &bad_tr),
            Err(FoldError::JlTraceMismatch { instance: 0, copy: 2 })
        );

        // 6. Trace-preserving tamper on `v_{0, 1}` (`+1` at coeff 1 and `-1` at coeff 2 has `Tr = 0`):
        //    passes trace check but fails in `OuterLab`!
        let mut tr_preserving_tamper = honest.clone();
        tr_preserving_tamper.jl_msgs[0].trace_elems[1].0[1] += Fp::ONE;
        tr_preserving_tamper.jl_msgs[0].trace_elems[1].0[2] -= Fp::ONE;
        let mut tr_v = Transcript::new(b"fold71-tamper");
        assert!(matches!(
            verify_folded_ring71(&crs, &plan, &mut tr_v, &instances, &tr_preserving_tamper),
            Err(FoldError::OuterLab(_))
        ));

        // 7. Re-proving with a forged claim `y_1` (so Fiat-Shamir transcript is self-consistent!)
        //    MUST still fail algebraic linear-lane verification in `OuterLab(TailError::LinearLane)`.
        let mut forged_claim_insts = instances.clone();
        forged_claim_insts[1].rhs.0[0] += Fp::ONE;
        let mut tr_cheat_p = Transcript::new(b"fold71-cheat");
        let cheat_proof =
            prove_folded_ring71(&crs, &plan, &mut tr_cheat_p, &forged_claim_insts, &witnesses).unwrap();
        let mut tr_cheat_v = Transcript::new(b"fold71-cheat");
        assert_eq!(
            verify_folded_ring71(&crs, &plan, &mut tr_cheat_v, &forged_claim_insts, &cheat_proof),
            Err(FoldError::OuterLab(TailError::LinearLane))
        );

        // 8. Truncated or trailing wire bytes must be rejected by `from_bytes`.
        let wire = honest.to_bytes();
        assert!(FoldRing71Proof::from_bytes(&plan, &wire[..wire.len() - 1]).is_none());
        let mut extra = wire.clone();
        extra.push(0);
        assert!(FoldRing71Proof::from_bytes(&plan, &extra).is_none());

        // 9. Wrong instance count rejected as `FoldError::Shape`.
        let mut tr_v = Transcript::new(b"fold71-tamper");
        assert_eq!(
            verify_folded_ring71(&crs, &plan, &mut tr_v, &instances[..3], &honest),
            Err(FoldError::Shape)
        );

        // 10. Tampering the fold CRS (`a_mat` or `outer_crs`) alters Fiat-Shamir challenges
        //     before JL verification and is rejected immediately.
        let mut bad_a_crs = FoldCrs::setup(&plan, {
            let mut s = [0u8; 32];
            s[..8].copy_from_slice(&0xBAD3u64.to_le_bytes());
            s
        });
        bad_a_crs.a_mat[0][0].0[0] += Fp::ONE;
        let mut tr_v = Transcript::new(b"fold71-tamper");
        assert_eq!(
            verify_folded_ring71(&bad_a_crs, &plan, &mut tr_v, &instances, &honest),
            Err(FoldError::JlTraceMismatch { instance: 0, copy: 0 })
        );

        let mut bad_outer_crs = FoldCrs::setup(&plan, {
            let mut s = [0u8; 32];
            s[..8].copy_from_slice(&0xBAD3u64.to_le_bytes());
            s
        });
        bad_outer_crs.outer_crs.rounds[0].a_mat[0][0].0[0] += Fp::ONE;
        let mut tr_v = Transcript::new(b"fold71-tamper");
        assert_eq!(
            verify_folded_ring71(&bad_outer_crs, &plan, &mut tr_v, &instances, &honest),
            Err(FoldError::JlTraceMismatch { instance: 0, copy: 0 })
        );
    }

    #[test]
    fn fold_ring71_standard128_meets_delta0_and_roundtrips() {
        use crate::ring71::root_hermite_delta0_ring71;

        for &mode in &[FoldMode::SharedLane, FoldMode::HeterogeneousLanes] {
            let k = 4usize;
            let n = 64usize;
            let in_bound_sq = (n * DEG71) as u128;
            let plan = FoldPlan::build_for_tier(k, n, mode, in_bound_sq, SecurityTier::Standard128).unwrap();
            assert_eq!(plan.tier, SecurityTier::Standard128);
            assert_eq!(plan.outer_plan.tier, SecurityTier::Standard128);
            assert!(root_hermite_delta0_ring71(plan.beta_fold_sq, plan.commit_rank) <= SecurityTier::Standard128.max_delta0_f64());
            for rp in &plan.outer_plan.rounds {
                assert!(root_hermite_delta0_ring71(rp.beta_a_sq, rp.rank_a) <= SecurityTier::Standard128.max_delta0_f64());
                if rp.rank_o > 0 {
                    assert!(root_hermite_delta0_ring71(rp.beta_o_sq, rp.rank_o) <= SecurityTier::Standard128.max_delta0_f64());
                }
            }
            let crs = FoldCrs::setup(&plan, [0x77u8; 32]);
            let mut rng = XofRng::from_seed([0x78u8; 32]);
            let witnesses: Vec<Vec<Ring71Coeff>> = (0..k)
                .map(|_| {
                    (0..n)
                        .map(|_| Ring71Coeff::from_signed(&core::array::from_fn(|_| (rng.fp().value() % 3) as i64 - 1)))
                        .collect()
                })
                .collect();
            let shared_lane: Vec<Ring71Ntt> =
                (0..n).map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt()).collect();
            let instances: Vec<FoldInstance> = witnesses
                .iter()
                .map(|w| {
                    let lane = match mode {
                        FoldMode::SharedLane => shared_lane.clone(),
                        FoldMode::HeterogeneousLanes => {
                            (0..n).map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt()).collect()
                        }
                    };
                    let w_ntt: Vec<Ring71Ntt> = w.iter().map(Ring71Coeff::to_ntt).collect();
                    let rhs = dot71(&lane, &w_ntt);
                    let commit = crs.commit(w);
                    FoldInstance { commit, lane, rhs }
                })
                .collect();
            let mut tr_p = Transcript::new(b"fold71-s128");
            let proof = prove_folded_ring71(&crs, &plan, &mut tr_p, &instances, &witnesses).unwrap();
            let wire = proof.to_bytes();
            let decoded = FoldRing71Proof::from_bytes(&plan, &wire).unwrap();
            assert_eq!(decoded, proof);
            let mut tr_v = Transcript::new(b"fold71-s128");
            verify_folded_ring71(&crs, &plan, &mut tr_v, &instances, &decoded).unwrap();
        }
    }
}

//! Outer-committed `LaBRADOR` + exact-`l_2` tail over `Ring71 = Z_{p61}[X] / Phi_71(X)`.
//!
//! Combines three ingredients for a short opening with exact Core-SVP Module-SIS sizing at the
//! [`SecurityTier`] the plan is built for (`SecurityTier::Everyday80`:
//! `delta_0 <= 1.0045`, `beta = 335`, `97.8`-bit classical / `86.1`-bit quantum Core-SVP;
//! `SecurityTier::Standard128`: `delta_0 <= 1.003409`, `beta = 499`, `145.7`-bit classical /
//! `128.2`-bit quantum Core-SVP):
//!
//! 1. **Field-ring single-lane folding (`Ring71 = GF(p61^70)`)**:
//!    Each round splits the witness `u` into `r` blocks `u_0, ..., u_{r-1}` and folds with
//!    `c_0 = 1` and `c_1, ..., c_{r-1}` drawn from the tier's challenge set: at `Everyday80`
//!    `C_{28, 9}` (`28` coeffs in `{-1, +1}`, `9` in `{-2, +2}`: `|C| = C(70, 28) C(42, 9) 2^37 =
//!    2^130.33`, `||c||_1 = 46`, `||c||_2^2 = 64`), at `Standard128` `C_{30, 11}` (`2^137.69`).
//!    The degree-2 folded linear identity has Schwartz-Zippel error at most `2 / |C|` for one
//!    draw (`2^-129.33` over `C_{28, 9}`); the verifier accepts any of `tier.fold_max_trials()`
//!    fold nonces, so a round's fold error is `2 * 64 / |C_{28, 9}| = 2^-123.33` at `Everyday80`
//!    (`Dsig.Crypto.LaBinius71Reduction.outerLab_fold_grind64_sound`,
//!    `outerLab_grind64_not_below_2_124`) and `2 * 32 / |C_{30, 11}| = 2^-131.69` at
//!    `Standard128`. Batching all ring constraints into a single lane over `GF(p61^70)` has error
//!    `< 2^-4200`.
//! 2. **Outer commitments (`u_1`, `u_2`) on non-final rounds**:
//!    Instead of sending `r * rank_a` inner block commitments `t_b = A u_b` and `r(r+1)/2 - 1`
//!    quadratic cross terms `h_{a,b}` in the clear, non-final rounds decompose them into balanced
//!    base-`2^b` digits and commit them into compact rank-`rank_o` outer commitments (`u_1`, `u_2`),
//!    folding those digits into the next round's witness.
//! 3. **Exact-`l_2` JL tail on every round**:
//!    Every round carries `tier.jl_reps()` independent 256-row JL projections (`1` for `Everyday80`,
//!    `2` for `Standard128`), each checked against `||p_k||_2^2 <= 256 B_in^2` and bound to the
//!    witness by `JL_COPIES = 3` trace elements (trace error `p^-3 < 2^-182`). The cited modular JL
//!    lemma fails with probability `<= 2^-128` per projection, so `<= 2^-128` (`Everyday80`) or
//!    `<= 2^-256` (`Standard128`) per round; outside that event the extractor obtains
//!    `||u||_2 <= 16 B_in / sqrt(30)` directly. The complete `Standard128` union bound is
//!    [`crate::ring71::slb_soundness_terms`]. By the proven `Phi_71` power-basis
//!    operator-norm ceiling (`CHAL71_OP2_CEIL = 113 >= 46 + 8*sqrt(70)`) + Cauchy-Schwarz over
//!    the `r` blocks (`Dsig.Crypto.OuterLabSound`), the inner Module-SIS residual has lift norm at
//!    most `B_z_proven + sqrt(1 + (r - 1) * 113^2) * 16 B_in / sqrt(30)`, and every rank (`rank_a`,
//!    `rank_o`) is sized via [`sis_rank_ring71_for_tier`] so `delta_0 <= tier.max_delta0_f64()`
//!    (`Everyday80`: `delta_0 <= 1.0045`, `beta = 335`; `Standard128`: `delta_0 <= 1.003409`,
//!    `beta = 499`).

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::fp::{Fp, P};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::WordChannel;

use crate::ring71::{
    CHAL71_L2_SQ, CHAL71_STD128_L2_SQ, DEG71, NTT71_LEN, RING71_WIRE_BYTES,
    Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, add_mul_deg2_acc, centered_fp,
    decompose_balanced71_into, dot71, dot71_acc, exact_decomp_params, fp_from_signed, mul_deg2_71,
    sample_chal71_for_tier, sample_deg2_71, sample_uniform71, sis_rank_ring71_for_tier,
};
use crate::jl::{
    JL_COPIES, JL_ROWS, JlMatrix, ProveError, TailError, ceil_sqrt, jl_blocks_within, jl_max_block_sq,
    jl_proven_sq, pack_wide, unpack_wide,
};

/// Ring commitment: `rank` elements of `Ring71Coeff` (canonical on the wire).
pub type Ring71Commit = Vec<Ring71Coeff>;

// The canonical Golomb-Rice + flat fallback codec for final l_2 witnesses lives in
// [`crate::golomb_rice`] (zero-alloc decode side); re-exported here for compatibility.
pub use crate::golomb_rice::{pack_l2_witness, unpack_l2_witness};

#[cfg(test)]
pub(crate) mod ratio_probe {
    use core::sync::atomic::{AtomicU64, Ordering};

    static MAX_JL_RATIO_BITS: AtomicU64 = AtomicU64::new(0);
    static MAX_FINAL_RATIO_BITS: AtomicU64 = AtomicU64::new(0);

    pub fn reset() {
        MAX_JL_RATIO_BITS.store(0, Ordering::Relaxed);
        MAX_FINAL_RATIO_BITS.store(0, Ordering::Relaxed);
    }

    fn update_max(slot: &AtomicU64, val: f64) {
        let bits = val.to_bits();
        let mut cur = slot.load(Ordering::Relaxed);
        while f64::from_bits(bits) > f64::from_bits(cur) {
            match slot.compare_exchange_weak(cur, bits, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => break,
                Err(actual) => cur = actual,
            }
        }
    }

    pub fn observe_jl(norm_sq: u128, bound_sq: u128) {
        if bound_sq > 0 {
            update_max(&MAX_JL_RATIO_BITS, norm_sq as f64 / bound_sq as f64);
        }
    }

    pub fn observe_final(norm_sq: u128, bound_sq: u128) {
        if bound_sq > 0 {
            update_max(&MAX_FINAL_RATIO_BITS, norm_sq as f64 / bound_sq as f64);
        }
    }

    pub fn read() -> (f64, f64) {
        (
            f64::from_bits(MAX_JL_RATIO_BITS.load(Ordering::Relaxed)),
            f64::from_bits(MAX_FINAL_RATIO_BITS.load(Ordering::Relaxed)),
        )
    }
}

// ---------------------------------------------------------------------------------------------
// Plan and exact Module-SIS rank accounting.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OuterRoundPlan {
    /// Input witness length in rings (before padding to `arity * bw`).
    pub n_in: usize,
    /// Number of blocks folded (`c_0 = 1`, `c_1..c_{arity-1} in C_{28, 9}`).
    pub arity: usize,
    /// Block width `ceil(n_in / arity)`.
    pub bw: usize,
    /// Inner commitment matrix `A` rank (`delta_0(beta_a_sq, rank_a) <= tier.max_delta0_f64()`).
    pub rank_a: usize,
    /// If true, inner commitments `t` are decomposed and outer-committed into `u_1`.
    pub commit_t: bool,
    /// If true, quadratic cross terms `h` are decomposed and outer-committed into `u_2`.
    pub commit_h: bool,
    /// Outer commitment matrix rank (`0` if `!commit_t && !commit_h`).
    pub rank_o: usize,
    /// Base `2^digit_bits` for decomposing `t` and/or `h`.
    pub digit_bits: u32,
    /// Balanced base-`2^digit_bits` digits per `Fp61` coefficient (`0` if `!commit_t && !commit_h`).
    pub digits: usize,
    /// Honest squared `l_2` bound on this round's input witness `u` (JL checks `||p||^2 <= 256 in_bound_sq`).
    pub in_bound_sq: u128,
    /// Honest squared `l_2` bound on the next witness (or the sent final `z` on the last round).
    pub out_bound_sq: u128,
    /// Extracted inner Module-SIS squared lift norm `beta_A^2`.
    pub beta_a_sq: u128,
    /// Extracted outer Module-SIS squared lift norm `beta_o^2` (`0` if no outer commit).
    pub beta_o_sq: u128,
}

impl OuterRoundPlan {
    /// Number of quadratic cross terms `h_{a, b}` (`0 <= a <= b < arity`, excluding `(0, 0)`).
    pub const fn num_h(&self) -> usize {
        self.arity * (self.arity + 1) / 2 - 1
    }

    /// Rings of decomposed `t` entering the next witness (`0` if `!commit_t`).
    pub const fn len_t_digits(&self) -> usize {
        if self.commit_t { self.arity * self.rank_a * self.digits } else { 0 }
    }

    /// Rings of decomposed `h` entering the next witness (`0` if `!commit_h`).
    pub const fn len_h_digits(&self) -> usize {
        if self.commit_h { self.num_h() * self.digits } else { 0 }
    }

    /// Witness length exiting this round (`bw` on final round; `bw + len_t + len_h` otherwise).
    pub const fn n_out(&self) -> usize {
        self.bw + self.len_t_digits() + self.len_h_digits()
    }

    /// Number of `Ring71` elements sent in this round (excluding JL projection & final witness).
    pub const fn sent_rings(&self) -> usize {
        let t_sent = if self.commit_t { self.rank_o } else { self.arity * self.rank_a };
        let h_sent = if self.commit_h { self.rank_o } else { self.num_h() };
        t_sent + h_sent + JL_COPIES
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterLabPlan {
    pub tier: SecurityTier,
    pub n0: usize,
    pub in_bound_sq: u128,
    pub rounds: Vec<OuterRoundPlan>,
}

/// Honest `l_2^2` fold growth factor for `z = u_0 + sum_{b=1}^{r-1} c_b u_b` (`c_b` from `tier`'s
/// challenge set: `C_{28, 9}` for `Everyday80`, `C_{30, 11}` for `Standard128`): the factors below
/// are `Everyday80`'s, and `Standard128`'s scale with `||c||_2^2`.
const fn honest_fold_grow_sq(n_in: usize, arity: usize, tier: SecurityTier) -> u128 {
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

/// Exact integer `beta_A^2` for inner matrix `A` under JL-bounded extraction in `Z[X] / Phi_71(X)`
/// for `tier` (`CHAL71_OP2_CEIL = 113` for `Everyday80`, `CHAL71_STD128_OP2_CEIL = 124` for `Standard128`).
pub fn outer_lab_sis_bound_sq_for_tier(
    z_proven_sq: u128,
    in_bound_sq: u128,
    arity: usize,
    tier: SecurityTier,
) -> Option<u128> {
    let u_in_sq = jl_proven_sq(in_bound_sq)?;
    let op2 = tier.chal71_op2_ceil() as u128;
    let l_sq_sum = 1u128.checked_add((arity as u128 - 1).checked_mul(op2 * op2)?)?;
    let fold_in_sq = l_sq_sum.checked_mul(u_in_sq)?;
    let b_fold = ceil_sqrt(fold_in_sq);
    let b_z = ceil_sqrt(z_proven_sq);
    let beta = b_z.checked_add(b_fold)?;
    beta.checked_mul(beta)
}

/// Evaluate a concrete schedule `[(arity, commit_t, commit_h, digit_bits)]` for `tier` using
/// worst-case deterministic `LEASH (ePrint 2026/2898)`-safe decomposition bounds (never applying
/// Gaussian average-case discounts to decomposed digits, which fail on correlated all-ones /
/// outlier neural-network weight blocks).
fn eval_schedule_for_tier(
    n0: usize,
    in_bound_sq: u128,
    spec: &[(usize, bool, bool, u32)],
    tier: SecurityTier,
) -> Option<OuterLabPlan> {
    const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
    // Guard against JL projection or centered lift approaching `p61 / 2`.
    const MAX_BOUND_SQ: u128 = 1u128 << 115;

    let mut rounds = Vec::with_capacity(spec.len());
    let mut n = n0.max(1);
    let mut b_in_sq = in_bound_sq.max(1);

    for (idx, &(arity, commit_t, commit_h, digit_bits)) in spec.iter().enumerate() {
        let is_last = idx + 1 == spec.len();
        if arity < 2 || (is_last && (commit_t || commit_h)) {
            return None;
        }
        let bw = n.div_ceil(arity);
        let grow = honest_fold_grow_sq(n, arity, tier);
        let b_z_sq = b_in_sq.checked_mul(grow)?;
        if b_in_sq >= MAX_BOUND_SQ || b_z_sq >= MAX_BOUND_SQ {
            return None;
        }
        let num_h = arity.checked_mul(arity.checked_add(1)?)? / 2 - 1;
        let (digits, coeff_sq_1) = if commit_t || commit_h {
            if !(2..=62).contains(&digit_bits) {
                return None;
            }
            exact_decomp_params(digit_bits)
        } else {
            (0, 0)
        };

        // Fixed-point iteration for `rank_a` and `rank_o` (monotone, converges in <= 4 steps).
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
            // Strict worst-case deterministic decomposition norm bound (`LEASH 2026/2898`-safe:
            // no 0.55x Gaussian discount that breaks completeness on correlated/all-ones blocks).
            let b_th_sq = (th_rings as u128).checked_mul(DEG71 as u128)?.checked_mul(coeff_sq_1)?;
            out_bound_sq = b_z_sq.checked_add(b_th_sq)?;
            if out_bound_sq >= MAX_BOUND_SQ {
                return None;
            }
            let z_proven_sq = if is_last { out_bound_sq } else { jl_proven_sq(out_bound_sq)? };
            beta_a_sq = outer_lab_sis_bound_sq_for_tier(z_proven_sq, b_in_sq, arity, tier)?;
            if beta_a_sq >= MAX_BETA_SQ {
                return None;
            }
            let new_ra = sis_rank_ring71_for_tier(beta_a_sq, 1, tier);
            let (new_ro, new_bo_sq) = if commit_t || commit_h {
                let bo_sq = z_proven_sq.checked_mul(4)?;
                if bo_sq >= MAX_BETA_SQ {
                    return None;
                }
                (sis_rank_ring71_for_tier(bo_sq, 1, tier), bo_sq)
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
    Some(OuterLabPlan { tier, n0, in_bound_sq, rounds })
}

/// Deterministic estimated wire bytes of an [`OuterLabPlan`] (used for schedule selection).
pub fn estimate_outer_lab_bytes(plan: &OuterLabPlan) -> usize {
    let mut bytes = 0usize;
    for rp in &plan.rounds {
        bytes += rp.sent_rings() * RING71_WIRE_BYTES;
        let p_max_sq = rp.in_bound_sq.saturating_mul(256);
        let p_bits = if p_max_sq <= 1 {
            2
        } else {
            (128 - (p_max_sq - 1).leading_zeros()).div_ceil(2) as usize + 1
        };
        bytes += 1 + (JL_ROWS * plan.tier.jl_reps() * p_bits).div_ceil(8);
    }
    let last = plan.rounds.last().expect("non-empty plan");
    let coeffs = last.bw * DEG71;
    // Honest RMS is ~ (1/2) sqrt(out_bound_sq / coeffs); Golomb-Rice uses ~ log2(rms) + 2.6 bits.
    let avg_sq = (last.out_bound_sq / (coeffs as u128).max(1)).max(1);
    let log_rms_x2 = 128 - (avg_sq - 1).leading_zeros();
    let est_bpc = (log_rms_x2.div_ceil(2) as usize).saturating_add(2);
    bytes += 2 + (coeffs * est_bpc).div_ceil(8);
    bytes
}

impl OuterLabPlan {
    /// Evaluate an explicit `LEASH`-safe schedule `[(arity, commit_t, commit_h, digit_bits)]` for `tier`.
    pub fn from_schedule_for_tier(
        n0: usize,
        in_bound_sq: u128,
        spec: &[(usize, bool, bool, u32)],
        tier: SecurityTier,
    ) -> Option<Self> {
        eval_schedule_for_tier(n0, in_bound_sq, spec, tier)
    }

    /// Choose the byte-optimal `LEASH`-safe schedule for an initial witness of `n0` rings with
    /// squared `l_2` bound `in_bound_sq`, every rank sized for `tier`
    /// (`Everyday80`: `delta_0 <= 1.0045`, `beta = 335`, `97.8`-bit classical / `86.1`-bit quantum
    /// Core-SVP; `Standard128`: `delta_0 <= 1.003409`, `beta = 499`, `145.7`-bit classical /
    /// `128.2`-bit quantum Core-SVP).
    pub fn build_for_tier(n0: usize, in_bound_sq: u128, tier: SecurityTier) -> Option<Self> {
        let mut best: Option<(usize, Self)> = None;
        let mut consider = |spec: &[(usize, bool, bool, u32)]| {
            if let Some(p) = eval_schedule_for_tier(n0, in_bound_sq, spec, tier) {
                let est = estimate_outer_lab_bytes(&p);
                if best.as_ref().is_none_or(|(b, bp)| (est, p.rounds.len()) < (*b, bp.rounds.len())) {
                    best = Some((est, p));
                }
            }
        };

        // 1-round schedules (optimal for tiny witnesses `n0 <= 160`).
        for r0 in [2usize, 3, 4] {
            consider(&[(r0, false, false, 0)]);
        }
        // 2-round schedules (optimal for small/medium witnesses `n0 ~ 160..800`).
        for r0 in [2usize, 3, 4, 6, 8] {
            for b0 in [10u32, 11, 13, 16, 21] {
                for ch0 in [false, true] {
                    for r1 in [2usize, 3, 4] {
                        consider(&[(r0, true, ch0, b0), (r1, false, false, 0)]);
                    }
                }
            }
        }
        // 3-round schedules (optimal for `nv = 14..24` witnesses `n0 ~ 700..10000`).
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
        // 4-round schedules (for large witnesses `n0 >= 4000`, e.g. `SLBZ v2` at `nv = 21..=26`).
        if n0 >= 4000 {
            let r0s: &[usize] = if n0 >= 16_000 { &[8, 12, 16, 24] } else { &[8, 12, 16] };
            let r1s: &[usize] = if n0 >= 16_000 { &[6, 8, 12] } else { &[6, 8] };
            for &r0 in r0s {
                for b0 in [11u32, 13, 16] {
                    for &r1 in r1s {
                        for b1 in [13u32, 16] {
                            for r2 in [3usize, 4] {
                                for b2 in [16u32, 21] {
                                    for ch2 in [false, true] {
                                        for r3 in [2usize, 3] {
                                            consider(&[
                                                (r0, true, true, b0),
                                                (r1, true, true, b1),
                                                (r2, true, ch2, b2),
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
        }
        best.map(|(_, p)| p)
    }

    /// Padded round-0 witness length `arity_0 * bw_0` (the length of an [`OuterQuad`] block layout).
    pub fn round0_padded_len(&self) -> usize {
        self.rounds.first().map_or(0, |r| r.arity * r.bw)
    }

    /// A round-0 witness/linear form is either `n0` rings or already padded to `arity_0 * bw_0`.
    pub fn round0_len_ok(&self, len: usize) -> bool {
        len == self.n0 || len == self.round0_padded_len()
    }

    /// Host-only schedules can exceed the fixed SBF cursor. Recompute the
    /// schedule with its evaluator before allocating a seeded CRS or encoding.
    pub fn fits_olb1_cursor(&self) -> bool {
        use crate::outer_lab_nostd::{OLB_MAX_ROUNDS, eval_schedule_nostd};
        if self.rounds.len() > OLB_MAX_ROUNDS || u32::try_from(self.n0).is_err() {
            return false;
        }
        let mut spec = [(0, false, false, 0); OLB_MAX_ROUNDS];
        for (dst, r) in spec.iter_mut().zip(&self.rounds) {
            *dst = (r.arity, r.commit_t, r.commit_h, r.digit_bits);
        }
        let Some((pods, _)) = eval_schedule_nostd(
            self.n0, self.in_bound_sq, &spec[..self.rounds.len()], self.tier,
        ) else {
            return false;
        };
        self.rounds.iter().zip(&pods).all(|(r, pod)| {
            r.n_in == pod.n_in as usize && r.bw == pod.bw as usize
                && r.rank_a == pod.rank_a as usize && r.rank_o == pod.rank_o as usize
                && r.digit_bits == pod.digit_bits && r.digits == pod.digits as usize
                && r.in_bound_sq == pod.in_bound_sq() && r.out_bound_sq == pod.out_bound_sq()
        })
    }

    /// Encode the plan descriptor for transcript binding.
    pub fn transcript_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 + self.rounds.len() * 54 + 1);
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
        // The tier: no byte for tier `0` (`Everyday80`), the tier's number after the rounds for any
        // other. The round count ahead of the rounds makes the two readings distinct, and
        // `outer_lab_nostd::encode_plan_transcript_bytes` writes the same bytes.
        if self.tier != SecurityTier::Everyday80 {
            out.push(self.tier as u8);
        }
        out
    }
}

// ---------------------------------------------------------------------------------------------
// Per-round independent CRS matrices.

pub struct OuterRoundCrs {
    /// Inner commitment matrix `A` (`rank_a` rows x `bw` cols).
    pub a_mat: Vec<Vec<Ring71Ntt>>,
    /// Outer commitment matrix `B_t` for `G^{-1}(t)` (`rank_o` rows x `len_t_digits` cols; empty if `!commit_t`).
    pub b_t_mat: Vec<Vec<Ring71Ntt>>,
    /// Outer commitment matrix `B_h` for `G^{-1}(h)` (`rank_o` rows x `len_h_digits` cols; empty if `!commit_h`).
    pub b_h_mat: Vec<Vec<Ring71Ntt>>,
}

pub struct OuterLabCrs {
    pub rounds: Vec<OuterRoundCrs>,
}

fn sample_ring71_matrix(rng: &mut XofRng, rows: usize, cols: usize) -> Vec<Vec<Ring71Ntt>> {
    if rows == 0 || cols == 0 {
        return Vec::new();
    }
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

fn absorb_ntt_elem<T: WordChannel>(tr: &mut T, domain: &[u8], elem: &Ring71Ntt) {
    tr.absorb_words(domain, &elem.0.map(|fp| fp.value()));
}

fn absorb_ring71_matrix<T: WordChannel>(tr: &mut T, domain: &[u8], mat: &[Vec<Ring71Ntt>]) {
    let rows = mat.len();
    let cols = mat.first().map_or(0, Vec::len);
    tr.absorb_words(domain, &[rows as u64, cols as u64]);
    for row in mat {
        tr.absorb_words(domain, &[row.len() as u64]);
        for elem in row {
            absorb_ntt_elem(tr, domain, elem);
        }
    }
}

impl OuterLabCrs {
    pub fn setup(plan: &OuterLabPlan, seed: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(seed);
        let rounds = plan
            .rounds
            .iter()
            .map(|rp| {
                let a_mat = sample_ring71_matrix(&mut rng, rp.rank_a, rp.bw);
                let b_t_mat = if rp.commit_t {
                    sample_ring71_matrix(&mut rng, rp.rank_o, rp.len_t_digits())
                } else {
                    Vec::new()
                };
                let b_h_mat = if rp.commit_h {
                    sample_ring71_matrix(&mut rng, rp.rank_o, rp.len_h_digits())
                } else {
                    Vec::new()
                };
                OuterRoundCrs { a_mat, b_t_mat, b_h_mat }
            })
            .collect();
        Self { rounds }
    }

    /// Absorb a canonical, length-prefixed encoding of every round matrix in this CRS.
    pub fn absorb_into<T: WordChannel>(&self, tr: &mut T) {
        tr.absorb_words(b"olab/crs/rounds", &[self.rounds.len() as u64]);
        for (rnd, rcrs) in self.rounds.iter().enumerate() {
            tr.absorb_words(b"olab/crs/round-idx", &[rnd as u64]);
            absorb_ring71_matrix(tr, b"olab/crs/a", &rcrs.a_mat);
            absorb_ring71_matrix(tr, b"olab/crs/bt", &rcrs.b_t_mat);
            absorb_ring71_matrix(tr, b"olab/crs/bh", &rcrs.b_h_mat);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Proof structs & wire codec.

/// Commitment message for `t`: either outer commitment `u_1` or direct `arity` inner commitments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TCommitMsg {
    Outer(Ring71Commit),
    Direct(Vec<Ring71Commit>),
}

/// Cross-term message for `h`: either outer commitment `u_2` or direct `num_h` elements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HCommitMsg {
    Outer(Ring71Commit),
    Direct(Vec<Ring71Coeff>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterJlMsg {
    /// Packed integer projection `p = Pi u` (256 signed integers via `pack_wide`).
    pub projection: Vec<u8>,
    /// `JL_COPIES = 3` trace elements `v_t = <l_tr_t, u>` (with `Tr(v_t) == target_t`).
    pub trace_elems: [Ring71Coeff; JL_COPIES],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterRoundProof {
    pub t_msg: TCommitMsg,
    pub jl: OuterJlMsg,
    pub h_msg: HCommitMsg,
    /// `[HKKTW26]` challenge-selection nonce in `0..tier.fold_max_trials()` bound before `sample_fold_chals`.
    pub fold_nonce: u8,
}

/// An `OuterLab` argument of knowledge. It is NOT zero-knowledge: every round publishes the integer
/// JL projection `p = Pi u` and the trace elements `<l_t, u>` of its witness `u`, the last round
/// publishes its inner commitments `t_b = A u_b`, cross terms `h` and the folded witness `z`, and
/// non-final outer commitments carry no hiding randomness. Callers that need privacy must only
/// feed it witnesses that are themselves simulatable (e.g. rejection-sampled masked openings).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterLabProof {
    pub rounds: Vec<OuterRoundProof>,
    /// Canonical Golomb-Rice / flat-fallback encoding of final witness `z`.
    pub final_witness: Vec<u8>,
}

impl OuterLabProof {
    pub fn wire_bytes(&self) -> usize {
        let mut n = 0usize;
        for r in &self.rounds {
            n += match &r.t_msg {
                TCommitMsg::Outer(c) => c.len() * RING71_WIRE_BYTES,
                TCommitMsg::Direct(cs) => cs.iter().map(Vec::len).sum::<usize>() * RING71_WIRE_BYTES,
            };
            n += r.jl.projection.len() + JL_COPIES * RING71_WIRE_BYTES;
            n += match &r.h_msg {
                HCommitMsg::Outer(c) => c.len() * RING71_WIRE_BYTES,
                HCommitMsg::Direct(hs) => hs.len() * RING71_WIRE_BYTES,
            };
            n += 1;
        }
        n + self.final_witness.len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        for r in &self.rounds {
            match &r.t_msg {
                TCommitMsg::Outer(c) => {
                    for e in c {
                        out.extend_from_slice(&e.to_wire_bytes());
                    }
                }
                TCommitMsg::Direct(cs) => {
                    for c in cs {
                        for e in c {
                            out.extend_from_slice(&e.to_wire_bytes());
                        }
                    }
                }
            }
            out.extend_from_slice(&r.jl.projection);
            for e in &r.jl.trace_elems {
                out.extend_from_slice(&e.to_wire_bytes());
            }
            match &r.h_msg {
                HCommitMsg::Outer(c) => {
                    for e in c {
                        out.extend_from_slice(&e.to_wire_bytes());
                    }
                }
                HCommitMsg::Direct(hs) => {
                    for e in hs {
                        out.extend_from_slice(&e.to_wire_bytes());
                    }
                }
            }
            out.push(r.fold_nonce);
        }
        out.extend_from_slice(&self.final_witness);
        debug_assert_eq!(out.len(), self.wire_bytes());
        out
    }

    pub fn from_bytes(plan: &OuterLabPlan, mut bytes: &[u8]) -> Option<Self> {
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = b.split_at_checked(n)?;
            *b = tail;
            Some(head)
        }
        fn take_ring(b: &mut &[u8]) -> Option<Ring71Coeff> {
            Ring71Coeff::from_wire_bytes(take(b, RING71_WIRE_BYTES)?.try_into().ok()?)
        }
        fn take_commit(b: &mut &[u8], rank: usize) -> Option<Ring71Commit> {
            (0..rank).map(|_| take_ring(b)).collect()
        }

        let mut rounds = Vec::with_capacity(plan.rounds.len());
        for rp in &plan.rounds {
            let t_msg = if rp.commit_t {
                TCommitMsg::Outer(take_commit(&mut bytes, rp.rank_o)?)
            } else {
                let mut cs = Vec::with_capacity(rp.arity);
                for _ in 0..rp.arity {
                    cs.push(take_commit(&mut bytes, rp.rank_a)?);
                }
                TCommitMsg::Direct(cs)
            };
            let width = *bytes.first()? as usize;
            if !(2..=crate::jl::WIDE_MAX_BITS as usize).contains(&width) {
                return None;
            }
            let proj_len = 1 + (JL_ROWS * plan.tier.jl_reps() * width).div_ceil(8);
            let projection = take(&mut bytes, proj_len)?.to_vec();
            let trace_elems = [take_ring(&mut bytes)?, take_ring(&mut bytes)?, take_ring(&mut bytes)?];
            let h_msg = if rp.commit_h {
                HCommitMsg::Outer(take_commit(&mut bytes, rp.rank_o)?)
            } else {
                HCommitMsg::Direct((0..rp.num_h()).map(|_| take_ring(&mut bytes)).collect::<Option<_>>()?)
            };
            let fold_nonce = *take(&mut bytes, 1)?.first()?;
            if fold_nonce >= plan.tier.fold_max_trials() {
                return None;
            }
            rounds.push(OuterRoundProof {
                t_msg,
                jl: OuterJlMsg { projection, trace_elems },
                h_msg,
                fold_nonce,
            });
        }
        let last = plan.rounds.last()?;
        let count = last.bw.checked_mul(DEG71)?;
        if unpack_l2_witness(bytes, count).is_none() {
            return None;
        }
        let final_witness = bytes.to_vec();
        Some(Self { rounds, final_witness })
    }
}

/// Extra `Fp61` linear functionals checked jointly inside round 0's `JL_COPIES = 3` trace rings
/// (zero extra wire bytes).
pub struct ExtraTrace {
    /// Starting ring offset inside round 0's witness `u`.
    pub offset_rings: usize,
    /// Flat `Fp61` coefficient weights (`weights[t].len() <= (u.len() - offset_rings) * 70`).
    pub weights: [Vec<Fp>; JL_COPIES],
    /// Target `Fp61` values added to `<beta_t, p_0>`.
    pub targets: [Fp; JL_COPIES],
}

/// Block-periodic quadratic form for `OuterLab`: every block's quad region holds `groups` chunks of
/// `chunk` rings at local offsets `[k * chunk, (k + 1) * chunk)`, and
/// `beta(x, y) = sum_{(gx, gy, s)} s * <x[gx], y[gy]>` (ring inner products of those chunks).
///
/// A claim `<l, u> + w * sum_b beta(u_b, u_b) = rhs` folds exactly like the linear claim: the
/// combined cross terms `H_{a,a} = <l_a, u_a> + w beta(u_a, u_a)` and
/// `H_{a,b} = <l_a, u_b> + <l_b, u_a> + w (beta(u_a, u_b) + beta(u_b, u_a))` (LaBRADOR's garbage
/// `g_{a,b}` merged into the existing `h_{a,b}` slots, so no extra wire elements) satisfy
/// `<l_f, z> + w beta(z, z) = rhs + sum_{a >= 1} (c_a^2 - 1) H_{a,a} + sum_{a < b} c_a c_b H_{a,b}`
/// for `z = sum_b c_b u_b`. Soundness: this is the same degree-2 identity in the fold challenges as
/// the linear-only fold, so the per-round Schwartz-Zippel term `2 / |C|` already accounted for in
/// [`crate::ring71::slb_soundness_terms`] is unchanged; the quadratic is carried to the next round
/// with the same weight `w` (equation 0 keeps weight 1), not re-randomised, so it adds no new
/// union-bound term. The final round checks `<l_f, z> + w beta(z, z)` on the `z` sent in the clear.
/// Between rounds the next witness (and its linear form) is permuted so the quad region of `z` (group `k` at
/// `z[k l_r .. (k + 1) l_r]`) lands at local offsets `[k l_{r+1}, (k + 1) l_{r+1})` of every
/// next-round block, `l_{r+1} = l_r / arity_{r+1}`; all other rings stream in order into the
/// remaining local slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterQuad {
    pub groups: usize,
    /// Round-0 per-block chunk length `l_0`; round `r >= 1` uses `l_r = l_{r-1} / arity_r` (exact).
    pub chunk0: usize,
    pub pairs: Vec<(usize, usize, Ring71Coeff)>,
}

/// A quadratic claim: `<l, u> + weight * sum_b beta(u_b, u_b) = rhs` (round-0 witness `u` already in block layout).
pub struct OuterQuadClaim<'a> {
    pub quad: &'a OuterQuad,
    pub weight: Ring71Coeff,
}

impl OuterQuad {
    /// Per-round chunk lengths `l_r`, or `None` if the pattern does not fit `plan`.
    fn chunks(&self, plan: &OuterLabPlan) -> Option<Vec<usize>> {
        if self.groups == 0 || plan.rounds.is_empty() || self.pairs.iter().any(|&(a, b, _)| a >= self.groups || b >= self.groups) {
            return None;
        }
        let mut out = Vec::with_capacity(plan.rounds.len());
        let mut l = self.chunk0;
        for (r, rp) in plan.rounds.iter().enumerate() {
            if r > 0 {
                if l % rp.arity != 0 {
                    return None;
                }
                l /= rp.arity;
            }
            if l == 0 || self.groups.checked_mul(l)? > rp.bw {
                return None;
            }
            out.push(l);
        }
        Some(out)
    }

    /// `chunk0 % prod_{r >= 1} arity_r == 0`, every round `groups * l_r <= bw_r`, `l_r >= 1`,
    /// `groups > 0`, pair indices `< groups`.
    pub fn fits(&self, plan: &OuterLabPlan) -> bool {
        self.chunks(plan).is_some()
    }

    /// Position of (group `group`, element `i < arity_0 * chunk0`) inside the padded round-0 witness:
    /// block `i / chunk0`, local offset `group * chunk0 + i % chunk0`.
    pub fn round0_quad_index(&self, plan: &OuterLabPlan, group: usize, i: usize) -> usize {
        let bw = plan.rounds[0].bw;
        (i / self.chunk0) * bw + group * self.chunk0 + i % self.chunk0
    }

    /// Position of the `j`-th non-quad ring inside the padded round-0 witness (`arity_0 * bw_0`
    /// rings): non-quad rings stream in order into the local slots `[groups * chunk0, bw_0)` of
    /// blocks `0, 1, 2, ...`.
    pub fn round0_rest_index(&self, plan: &OuterLabPlan, j: usize) -> usize {
        let bw = plan.rounds[0].bw;
        let q = self.groups * self.chunk0;
        let rest_per = bw - q;
        (j / rest_per) * bw + q + j % rest_per
    }
}

/// Precomputed per-proof form of an [`OuterQuadClaim`].
struct QuadRt {
    groups: usize,
    pairs: Vec<(usize, usize, Ring71Ntt)>,
    weight: Ring71Ntt,
    chunks: Vec<usize>,
}

impl QuadRt {
    fn new(claim: &OuterQuadClaim, plan: &OuterLabPlan) -> Option<Self> {
        let chunks = claim.quad.chunks(plan)?;
        Some(Self {
            groups: claim.quad.groups,
            pairs: claim.quad.pairs.iter().map(|&(a, b, s)| (a, b, s.to_ntt())).collect(),
            weight: claim.weight.to_ntt(),
            chunks,
        })
    }

    /// `beta_l(x, y)` for blocks `x`, `y` (chunk length `l`).
    fn beta(&self, l: usize, x: &[Ring71Ntt], y: &[Ring71Ntt]) -> Ring71Acc {
        let mut acc = Ring71Acc::ZERO;
        for &(gx, gy, ref s) in &self.pairs {
            let d = dot71(&x[gx * l..(gx + 1) * l], &y[gy * l..(gy + 1) * l]).to_ntt();
            acc.add_assign(&s.mul(&d));
        }
        acc
    }

    /// Add `w * G_{a,b}` into the linear cross terms `hs` (ordering of [`compute_h`]).
    fn add_cross(&self, rnd: usize, hs: &mut [Ring71Coeff], u: &[Ring71Ntt], bw: usize, arity: usize) {
        let l = self.chunks[rnd];
        let blk = |a: usize| &u[a * bw..(a + 1) * bw];
        let mut idx = 0usize;
        for a in 1..arity {
            let g = self.beta(l, blk(a), blk(a)).reduce().to_ntt();
            hs[idx] = hs[idx].add(&self.weight.mul(&g).reduce());
            idx += 1;
        }
        for a in 0..arity {
            for b in (a + 1)..arity {
                let mut g = self.beta(l, blk(a), blk(b));
                g.add_assign(&self.beta(l, blk(b), blk(a)));
                let g = g.reduce().to_ntt();
                hs[idx] = hs[idx].add(&self.weight.mul(&g).reduce());
                idx += 1;
            }
        }
    }

    /// `w * beta_{l_last}(z, z)` for the final folded witness.
    fn final_term(&self, z: &[Ring71Ntt]) -> Ring71Coeff {
        let l = *self.chunks.last().unwrap();
        let b = self.beta(l, z, z).reduce().to_ntt();
        self.weight.mul(&b).reduce()
    }

    /// Permute round `rnd`'s natural next witness (or linear form) into round `rnd + 1`'s block layout.
    fn scatter<T: Copy>(&self, rnd: usize, v: &[T], zero: T, arity: usize, bw: usize) -> Vec<T> {
        let l_src = self.chunks[rnd];
        let l = self.chunks[rnd + 1];
        debug_assert_eq!(l_src, l * arity);
        let q = self.groups * l_src;
        let mut out = vec![zero; arity * bw];
        for k in 0..self.groups {
            for b in 0..arity {
                let src = k * l_src + b * l;
                let dst = b * bw + k * l;
                out[dst..dst + l].copy_from_slice(&v[src..src + l]);
            }
        }
        let ql = self.groups * l;
        let rest_per = bw - ql;
        for (j, &x) in v[q..].iter().enumerate() {
            out[(j / rest_per) * bw + ql + j % rest_per] = x;
        }
        out
    }
}

fn absorb_quad<T: WordChannel>(tr: &mut T, claim: &OuterQuadClaim) {
    let q = claim.quad;
    tr.absorb_words(b"olab/quad-shape", &[round_word(q.groups, q.chunk0)]);
    tr.absorb_words(b"olab/quad-pairs", &[q.pairs.len() as u64]);
    for &(a, b, s) in &q.pairs {
        tr.absorb_words(b"olab/quad-pair", &[round_word(a, b)]);
        tr.absorb_bytes(b"olab/quad-scale", &s.to_wire_bytes());
    }
    tr.absorb_bytes(b"olab/quad-weight", &claim.weight.to_wire_bytes());
}

// ---------------------------------------------------------------------------------------------
// Core helpers.

pub(crate) fn commit_mat(mat: &[Vec<Ring71Ntt>], v: &[Ring71Ntt]) -> Ring71Commit {
    par::map_range(mat.len(), 1, |r| dot71(&mat[r][..v.len()], v))
}

pub(crate) fn rings_l2_sq(rings: &[Ring71Coeff]) -> u128 {
    par::fold_range(
        rings.len(),
        64,
        || 0u128,
        |acc, i| {
            let mut r_sq = 0u128;
            for &c in &rings[i].0 {
                let v = centered_fp(c) as i128;
                r_sq = r_sq.saturating_add((v * v) as u128);
            }
            acc.saturating_add(r_sq)
        },
        u128::saturating_add,
    )
}

fn absorb_fold_nonce<T: WordChannel>(tr: &mut T, rnd: usize, fold_nonce: u8) {
    let mut buf = [0u8; 5];
    buf[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
    buf[4] = fold_nonce;
    tr.absorb_bytes(b"olab/fold-nonce", &buf);
}

fn decompose_vec(elems: &[Ring71Coeff], bits: u32, digits: usize) -> Vec<Ring71Coeff> {
    let mut out = vec![Ring71Coeff::ZERO; elems.len() * digits];
    for (i, e) in elems.iter().enumerate() {
        decompose_balanced71_into(e, bits, &mut out[i * digits..(i + 1) * digits]);
    }
    out
}

/// [`round_label`] as one word (`rnd` in the low half, `sub` in the high half).
fn round_word(rnd: usize, sub: usize) -> u64 {
    u64::from_le_bytes(round_label(rnd, sub))
}

fn round_label(rnd: usize, sub: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
    out[4..].copy_from_slice(&(sub as u32).to_le_bytes());
    out
}

fn absorb_t_msg<T: WordChannel>(tr: &mut T, rnd: usize, msg: &TCommitMsg) {
    match msg {
        TCommitMsg::Outer(c) => {
            tr.absorb_words(b"olab/u1-rnd", &[round_word(rnd, c.len())]);
            for e in c {
                tr.absorb_bytes(b"olab/u1", &e.to_wire_bytes());
            }
        }
        TCommitMsg::Direct(cs) => {
            tr.absorb_words(b"olab/t-rnd", &[round_word(rnd, cs.len())]);
            for c in cs {
                for e in c {
                    tr.absorb_bytes(b"olab/t", &e.to_wire_bytes());
                }
            }
        }
    }
}

fn absorb_h_msg<T: WordChannel>(tr: &mut T, rnd: usize, msg: &HCommitMsg) {
    match msg {
        HCommitMsg::Outer(c) => {
            tr.absorb_words(b"olab/u2-rnd", &[round_word(rnd, c.len())]);
            for e in c {
                tr.absorb_bytes(b"olab/u2", &e.to_wire_bytes());
            }
        }
        HCommitMsg::Direct(hs) => {
            tr.absorb_words(b"olab/h-rnd", &[round_word(rnd, hs.len())]);
            for e in hs {
                tr.absorb_bytes(b"olab/h", &e.to_wire_bytes());
            }
        }
    }
}

fn sample_fold_chals<T: WordChannel>(tr: &mut T, rnd: usize, arity: usize, tier: SecurityTier) -> Vec<Ring71Ntt> {
    let mut cs = Vec::with_capacity(arity);
    cs.push(Ring71Coeff::one().to_ntt());
    for b in 1..arity {
        cs.push(sample_chal71_for_tier(tr, b"olab/fold", &round_label(rnd, b), tier).to_ntt());
    }
    cs
}

fn lane_of_functional71(w: &[Fp]) -> Vec<Ring71Ntt> {
    debug_assert_eq!(w.len() % DEG71, 0);
    let n = w.len() / DEG71;
    par::map_range(n, 32, |i| {
        let chunk: &[Fp; DEG71] = w[i * DEG71..(i + 1) * DEG71].try_into().unwrap();
        Ring71Coeff::coeff_dual(chunk).to_ntt()
    })
}

fn compute_h(lane: &[Ring71Ntt], u: &[Ring71Ntt], bw: usize, arity: usize) -> Vec<Ring71Coeff> {
    let mut out = Vec::with_capacity(arity * (arity + 1) / 2 - 1);
    // Diagonal terms `h_{a, a} = <l_a, u_a>` for `1 <= a < arity`.
    for a in 1..arity {
        out.push(dot71(&lane[a * bw..(a + 1) * bw], &u[a * bw..(a + 1) * bw]));
    }
    // Off-diagonal symmetric terms `h_{a, b} = <l_a, u_b> + <l_b, u_a>` for `0 <= a < b < arity`.
    for a in 0..arity {
        for b in (a + 1)..arity {
            let mut acc = dot71_acc(&lane[a * bw..(a + 1) * bw], &u[b * bw..(b + 1) * bw]);
            acc.add_assign(&dot71_acc(&lane[b * bw..(b + 1) * bw], &u[a * bw..(a + 1) * bw]));
            out.push(acc.reduce());
        }
    }
    out
}

/// Evaluate `<l_f, z>` from `rhs`, `h` and challenges `c_0 = 1, c_1..c_{r-1}`:
/// `rhs + sum_{a=1}^{r-1} (c_a^2 - 1) h_{a,a} + sum_{0 <= a < b < r} c_a c_b h_{a,b}`.
fn eval_folded_rhs(rhs: &Ring71Coeff, h: &[Ring71Coeff], cs: &[Ring71Ntt]) -> Ring71Coeff {
    let arity = cs.len();
    let one_ntt = Ring71Coeff::one().to_ntt();
    let mut acc = Ring71Acc::ZERO;
    let mut idx = 0usize;
    for a in 1..arity {
        let ca2_m1 = cs[a].mul(&cs[a]).reduce().to_ntt().sub(&one_ntt);
        acc.add_assign(&ca2_m1.mul(&h[idx].to_ntt()));
        idx += 1;
    }
    for a in 0..arity {
        for b in (a + 1)..arity {
            let cab = if a == 0 { cs[b] } else { cs[a].mul(&cs[b]).reduce().to_ntt() };
            acc.add_assign(&cab.mul(&h[idx].to_ntt()));
            idx += 1;
        }
    }
    rhs.add(&acc.reduce())
}

/// Fold `r` blocks `u_0..u_{r-1}` with `c_0 = 1, c_1..c_{r-1}` into `z` (`bw` elements).
fn fold_blocks(u: &[Ring71Ntt], bw: usize, cs: &[Ring71Ntt]) -> Vec<Ring71Coeff> {
    let arity = cs.len();
    par::map_range(bw, 4, |j| {
        let mut acc = [0u128; NTT71_LEN];
        for b in 1..arity {
            let cb = &cs[b];
            let ub = &u[b * bw + j];
            for s in 0..NTT71_LEN {
                acc[s] += cb.0[s].value() as u128 * ub.0[s].value() as u128;
            }
        }
        let mut sum_acc = Ring71Acc(acc.map(Fp::from_u128));
        sum_acc.add_assign(&Ring71Acc(u[j].0));
        sum_acc.reduce()
    })
}

/// Fold linear form `lane` alone (used on the final round).
pub(crate) fn fold_lane_only(lane: &[Ring71Ntt], bw: usize, cs: &[Ring71Ntt]) -> Vec<Ring71Ntt> {
    let arity = cs.len();
    par::map_range(bw, 4, |j| {
        let mut acc = [0u128; NTT71_LEN];
        for b in 1..arity {
            let cb = &cs[b];
            let lb = &lane[b * bw + j];
            for s in 0..NTT71_LEN {
                acc[s] += cb.0[s].value() as u128 * lb.0[s].value() as u128;
            }
        }
        let mut sum_acc = Ring71Acc(acc.map(Fp::from_u128));
        sum_acc.add_assign(&Ring71Acc(lane[j].0));
        sum_acc.reduce().to_ntt()
    })
}

/// Fused `lane_f + sum_{row < rank_a} alpha_a[row] * A[row]` in ONE CRT reduction + forward transform
/// per column `j < bw`, plus the `g_t` and `g_h` portions of `lane_next`!
#[allow(clippy::too_many_arguments)]
fn build_next_lane(
    rcrs: &OuterRoundCrs,
    rp: &OuterRoundPlan,
    lane: &[Ring71Ntt],
    rhs: &Ring71Coeff,
    t_msg: &TCommitMsg,
    h_msg: &HCommitMsg,
    cs: &[Ring71Ntt],
    alpha: &Ring71Ntt,
    pending: Option<&mut crate::verifier::setup::Trace>,
) -> (Vec<Ring71Ntt>, Ring71Coeff) {
    let bw = rp.bw;
    let arity = rp.arity;
    let one_ntt = Ring71Coeff::one().to_ntt();

    let mut cur = *alpha;
    let mut next_pow = || {
        let w = cur;
        cur = cur.mul(alpha).reduce().to_ntt();
        w
    };

    // Equation 0 (weight 1): folded linear relation.
    //   If `commit_h`: `<lane_f, z> - sum (c_a^2 - 1) G(g_h[a,a]) - sum (c_a c_b) G(g_h[a,b]) = rhs`
    //   Else:          `<lane_f, z> = eval_folded_rhs(rhs, h, cs)`.
    let mut rhs_next = match h_msg {
        HCommitMsg::Outer(_) => *rhs,
        HCommitMsg::Direct(hs) => eval_folded_rhs(rhs, hs, cs),
    };

    // Equations `1..=rank_a`: `A z - sum_b c_b t_b = 0`.
    let alpha_a: Vec<Ring71Ntt> = (0..rp.rank_a).map(|_| next_pow()).collect();
    if let TCommitMsg::Direct(ts) = t_msg {
        // `A z = sum_b c_b t_b` => move RHS `sum_r alpha_a[r] * (sum_b c_b t_b[r])` to `rhs_next`.
        let mut acc = Ring71Acc::ZERO;
        for r in 0..rp.rank_a {
            let mut t_fold = Ring71Acc(ts[0][r].to_ntt().0);
            for b in 1..arity {
                t_fold.add_assign(&cs[b].mul(&ts[b][r].to_ntt()));
            }
            let tf_ntt = t_fold.reduce().to_ntt();
            acc.add_assign(&alpha_a[r].mul(&tf_ntt));
        }
        rhs_next = rhs_next.add(&acc.reduce());
    }

    // Equations for outer commitment `B_t g_t = u_1` (if `commit_t`).
    let alpha_bt: Vec<Ring71Ntt> = if let TCommitMsg::Outer(u1) = t_msg {
        let mut acc = Ring71Acc::ZERO;
        let ws: Vec<Ring71Ntt> = (0..rp.rank_o)
            .map(|r| {
                let w = next_pow();
                acc.add_assign(&w.mul(&u1[r].to_ntt()));
                w
            })
            .collect();
        rhs_next = rhs_next.add(&acc.reduce());
        ws
    } else {
        Vec::new()
    };

    // Equations for outer commitment `B_h g_h = u_2` (if `commit_h`).
    let alpha_bh: Vec<Ring71Ntt> = if let HCommitMsg::Outer(u2) = h_msg {
        let mut acc = Ring71Acc::ZERO;
        let ws: Vec<Ring71Ntt> = (0..rp.rank_o)
            .map(|r| {
                let w = next_pow();
                acc.add_assign(&w.mul(&u2[r].to_ntt()));
                w
            })
            .collect();
        rhs_next = rhs_next.add(&acc.reduce());
        ws
    } else {
        Vec::new()
    };

    let radix: Vec<Fp> = if rp.digits > 0 {
        (0..rp.digits).map(|d| Fp::new(1u64 << (rp.digit_bits as usize * d))).collect()
    } else {
        Vec::new()
    };

    let len_t = if rp.commit_t { rp.len_t_digits() } else { 0 };
    let len_h = if rp.commit_h { rp.len_h_digits() } else { 0 };

    let neg_ca: Vec<Ring71Ntt> = if rp.commit_t {
        (0..arity)
            .flat_map(|b| {
                let cb = cs[b];
                let aa = &alpha_a;
                (0..rp.rank_a).map(move |r| {
                    let prod = if b == 0 { aa[r] } else { cb.mul(&aa[r]).reduce().to_ntt() };
                    Ring71Ntt::ZERO.sub(&prod)
                })
            })
            .collect()
    } else {
        Vec::new()
    };

    let neg_hc: Vec<Ring71Ntt> = if rp.commit_h {
        let mut v = Vec::with_capacity(rp.num_h());
        for a in 1..arity {
            let ca2_m1 = cs[a].mul(&cs[a]).reduce().to_ntt().sub(&one_ntt);
            v.push(Ring71Ntt::ZERO.sub(&ca2_m1));
        }
        for a in 0..arity {
            for b in (a + 1)..arity {
                let cab = if a == 0 { cs[b] } else { cs[a].mul(&cs[b]).reduce().to_ntt() };
                v.push(Ring71Ntt::ZERO.sub(&cab));
            }
        }
        v
    } else {
        Vec::new()
    };

    // Single parallel pass covering `z`, `g_t`, and `g_h` together (one thread-pool dispatch!).
    let n_out = bw + len_t + len_h;
    debug_assert_eq!(n_out, rp.n_out());
    let defer = pending.is_some();
    let lane_next: Vec<Ring71Ntt> = par::map_range(n_out, 4, |idx| {
        if idx < bw {
            let mut acc = [0u128; NTT71_LEN];
            let mut out = Ring71Acc(lane[idx].0);
            let mut cnt = 0usize;
            for b in 1..arity {
                let cb = &cs[b];
                let lb = &lane[b * bw + idx];
                for s in 0..NTT71_LEN {
                    acc[s] += cb.0[s].value() as u128 * lb.0[s].value() as u128;
                }
                cnt += 1;
                if cnt % 32 == 0 {
                    for s in 0..NTT71_LEN {
                        out.0[s] += Fp::from_u128(acc[s]);
                        acc[s] = 0;
                    }
                }
            }
            if !defer {
                for r in 0..rp.rank_a {
                    let ar = &rcrs.a_mat[r][idx];
                    let wr = &alpha_a[r];
                    for s in 0..NTT71_LEN {
                        acc[s] += ar.0[s].value() as u128 * wr.0[s].value() as u128;
                    }
                    cnt += 1;
                    if cnt % 32 == 0 {
                        for s in 0..NTT71_LEN {
                            out.0[s] += Fp::from_u128(acc[s]);
                            acc[s] = 0;
                        }
                    }
                }
            }
            for s in 0..NTT71_LEN {
                out.0[s] += Fp::from_u128(acc[s]);
            }
            out.reduce().to_ntt()
        } else if idx < bw + len_t {
            let col = idx - bw;
            let ring_idx = col / rp.digits;
            let d = col % rp.digits;
            let mut acc = [0u128; NTT71_LEN];
            if !defer {
                for o in 0..rp.rank_o {
                    let bo = &rcrs.b_t_mat[o][col];
                    let wo = &alpha_bt[o];
                    for s in 0..NTT71_LEN {
                        acc[s] += bo.0[s].value() as u128 * wo.0[s].value() as u128;
                    }
                }
            }
            let mut out = Ring71Acc(acc.map(Fp::from_u128));
            out.add_assign(&Ring71Acc(neg_ca[ring_idx].scale_fp(radix[d]).0));
            out.reduce().to_ntt()
        } else {
            let col = idx - bw - len_t;
            let ring_idx = col / rp.digits;
            let d = col % rp.digits;
            let mut acc = [0u128; NTT71_LEN];
            if !defer {
                for o in 0..rp.rank_o {
                    let bo = &rcrs.b_h_mat[o][col];
                    let wo = &alpha_bh[o];
                    for s in 0..NTT71_LEN {
                        acc[s] += bo.0[s].value() as u128 * wo.0[s].value() as u128;
                    }
                }
            }
            let mut out = Ring71Acc(acc.map(Fp::from_u128));
            out.add_assign(&Ring71Acc(neg_hc[ring_idx].scale_fp(radix[d]).0));
            out.reduce().to_ntt()
        }
    });

    if let Some(trace) = pending {
        trace.weights.push([alpha_a, alpha_bt, alpha_bh]);
    }
    (lane_next, rhs_next)
}

// ---------------------------------------------------------------------------------------------
// Staged Prover & Verifier (supports round-0 PCS constraint batching with merged JL + extra traces).

/// Prover state after committing round 0's witness `u` (before round 0's JL and `alpha_0`).
pub struct OuterCommitted {
    pub u_coeff: Vec<Ring71Coeff>,
    pub u_ntt: Vec<Ring71Ntt>,
    pub t_msg: TCommitMsg,
    pub g_t_coeff: Vec<Ring71Coeff>,
}

/// Step 1 (Prover): commit round 0's witness `u` (`u.len() == plan.n0`), absorb `plan` and `t_msg`.
pub fn commit_round0<T: WordChannel>(
    crs: &OuterLabCrs,
    plan: &OuterLabPlan,
    tr: &mut T,
    witness: Vec<Ring71Coeff>,
) -> OuterCommitted {
    assert!(plan.round0_len_ok(witness.len()), "round-0 witness must have n0 or arity_0 * bw_0 rings");
    let rp = plan.rounds[0];
    let rcrs = &crs.rounds[0];
    let mut u_coeff = witness;
    u_coeff.resize(rp.arity * rp.bw, Ring71Coeff::ZERO);
    let u_ntt: Vec<Ring71Ntt> = par::map_range(u_coeff.len(), 32, |i| u_coeff[i].to_ntt());

    let blocks_t: Vec<Ring71Commit> =
        (0..rp.arity).map(|b| commit_mat(&rcrs.a_mat, &u_ntt[b * rp.bw..(b + 1) * rp.bw])).collect();
    let (t_msg, g_t_coeff) = if rp.commit_t {
        let flat_t: Vec<Ring71Coeff> = blocks_t.into_iter().flatten().collect();
        let g_t = decompose_vec(&flat_t, rp.digit_bits, rp.digits);
        let g_t_ntt: Vec<Ring71Ntt> = par::map_range(g_t.len(), 32, |i| g_t[i].to_ntt());
        let u1 = commit_mat(&rcrs.b_t_mat, &g_t_ntt);
        (TCommitMsg::Outer(u1), g_t)
    } else {
        (TCommitMsg::Direct(blocks_t), Vec::new())
    };
    tr.absorb_bytes(b"olab/plan", &plan.transcript_bytes());
    absorb_t_msg(tr, 0, &t_msg);
    OuterCommitted { u_coeff, u_ntt, t_msg, g_t_coeff }
}

/// Step 1 (Verifier): check round 0's commitment shape and absorb `plan` and `t_msg`.
pub fn absorb_round0_commit<T: WordChannel>(
    plan: &OuterLabPlan,
    tr: &mut T,
    proof: &OuterLabProof,
) -> Result<(), TailError> {
    if proof.rounds.len() != plan.rounds.len() || plan.rounds.is_empty() {
        return Err(TailError::Shape);
    }
    let rp = plan.rounds[0];
    let ok = match &proof.rounds[0].t_msg {
        TCommitMsg::Outer(c) => rp.commit_t && c.len() == rp.rank_o,
        TCommitMsg::Direct(cs) => !rp.commit_t && cs.len() == rp.arity && cs.iter().all(|c| c.len() == rp.rank_a),
    };
    if !ok {
        return Err(TailError::Shape);
    }
    tr.absorb_bytes(b"olab/plan", &plan.transcript_bytes());
    absorb_t_msg(tr, 0, &proof.rounds[0].t_msg);
    Ok(())
}

/// Step 2 (Prover): run round 0's JL projection merged with caller's `extra_traces`.
/// Returns `(OuterJlMsg, ws[0..3])` (matching [`verify_round0_jl`]).
pub fn prove_round0_jl<T: WordChannel>(
    plan: &OuterLabPlan,
    tr: &mut T,
    committed: &OuterCommitted,
    build_extras: impl FnOnce(&mut T) -> Vec<ExtraTrace>,
) -> Result<(OuterJlMsg, [Vec<Fp>; JL_COPIES]), ProveError> {
    let rp = plan.rounds[0];
    let s: Vec<i64> = committed.u_coeff.iter().flat_map(|e| e.centered()).collect();
    let pi = JlMatrix::sample_reps(tr, 0, s.len(), plan.tier.jl_reps());
    let p = pi.project(&s);
    let jl_norm_sq = jl_max_block_sq(&p);
    let jl_bound_sq = rp.in_bound_sq.saturating_mul(256);
    #[cfg(test)]
    ratio_probe::observe_jl(jl_norm_sq, jl_bound_sq);
    if jl_norm_sq > jl_bound_sq {
        return Err(ProveError::JlProjection { round: 0 });
    }
    let p64: Vec<i64> = p
        .iter()
        .map(|&v| i64::try_from(v).map_err(|_| ProveError::JlProjection { round: 0 }))
        .collect::<Result<_, _>>()?;
    let projection = pack_wide(&p64).ok_or(ProveError::JlProjection { round: 0 })?;
    tr.absorb_words(b"olab/jl-proj-rnd", &[round_word(0, 0)]);
    tr.absorb_bytes(b"olab/jl-proj", &projection);
    let betas: Vec<Vec<Fp>> = (0..JL_COPIES).map(|_| (0..pi.rows()).map(|_| tr.challenge::<Fp>()).collect()).collect();
    let extras = build_extras(tr);
    let mut ws = pi.combine_all(&betas);
    for ex in &extras {
        let base = ex.offset_rings.checked_mul(DEG71).ok_or(ProveError::JlProjection { round: 0 })?;
        for t in 0..JL_COPIES {
            if base.checked_add(ex.weights[t].len()).is_none_or(|end| end > ws[t].len()) {
                return Err(ProveError::JlProjection { round: 0 });
            }
            for (k, &w) in ex.weights[t].iter().enumerate() {
                ws[t][base + k] += w;
            }
        }
    }
    let trace_elems: [Ring71Coeff; JL_COPIES] = core::array::from_fn(|t| {
        let l_tr = lane_of_functional71(&ws[t]);
        dot71(&l_tr, &committed.u_ntt)
    });
    for (t, e) in trace_elems.iter().enumerate() {
        tr.absorb_words(b"olab/jl-tr-rnd", &[round_word(0, t)]);
        tr.absorb_bytes(b"olab/jl-tr", &e.to_wire_bytes());
    }
    let [w0, w1, w2]: [Vec<Fp>; JL_COPIES] = ws.try_into().unwrap();
    Ok((OuterJlMsg { projection, trace_elems }, [w0, w1, w2]))
}

/// Step 2 (Verifier): check round 0's JL projection and merged trace equations, returning the
/// `JL_COPIES = 3` flat `Fp` functional vectors `ws[0..3]` (fused into `aggregated_lane` without
/// materializing intermediate `Ring71Ntt` vectors).
pub fn verify_round0_jl<T: WordChannel>(
    plan: &OuterLabPlan,
    tr: &mut T,
    jl: &OuterJlMsg,
    build_extras: impl FnOnce(&mut T) -> Vec<ExtraTrace>,
) -> Result<[Vec<Fp>; JL_COPIES], TailError> {
    let rp = plan.rounds[0];
    let coeffs = rp
        .arity
        .checked_mul(rp.bw)
        .and_then(|v| v.checked_mul(DEG71))
        .ok_or(TailError::Shape)?;
    let pi = JlMatrix::sample_reps(tr, 0, coeffs, plan.tier.jl_reps());
    let p = unpack_wide(&jl.projection, pi.rows()).ok_or(TailError::Shape)?;
    let p128: Vec<i128> = p.iter().map(|&v| v as i128).collect();
    if !jl_blocks_within(&p128, rp.in_bound_sq) {
        return Err(TailError::JlProjectionBound);
    }
    tr.absorb_words(b"olab/jl-proj-rnd", &[round_word(0, 0)]);
    tr.absorb_bytes(b"olab/jl-proj", &jl.projection);
    let betas: Vec<Vec<Fp>> = (0..JL_COPIES).map(|_| (0..pi.rows()).map(|_| tr.challenge::<Fp>()).collect()).collect();
    let extras = build_extras(tr);
    for t in 0..JL_COPIES {
        let mut target = p.iter().zip(&betas[t]).fold(Fp::ZERO, |acc, (&pj, &bj)| acc + fp_from_signed(pj) * bj);
        for ex in &extras {
            target += ex.targets[t];
        }
        if jl.trace_elems[t].trace() != target {
            return Err(TailError::JlTraceMismatch);
        }
    }
    let mut ws = pi.combine_all(&betas);
    for ex in &extras {
        let base = ex.offset_rings.checked_mul(DEG71).ok_or(TailError::Shape)?;
        for t in 0..JL_COPIES {
            if base.checked_add(ex.weights[t].len()).is_none_or(|end| end > coeffs) {
                return Err(TailError::Shape);
            }
            for (k, &w) in ex.weights[t].iter().enumerate() {
                ws[t][base + k] += w;
            }
        }
    }
    for (t, e) in jl.trace_elems.iter().enumerate() {
        tr.absorb_words(b"olab/jl-tr-rnd", &[round_word(0, t)]);
        tr.absorb_bytes(b"olab/jl-tr", &e.to_wire_bytes());
    }
    let [w0, w1, w2]: [Vec<Fp>; JL_COPIES] = ws.try_into().unwrap();
    Ok([w0, w1, w2])
}

/// Step 3 (Prover): complete round 0's folding and all remaining rounds `1..k-1`.
pub fn prove_after_round0_jl<T: WordChannel + Clone>(
    crs: &OuterLabCrs,
    plan: &OuterLabPlan,
    tr: &mut T,
    committed: OuterCommitted,
    jl0: OuterJlMsg,
    mut lane: Vec<Ring71Ntt>,
    mut rhs: Ring71Coeff,
    quad: Option<&OuterQuadClaim>,
) -> Result<OuterLabProof, ProveError> {
    let quad_rt = if let Some(q) = quad {
        let rt = QuadRt::new(q, plan).ok_or(ProveError::Shape)?;
        absorb_quad(tr, q);
        Some(rt)
    } else {
        None
    };
    let mut rounds_out = Vec::with_capacity(plan.rounds.len());
    let mut u_coeff = committed.u_coeff;
    let mut u_ntt = committed.u_ntt;
    let mut cur_t_msg = Some(committed.t_msg);
    let mut cur_g_t = committed.g_t_coeff;
    let mut cur_jl0 = Some(jl0);

    for (rnd, rp) in plan.rounds.iter().enumerate() {
        let rcrs = &crs.rounds[rnd];
        let is_last = rnd + 1 == plan.rounds.len();
        lane.resize(rp.arity * rp.bw, Ring71Ntt::ZERO);
        u_coeff.resize(rp.arity * rp.bw, Ring71Coeff::ZERO);
        u_ntt.resize(rp.arity * rp.bw, Ring71Ntt::ZERO);

        let (t_msg, g_t_coeff, jl_msg) = if rnd == 0 {
            (cur_t_msg.take().unwrap(), core::mem::take(&mut cur_g_t), cur_jl0.take().unwrap())
        } else {
            let blocks_t: Vec<Ring71Commit> =
                (0..rp.arity).map(|b| commit_mat(&rcrs.a_mat, &u_ntt[b * rp.bw..(b + 1) * rp.bw])).collect();
            let (t_msg, g_t) = if rp.commit_t {
                let flat_t: Vec<Ring71Coeff> = blocks_t.into_iter().flatten().collect();
                let g_t = decompose_vec(&flat_t, rp.digit_bits, rp.digits);
                let g_t_ntt: Vec<Ring71Ntt> = par::map_range(g_t.len(), 32, |i| g_t[i].to_ntt());
                (TCommitMsg::Outer(commit_mat(&rcrs.b_t_mat, &g_t_ntt)), g_t)
            } else {
                (TCommitMsg::Direct(blocks_t), Vec::new())
            };
            absorb_t_msg(tr, rnd, &t_msg);

            let s: Vec<i64> = u_coeff.iter().flat_map(|e| e.centered()).collect();
            let pi = JlMatrix::sample_reps(tr, rnd, s.len(), plan.tier.jl_reps());
            let p = pi.project(&s);
            let jl_norm_sq = jl_max_block_sq(&p);
            let jl_bound_sq = rp.in_bound_sq.saturating_mul(256);
            #[cfg(test)]
            ratio_probe::observe_jl(jl_norm_sq, jl_bound_sq);
            if jl_norm_sq > jl_bound_sq {
                return Err(ProveError::JlProjection { round: rnd });
            }
            let p64: Vec<i64> = p
                .iter()
                .map(|&v| i64::try_from(v).map_err(|_| ProveError::JlProjection { round: rnd }))
                .collect::<Result<_, _>>()?;
            let projection = pack_wide(&p64).ok_or(ProveError::JlProjection { round: rnd })?;
            tr.absorb_words(b"olab/jl-proj-rnd", &[round_word(rnd, 0)]);
            tr.absorb_bytes(b"olab/jl-proj", &projection);
            let betas: Vec<Vec<Fp>> =
                (0..JL_COPIES).map(|_| (0..pi.rows()).map(|_| tr.challenge::<Fp>()).collect()).collect();
            let ws = pi.combine_all(&betas);
            let trace_elems: [Ring71Coeff; JL_COPIES] = core::array::from_fn(|t| {
                let l_jl = lane_of_functional71(&ws[t]);
                dot71(&l_jl, &u_ntt)
            });
            for (t, v) in trace_elems.iter().enumerate() {
                tr.absorb_words(b"olab/jl-tr-rnd", &[round_word(rnd, t)]);
                tr.absorb_bytes(b"olab/jl-tr", &v.to_wire_bytes());
            }
            let mut gammas = [[Fp::ZERO; 3]; JL_COPIES];
            for t in 0..JL_COPIES {
                let g = sample_deg2_71(tr, b"olab/jl_gamma", &round_label(rnd, 0x100 + t));
                gammas[t] = g;
                rhs = rhs.add(&mul_deg2_71(&trace_elems[t], &g));
            }
            let len = lane.len();
            lane = par::map_range(len, 8, |i| {
                let mut acc = [0u128; DEG71];
                for t in 0..JL_COPIES {
                    let chunk: &[Fp; DEG71] = ws[t][i * DEG71..(i + 1) * DEG71].try_into().unwrap();
                    let c = Ring71Coeff::coeff_dual(chunk);
                    add_mul_deg2_acc(&mut acc, &c, &gammas[t]);
                }
                let comb = Ring71Coeff(acc.map(Fp::from_u128)).to_ntt();
                lane[i].add(&comb)
            });
            (t_msg, g_t, OuterJlMsg { projection, trace_elems })
        };

        // Quadratic cross terms `h`.
        let mut hs = compute_h(&lane, &u_ntt, rp.bw, rp.arity);
        if let Some(q) = &quad_rt {
            q.add_cross(rnd, &mut hs, &u_ntt, rp.bw, rp.arity);
        }
        let (h_msg, g_h_coeff) = if rp.commit_h {
            let g_h = decompose_vec(&hs, rp.digit_bits, rp.digits);
            let g_h_ntt: Vec<Ring71Ntt> = par::map_range(g_h.len(), 32, |i| g_h[i].to_ntt());
            (HCommitMsg::Outer(commit_mat(&rcrs.b_h_mat, &g_h_ntt)), g_h)
        } else {
            (HCommitMsg::Direct(hs), Vec::new())
        };
        absorb_h_msg(tr, rnd, &h_msg);

        // `[HKKTW26]` (`ePrint 2026/016`) deterministic challenge selection over
        // `tier.fold_max_trials()` nonces (`64` for `Everyday80`, `32` for `Standard128`):
        // eliminates correlated-block `chi^2_1` / `Exp(1)` tails at `6` / `5` bits of grinding loss.
        let th_sq = if is_last {
            0u128
        } else {
            let gt_sq = if rp.commit_t { rings_l2_sq(&g_t_coeff) } else { 0 };
            let gh_sq = if rp.commit_h { rings_l2_sq(&g_h_coeff) } else { 0 };
            gt_sq.saturating_add(gh_sq)
        };
        let fold_target_sq = if is_last {
            rp.out_bound_sq - (rp.out_bound_sq >> 2)
        } else {
            rp.out_bound_sq.saturating_sub(rp.out_bound_sq * 3 / 20)
        };
        let mut best_fold: Option<(u8, T, Vec<Ring71Ntt>, Vec<Ring71Coeff>, u128)> = None;
        for cand_nonce in 0..plan.tier.fold_max_trials() {
            let mut cand_tr = tr.clone();
            absorb_fold_nonce(&mut cand_tr, rnd, cand_nonce);
            let cand_cs = sample_fold_chals(&mut cand_tr, rnd, rp.arity, plan.tier);
            let cand_z = fold_blocks(&u_ntt, rp.bw, &cand_cs);
            let cand_sq = th_sq.saturating_add(rings_l2_sq(&cand_z));
            if cand_sq <= fold_target_sq {
                best_fold = Some((cand_nonce, cand_tr, cand_cs, cand_z, cand_sq));
                break;
            }
            if best_fold.as_ref().is_none_or(|b| cand_sq < b.4) {
                best_fold = Some((cand_nonce, cand_tr, cand_cs, cand_z, cand_sq));
            }
        }
        let (fold_nonce, chosen_tr, cs, z_coeff, _) = best_fold.expect("fold_max_trials > 0");
        *tr = chosen_tr;

        if is_last {
            let flat: Vec<i64> = z_coeff.iter().flat_map(|e| e.centered()).collect();
            let norm_sq: u128 = flat
                .iter()
                .fold(0u128, |acc, &v| acc.saturating_add((v as i128 * v as i128) as u128));
            #[cfg(test)]
            ratio_probe::observe_final(norm_sq, rp.out_bound_sq);
            if norm_sq > rp.out_bound_sq {
                return Err(ProveError::FinalL2 { norm_sq, bound_sq: rp.out_bound_sq });
            }
            let final_witness = pack_l2_witness(&flat).ok_or(ProveError::FinalWidth)?;
            rounds_out.push(OuterRoundProof { t_msg, jl: jl_msg, h_msg, fold_nonce });
            return Ok(OuterLabProof { rounds: rounds_out, final_witness });
        }

        let alpha = sample_uniform71(tr, &round_label(rnd, 0x200)).to_ntt();
        let (lane_next, rhs_next) = build_next_lane(rcrs, rp, &lane, &rhs, &t_msg, &h_msg, &cs, &alpha, None);

        let mut next_u = Vec::with_capacity(rp.n_out());
        next_u.extend(z_coeff);
        if rp.commit_t {
            next_u.extend(g_t_coeff);
        }
        if rp.commit_h {
            next_u.extend(g_h_coeff);
        }
        debug_assert_eq!(next_u.len(), rp.n_out());
        let (next_u, lane_next) = match &quad_rt {
            Some(q) => {
                let np = &plan.rounds[rnd + 1];
                (
                    q.scatter(rnd, &next_u, Ring71Coeff::ZERO, np.arity, np.bw),
                    q.scatter(rnd, &lane_next, Ring71Ntt::ZERO, np.arity, np.bw),
                )
            }
            None => (next_u, lane_next),
        };
        let next_u_ntt: Vec<Ring71Ntt> = par::map_range(next_u.len(), 32, |i| next_u[i].to_ntt());

        rounds_out.push(OuterRoundProof { t_msg, jl: jl_msg, h_msg, fold_nonce });
        u_coeff = next_u;
        u_ntt = next_u_ntt;
        lane = lane_next;
        rhs = rhs_next;
    }
    unreachable!("plan is non-empty")
}

pub(crate) fn decode_final(rp: &OuterRoundPlan, packed: &[u8]) -> Result<Vec<Ring71Ntt>, TailError> {
    let count = rp.bw.checked_mul(DEG71).ok_or(TailError::Shape)?;
    let flat = unpack_l2_witness(packed, count).ok_or(TailError::Shape)?;
    let norm_sq = flat.iter().fold(0u128, |acc, &v| acc.saturating_add((v as i128 * v as i128) as u128));
    if norm_sq > rp.out_bound_sq {
        return Err(TailError::FinalL2Bound);
    }
    let z_ntt: Vec<Ring71Ntt> = par::map_range(rp.bw, 4, |j| {
        let chunk: &[i64; DEG71] = flat[j * DEG71..(j + 1) * DEG71].try_into().unwrap();
        Ring71Coeff::from_signed(chunk).to_ntt()
    });
    Ok(z_ntt)
}

/// Step 3 (Verifier): verify round 0's folding and all remaining rounds `1..k-1`.
pub fn verify_after_round0_jl<T: WordChannel>(
    crs: &OuterLabCrs,
    plan: &OuterLabPlan,
    tr: &mut T,
    lane: Vec<Ring71Ntt>,
    rhs: Ring71Coeff,
    proof: &OuterLabProof,
    quad: Option<&OuterQuadClaim>,
) -> Result<(), TailError> {
    verify_after_round0_jl_inner(crs, plan, tr, lane, rhs, proof, quad, None)
}

pub(crate) fn verify_after_round0_jl_inner<T: WordChannel>(
    crs: &OuterLabCrs,
    plan: &OuterLabPlan,
    tr: &mut T,
    mut lane: Vec<Ring71Ntt>,
    mut rhs: Ring71Coeff,
    proof: &OuterLabProof,
    quad: Option<&OuterQuadClaim>,
    mut pending: Option<&mut crate::verifier::setup::Trace>,
) -> Result<(), TailError> {
    if pending.is_some() && quad.is_some() {
        return Err(TailError::Shape);
    }
    if proof.rounds.len() != plan.rounds.len() || crs.rounds.len() != plan.rounds.len() {
        return Err(TailError::Shape);
    }
    let quad_rt = match quad {
        Some(q) => {
            absorb_quad(tr, q);
            Some(QuadRt::new(q, plan).ok_or(TailError::Shape)?)
        }
        None => None,
    };
    for (rnd, (step, rp)) in proof.rounds.iter().zip(&plan.rounds).enumerate() {
        let rcrs = &crs.rounds[rnd];
        let is_last = rnd + 1 == plan.rounds.len();
        if rp.arity < 2 || ((rp.commit_t || rp.commit_h) && rp.digits == 0) {
            return Err(TailError::Shape);
        }
        lane.resize(rp.arity * rp.bw, Ring71Ntt::ZERO);

        if rnd > 0 {
            let t_ok = match &step.t_msg {
                TCommitMsg::Outer(c) => rp.commit_t && c.len() == rp.rank_o,
                TCommitMsg::Direct(cs) => !rp.commit_t && cs.len() == rp.arity && cs.iter().all(|c| c.len() == rp.rank_a),
            };
            if !t_ok {
                return Err(TailError::Shape);
            }
            absorb_t_msg(tr, rnd, &step.t_msg);

            let coeffs = rp
                .arity
                .checked_mul(rp.bw)
                .and_then(|v| v.checked_mul(DEG71))
                .ok_or(TailError::Shape)?;
            let pi = JlMatrix::sample_reps(tr, rnd, coeffs, plan.tier.jl_reps());
            let p = unpack_wide(&step.jl.projection, pi.rows()).ok_or(TailError::Shape)?;
            let p128: Vec<i128> = p.iter().map(|&v| v as i128).collect();
            if !jl_blocks_within(&p128, rp.in_bound_sq) {
                return Err(TailError::JlProjectionBound);
            }
            tr.absorb_words(b"olab/jl-proj-rnd", &[round_word(rnd, 0)]);
            tr.absorb_bytes(b"olab/jl-proj", &step.jl.projection);
            let betas: Vec<Vec<Fp>> =
                (0..JL_COPIES).map(|_| (0..pi.rows()).map(|_| tr.challenge::<Fp>()).collect()).collect();
            for t in 0..JL_COPIES {
                let target = p.iter().zip(&betas[t]).fold(Fp::ZERO, |acc, (&pj, &bj)| acc + fp_from_signed(pj) * bj);
                if step.jl.trace_elems[t].trace() != target {
                    return Err(TailError::JlTraceMismatch);
                }
            }
            let ws = pi.combine_all(&betas);
            for (t, v) in step.jl.trace_elems.iter().enumerate() {
                tr.absorb_words(b"olab/jl-tr-rnd", &[round_word(rnd, t)]);
                tr.absorb_bytes(b"olab/jl-tr", &v.to_wire_bytes());
            }
            let mut gammas = [[Fp::ZERO; 3]; JL_COPIES];
            for t in 0..JL_COPIES {
                let v = step.jl.trace_elems[t];
                let g = sample_deg2_71(tr, b"olab/jl_gamma", &round_label(rnd, 0x100 + t));
                gammas[t] = g;
                rhs = rhs.add(&mul_deg2_71(&v, &g));
            }
            let len = lane.len();
            lane = par::map_range(len, 8, |i| {
                let mut acc = [0u128; DEG71];
                for t in 0..JL_COPIES {
                    let chunk: &[Fp; DEG71] = ws[t][i * DEG71..(i + 1) * DEG71].try_into().unwrap();
                    let c = Ring71Coeff::coeff_dual(chunk);
                    add_mul_deg2_acc(&mut acc, &c, &gammas[t]);
                }
                let comb = Ring71Coeff(acc.map(Fp::from_u128)).to_ntt();
                lane[i].add(&comb)
            });
        }

        let h_ok = match &step.h_msg {
            HCommitMsg::Outer(c) => rp.commit_h && c.len() == rp.rank_o,
            HCommitMsg::Direct(hs) => !rp.commit_h && hs.len() == rp.num_h(),
        };
        if !h_ok {
            return Err(TailError::Shape);
        }
        absorb_h_msg(tr, rnd, &step.h_msg);
        if step.fold_nonce >= plan.tier.fold_max_trials() {
            return Err(TailError::Shape);
        }
        absorb_fold_nonce(tr, rnd, step.fold_nonce);

        let cs = sample_fold_chals(tr, rnd, rp.arity, plan.tier);
        if is_last {
            let z_ntt = decode_final(rp, &proof.final_witness)?;
            let lf = fold_lane_only(&lane, rp.bw, &cs);
            let HCommitMsg::Direct(hs) = &step.h_msg else {
                return Err(TailError::Shape);
            };
            let rhs_f = eval_folded_rhs(&rhs, hs, &cs);
            let mut lhs = dot71(&lf, &z_ntt);
            if let Some(q) = &quad_rt {
                lhs = lhs.add(&q.final_term(&z_ntt));
            }
            if pending.is_none() && lhs != rhs_f {
                return Err(TailError::LinearLane);
            }
            let TCommitMsg::Direct(ts) = &step.t_msg else {
                return Err(TailError::Shape);
            };
            let expected_t: Ring71Commit = (0..rp.rank_a)
                .map(|r| {
                    let mut acc = Ring71Acc(ts[0][r].to_ntt().0);
                    for b in 1..rp.arity {
                        acc.add_assign(&cs[b].mul(&ts[b][r].to_ntt()));
                    }
                    acc.reduce()
                })
                .collect();
            if let Some(trace) = pending {
                trace.folds.push(cs);
                trace.residual = rhs_f.sub(&lhs);
                trace.expected_t = expected_t;
                return Ok(());
            }
            if commit_mat(&rcrs.a_mat, &z_ntt) != expected_t {
                return Err(TailError::AjtaiCommitment);
            }
            return Ok(());
        }

        let alpha = sample_uniform71(tr, &round_label(rnd, 0x200)).to_ntt();
        let (lane_next, rhs_next) = build_next_lane(
            rcrs, rp, &lane, &rhs, &step.t_msg, &step.h_msg, &cs, &alpha, pending.as_deref_mut(),
        );
        if let Some(trace) = pending.as_deref_mut() {
            trace.folds.push(cs);
        }
        let lane_next = match &quad_rt {
            Some(q) => {
                let np = &plan.rounds[rnd + 1];
                q.scatter(rnd, &lane_next, Ring71Ntt::ZERO, np.arity, np.bw)
            }
            None => lane_next,
        };
        lane = lane_next;
        rhs = rhs_next;
    }
    Err(TailError::Shape)
}

/// Absorb canonical length-prefixed `(plan, crs, lane, rhs)` before any standalone challenge.
fn absorb_outer_statement<T: WordChannel>(
    crs: &OuterLabCrs,
    plan: &OuterLabPlan,
    lane: &[Ring71Ntt],
    rhs: &Ring71Coeff,
    tr: &mut T,
) {
    let plan_bytes = plan.transcript_bytes();
    tr.absorb_words(b"olab/stmt/plan-len", &[plan_bytes.len() as u64]);
    tr.absorb_bytes(b"olab/stmt/plan", &plan_bytes);
    crs.absorb_into(tr);
    tr.absorb_words(b"olab/stmt/lane-len", &[lane.len() as u64]);
    for elem in lane {
        absorb_ntt_elem(tr, b"olab/stmt/lane", elem);
    }
    tr.absorb_bytes(b"olab/stmt/rhs", &rhs.to_wire_bytes());
}

/// Standalone prover for a single `Ring71` relation `<l, witness> = rhs` (plus `weight * sum_b beta(u_b, u_b)`
/// when `quad` is given, witness in [`OuterQuad`] block layout) with `||witness||_2^2 <= in_bound_sq`.
pub fn prove_outer_lab<T: WordChannel + Clone>(
    crs: &OuterLabCrs,
    plan: &OuterLabPlan,
    tr: &mut T,
    witness: Vec<Ring71Coeff>,
    mut lane: Vec<Ring71Ntt>,
    mut rhs: Ring71Coeff,
    quad: Option<&OuterQuadClaim>,
) -> Result<OuterLabProof, ProveError> {
    if plan.rounds.is_empty() || crs.rounds.len() != plan.rounds.len()
        || !plan.round0_len_ok(lane.len()) || !plan.round0_len_ok(witness.len())
        || quad.is_some_and(|q| !q.quad.fits(plan))
    {
        return Err(ProveError::Shape);
    }
    absorb_outer_statement(crs, plan, &lane, &rhs, tr);
    let committed = commit_round0(crs, plan, tr, witness);
    let (jl0, ws) = prove_round0_jl(plan, tr, &committed, |_| Vec::new())?;
    lane.resize(committed.u_ntt.len(), Ring71Ntt::ZERO);
    let gammas: [[Fp; 3]; JL_COPIES] = core::array::from_fn(|t| {
        let g = sample_deg2_71(tr, b"olab/jl_gamma", &round_label(0, 0x100 + t));
        rhs = rhs.add(&mul_deg2_71(&jl0.trace_elems[t], &g));
        g
    });
    let len = lane.len();
    lane = par::map_range(len, 8, |i| {
        let mut acc = [0u128; DEG71];
        for t in 0..JL_COPIES {
            let chunk: &[Fp; DEG71] = ws[t][i * DEG71..(i + 1) * DEG71].try_into().unwrap();
            let c = Ring71Coeff::coeff_dual(chunk);
            add_mul_deg2_acc(&mut acc, &c, &gammas[t]);
        }
        let comb = Ring71Coeff(acc.map(Fp::from_u128)).to_ntt();
        lane[i].add(&comb)
    });
    prove_after_round0_jl(crs, plan, tr, committed, jl0, lane, rhs, quad)
}

/// Standalone verifier for [`prove_outer_lab`].
pub fn verify_outer_lab<T: WordChannel>(
    crs: &OuterLabCrs,
    plan: &OuterLabPlan,
    tr: &mut T,
    mut lane: Vec<Ring71Ntt>,
    mut rhs: Ring71Coeff,
    proof: &OuterLabProof,
    quad: Option<&OuterQuadClaim>,
) -> Result<(), TailError> {
    if !plan.round0_len_ok(lane.len()) || crs.rounds.len() != plan.rounds.len() {
        return Err(TailError::Shape);
    }
    absorb_outer_statement(crs, plan, &lane, &rhs, tr);
    absorb_round0_commit(plan, tr, proof)?;
    let ws = verify_round0_jl(plan, tr, &proof.rounds[0].jl, |_| Vec::new())?;
    let rp0 = plan.rounds[0];
    lane.resize(rp0.arity * rp0.bw, Ring71Ntt::ZERO);
    let gammas: [[Fp; 3]; JL_COPIES] = core::array::from_fn(|t| {
        let g = sample_deg2_71(tr, b"olab/jl_gamma", &round_label(0, 0x100 + t));
        rhs = rhs.add(&mul_deg2_71(&proof.rounds[0].jl.trace_elems[t], &g));
        g
    });
    let len = lane.len();
    lane = par::map_range(len, 8, |i| {
        let mut acc = [0u128; DEG71];
        for t in 0..JL_COPIES {
            let chunk: &[Fp; DEG71] = ws[t][i * DEG71..(i + 1) * DEG71].try_into().unwrap();
            let c = Ring71Coeff::coeff_dual(chunk);
            add_mul_deg2_acc(&mut acc, &c, &gammas[t]);
        }
        let comb = Ring71Coeff(acc.map(Fp::from_u128)).to_ntt();
        lane[i].add(&comb)
    });
    verify_after_round0_jl(crs, plan, tr, lane, rhs, proof, quad)
}

/// Deterministically expand `n0` initial `Ring71Ntt` lane elements from `(lane_seed, statement_digest)`,
/// matching [`crate::outer_lab_nostd`] bit-for-bit.
pub fn expand_seeded_lane(
    lane_seed: &[u8; 32],
    statement_digest: &[u8; 32],
    n0: usize,
) -> Vec<Ring71Ntt> {
    let mut ltr = dsig_field::transcript::Transcript::new(crate::outer_lab_nostd::OLB_SEEDED_LANE_DOMAIN);
    ltr.absorb(b"lane-seed", lane_seed);
    ltr.absorb(b"stmt", statement_digest);
    let mut rng = XofRng::from_seed(ltr.challenge_bytes32());
    (0..n0)
        .map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt())
        .collect()
}

/// Encode a canonical `OLB1` wire payload `[header || OuterLabProof::to_bytes()]` verifiable
/// directly by the zero-alloc `#![no_std]` Solana SBF verifier in [`crate::outer_lab_nostd`].
pub fn encode_olb1_payload(
    plan: &OuterLabPlan,
    crs_seed: &[u8; 32],
    lane_seed: &[u8; 32],
    statement_digest: &[u8; 32],
    rhs: &Ring71Coeff,
    proof: &OuterLabProof,
) -> Result<Vec<u8>, ProveError> {
    if proof.rounds.len() != plan.rounds.len() {
        return Err(ProveError::Shape);
    }
    let mut out = olb1_header(plan, crs_seed, lane_seed, statement_digest, rhs)?;
    out.extend_from_slice(&proof.to_bytes());
    Ok(out)
}

fn olb1_header(
    plan: &OuterLabPlan,
    crs_seed: &[u8; 32],
    lane_seed: &[u8; 32],
    statement_digest: &[u8; 32],
    rhs: &Ring71Coeff,
) -> Result<Vec<u8>, ProveError> {
    if !plan.fits_olb1_cursor() {
        return Err(ProveError::Shape);
    }
    let hdr_len = crate::outer_lab_nostd::OLB_HEADER_FIXED_BYTES + 4 * plan.rounds.len();
    let mut out = Vec::with_capacity(hdr_len);
    out.extend_from_slice(&crate::outer_lab_nostd::OLB_MAGIC);
    out.push(plan.tier as u8);
    out.push(plan.rounds.len() as u8);
    out.extend_from_slice(&[0u8; 2]);
    out.extend_from_slice(&(plan.n0 as u32).to_le_bytes());
    out.extend_from_slice(&plan.in_bound_sq.to_le_bytes());
    out.extend_from_slice(crs_seed);
    out.extend_from_slice(lane_seed);
    out.extend_from_slice(statement_digest);
    out.extend_from_slice(&rhs.to_wire_bytes());
    for rp in &plan.rounds {
        out.push(rp.arity as u8);
        out.push(rp.commit_t as u8);
        out.push(rp.commit_h as u8);
        out.push(rp.digit_bits as u8);
    }
    debug_assert_eq!(out.len(), hdr_len);
    Ok(out)
}

/// Seeded `Ring71 OuterLab` prover producing an `OLB1` proof payload verifiable bit-for-bit by
/// both [`verify_outer_lab_seeded`] and the zero-alloc `#![no_std]` SBF cursor verifier
/// [`crate::outer_lab_nostd::olab_verify_crank_step`].
pub fn prove_outer_lab_seeded(
    plan: &OuterLabPlan,
    crs_seed: [u8; 32],
    lane_seed: [u8; 32],
    statement_digest: [u8; 32],
    witness: Vec<Ring71Coeff>,
) -> Result<(Ring71Coeff, OuterLabProof, Vec<u8>), ProveError> {
    if witness.len() != plan.n0 || !plan.fits_olb1_cursor() {
        return Err(ProveError::Shape);
    }
    let crs = OuterLabCrs::setup(plan, crs_seed);
    let mut lane = expand_seeded_lane(&lane_seed, &statement_digest, plan.n0);
    let w_ntt: Vec<Ring71Ntt> = witness.iter().map(Ring71Coeff::to_ntt).collect();
    let rhs_orig = dot71(&lane, &w_ntt);

    let mut tr = dsig_field::transcript::Transcript::new(
        crate::outer_lab_nostd::OLB_SEEDED_TRANSCRIPT_DOMAIN,
    );
    tr.absorb(b"olab/seeded/crs", &crs_seed);
    tr.absorb(b"olab/seeded/lane", &lane_seed);
    tr.absorb(b"olab/seeded/stmt", &statement_digest);
    tr.absorb(b"olab/seeded/rhs", &rhs_orig.to_wire_bytes());

    let committed = commit_round0(&crs, plan, &mut tr, witness);
    let (jl0, ws) = prove_round0_jl(plan, &mut tr, &committed, |_| Vec::new())?;
    lane.resize(committed.u_ntt.len(), Ring71Ntt::ZERO);
    let mut rhs = rhs_orig;
    let gammas: [[Fp; 3]; JL_COPIES] = core::array::from_fn(|t| {
        let g = sample_deg2_71(&mut tr, b"olab/jl_gamma", &round_label(0, 0x100 + t));
        rhs = rhs.add(&mul_deg2_71(&jl0.trace_elems[t], &g));
        g
    });
    let len = lane.len();
    lane = par::map_range(len, 8, |i| {
        let mut acc = [0u128; DEG71];
        for t in 0..JL_COPIES {
            let chunk: &[Fp; DEG71] = ws[t][i * DEG71..(i + 1) * DEG71].try_into().unwrap();
            let c = Ring71Coeff::coeff_dual(chunk);
            add_mul_deg2_acc(&mut acc, &c, &gammas[t]);
        }
        let comb = Ring71Coeff(acc.map(Fp::from_u128)).to_ntt();
        lane[i].add(&comb)
    });
    let proof = prove_after_round0_jl(&crs, plan, &mut tr, committed, jl0, lane, rhs, None)?;
    let olb1 = encode_olb1_payload(plan, &crs_seed, &lane_seed, &statement_digest, &rhs_orig, &proof)?;
    Ok((rhs_orig, proof, olb1))
}

/// Host reference verifier matching [`prove_outer_lab_seeded`] and [`crate::outer_lab_nostd`].
pub fn verify_outer_lab_seeded(
    plan: &OuterLabPlan,
    crs_seed: [u8; 32],
    lane_seed: [u8; 32],
    statement_digest: [u8; 32],
    rhs_orig: Ring71Coeff,
    proof: &OuterLabProof,
) -> Result<(), TailError> {
    let crs = OuterLabCrs::setup(plan, crs_seed);
    let mut lane = expand_seeded_lane(&lane_seed, &statement_digest, plan.n0);
    let mut tr = dsig_field::transcript::Transcript::new(
        crate::outer_lab_nostd::OLB_SEEDED_TRANSCRIPT_DOMAIN,
    );
    tr.absorb(b"olab/seeded/crs", &crs_seed);
    tr.absorb(b"olab/seeded/lane", &lane_seed);
    tr.absorb(b"olab/seeded/stmt", &statement_digest);
    tr.absorb(b"olab/seeded/rhs", &rhs_orig.to_wire_bytes());

    absorb_round0_commit(plan, &mut tr, proof)?;
    let ws = verify_round0_jl(plan, &mut tr, &proof.rounds[0].jl, |_| Vec::new())?;
    let rp0 = plan.rounds[0];
    lane.resize(rp0.arity * rp0.bw, Ring71Ntt::ZERO);
    let mut rhs = rhs_orig;
    let gammas: [[Fp; 3]; JL_COPIES] = core::array::from_fn(|t| {
        let g = sample_deg2_71(&mut tr, b"olab/jl_gamma", &round_label(0, 0x100 + t));
        rhs = rhs.add(&mul_deg2_71(&proof.rounds[0].jl.trace_elems[t], &g));
        g
    });
    let len = lane.len();
    lane = par::map_range(len, 8, |i| {
        let mut acc = [0u128; DEG71];
        for t in 0..JL_COPIES {
            let chunk: &[Fp; DEG71] = ws[t][i * DEG71..(i + 1) * DEG71].try_into().unwrap();
            let c = Ring71Coeff::coeff_dual(chunk);
            add_mul_deg2_acc(&mut acc, &c, &gammas[t]);
        }
        let comb = Ring71Coeff(acc.map(Fp::from_u128)).to_ntt();
        lane[i].add(&comb)
    });
    verify_after_round0_jl(&crs, plan, &mut tr, lane, rhs, proof, None)
}

#[cfg(test)]
mod tests {
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    use super::*;
    use crate::ring71::CHAL71_MAX_TRIALS;
    use crate::ring71::root_hermite_delta0_ring71;

    fn random_short(rng: &mut SplitMix64, bound: i64) -> Ring71Coeff {
        Ring71Coeff::from_signed(&core::array::from_fn(|_| {
            (rng.next_u64() % (2 * bound as u64 + 1)) as i64 - bound
        }))
    }

    #[test]
    fn outer_lab_completeness_wire_delta0_and_rejections() {
        for (n0, coeff_bound) in [(16usize, 64i64), (400, 64), (2575, 64)] {
            let mut rng = SplitMix64::new(100 + n0 as u64);
            let witness: Vec<Ring71Coeff> = (0..n0).map(|_| random_short(&mut rng, coeff_bound)).collect();
            let true_sq: u128 = witness
                .iter()
                .flat_map(|e| e.centered())
                .map(|v| (v as i128 * v as i128) as u128)
                .sum();
            let in_bound_sq = true_sq.max(1);
            let plan = OuterLabPlan::build_for_tier(n0, in_bound_sq, SecurityTier::Everyday80).unwrap();

            // Verify delta_0 <= 1.0045 on EVERY inner and outer matrix of EVERY round!
            for (i, rp) in plan.rounds.iter().enumerate() {
                let d0_a = root_hermite_delta0_ring71(rp.beta_a_sq, rp.rank_a);
                assert!(d0_a <= 1.0045, "n0={n0} r{i} rank_a={} d0={d0_a}", rp.rank_a);
                assert!(rp.beta_a_sq < ((P / 2) as u128) * ((P / 2) as u128));
                if rp.rank_o > 0 {
                    let d0_o = root_hermite_delta0_ring71(rp.beta_o_sq, rp.rank_o);
                    assert!(d0_o <= 1.0045, "n0={n0} r{i} rank_o={} d0={d0_o}", rp.rank_o);
                }
            }

            let crs = OuterLabCrs::setup(&plan, [7u8; 32]);
            let mut xrng = XofRng::from_seed([8u8; 32]);
            let lane: Vec<Ring71Ntt> =
                (0..n0).map(|_| Ring71Coeff(core::array::from_fn(|_| xrng.fp())).to_ntt()).collect();
            let w_ntt: Vec<Ring71Ntt> = witness.iter().map(Ring71Coeff::to_ntt).collect();
            let rhs = dot71(&lane, &w_ntt);

            let proof = prove_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-test"), witness, lane.clone(), rhs, None)
                .expect("honest outer_lab prover");
            let bytes = proof.to_bytes();
            assert_eq!(bytes.len(), proof.wire_bytes());
            let back = OuterLabProof::from_bytes(&plan, &bytes).unwrap();
            assert_eq!(back, proof);
            verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-test"), lane.clone(), rhs, &back, None).unwrap();

            // Rejections:
            // 1. Wrong RHS.
            assert!(verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-test"), lane.clone(), rhs.add(&Ring71Coeff::one()), &proof, None).is_err());
            // 2. Tampered commitment.
            let mut bad_t = proof.clone();
            match &mut bad_t.rounds[0].t_msg {
                TCommitMsg::Outer(c) => c[0] = c[0].add(&Ring71Coeff::one()),
                TCommitMsg::Direct(cs) => cs[0][0] = cs[0][0].add(&Ring71Coeff::one()),
            }
            assert!(verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-test"), lane.clone(), rhs, &bad_t, None).is_err());
            // 3. Tampered JL projection (trace mismatch).
            let mut bad_jl = proof.clone();
            let mut p = unpack_wide(&bad_jl.rounds[0].jl.projection, JL_ROWS).unwrap();
            p[0] += 1;
            bad_jl.rounds[0].jl.projection = pack_wide(&p).unwrap();
            assert_eq!(
                verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-test"), lane.clone(), rhs, &bad_jl, None),
                Err(TailError::JlTraceMismatch)
            );
            // 4. Final witness over l_2 bound.
            let last = plan.rounds.last().unwrap();
            let mut z = unpack_l2_witness(&proof.final_witness, last.bw * DEG71).unwrap();
            z[0] = ceil_sqrt(last.out_bound_sq) as i64 + 1;
            let mut bad_z = proof.clone();
            bad_z.final_witness = pack_l2_witness(&z).unwrap();
            assert_eq!(
                verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-test"), lane.clone(), rhs, &bad_z, None),
                Err(TailError::FinalL2Bound)
            );
            // 5. Out-of-range or tampered fold_nonce.
            let mut oob_nonce = proof.clone();
            oob_nonce.rounds[0].fold_nonce = CHAL71_MAX_TRIALS;
            assert!(OuterLabProof::from_bytes(&plan, &oob_nonce.to_bytes()).is_none());
            assert_eq!(
                verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-test"), lane.clone(), rhs, &oob_nonce, None),
                Err(TailError::Shape)
            );
            let mut wrong_nonce = proof.clone();
            wrong_nonce.rounds[0].fold_nonce ^= 1;
            assert!(verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-test"), lane.clone(), rhs, &wrong_nonce, None).is_err());
        }
    }

    #[test]
    fn round0_jl_rejects_oversized_extra_trace_weights_and_overflow_projection() {
        let n0 = 16usize;
        let plan = OuterLabPlan::build_for_tier(n0, 1u128 << 30, SecurityTier::Everyday80).unwrap();
        let crs = OuterLabCrs::setup(&plan, [3u8; 32]);
        let witness = vec![Ring71Coeff::ZERO; n0];
        let committed = commit_round0(&crs, &plan, &mut Transcript::new(b"jl-neg"), witness);
        let (jl0, _) = prove_round0_jl(&plan, &mut Transcript::new(b"jl-neg2"), &committed, |_| Vec::new()).unwrap();

        // Oversized weights on copy index 1 (not 0) must return `Err(TailError::Shape)` rather than panicking.
        let coeffs = plan.rounds[0].arity * plan.rounds[0].bw * DEG71;
        let err = verify_round0_jl(&plan, &mut Transcript::new(b"jl-neg2"), &jl0, |_| {
            vec![ExtraTrace {
                offset_rings: 0,
                weights: [vec![Fp::ZERO; 1], vec![Fp::ZERO; coeffs + 1], vec![Fp::ZERO; 1]],
                targets: [Fp::ZERO; JL_COPIES],
            }]
        })
        .unwrap_err();
        assert_eq!(err, TailError::Shape);

        // Witness whose JL projection exceeds `i64` must fail cleanly with `ProveError::JlProjection` (no panic).
        let mut huge_plan = plan.clone();
        huge_plan.rounds[0].in_bound_sq = u128::MAX / 256;
        let max_fp = Ring71Coeff([Fp::new((P - 1) / 2); DEG71]);
        let huge_witness = vec![max_fp; n0];
        let huge_committed = commit_round0(&crs, &huge_plan, &mut Transcript::new(b"jl-huge"), huge_witness);
        let mut tr = Transcript::new(b"jl-huge2");
        let res = prove_round0_jl(&huge_plan, &mut tr, &huge_committed, |_| Vec::new());
        // Either JL norm fits or cleanly reports `JlProjection`, never panics.
        assert!(matches!(res, Ok(_) | Err(ProveError::JlProjection { round: 0 })));
    }

    #[test]
    fn host_only_plan_rejected_before_seeded_proving() {
        let tier = SecurityTier::Everyday80;
        let plan = OuterLabPlan::from_schedule_for_tier(24, 100, &[(24, false, false, 0)], tier).unwrap();
        assert!(!plan.fits_olb1_cursor());
        assert!(matches!(
            prove_outer_lab_seeded(&plan, [1; 32], [2; 32], [3; 32], vec![Ring71Coeff::ZERO; 24]),
            Err(ProveError::Shape)
        ));
        let mut ok = OuterLabPlan::from_schedule_for_tier(24, 100, &[(4, false, false, 0)], tier).unwrap();
        assert!(ok.fits_olb1_cursor());
        ok.rounds[0].rank_a += 1;
        assert!(!ok.fits_olb1_cursor());
        assert!(OuterLabPlan::from_schedule_for_tier(24, 100,
            &[(4, true, false, 1), (2, false, false, 0)], tier).is_none());
    }

    #[test]
    fn deployed_outer_lab_schedules_nv_16_20_24_match_lean_specs() {
        use crate::params::{OuterLab71Shape, GENERAL_LIMBS};

        #[derive(Debug, PartialEq, Eq)]
        struct ExpectedRound {
            n_in: usize,
            arity: usize,
            bw: usize,
            rank_a: usize,
            commit_t: bool,
            commit_h: bool,
            rank_o: usize,
            digit_bits: u32,
            digits: usize,
            in_bound_sq: u128,
            out_bound_sq: u128,
            beta_a_sq: u128,
            beta_o_sq: u128,
        }

        const fn er(
            n_in: usize,
            arity: usize,
            bw: usize,
            rank_a: usize,
            commit_t: bool,
            commit_h: bool,
            rank_o: usize,
            digit_bits: u32,
            digits: usize,
            in_bound_sq: u128,
            out_bound_sq: u128,
            beta_a_sq: u128,
            beta_o_sq: u128,
        ) -> ExpectedRound {
            ExpectedRound {
                n_in,
                arity,
                bw,
                rank_a,
                commit_t,
                commit_h,
                rank_o,
                digit_bits,
                digits,
                in_bound_sq,
                out_bound_sq,
                beta_a_sq,
                beta_o_sq,
            }
        }

        // Exact `LEASH`-safe `Everyday80` schedules emitted by `OuterLab71Shape::with_tier` + `OuterLabPlan::build_for_tier`,
        // checked against the full `Dsig.Crypto.OuterLabSound.planSoundnessCheck` invariants.
        let expected: &[(&str, usize, usize, usize, usize, u128, &[ExpectedRound])] = &[
            (
                "norm1_mask1280",
                16,
                1,
                1280,
                666,
                191_928_320,
                &[er(666, 4, 167, 5, false, false, 0, 0, 0, 191_928_320, 41_456_517_120, 66_007_386_507_049, 0)],
            ),
            (
                "norm1_mask1280",
                20,
                1,
                1280,
                2629,
                376_910_400,
                &[
                    er(2629, 6, 439, 6, true, true, 4, 11, 6, 376_910_400, 111_014_599_680, 234_190_286_938_729, 3_789_298_335_744),
                    er(775, 4, 194, 7, true, false, 6, 16, 4, 111_014_599_680, 30_325_127_004_160, 42_677_816_713_210_000, 1_035_097_668_408_664),
                    er(306, 3, 102, 9, false, false, 0, 0, 0, 30_325_127_004_160, 5_822_424_384_798_720, 7_006_985_964_340_152_025, 0),
                ],
            ),
            (
                "norm1_mask1280",
                24,
                1,
                1280,
                11542,
                3_961_359_680,
                &[
                    er(11542, 12, 962, 7, true, true, 5, 11, 6, 3_961_359_680, 1_009_825_121_280, 5_161_219_513_690_384, 34_468_697_473_024),
                    er(1928, 6, 322, 8, true, true, 7, 16, 4, 1_009_825_121_280, 257_769_678_970_880, 621_946_966_045_916_449, 8_798_538_375_539_372),
                    er(594, 3, 198, 10, true, false, 9, 21, 3, 257_769_678_970_880, 54_251_792_050_421_760, 66_838_792_712_189_212_521, 1_851_794_501_987_729_408),
                    er(288, 3, 96, 13, false, false, 0, 0, 0, 54_251_792_050_421_760, 10_416_344_073_680_977_920, 12_535_530_188_572_376_349_849, 0),
                ],
            ),
            (
                "generalfp",
                16,
                GENERAL_LIMBS,
                0,
                1223,
                131_463_143_653_376,
                &[
                    er(1223, 4, 306, 10, true, false, 9, 21, 3, 131_463_143_653_376, 34_742_723_946_479_616, 50_409_942_518_416_386_304, 1_185_884_977_373_170_896),
                    er(426, 3, 142, 13, false, false, 0, 0, 0, 34_742_723_946_479_616, 6_670_602_997_724_086_272, 8_027_724_954_527_531_218_564, 0),
                ],
            ),
            (
                "generalfp",
                20,
                GENERAL_LIMBS,
                0,
                5128,
                1_805_491_813_482_496,
                &[
                    er(5128, 8, 641, 12, true, true, 10, 16, 4, 1_805_491_813_482_496, 433_347_725_325_977_600, 1_523_548_200_924_317_336_041, 14_791_602_357_793_368_748),
                    er(1165, 4, 292, 14, true, false, 12, 21, 3, 433_347_725_325_977_600, 93_611_994_029_295_452_160, 163_733_384_431_385_777_184_400, 3_195_289_396_199_951_433_728),
                    er(460, 3, 154, 17, false, false, 0, 0, 0, 93_611_994_029_295_452_160, 17_973_502_853_624_726_814_720, 21_630_179_074_374_081_079_373_376, 0),
                ],
            ),
            (
                "generalfp",
                24,
                GENERAL_LIMBS,
                0,
                28937,
                27_268_860_619_390_976,
                &[
                    er(28937, 16, 1809, 13, true, true, 11, 16, 4, 27_268_860_619_390_976, 6_544_604_286_828_881_920, 47_780_539_761_662_835_324_961, 223_389_159_657_092_502_872),
                    er(3181, 6, 531, 16, true, true, 13, 16, 4, 6_544_604_286_828_881_920, 1_570_705_055_129_393_192_960, 4_016_254_002_461_875_835_664_784, 53_613_399_215_083_287_653_036),
                    er(995, 4, 249, 18, true, false, 16, 21, 3, 1_570_705_055_129_393_192_960, 339_272_303_331_981_780_910_080, 593_461_405_532_292_110_180_535_169, 11_580_494_620_398_311_455_064_064),
                    er(465, 3, 155, 21, false, false, 0, 0, 0, 339_272_303_331_981_780_910_080, 65_140_282_239_740_501_934_735_360, 78_392_953_297_704_675_345_873_997_284, 0),
                ],
            ),
        ];

        const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
        for &(label, nv, leaf, mask, exp_n0, exp_in_sq, exp_rounds) in expected {
            let s = OuterLab71Shape::with_tier(nv, leaf, mask, SecurityTier::Everyday80).unwrap();
            let n0 = s.w1_len(s.widest_kind());
            let plan = OuterLabPlan::build_for_tier(n0, s.w1_bound_sq, SecurityTier::Everyday80).unwrap();
            // Exercise deployed metadata through nv=24. The cursor parser
            // requires at least one byte beyond the header.
            let mut header = olb1_header(&plan, &[0; 32], &[1; 32], &[2; 32], &Ring71Coeff::ZERO).unwrap();
            header.push(0);
            let (decoded, used) = crate::outer_lab_nostd::parse_olb_header(&header).unwrap();
            assert_eq!(used + 1, header.len());
            assert_eq!(decoded.max_lane_rings, plan.rounds.iter().map(|r| r.arity * r.bw).max().unwrap());
            assert_eq!(plan.n0, exp_n0, "{label} nv={nv} n0");
            assert_eq!(plan.in_bound_sq, exp_in_sq, "{label} nv={nv} in_bound_sq");
            assert_eq!(plan.rounds.len(), exp_rounds.len(), "{label} nv={nv} round count");
            let mut cur_n = plan.n0;
            let mut cur_in = plan.in_bound_sq;
            for (i, (rp, exp)) in plan.rounds.iter().zip(exp_rounds).enumerate() {
                let is_last = i + 1 == plan.rounds.len();
                assert_eq!(rp.n_in, cur_n, "{label} nv={nv} r{i} n_in chain");
                assert_eq!(rp.in_bound_sq, cur_in, "{label} nv={nv} r{i} in_bound_sq chain");
                assert!(rp.beta_a_sq < MAX_BETA_SQ);
                assert!(root_hermite_delta0_ring71(rp.beta_a_sq, rp.rank_a) <= 1.0045);
                if rp.rank_o > 0 {
                    assert!(rp.beta_o_sq < MAX_BETA_SQ);
                    assert!(root_hermite_delta0_ring71(rp.beta_o_sq, rp.rank_o) <= 1.0045);
                } else {
                    assert!(!rp.commit_t && !rp.commit_h);
                }
                if is_last {
                    assert!(!rp.commit_t && !rp.commit_h);
                }
                let got = er(
                    rp.n_in,
                    rp.arity,
                    rp.bw,
                    rp.rank_a,
                    rp.commit_t,
                    rp.commit_h,
                    rp.rank_o,
                    rp.digit_bits,
                    rp.digits,
                    rp.in_bound_sq,
                    rp.out_bound_sq,
                    rp.beta_a_sq,
                    rp.beta_o_sq,
                );
                assert_eq!(&got, exp, "{label} nv={nv} round {i}");
                cur_n = rp.n_out();
                cur_in = rp.out_bound_sq;
            }
        }
    }

    #[test]
    fn standalone_outer_lab_fiat_shamir_binds_crs_lane_and_rhs() {
        let n0 = 16usize;
        let mut rng = SplitMix64::new(0xF5B1_0001);
        let witness: Vec<Ring71Coeff> = (0..n0).map(|_| random_short(&mut rng, 16)).collect();
        let true_sq: u128 = witness
            .iter()
            .flat_map(|e| e.centered())
            .map(|v| (v as i128 * v as i128) as u128)
            .sum();
        let plan = OuterLabPlan::build_for_tier(n0, true_sq.max(1), SecurityTier::Everyday80).unwrap();
        let crs = OuterLabCrs::setup(&plan, [0x11u8; 32]);
        let mut xrng = XofRng::from_seed([0x22u8; 32]);
        let lane: Vec<Ring71Ntt> =
            (0..n0).map(|_| Ring71Coeff(core::array::from_fn(|_| xrng.fp())).to_ntt()).collect();
        let w_ntt: Vec<Ring71Ntt> = witness.iter().map(Ring71Coeff::to_ntt).collect();
        let rhs = dot71(&lane, &w_ntt);

        let proof = prove_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-fs"), witness, lane.clone(), rhs, None)
            .expect("honest proof");
        verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-fs"), lane.clone(), rhs, &proof, None)
            .expect("honest verify");

        // 1. Tampering any CRS matrix entry alters Fiat-Shamir challenges before JL trace check.
        let mut bad_crs = OuterLabCrs::setup(&plan, [0x11u8; 32]);
        bad_crs.rounds[0].a_mat[0][0].0[0] += Fp::ONE;
        assert_eq!(
            verify_outer_lab(&bad_crs, &plan, &mut Transcript::new(b"olab-fs"), lane.clone(), rhs, &proof, None),
            Err(TailError::JlTraceMismatch)
        );
        // 2. Different CRS seed is rejected before JL trace check.
        let other_crs = OuterLabCrs::setup(&plan, [0x99u8; 32]);
        assert_eq!(
            verify_outer_lab(&other_crs, &plan, &mut Transcript::new(b"olab-fs"), lane.clone(), rhs, &proof, None),
            Err(TailError::JlTraceMismatch)
        );
        // 3. Tampering `lane` alters Fiat-Shamir challenges BEFORE round-0 JL opens (blocks adaptive lane choice).
        let mut bad_lane = lane.clone();
        bad_lane[0].0[0] += Fp::ONE;
        assert_eq!(
            verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-fs"), bad_lane, rhs, &proof, None),
            Err(TailError::JlTraceMismatch)
        );
        // 4. Tampering `rhs` alters Fiat-Shamir challenges BEFORE round-0 JL opens (blocks adaptive rhs choice).
        let bad_rhs = rhs.add(&Ring71Coeff::one());
        assert_eq!(
            verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-fs"), lane, bad_rhs, &proof, None),
            Err(TailError::JlTraceMismatch)
        );
    }

    #[test]
    fn standard128_outer_lab_meets_delta0_and_2_minus_128_post_grinding() {
        use crate::params::{OuterLab71Shape, GENERAL_LIMBS};
        use crate::ring71::{CHAL71_STD128_T1, CHAL71_STD128_T2, chal71_split_set_log2};

        const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
        let log2_c = chal71_split_set_log2(CHAL71_STD128_T1, CHAL71_STD128_T2);
        // 32 trials * degree-2 = 64 / |C_{30, 11}| = 2^-131.69 per round; the complete union bound
        // over every round is `ring71::slb_soundness_terms`, which covers up to 4 rounds.
        let trials = SecurityTier::Standard128.fold_max_trials() as f64;
        assert!(log2_c - (2.0 * trials).log2() > 131.6);

        for (leaf, mask) in [(1usize, 0usize), (1, 1280), (GENERAL_LIMBS, 0)] {
            for nv in [16usize, 20, 24] {
                let s = OuterLab71Shape::with_tier(nv, leaf, mask, SecurityTier::Standard128).unwrap();
                assert_eq!(s.tier, SecurityTier::Standard128);
                let n0 = s.w1_len(s.widest_kind());
                let plan = OuterLabPlan::build_for_tier(n0, s.w1_bound_sq, SecurityTier::Standard128).unwrap();
                assert_eq!(plan.tier, SecurityTier::Standard128);
                assert!(plan.rounds.len() <= crate::ring71::OUTER_LAB_ROUNDS_MAX);
                for (i, rp) in plan.rounds.iter().enumerate() {
                    assert!(rp.beta_a_sq < MAX_BETA_SQ, "nv={nv} r{i} beta_a wrapped");
                    let d0_a = root_hermite_delta0_ring71(rp.beta_a_sq, rp.rank_a);
                    assert!(d0_a <= SecurityTier::Standard128.max_delta0_f64(), "nv={nv} r{i} d0_a={d0_a}");
                    if rp.rank_o > 0 {
                        assert!(rp.beta_o_sq < MAX_BETA_SQ, "nv={nv} r{i} beta_o wrapped");
                        let d0_o = root_hermite_delta0_ring71(rp.beta_o_sq, rp.rank_o);
                        assert!(d0_o <= SecurityTier::Standard128.max_delta0_f64(), "nv={nv} r{i} d0_o={d0_o}");
                    }
                }
            }
        }

        // End-to-end Standard128 prove/verify roundtrip & cross-tier plan rejection.
        let n0 = 400usize;
        let mut rng = SplitMix64::new(0x5128_0001);
        let witness: Vec<Ring71Coeff> = (0..n0).map(|_| random_short(&mut rng, 64)).collect();
        let true_sq: u128 = witness
            .iter()
            .flat_map(|e| e.centered())
            .map(|v| (v as i128 * v as i128) as u128)
            .sum();
        let plan = OuterLabPlan::build_for_tier(n0, true_sq.max(1), SecurityTier::Standard128).unwrap();
        let crs = OuterLabCrs::setup(&plan, [0x51u8; 32]);
        let mut xrng = XofRng::from_seed([0x52u8; 32]);
        let lane: Vec<Ring71Ntt> =
            (0..n0).map(|_| Ring71Coeff(core::array::from_fn(|_| xrng.fp())).to_ntt()).collect();
        let w_ntt: Vec<Ring71Ntt> = witness.iter().map(Ring71Coeff::to_ntt).collect();
        let rhs = dot71(&lane, &w_ntt);
        let proof = prove_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-s128"), witness, lane.clone(), rhs, None)
            .expect("honest Standard128 outer_lab prove");
        let bytes = proof.to_bytes();
        let back = OuterLabProof::from_bytes(&plan, &bytes).unwrap();
        assert_eq!(back, proof);
        for r in &proof.rounds {
            assert!(r.fold_nonce < SecurityTier::Standard128.fold_max_trials());
            let width = r.jl.projection[0] as usize;
            assert_eq!(r.jl.projection.len(), 1 + (2 * JL_ROWS * width).div_ceil(8));
        }
        verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-s128"), lane.clone(), rhs, &back, None)
            .expect("honest Standard128 outer_lab verify");
        // A second projection block above `256 B^2` is rejected even when the first is in range.
        let mut bad = back.clone();
        let mut p = unpack_wide(&bad.rounds[0].jl.projection, 2 * JL_ROWS).unwrap();
        p[JL_ROWS] = (ceil_sqrt(plan.rounds[0].in_bound_sq.saturating_mul(256)) + 1) as i64;
        bad.rounds[0].jl.projection = pack_wide(&p).unwrap();
        assert_eq!(
            verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-s128"), lane.clone(), rhs, &bad, None),
            Err(TailError::JlProjectionBound)
        );
        // A nonce in `32..64` (valid for `Everyday80`) is rejected for `Standard128`.
        let mut bad_nonce = back.clone();
        bad_nonce.rounds[0].fold_nonce = SecurityTier::Standard128.fold_max_trials();
        assert!(OuterLabProof::from_bytes(&plan, &bad_nonce.to_bytes()).is_none());
        assert_eq!(
            verify_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-s128"), lane, rhs, &bad_nonce, None),
            Err(TailError::Shape)
        );
    }
}


#[cfg(test)]
mod quad_tests {
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    use super::*;

    fn small(rng: &mut SplitMix64, bound: i64) -> Ring71Coeff {
        Ring71Coeff::from_signed(&core::array::from_fn(|_| (rng.next_u64() % (2 * bound as u64 + 1)) as i64 - bound))
    }

    fn fnv(b: &[u8]) -> u64 {
        b.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &x| (h ^ x as u64).wrapping_mul(0x0100_0000_01b3))
    }

    /// Independent reference `sum_b beta(u_b, u_b)` straight from the definition (coefficient domain).
    fn quad_value(quad: &OuterQuad, plan: &OuterLabPlan, u: &[Ring71Coeff]) -> Ring71Coeff {
        let bw = plan.rounds[0].bw;
        let l = quad.chunk0;
        let mut acc = Ring71Coeff::ZERO;
        for b in 0..plan.rounds[0].arity {
            for &(gx, gy, s) in &quad.pairs {
                for i in 0..l {
                    let x = u[b * bw + gx * l + i];
                    let y = u[b * bw + gy * l + i];
                    acc = acc.add(&s.mul(&x.mul(&y)));
                }
            }
        }
        acc
    }

    struct Inst {
        plan: OuterLabPlan,
        crs: OuterLabCrs,
        quad: OuterQuad,
        u: Vec<Ring71Coeff>,
        lane: Vec<Ring71Ntt>,
        weight: Ring71Coeff,
        rhs_lin: Ring71Coeff,
    }

    fn instance(n0: usize, seed: u64, tier: SecurityTier) -> Inst {
        let bound = 16i64;
        let in_bound_sq = (n0 as u128) * DEG71 as u128 * (bound * bound) as u128;
        let plan = OuterLabPlan::build_for_tier(n0, in_bound_sq, tier).unwrap();
        let r0 = plan.rounds[0];
        let later: usize = plan.rounds[1..].iter().map(|r| r.arity).product();
        let groups = 3usize;
        let chunk0 = later * (r0.bw / (4 * groups * later)).max(1);
        let quad = OuterQuad {
            groups,
            chunk0,
            pairs: vec![
                (0, 1, Ring71Coeff::from_signed(&core::array::from_fn(|k| if k == 0 { 71 } else { 0 }))),
                (2, 2, Ring71Coeff::one()),
                (1, 2, Ring71Coeff::from_signed(&core::array::from_fn(|k| k as i64 - 35))),
            ],
        };
        assert!(quad.fits(&plan), "n0={n0} plan={:?}", plan.rounds);
        let mut rng = SplitMix64::new(seed);
        let mut u = vec![Ring71Coeff::ZERO; plan.round0_padded_len()];
        let quad_count = r0.arity * chunk0;
        for k in 0..groups {
            for i in 0..quad_count {
                u[quad.round0_quad_index(&plan, k, i)] = small(&mut rng, bound);
            }
        }
        for j in 0..(n0 - groups * quad_count) {
            u[quad.round0_rest_index(&plan, j)] = small(&mut rng, bound);
        }
        let crs = OuterLabCrs::setup(&plan, [0x41u8; 32]);
        let mut xrng = XofRng::from_seed([0x42u8; 32]);
        let lane: Vec<Ring71Ntt> =
            (0..u.len()).map(|_| Ring71Coeff(core::array::from_fn(|_| xrng.fp())).to_ntt()).collect();
        let weight = Ring71Coeff(core::array::from_fn(|_| xrng.fp()));
        let u_ntt: Vec<Ring71Ntt> = u.iter().map(Ring71Coeff::to_ntt).collect();
        let rhs_lin = dot71(&lane, &u_ntt);
        Inst { plan, crs, quad, u, lane, weight, rhs_lin }
    }

    fn run(n0: usize, seed: u64, tier: SecurityTier, want_rounds: usize) {
        let inst = instance(n0, seed, tier);
        assert_eq!(inst.plan.rounds.len(), want_rounds, "n0={n0}");
        let claim = OuterQuadClaim { quad: &inst.quad, weight: inst.weight };
        let rhs = inst.rhs_lin.add(&inst.weight.mul(&quad_value(&inst.quad, &inst.plan, &inst.u)));
        let label = b"olab-quad";
        let proof =
            prove_outer_lab(&inst.crs, &inst.plan, &mut Transcript::new(label), inst.u.clone(), inst.lane.clone(), rhs, Some(&claim))
                .expect("honest quad prover");
        let back = OuterLabProof::from_bytes(&inst.plan, &proof.to_bytes()).unwrap();
        assert_eq!(back, proof);
        let v = |lane: &[Ring71Ntt], rhs: Ring71Coeff, p: &OuterLabProof, q: Option<&OuterQuadClaim>| {
            verify_outer_lab(&inst.crs, &inst.plan, &mut Transcript::new(label), lane.to_vec(), rhs, p, q)
        };
        v(&inst.lane, rhs, &back, Some(&claim)).expect("honest quad verify");

        // Wrong rhs, wrong weight, quad claim dropped.
        assert!(v(&inst.lane, rhs.add(&Ring71Coeff::one()), &proof, Some(&claim)).is_err());
        let bad_w = OuterQuadClaim { quad: &inst.quad, weight: inst.weight.add(&Ring71Coeff::one()) };
        assert!(v(&inst.lane, rhs, &proof, Some(&bad_w)).is_err());
        assert!(v(&inst.lane, rhs, &proof, None).is_err());
        let other_pattern = OuterQuad { pairs: inst.quad.pairs[..2].to_vec(), ..inst.quad.clone() };
        let bad_pat = OuterQuadClaim { quad: &other_pattern, weight: inst.weight };
        assert!(v(&inst.lane, rhs, &proof, Some(&bad_pat)).is_err());

        // Witness meets the linear part only: the (honestly run) prover's proof must not verify.
        let lin_only = prove_outer_lab(
            &inst.crs,
            &inst.plan,
            &mut Transcript::new(label),
            inst.u.clone(),
            inst.lane.clone(),
            inst.rhs_lin,
            Some(&claim),
        )
        .unwrap();
        assert!(v(&inst.lane, inst.rhs_lin, &lin_only, Some(&claim)).is_err());

        // Tampered cross term (last round, sent directly) and tampered final witness.
        let mut bad_h = proof.clone();
        if let HCommitMsg::Direct(hs) = &mut bad_h.rounds.last_mut().unwrap().h_msg {
            hs[0] = hs[0].add(&Ring71Coeff::one());
        } else {
            panic!("last round sends h directly");
        }
        assert!(v(&inst.lane, rhs, &bad_h, Some(&claim)).is_err());
        let mut bad_z = proof.clone();
        let mid = bad_z.final_witness.len() / 2;
        bad_z.final_witness[mid] ^= 0x10;
        assert!(v(&inst.lane, rhs, &bad_z, Some(&claim)).is_err());
        if inst.plan.rounds.len() > 1 {
            let mut bad_h0 = proof.clone();
            match &mut bad_h0.rounds[0].h_msg {
                HCommitMsg::Direct(hs) => hs[0] = hs[0].add(&Ring71Coeff::one()),
                HCommitMsg::Outer(c) => c[0] = c[0].add(&Ring71Coeff::one()),
            }
            assert!(v(&inst.lane, rhs, &bad_h0, Some(&claim)).is_err());
        }
    }

    #[test]
    fn outer_lab_quad_completeness_and_tamper_two_rounds() {
        run(1600, 0x0A0D_0002, SecurityTier::Everyday80, 2);
    }

    #[test]
    fn outer_lab_quad_completeness_and_tamper_three_rounds() {
        run(4000, 0x0A0D_0003, SecurityTier::Everyday80, 3);
    }

    #[test]
    fn outer_lab_quad_standard128_roundtrip() {
        let inst = instance(1600, 0x0A0D_0128, SecurityTier::Standard128);
        let claim = OuterQuadClaim { quad: &inst.quad, weight: inst.weight };
        let rhs = inst.rhs_lin.add(&inst.weight.mul(&quad_value(&inst.quad, &inst.plan, &inst.u)));
        let proof = prove_outer_lab(&inst.crs, &inst.plan, &mut Transcript::new(b"q128"), inst.u.clone(), inst.lane.clone(), rhs, Some(&claim))
            .unwrap();
        verify_outer_lab(&inst.crs, &inst.plan, &mut Transcript::new(b"q128"), inst.lane.clone(), rhs, &proof, Some(&claim)).unwrap();
    }

    #[test]
    fn outer_lab_quad_fits_rejects_bad_patterns() {
        let inst = instance(1600, 1, SecurityTier::Everyday80);
        let q = &inst.quad;
        for bad in [OuterQuad { groups: 0, ..q.clone() }, OuterQuad { chunk0: q.chunk0 + 1, ..q.clone() }] {
            let claim = OuterQuadClaim { quad: &bad, weight: inst.weight };
            let mut tr = Transcript::new(b"bad-layout");
            let mut untouched = tr.clone();
            let result = prove_outer_lab(&inst.crs, &inst.plan, &mut tr, inst.u.clone(),
                inst.lane.clone(), inst.rhs_lin, Some(&claim));
            assert!(matches!(result, Err(ProveError::Shape)));
            assert_eq!(tr.challenge_bytes32(), untouched.challenge_bytes32());
        }
        assert!(!OuterQuad { groups: 0, ..q.clone() }.fits(&inst.plan));
        assert!(!OuterQuad { chunk0: q.chunk0 + 1, ..q.clone() }.fits(&inst.plan));
        assert!(!OuterQuad { chunk0: inst.plan.rounds[0].bw, ..q.clone() }.fits(&inst.plan));
        assert!(!OuterQuad { pairs: vec![(3, 0, Ring71Coeff::one())], ..q.clone() }.fits(&inst.plan));
    }

    /// `quad = None` keeps every pre-existing linear proof byte-identical (hashes recorded on the
    /// tree before the quadratic extension landed).
    #[test]
    fn outer_lab_quad_none_path_byte_identical() {
        for (n0, seed, want_len, want_hash) in
            [(400usize, 1u64, 26_252usize, 0xa782_c235_7076_2481u64), (2575, 2, 53_732, 0xd7bf_82d1_f6e2_4816)]
        {
            let mut rng = SplitMix64::new(seed);
            let witness: Vec<Ring71Coeff> = (0..n0)
                .map(|_| Ring71Coeff::from_signed(&core::array::from_fn(|_| (rng.next_u64() % 129) as i64 - 64)))
                .collect();
            let true_sq: u128 =
                witness.iter().flat_map(|e| e.centered()).map(|v| (v as i128 * v as i128) as u128).sum();
            let plan = OuterLabPlan::build_for_tier(n0, true_sq.max(1), SecurityTier::Everyday80).unwrap();
            let crs = OuterLabCrs::setup(&plan, [0x3Cu8; 32]);
            let mut xrng = XofRng::from_seed([0x3Du8; 32]);
            let lane: Vec<Ring71Ntt> =
                (0..n0).map(|_| Ring71Coeff(core::array::from_fn(|_| xrng.fp())).to_ntt()).collect();
            let w_ntt: Vec<Ring71Ntt> = witness.iter().map(Ring71Coeff::to_ntt).collect();
            let rhs = dot71(&lane, &w_ntt);
            let b = prove_outer_lab(&crs, &plan, &mut Transcript::new(b"olab-quad-none"), witness, lane, rhs, None)
                .unwrap()
                .to_bytes();
            assert_eq!((b.len(), fnv(&b)), (want_len, want_hash), "n0={n0}");
        }
    }
}

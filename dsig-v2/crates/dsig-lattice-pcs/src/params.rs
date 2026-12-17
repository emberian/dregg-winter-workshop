//! 2-tier `Ring71` + Outer-Committed `LaBRADOR` + Exact-`l_2` Tail PCS parameters (`params.rs`).
//!
//! Every tier's Module-SIS rank (`kappa_0` for root `B`, `kappa_1` for leaf `A`, `kappa_v` for
//! row-eval outer commitment `B_v`) and every round of [`OuterLabPlan`] is sized via
//! [`sis_rank_ring71_for_tier`] so that EVERY matrix satisfies the chosen [`SecurityTier`] bound
//! (`SecurityTier::Everyday80` default: `delta_0 <= 1.0045`, `beta = 335`, `97.8`-bit classical /
//! `86.1`-bit quantum Core-SVP; `SecurityTier::Standard128`: `delta_0 <= 1.003409`, `beta = 499`,
//! `145.7`-bit classical / `128.2`-bit quantum Core-SVP) and `beta_2 < p61 / 2` over
//! `Z_{p61}[X] / Phi_71(X)`.

use alloc::vec::Vec;

use dsig_field::fp::P;
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::outer_lab::{OuterLabCrs, OuterLabPlan, estimate_outer_lab_bytes};
use crate::ring71::{
    CHAL71_L2_SQ, CHAL71_STD128_L2_SQ, DEG71, IDX71, RING71_WIRE_BYTES, Ring71Coeff, Ring71Ntt,
    SecurityTier, exact_decomp_params, sis_rank_ring71_for_tier,
};
use crate::jl::{ceil_sqrt, jl_proven_sq};

/// Balanced base-`2^11` digits (`[-1023, 1024]`) used for decomposing `GeneralFp` leaves.
pub const DECOMP_BITS: u32 = 11;
/// Digits needed for an arbitrary centered `Fp61` value (`|c| <= (p - 1) / 2 < 2^60`).
pub const DECOMP_LIMBS: usize = 6;
/// Digits of the `GeneralFp` leaf split (`6 x 11 = 66` bits cover all of `Fp61`).
pub const GENERAL_LIMBS: usize = DECOMP_LIMBS;
pub const LIMB_BITS: u32 = DECOMP_BITS;
/// Infinity bound of every balanced base-`2^11` digit (`[-1023, 1024]`).
pub const DECOMP_INF: i64 = 1 << (DECOMP_BITS - 1);

/// Number of scalars packed into the low coefficients `0..64` of each `Ring71` leaf element
/// (coefficients `64..70` are zero so power-of-two hypercube indexing factors cleanly).
pub const LEAF_SCALARS_PER_RING: usize = 64;

/// Signed bit-width of the flat parity masks (`|m| <= 2^(BRIDGE_MASK_BITS - 1)`).
pub const BRIDGE_MASK_BITS: u32 = 32;
/// Largest parity-mask magnitude, `2^31`: masks are uniform on the `2^32 + 1` integers
/// `[-2^31, 2^31]`, and a value `c` is published as `c' = c + 2m`.
///
/// This preserves `c mod 2` and nothing stronger. For two values `c_0, c_1` of equal parity,
/// `c_0 + 2m` and `c_1 + 2m` are at statistical distance exactly `min(1, |c_0 - c_1| / (2 (2^32 + 1)))`, so
/// `n` independent coordinates with `|c_0 - c_1| <= D` are within `n D / (2 (2^32 + 1))`: in the
/// bridge (`n = 320 * 2^l2`, `0 <= c <= 2^l1`) at most `320 * 2^(l2 + l1 - 1) / (2^32 + 1)`; in
/// `SLB1` (`n = 162`, `|c| <= p_max_honest`) at most `162 * p_max_honest / (2^32 + 1)`. Any two
/// distinct equal-parity values are already `>= 1 / (2^32 + 1)` apart, so this is never a
/// `2^-40` statistical hiding mask, and neither `SLB1` nor the OuterLab71 bridge is zero-knowledge
/// (their `OuterLab` openings publish witness-derived data). No security claim rests on it.
pub const BRIDGE_MASK_MAX: i64 = 1i64 << (BRIDGE_MASK_BITS - 1);

/// Largest `|v|` exactly representable by `limbs` balanced base-`2^bits` digits in
/// `(-2^(bits-1), 2^(bits-1)]` (the negative side is the binding one).
pub const fn balanced_coverage(bits: u32, limbs: usize) -> u128 {
    let base = 1u128 << bits;
    let digit = (base >> 1) - 1;
    digit * ((1u128 << (bits as usize * limbs)) - 1) / (base - 1)
}

/// Fewest balanced base-`2^bits` digits covering every `|v| <= bound`.
pub const fn decomp_limbs_for_bits(bits: u32, bound: u128) -> usize {
    let mut k = 1;
    while balanced_coverage(bits, k) < bound {
        k += 1;
    }
    k
}

/// Fewest balanced base-`2^DECOMP_BITS` digits covering every `|v| <= bound`.
pub const fn decomp_limbs_for(bound: u128) -> usize {
    decomp_limbs_for_bits(DECOMP_BITS, bound)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColumnKind {
    /// `{0, 1}` vector (Keccak boundary bits, selectors, one-hot indicators): one leaf limb,
    /// committed with additions only, range enforced by `b(1 - b) = 0`.
    Bit,
    /// `{-1, 0, +1}` vector: one leaf limb, committed with add/sub only, range enforced by
    /// `w(w - 1)(w + 1) = 0`.
    Ternary,
    /// Arbitrary `Fp61` column split into `GENERAL_LIMBS = 6` balanced base-`2^11` limbs,
    /// committed via SIMD int16 Ajtai GEMM (`ajtai_int8.rs`).
    GeneralFp,
}

impl ColumnKind {
    pub const fn limb_count(self) -> usize {
        match self {
            Self::Bit | Self::Ternary => 1,
            Self::GeneralFp => GENERAL_LIMBS,
        }
    }

    pub const fn limb_inf_bound(self) -> u64 {
        match self {
            Self::Bit | Self::Ternary => 1,
            Self::GeneralFp => DECOMP_INF as u64,
        }
    }

    /// Whether the opening carries an exact Hamming-weight (`sum w^2`) claim.
    pub const fn has_weight_claim(self) -> bool {
        matches!(self, Self::Bit | Self::Ternary)
    }

    pub const fn tag(self) -> u8 {
        match self {
            Self::Bit => 1,
            Self::Ternary => 2,
            Self::GeneralFp => 3,
        }
    }
}

/// 2-tier `Ring71` PCS geometry (`N = 64 * m_rows * n_col`), with exact Module-SIS ranks sized for
/// `tier.max_delta0_f64()` on every tier (`A`, `B`, `B_v`): `delta_0 <= 1.0045` (`beta = 335`,
/// `97.8`-bit classical / `86.1`-bit quantum Core-SVP) for [`SecurityTier::Everyday80`] and
/// `delta_0 <= 1.003409` (`beta = 499`, `145.7`-bit classical / `128.2`-bit quantum Core-SVP) for
/// [`SecurityTier::Standard128`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OuterLab71Shape {
    pub tier: SecurityTier,
    pub num_vars: usize,
    pub leaf_limbs: usize,
    pub l_row: usize,
    pub l_col: usize,
    pub m_rows: usize,
    pub n_col: usize,
    /// Number of signed bridge-mask integers committed inside `root` (`0` for plain PCS).
    pub mask_counts: usize,
    /// Balanced base-`2^b_t` decomposition of tier-1 row commitments `t_i`.
    pub b_t: u32,
    pub d_t: usize,
    /// Balanced base-`2^b_v` decomposition of row evaluation rings `v_{i, s}`.
    pub b_v: u32,
    pub d_v: usize,
    /// Balanced base-`2^b_m` decomposition of bridge mask rings (`0` if `mask_counts == 0`).
    pub b_m: u32,
    pub d_m: usize,
    /// Module-SIS rank of root commitment `B` (`delta_0(beta_b_sq, kappa_0) <= tier.max_delta0_f64()`).
    pub kappa_0: usize,
    /// Module-SIS rank of leaf commitment `A` (`delta_0(beta_a_sq, kappa_1) <= tier.max_delta0_f64()`).
    pub kappa_1: usize,
    /// Module-SIS rank of row-eval outer commitment `B_v` (`== kappa_0`, `delta_0 <= tier.max_delta0_f64()`).
    pub kappa_v: usize,
    /// Honest squared `l_2` bound of the round-0 `OuterLab` witness `W_1` for `widest_kind()`.
    pub w1_bound_sq: u128,
    /// Extracted squared lift norm bound `beta_B^2 = (2 B_{ext,1})^2` for `B` and `B_v`.
    pub beta_b_sq: u128,
    /// Extracted squared lift norm bound `beta_A^2 = (8 L B_{ext,1})^2` for `A`.
    pub beta_a_sq: u128,
}

impl OuterLab71Shape {
    /// Shape capable of opening every [`ColumnKind`] (plain, no bridge mask).
    pub fn new(num_vars: usize) -> Option<Self> {
        Self::with_options(num_vars, GENERAL_LIMBS, 0)
    }

    /// Compact shape for norm-1 (`Bit` / `Ternary`) columns (plain, no bridge mask).
    pub fn with_leaf_limbs(num_vars: usize, leaf_limbs: usize) -> Option<Self> {
        Self::with_options(num_vars, leaf_limbs, 0)
    }

    /// Optimal 2-tier `Ring71` shape for `(num_vars, leaf_limbs, mask_counts)` under the default
    /// [`SecurityTier::Everyday80`] Core-SVP profile (`delta_0 <= 1.0045`, `beta = 335`,
    /// `97.8`-bit classical / `86.1`-bit quantum Core-SVP).
    pub fn with_options(num_vars: usize, leaf_limbs: usize, mask_counts: usize) -> Option<Self> {
        Self::with_tier(num_vars, leaf_limbs, mask_counts, SecurityTier::Everyday80)
    }

    /// Optimal 2-tier `Ring71` shape for `(num_vars, leaf_limbs, mask_counts, tier)` minimizing
    /// wire bytes with worst-case deterministic `LEASH`-safe decomposition bounds and enforcing
    /// `tier`'s Core-SVP bound on every matrix (`Everyday80`: `delta_0 <= 1.0045`, `beta = 335`,
    /// `97.8`-bit classical / `86.1`-bit quantum Core-SVP; `Standard128`: `delta_0 <= 1.003409`,
    /// `beta = 499`, `145.7`-bit classical / `128.2`-bit quantum Core-SVP).
    pub fn with_tier(
        num_vars: usize,
        leaf_limbs: usize,
        mask_counts: usize,
        tier: SecurityTier,
    ) -> Option<Self> {
        if !(12..=28).contains(&num_vars) || !(leaf_limbs == 1 || leaf_limbs == GENERAL_LIMBS) {
            return None;
        }
        let lm = num_vars - 6;
        let max_l_row = lm.saturating_sub(2).min(if num_vars <= 26 { 7 } else { 9 });
        let min_l_row = 2.min(max_l_row);

        let b_candidates: &[u32] = if leaf_limbs == 1 {
            &[6, 7, 8, 9, 10, 11]
        } else {
            &[11, 13, 16]
        };

        let mut best: Option<(usize, Self)> = None;
        for l_row in min_l_row..=max_l_row {
            let l_col = lm - l_row;
            for &b_t in b_candidates {
                for &b_v in b_candidates {
                    if b_t.abs_diff(b_v) > 2 {
                        continue;
                    }
                    let Some(cand) =
                        Self::eval_candidate(num_vars, leaf_limbs, l_row, l_col, mask_counts, b_t, b_v, tier)
                    else {
                        continue;
                    };
                    let Some(plan) = OuterLabPlan::build_for_tier(
                        cand.w1_len(cand.widest_kind()),
                        cand.w1_bound_sq,
                        tier,
                    ) else {
                        continue;
                    };
                    let est = (cand.kappa_0 + cand.kappa_v) * RING71_WIRE_BYTES
                        + cand.m_rows * 40
                        + estimate_outer_lab_bytes(&plan);
                    if best.as_ref().is_none_or(|(b, _)| est < *b) {
                        best = Some((est, cand));
                    }
                }
            }
        }
        best.map(|(_, s)| s)
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_candidate(
        num_vars: usize,
        leaf_limbs: usize,
        l_row: usize,
        l_col: usize,
        mask_counts: usize,
        b_t: u32,
        b_v: u32,
        tier: SecurityTier,
    ) -> Option<Self> {
        const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
        const MAX_BOUND_SQ: u128 = 1u128 << 114;

        let m_rows = 1usize << l_row;
        let n_col = 1usize << l_col;
        let (d_t, sq_t_1) = exact_decomp_params(b_t);
        let (d_v, sq_v_1) = exact_decomp_params(b_v);

        let (b_m, d_m, mask_raw_rings) = if mask_counts > 0 {
            let dm = decomp_limbs_for_bits(b_t, BRIDGE_MASK_MAX as u128);
            (b_t, dm, mask_counts.div_ceil(DEG71))
        } else {
            (0, 0, 0)
        };
        let len_gm = mask_raw_rings * d_m;

        // Honest squared `l_2` norm of leaf matrix `S` for `widest_kind()`:
        let s_norm_sq: u128 = if leaf_limbs == 1 {
            1u128 << num_vars
        } else {
            (DECOMP_INF as u128)
                .checked_mul(DECOMP_INF as u128)?
                .checked_mul(leaf_limbs as u128)?
                .checked_mul(1u128 << num_vars)?
        };
        // Empirical mean of `||sum c_i s_i||_2^2 / ||S||_2^2` is 68 (Bit) / 128 (dense) for `C_{28, 9}`.
        // Keep `Everyday80` identical and scale `Standard128` proportionally to `||c||_2^2`.
        let base_grow: u128 = if leaf_limbs == 1 && num_vars >= 16 { 180 } else { 256 };
        let grow_r0: u128 = match tier {
            SecurityTier::Everyday80 => base_grow,
            SecurityTier::Standard128 => (base_grow * CHAL71_STD128_L2_SQ as u128).div_ceil(CHAL71_L2_SQ as u128),
        };
        let b_z0_sq = s_norm_sq.checked_mul(grow_r0)?;

        let mut kappa_0 = 4usize;
        let mut kappa_1 = 6usize;
        let mut w1_bound_sq = 0u128;
        let mut beta_b_sq = 0u128;
        let mut beta_a_sq = 0u128;
        let mut converged = false;

        for _ in 0..8 {
            let half_bt = 1u128 << (b_t - 1);
            let raw_gt_sq = (m_rows as u128)
                .checked_mul(kappa_1 as u128)?
                .checked_mul(DEG71 as u128)?
                .checked_mul(sq_t_1)?
                .checked_add(
                    (kappa_0 as u128)
                        .checked_mul(DEG71 as u128)?
                        .checked_mul(half_bt * half_bt)?,
                )?;
            let raw_gv_sq = (3 * m_rows as u128)
                .checked_mul(DEG71 as u128)?
                .checked_mul(sq_v_1)?;
            let raw_gm_sq = if len_gm > 0 {
                let half_bm = 1u128 << (b_m - 1);
                (len_gm as u128)
                    .checked_mul(DEG71 as u128)?
                    .checked_mul(half_bm * half_bm)?
            } else {
                0
            };
            // Strict worst-case deterministic decomposition norm bound (`LEASH 2026/2898`-safe).
            let dig_sq = raw_gt_sq.checked_add(raw_gv_sq)?.checked_add(raw_gm_sq)?;
            w1_bound_sq = b_z0_sq.checked_add(dig_sq)?;
            if w1_bound_sq >= MAX_BOUND_SQ {
                return None;
            }
            let w1_ext_sq = jl_proven_sq(w1_bound_sq)?;
            let b_ext = ceil_sqrt(w1_ext_sq);
            // Binding of `B` and `B_v`: two openings differ by `<= 2 * b_ext`.
            let beta_b = b_ext.checked_mul(2)?;
            beta_b_sq = beta_b.checked_mul(beta_b)?;
            // Two-transcript relaxed binding of `A` in `Z[X] / Phi_71(X)`:
            // `delta_k' f_k - delta_k f_k'` has norm `<= 8 * tier.chal71_op2_ceil() * b_ext`.
            let beta_a = b_ext.checked_mul(8 * tier.chal71_op2_ceil() as u128)?;
            beta_a_sq = beta_a.checked_mul(beta_a)?;
            if beta_b_sq >= MAX_BETA_SQ || beta_a_sq >= MAX_BETA_SQ {
                return None;
            }

            // Verify no-wraparound mod `p61` for blinded bridge masks (if present):
            // `|m_ext| <= (sum_{d < d_m} 2^{b_m * d}) * b_ext`, and `2^num_vars + 2 * BRIDGE_MASK_MAX + 2 * |m_ext| < P`.
            if len_gm > 0 {
                let mut radix_sum = 0u128;
                for d in 0..d_m {
                    radix_sum = radix_sum.checked_add(1u128 << (b_m as usize * d))?;
                }
                let m_ext = radix_sum.checked_mul(b_ext)?;
                let max_diff = (1u128 << num_vars)
                    .checked_add(2 * BRIDGE_MASK_MAX as u128)?
                    .checked_add(m_ext.checked_mul(2)?)?;
                if max_diff >= P as u128 {
                    return None;
                }
            }

            let new_k0 = sis_rank_ring71_for_tier(beta_b_sq, 1, tier);
            let new_k1 = sis_rank_ring71_for_tier(beta_a_sq, 1, tier);
            if new_k0 == kappa_0 && new_k1 == kappa_1 {
                converged = true;
                break;
            }
            kappa_0 = new_k0;
            kappa_1 = new_k1;
        }
        if !converged {
            return None;
        }
        Some(Self {
            tier,
            num_vars,
            leaf_limbs,
            l_row,
            l_col,
            m_rows,
            n_col,
            mask_counts,
            b_t,
            d_t,
            b_v,
            d_v,
            b_m,
            d_m,
            kappa_0,
            kappa_1,
            kappa_v: kappa_0,
            w1_bound_sq,
            beta_b_sq,
            beta_a_sq,
        })
    }

    pub const fn num_scalars(&self) -> usize {
        1usize << self.num_vars
    }

    pub const fn num_rings(&self) -> usize {
        self.m_rows * self.n_col
    }

    pub const fn raw_leaf_len(&self) -> usize {
        self.leaf_limbs * self.n_col
    }

    pub const fn len_gt(&self) -> usize {
        self.m_rows * self.kappa_1 * self.d_t
    }

    pub const fn mask_raw_rings(&self) -> usize {
        if self.mask_counts == 0 { 0 } else { self.mask_counts.div_ceil(DEG71) }
    }

    pub const fn len_gm(&self) -> usize {
        self.mask_raw_rings() * self.d_m
    }

    /// Length of the root commitment witness `(g_t || blinders || g_m)`.
    pub const fn len_root_witness(&self) -> usize {
        self.len_gt() + self.kappa_0 + self.len_gm()
    }

    pub const fn len_gv(&self) -> usize {
        3 * self.m_rows * self.d_v
    }

    /// Length of the `OuterLab` witness `W_1 = (z || g_t || blinders || g_m || g_v)` for `kind`.
    pub const fn w1_len(&self, kind: ColumnKind) -> usize {
        kind.limb_count() * self.n_col + self.len_root_witness() + self.len_gv()
    }

    pub const fn commit_wire_bytes(&self) -> usize {
        self.kappa_0 * RING71_WIRE_BYTES
    }

    pub const fn widest_kind(&self) -> ColumnKind {
        if self.leaf_limbs >= GENERAL_LIMBS { ColumnKind::GeneralFp } else { ColumnKind::Ternary }
    }

    pub const fn supports(&self, kind: ColumnKind) -> bool {
        kind.limb_count() <= self.leaf_limbs
    }
}

/// Public 2-tier `Ring71` PCS parameters and `OuterLab` CRS.
pub struct OuterLab71Params {
    pub shape: OuterLab71Shape,
    /// Seed every matrix below is expanded from (bound into every opening transcript).
    pub crs_seed: [u8; 32],
    /// Leaf Ajtai matrix `A` in coefficient form (`kappa_1` x `raw_leaf_len`), used by `ajtai_int8`.
    pub a_coeff: Vec<Vec<Ring71Coeff>>,
    /// Leaf Ajtai matrix `A` in CRT evaluation form (`kappa_1` x `raw_leaf_len`).
    pub a_ntt: Vec<Vec<Ring71Ntt>>,
    /// Doubled cyclic-shift table for zero-mul bit/ternary commitments (`a_double[r][j]` has
    /// `142` canonical `u64`s: `[a_0..a_69, 0, a_0..a_69, 0]`, only for the first `n_col` columns).
    pub a_double: Vec<Vec<[u64; 2 * IDX71]>>,
    /// Root outer-commitment matrix `B` (`kappa_0` x `len_root_witness`).
    pub b_ntt: Vec<Vec<Ring71Ntt>>,
    /// Row-eval outer-commitment matrix `B_v` (`kappa_v` x `len_gv`).
    pub bv_ntt: Vec<Vec<Ring71Ntt>>,
    /// `OuterLab` plan & CRS for norm-1 (`Bit`/`Ternary`) openings.
    pub lab_plan_norm1: OuterLabPlan,
    pub lab_crs_norm1: OuterLabCrs,
    /// `OuterLab` plan & CRS for `GeneralFp` openings (`Some` iff `leaf_limbs == GENERAL_LIMBS`).
    pub lab_plan_fp: Option<OuterLabPlan>,
    pub lab_crs_fp: Option<OuterLabCrs>,
}

fn sample_ring71_coeff_matrix(rng: &mut XofRng, rows: usize, cols: usize) -> Vec<Vec<Ring71Coeff>> {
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
            .map(|_| Ring71Coeff(core::array::from_fn(|_| rrng.fp())))
            .collect()
    })
}

fn coeff_mat_to_ntt(mat: &[Vec<Ring71Coeff>]) -> Vec<Vec<Ring71Ntt>> {
    mat.iter()
        .map(|row| par::map_range(row.len(), 32, |j| row[j].to_ntt()))
        .collect()
}

fn build_a_double(a_coeff: &[Vec<Ring71Coeff>], n_col: usize) -> Vec<Vec<[u64; 2 * IDX71]>> {
    a_coeff
        .iter()
        .map(|row| {
            par::map_range(n_col, 32, |j| {
                let mut dbl = [0u64; 2 * IDX71];
                for c in 0..DEG71 {
                    let v = row[j].0[c].value();
                    dbl[c] = v;
                    dbl[IDX71 + c] = v;
                }
                dbl
            })
        })
        .collect()
}

impl OuterLab71Params {
    /// Parameters able to open every [`ColumnKind`] (`Everyday80` default).
    pub fn setup(num_vars: usize, seed: [u8; 32]) -> Option<Self> {
        Self::setup_with_options(num_vars, GENERAL_LIMBS, 0, SecurityTier::Everyday80, seed)
    }

    /// Compact parameters for norm-1 (`Bit` / `Ternary`) columns only (`Everyday80` default).
    pub fn setup_norm1(num_vars: usize, seed: [u8; 32]) -> Option<Self> {
        Self::setup_with_options(num_vars, 1, 0, SecurityTier::Everyday80, seed)
    }

    /// Compact parameters for norm-1 columns with `mask_counts` blinded bridge masks (`Everyday80` default).
    pub fn setup_norm1_with_mask(num_vars: usize, mask_counts: usize, seed: [u8; 32]) -> Option<Self> {
        Self::setup_with_options(num_vars, 1, mask_counts, SecurityTier::Everyday80, seed)
    }

    /// Parameters able to open every [`ColumnKind`] at an explicit [`SecurityTier`].
    pub fn setup_for_tier(num_vars: usize, tier: SecurityTier, seed: [u8; 32]) -> Option<Self> {
        Self::setup_with_options(num_vars, GENERAL_LIMBS, 0, tier, seed)
    }

    /// Compact norm-1 parameters at an explicit [`SecurityTier`].
    pub fn setup_norm1_for_tier(num_vars: usize, tier: SecurityTier, seed: [u8; 32]) -> Option<Self> {
        Self::setup_with_options(num_vars, 1, 0, tier, seed)
    }

    /// Compact norm-1 masked parameters at an explicit [`SecurityTier`].
    pub fn setup_norm1_with_mask_for_tier(
        num_vars: usize,
        mask_counts: usize,
        tier: SecurityTier,
        seed: [u8; 32],
    ) -> Option<Self> {
        Self::setup_with_options(num_vars, 1, mask_counts, tier, seed)
    }

    fn setup_with_options(
        num_vars: usize,
        leaf_limbs: usize,
        mask_counts: usize,
        tier: SecurityTier,
        seed: [u8; 32],
    ) -> Option<Self> {
        let shape = OuterLab71Shape::with_tier(num_vars, leaf_limbs, mask_counts, tier)?;
        let mut rng = XofRng::from_seed(seed);
        let a_coeff = sample_ring71_coeff_matrix(&mut rng, shape.kappa_1, shape.raw_leaf_len());
        let a_ntt = coeff_mat_to_ntt(&a_coeff);
        let a_double = build_a_double(&a_coeff, shape.n_col);
        let b_coeff = sample_ring71_coeff_matrix(&mut rng, shape.kappa_0, shape.len_root_witness());
        let b_ntt = coeff_mat_to_ntt(&b_coeff);
        let bv_coeff = sample_ring71_coeff_matrix(&mut rng, shape.kappa_v, shape.len_gv());
        let bv_ntt = coeff_mat_to_ntt(&bv_coeff);

        let mut seed_n1 = [0u8; 32];
        rng.fill(&mut seed_n1);
        let lab_plan_norm1 = OuterLabPlan::build_for_tier(shape.w1_len(ColumnKind::Bit), shape.w1_bound_sq, tier)?;
        let lab_crs_norm1 = OuterLabCrs::setup(&lab_plan_norm1, seed_n1);

        let (lab_plan_fp, lab_crs_fp) = if leaf_limbs == GENERAL_LIMBS {
            let mut seed_fp = [0u8; 32];
            rng.fill(&mut seed_fp);
            let plan = OuterLabPlan::build_for_tier(shape.w1_len(ColumnKind::GeneralFp), shape.w1_bound_sq, tier)?;
            let crs = OuterLabCrs::setup(&plan, seed_fp);
            (Some(plan), Some(crs))
        } else {
            (None, None)
        };

        Some(Self {
            shape,
            crs_seed: seed,
            a_coeff,
            a_ntt,
            a_double,
            b_ntt,
            bv_ntt,
            lab_plan_norm1,
            lab_crs_norm1,
            lab_plan_fp,
            lab_crs_fp,
        })
    }

    pub fn lab_for(&self, kind: ColumnKind) -> (&OuterLabPlan, &OuterLabCrs) {
        match kind {
            ColumnKind::Bit | ColumnKind::Ternary => (&self.lab_plan_norm1, &self.lab_crs_norm1),
            ColumnKind::GeneralFp => (
                self.lab_plan_fp.as_ref().expect("GeneralFp requires OuterLab71Params::setup"),
                self.lab_crs_fp.as_ref().expect("GeneralFp requires OuterLab71Params::setup"),
            ),
        }
    }

    pub fn commit_wire_bytes(&self) -> usize {
        self.shape.commit_wire_bytes()
    }

    /// Transcript encoding of every public parameter an opening depends on.
    pub fn transcript_descriptor(&self) -> Vec<u8> {
        let s = &self.shape;
        let mut out = Vec::with_capacity(32 + 8 * 11);
        out.extend_from_slice(&self.crs_seed);
        for v in [
            s.num_vars,
            s.leaf_limbs,
            s.l_row,
            s.l_col,
            s.mask_counts,
            s.b_t as usize,
            s.b_v as usize,
            s.b_m as usize,
            s.kappa_0,
            s.kappa_1,
            s.kappa_v,
        ] {
            out.extend_from_slice(&(v as u64).to_le_bytes());
        }
        if s.tier != SecurityTier::Everyday80 {
            out.push(s.tier as u8);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ring71::root_hermite_delta0_ring71;

    #[test]
    fn every_tier_and_round_meets_everyday80_delta0_across_all_scales() {
        for (leaf, mask) in [(1usize, 0usize), (1, 320), (1, 640), (1, 1280), (GENERAL_LIMBS, 0)] {
            for nv in 12..=28 {
                let s = OuterLab71Shape::with_options(nv, leaf, mask).unwrap();
                assert_eq!(s.l_row + s.l_col + 6, nv);
                let d0_b = root_hermite_delta0_ring71(s.beta_b_sq, s.kappa_0);
                let d0_a = root_hermite_delta0_ring71(s.beta_a_sq, s.kappa_1);
                assert!(d0_b <= 1.0045, "nv={nv} leaf={leaf} mask={mask} kappa_0={} d0={d0_b}", s.kappa_0);
                assert!(d0_a <= 1.0045, "nv={nv} leaf={leaf} mask={mask} kappa_1={} d0={d0_a}", s.kappa_1);
                assert!(s.beta_a_sq < ((P / 2) as u128) * ((P / 2) as u128));
                let plan = OuterLabPlan::build(s.w1_len(s.widest_kind()), s.w1_bound_sq).unwrap();
                let mut r_info = Vec::new();
                for (r, rp) in plan.rounds.iter().enumerate() {
                    let da = root_hermite_delta0_ring71(rp.beta_a_sq, rp.rank_a);
                    assert!(da <= 1.0045, "nv={nv} r{r} rank_a={} d0={da}", rp.rank_a);
                    if rp.rank_o > 0 {
                        let do_ = root_hermite_delta0_ring71(rp.beta_o_sq, rp.rank_o);
                        assert!(do_ <= 1.0045, "nv={nv} r{r} rank_o={} d0={do_}", rp.rank_o);
                        r_info.push(format!("r{r}:a={}({da:.4})/o={}({do_:.4})", rp.rank_a, rp.rank_o));
                    } else {
                        r_info.push(format!("r{r}:a={}({da:.4})", rp.rank_a));
                    }
                }
                if (mask == 1280 && matches!(nv, 20 | 21 | 22 | 24 | 26 | 27 | 28))
                    || (mask == 320 && matches!(nv, 27 | 28))
                    || (leaf == GENERAL_LIMBS && matches!(nv, 16 | 18 | 20 | 24))
                {
                    println!(
                        "nv={nv} leaf={leaf} mask={mask} shape={}x{} k0={}({d0_b:.4}) k1={}({d0_a:.4}) | {}",
                        s.m_rows,
                        s.n_col,
                        s.kappa_0,
                        s.kappa_1,
                        r_info.join(" "),
                    );
                }
            }
        }
    }

    #[test]
    fn decomposition_coverage_is_exact() {
        assert!(balanced_coverage(DECOMP_BITS, DECOMP_LIMBS) >= (P as u128) / 2);
        assert!(balanced_coverage(DECOMP_BITS, DECOMP_LIMBS - 1) < (P as u128) / 2);
        assert_eq!(decomp_limbs_for(1023), 1);
        assert_eq!(decomp_limbs_for(1024), 2);
    }

    #[test]
    fn standard128_meets_beta499_delta0_and_strictly_exceeds_everyday80_ranks() {
        for nv in [12usize, 16, 20] {
            let e80 = OuterLab71Shape::with_tier(nv, 1, 0, SecurityTier::Everyday80).unwrap();
            let s128 = OuterLab71Shape::with_tier(nv, 1, 0, SecurityTier::Standard128).unwrap();
            let d0_e80_a = root_hermite_delta0_ring71(e80.beta_a_sq, e80.kappa_1);
            let d0_s128_a = root_hermite_delta0_ring71(s128.beta_a_sq, s128.kappa_1);
            let d0_s128_b = root_hermite_delta0_ring71(s128.beta_b_sq, s128.kappa_0);
            assert!(d0_e80_a <= 1.0045, "Everyday80 nv={nv} d0={d0_e80_a}");
            assert!(d0_s128_a <= 1.003409, "Standard128 nv={nv} kappa_1 d0={d0_s128_a}");
            assert!(d0_s128_b <= 1.003409, "Standard128 nv={nv} kappa_0 d0={d0_s128_b}");
            assert!(s128.kappa_1 > e80.kappa_1, "Standard128 (beta=499) must require strictly higher SIS rank than Everyday80 (beta=335)");
        }
    }
}

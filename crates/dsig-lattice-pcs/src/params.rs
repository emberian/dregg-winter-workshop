//! Multi-tier `Akita` / `LaBRADOR` public parameters (`K = 3` commitment tree over `R_{p61}`) with a
//! cost-balanced `O(N^{1/3})` tier split.

use dsig_field::fp::Fp;
use dsig_field::rng::XofRng;

use crate::labrador::{LabradorCrs, LAB_ARITY};
use crate::ring64::{RING_DIM, RING_WIRE_BYTES, Ring64Coeff, Ring64Ntt};
use crate::sumcheck::{FOLD_LANES, FOLD_MAX_ABS};

/// Module-SIS rank `kappa = 12`: every Ajtai matrix in this crate has `12 * 64 = 768` `Fp61` rows.
///
/// For an `l_2` relaxation of the final `LaBRADOR` check (`||z||_inf <= 2^24.1`, `m <= 2^15` columns,
/// `beta_2 <= 2^32.2`), the cheapest sub-lattice attack needs root-Hermite factor
/// `delta_0 = 2^((log2 beta_2)^2 / (4 * 768 * 61)) ~ 1.0038`.
/// One commitment is `12 * 488 = 5,856` bytes.
pub const SIS_RANK: usize = 12;
pub const COMMIT_WIRE_BYTES: usize = SIS_RANK * RING_WIRE_BYTES;

/// Balanced base-`2^11` digits (`[-1023, 1024]`) used for every decomposition of a commitment or
/// folded vector that enters the `LaBRADOR` witness.
pub const DECOMP_BITS: u32 = 11;
/// Digits needed for an arbitrary centered `Fp61` value (`|c| <= (p - 1) / 2 < 2^60`).
pub const DECOMP_LIMBS: usize = 6;
/// Digits of the `GeneralFp` leaf split (`6 x 11 = 66` bits cover all of `Fp61`).
pub const GENERAL_LIMBS: usize = DECOMP_LIMBS;
pub const LIMB_BITS: u32 = DECOMP_BITS;
/// Infinity bound of every balanced base-`2^11` digit.
pub const DECOMP_INF: i64 = 1 << (DECOMP_BITS - 1);

/// Largest `|v|` exactly representable by `limbs` balanced base-`2^bits` digits in
/// `(-2^(bits-1), 2^(bits-1)]` (the negative side is the binding one).
pub const fn balanced_coverage(bits: u32, limbs: usize) -> u128 {
    let base = 1u128 << bits;
    let digit = (base >> 1) - 1;
    digit * ((1u128 << (bits as usize * limbs)) - 1) / (base - 1)
}

/// Fewest balanced base-`2^DECOMP_BITS` digits covering every `|v| <= bound`.
pub const fn decomp_limbs_for(bound: u128) -> usize {
    let mut k = 1;
    while balanced_coverage(DECOMP_BITS, k) < bound {
        k += 1;
    }
    k
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColumnKind {
    /// `{0, 1}` vector (`Shout` one-hot indicators, Keccak boundary bits, selectors): one leaf limb,
    /// committed with additions only, range enforced by the zerocheck `b(1 - b) = 0`.
    Bit,
    /// `{-1, 0, +1}` vector: one leaf limb, committed with ring add/sub only, range enforced by the
    /// zerocheck `w(w - 1)(w + 1) = 0`.
    Ternary,
    /// Arbitrary `Fp61` column split into `GENERAL_LIMBS` balanced base-`2^11` limbs. This is a plain
    /// binding PCS for `Fp61^N`; no norm claim is made about the values.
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

/// 3-tier tensor factorization `N = 64 * d0 * d1 * d2`, with every `d_i = Theta(N^{1/3})`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AkitaShape {
    pub num_vars: usize,
    pub leaf_limbs: usize,
    pub l0: usize,
    pub l1: usize,
    pub l2: usize,
    pub d0: usize,
    pub d1: usize,
    pub d2: usize,
}

/// `l1` norm of a `Subring4Chal` (`4` coefficients in `[-FOLD_MAX_ABS, FOLD_MAX_ABS]`).
const FOLD_CHAL_L1: u128 = 4 * FOLD_MAX_ABS as u128;

impl AkitaShape {
    /// Shape for `GeneralFp`-capable parameters.
    pub fn new(num_vars: usize) -> Option<Self> {
        Self::with_leaf_limbs(num_vars, GENERAL_LIMBS)
    }

    /// Chooses `(l0, l1, l2)` minimizing the `LaBRADOR` witness length, which is what the verifier's
    /// relation-building and folding work is linear in:
    /// `72 d0 + 216 k1(d0) d1 + 3 g k2(d0 d1) d2` rings (`k1`, `k2`: digit counts of the folded
    /// tier-1 and leaf vectors). All three coefficients are constants, so the
    /// optimum has every `d_i = Theta(N^{1/3})`.
    pub fn with_leaf_limbs(num_vars: usize, leaf_limbs: usize) -> Option<Self> {
        if !(12..=26).contains(&num_vars) || !(leaf_limbs == 1 || leaf_limbs == GENERAL_LIMBS) {
            return None;
        }
        let lm = num_vars - 6;
        let mut best: Option<(usize, Self)> = None;
        for l0 in 1..lm - 1 {
            for l1 in 1..lm - l0 {
                let l2 = lm - l0 - l1;
                let cand = Self {
                    num_vars,
                    leaf_limbs,
                    l0,
                    l1,
                    l2,
                    d0: 1 << l0,
                    d1: 1 << l1,
                    d2: 1 << l2,
                };
                let cost = cand.labrador_witness_len(cand.widest_kind());
                if best.as_ref().is_none_or(|(c, _)| cost < *c) {
                    best = Some((cost, cand));
                }
            }
        }
        best.map(|(_, s)| s)
    }

    pub const fn num_scalars(&self) -> usize {
        1usize << self.num_vars
    }

    pub const fn num_rings(&self) -> usize {
        self.d0 * self.d1 * self.d2
    }

    /// `||z1||_inf <= d0 * ||c0||_1 * 2^10` for `z1 = sum_{i0} c0[i0] * tier1_decomp[i0]`.
    pub const fn z1_inf_bound(&self) -> u128 {
        self.d0 as u128 * FOLD_CHAL_L1 * DECOMP_INF as u128
    }

    /// `||w||_inf <= d0 * d1 * ||c0 c1||_1 * leaf_inf` for `w = sum c0[i0] c1[i1] leaf[i0, i1]`.
    pub const fn leaf_fold_inf_bound(&self, kind: ColumnKind) -> u128 {
        (self.d0 * self.d1) as u128 * FOLD_CHAL_L1 * FOLD_CHAL_L1 * kind.limb_inf_bound() as u128
    }

    pub const fn z1_limbs(&self) -> usize {
        decomp_limbs_for(self.z1_inf_bound())
    }

    pub const fn leaf_fold_limbs(&self, kind: ColumnKind) -> usize {
        decomp_limbs_for(self.leaf_fold_inf_bound(kind))
    }

    /// Length (in rings) of the root tier witness: decomposed `tier2` plus `SIS_RANK` blinders.
    pub const fn len_u2(&self) -> usize {
        DECOMP_LIMBS * SIS_RANK * self.d0 + SIS_RANK
    }

    /// Length of one lane's raw (un-decomposed) folded tier-1 vector `z1`.
    pub const fn raw_u1_len(&self) -> usize {
        DECOMP_LIMBS * SIS_RANK * self.d1
    }

    pub const fn len_z1(&self) -> usize {
        FOLD_LANES * self.raw_u1_len() * self.z1_limbs()
    }

    /// Columns of `A_2` (leaf limbs times `d2`).
    pub const fn raw_leaf_len(&self) -> usize {
        self.leaf_limbs * self.d2
    }

    pub const fn len_w(&self, kind: ColumnKind) -> usize {
        FOLD_LANES * kind.limb_count() * self.d2 * self.leaf_fold_limbs(kind)
    }

    pub const fn labrador_witness_len(&self, kind: ColumnKind) -> usize {
        self.len_u2() + self.len_z1() + self.len_w(kind)
    }

    /// The widest column kind these parameters can open.
    pub const fn widest_kind(&self) -> ColumnKind {
        if self.leaf_limbs >= GENERAL_LIMBS { ColumnKind::GeneralFp } else { ColumnKind::Ternary }
    }

    pub const fn supports(&self, kind: ColumnKind) -> bool {
        kind.limb_count() <= self.leaf_limbs
    }
}

/// Public Ring-SIS commitment key (`O(N^{1/3})` rings) with precomputed bit-addition tables.
pub struct AkitaParams {
    pub shape: AkitaShape,
    /// Seed every matrix below is expanded from (bound into every opening transcript).
    pub crs_seed: [u8; 32],
    pub a2_ntt: [Vec<Ring64Ntt>; SIS_RANK],
    pub a1_ntt: [Vec<Ring64Ntt>; SIS_RANK],
    pub a0_ntt: [Vec<Ring64Ntt>; SIS_RANK],
    /// `a2_bit_add[i2][k]` = `[A_2[r, i2] * X^k (NTT domain)]_{r < SIS_RANK}`: lets norm-1 leaves be
    /// committed with additions only.
    pub a2_bit_add: Vec<[[Ring64Ntt; SIS_RANK]; RING_DIM]>,
    pub labrador_crs: LabradorCrs,
}

fn sample_matrix(rng: &mut XofRng, cols: usize) -> [Vec<Ring64Ntt>; SIS_RANK] {
    core::array::from_fn(|_| {
        (0..cols)
            .map(|_| Ring64Ntt(core::array::from_fn(|_| rng.fp())))
            .collect()
    })
}

impl AkitaParams {
    /// Parameters able to open every [`ColumnKind`].
    pub fn setup(num_vars: usize, seed: [u8; 32]) -> Option<Self> {
        Self::setup_with_leaf_limbs(num_vars, GENERAL_LIMBS, seed)
    }

    /// Compact parameters for norm-1 (`Bit` / `Ternary`) columns only (one leaf limb).
    pub fn setup_norm1(num_vars: usize, seed: [u8; 32]) -> Option<Self> {
        Self::setup_with_leaf_limbs(num_vars, 1, seed)
    }

    fn setup_with_leaf_limbs(num_vars: usize, leaf_limbs: usize, seed: [u8; 32]) -> Option<Self> {
        let shape = AkitaShape::with_leaf_limbs(num_vars, leaf_limbs)?;
        let mut rng = XofRng::from_seed(seed);
        let a2_ntt = sample_matrix(&mut rng, shape.raw_leaf_len());
        let a1_ntt = sample_matrix(&mut rng, shape.raw_u1_len());
        let a0_ntt = sample_matrix(&mut rng, shape.len_u2());

        let x_monomials: [Ring64Ntt; RING_DIM] = core::array::from_fn(|k| {
            let mut cf = [Fp::ZERO; RING_DIM];
            cf[k] = Fp::ONE;
            Ring64Coeff(cf).to_ntt()
        });
        let a2_bit_add = (0..shape.d2)
            .map(|i2| {
                core::array::from_fn(|k| core::array::from_fn(|r| a2_ntt[r][i2].mul(&x_monomials[k])))
            })
            .collect();

        let mut lab_seed = [0u8; 32];
        rng.fill(&mut lab_seed);
        let max_witness = shape.labrador_witness_len(shape.widest_kind());
        let labrador_crs = LabradorCrs::setup(max_witness.div_ceil(LAB_ARITY), lab_seed);

        Some(Self { shape, crs_seed: seed, a2_ntt, a1_ntt, a0_ntt, a2_bit_add, labrador_crs })
    }

    /// Transcript encoding of every public parameter an opening depends on.
    pub fn transcript_descriptor(&self) -> Vec<u8> {
        let s = &self.shape;
        let mut out = Vec::with_capacity(32 + 8 * 6);
        out.extend_from_slice(&self.crs_seed);
        for v in [s.num_vars, s.leaf_limbs, s.l0, s.l1, s.l2, SIS_RANK] {
            out.extend_from_slice(&(v as u64).to_le_bytes());
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shape_is_cube_root_balanced() {
        for leaf in [1, GENERAL_LIMBS] {
            for nv in 12..=26 {
                let s = AkitaShape::with_leaf_limbs(nv, leaf).unwrap();
                assert_eq!(s.l0 + s.l1 + s.l2 + 6, nv);
                // Every tier grows: no tier is stuck at a constant while another carries Theta(N).
                let lm = nv - 6;
                for l in [s.l0, s.l1, s.l2] {
                    assert!(l + 6 >= lm / 3, "nv={nv} leaf={leaf} shape={s:?}");
                }
            }
            let big = AkitaShape::with_leaf_limbs(26, leaf).unwrap();
            // The verifier-side witness is far below N / 64 rings (the old `d2 = N / 4096` shape).
            assert!(big.labrador_witness_len(big.widest_kind()) * 16 < big.num_rings(), "{big:?}");
        }
    }

    #[test]
    fn decomposition_coverage_is_exact() {
        assert!(balanced_coverage(DECOMP_BITS, DECOMP_LIMBS) >= (dsig_field::fp::P as u128) / 2);
        assert!(balanced_coverage(DECOMP_BITS, DECOMP_LIMBS - 1) < (dsig_field::fp::P as u128) / 2);
        assert_eq!(decomp_limbs_for(1023), 1);
        assert_eq!(decomp_limbs_for(1024), 2);
    }
}

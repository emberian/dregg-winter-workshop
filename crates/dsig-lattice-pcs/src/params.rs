//! Multi-tier `Akita` / `LaBRADOR` public parameters (`K = 3` commitment tree over `R_{p61}`)
//! with `O(N^{1/3})` setup offloading (`< 20 MiB` CRS even at `N = 2^24`).

use dsig_field::fp::Fp;
use dsig_field::rng::XofRng;

use crate::labrador::LabradorCrs;
use crate::ring64::{RING_DIM, RING_WIRE_BYTES, Ring64Coeff, Ring64Ntt};

/// Module-SIS rank `kappa = 6` (`6 * 64 = 384` `Fp61` scalars > `368` required for `delta_0 <= 1.0041`
/// 128-bit PQ security at `beta_SIS ~ 2^28`). One commitment is `6 * 488 = 2,928` bytes (`2.86 KiB`).
pub const SIS_RANK: usize = 6;
pub const COMMIT_WIRE_BYTES: usize = SIS_RANK * RING_WIRE_BYTES;
pub const GENERAL_LIMBS: usize = 4;
pub const LIMB_BITS: u32 = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColumnKind {
    /// `{0, 1}` bit vector (`Shout` one-hot indicators, Keccak boundary bits, selectors):
    /// `g_w = 1`, `||w||_inf <= 1`, committed with additions only + booleanity zerocheck `b(1-b)=0`.
    Bit,
    /// `{-1, 0, +1}` ternary weight column (`Ternary Bonsai 2.5 27B` `prism_hadamard_qwen35`):
    /// `g_w = 1` (`0` radix split digits!), `||w||_inf <= 1`, committed with pure ring add/sub on
    /// `+-1` (`0` ops on `0`s, `0` muls!) + degree-3 trit validity zerocheck `w(w-1)(w+1)=0`.
    Ternary,
    /// General `Fp61` field column decomposed into `g_w = 4` signed balanced base-`2^16` limbs.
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
            Self::GeneralFp => 1 << (LIMB_BITS - 1),
        }
    }
}

/// Balanced 3-tier tensor factorization `N = 64 * d0 * d1 * d2` (`d0, d1, d2 <= 64` for `N <= 2^24`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AkitaShape {
    pub num_vars: usize,
    pub l0: usize,
    pub l1: usize,
    pub l2: usize,
    pub d0: usize,
    pub d1: usize,
    pub d2: usize,
}

impl AkitaShape {
    pub fn new(num_vars: usize) -> Option<Self> {
        if !(12..=26).contains(&num_vars) {
            return None;
        }
        let lm = num_vars - 6;
        // `(4, 4, 64)` at `2^16`, `(8, 8, 256)` at `2^20`, `(8, 8, 4096)` at `2^24`:
        // keeps upper tiers `<= 5 KiB` so both `{0, 1}` and 4-limb `Fp61` stay `< 59 KiB` at `2^24`!
        let l0 = (lm / 4).clamp(2, 3);
        let l1 = ((lm - l0) / 4).clamp(2, 3);
        let l2 = lm - l0 - l1;
        Some(Self { num_vars, l0, l1, l2, d0: 1 << l0, d1: 1 << l1, d2: 1 << l2 })
    }

    pub const fn num_scalars(&self) -> usize {
        1usize << self.num_vars
    }

    pub const fn num_rings(&self) -> usize {
        self.d0 * self.d1 * self.d2
    }
}

/// Public Ring-SIS commitment key (`O(N^{1/3})` size) with precomputed bit-addition tables.
pub struct AkitaParams {
    pub shape: AkitaShape,
    pub a2_ntt: [Vec<Ring64Ntt>; SIS_RANK],
    pub a1_ntt: [Vec<Ring64Ntt>; SIS_RANK],
    pub a0_ntt: [Vec<Ring64Ntt>; SIS_RANK],
    /// `a2_bit_add[i2][k]` = `[A_2[r, i2] * X^k (in NTT domain)]_{r=0..SIS_RANK}`, enabling
    /// zero-multiplication, zero-NTT pay-per-nonzero bit commitment!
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
    pub fn setup(num_vars: usize, seed: [u8; 32]) -> Option<Self> {
        Self::setup_with_leaf_limbs(num_vars, GENERAL_LIMBS, seed)
    }

    /// Compact setup for norm-1 (`Bit` / `Ternary`) witnesses (`g_w = 1` leaf limb -> `4x` smaller `A_2` CRS!).
    pub fn setup_norm1(num_vars: usize, seed: [u8; 32]) -> Option<Self> {
        Self::setup_with_leaf_limbs(num_vars, 1, seed)
    }

    fn setup_with_leaf_limbs(num_vars: usize, max_leaf_limbs: usize, seed: [u8; 32]) -> Option<Self> {
        let shape = AkitaShape::new(num_vars)?;
        let mut rng = XofRng::from_seed(seed);
        let a2_cols = max_leaf_limbs * shape.d2;
        let a1_cols = GENERAL_LIMBS * SIS_RANK * shape.d1;
        let a0_cols = GENERAL_LIMBS * SIS_RANK * shape.d0 + SIS_RANK; // +SIS_RANK root HVZK blinders
        let a2_ntt = sample_matrix(&mut rng, a2_cols);
        let a1_ntt = sample_matrix(&mut rng, a1_cols);
        let a0_ntt = sample_matrix(&mut rng, a0_cols);

        // Precompute NTT(X^k) for k = 0..64 once.
        let x_monomials: [Ring64Ntt; RING_DIM] = core::array::from_fn(|k| {
            let mut cf = [Fp::ZERO; RING_DIM];
            cf[k] = Fp::ONE;
            Ring64Coeff(cf).to_ntt()
        });
        let a2_bit_add = (0..shape.d2)
            .map(|i2| {
                core::array::from_fn(|k| {
                    core::array::from_fn(|r| a2_ntt[r][i2].mul(&x_monomials[k]))
                })
            })
            .collect();

        let mut lab_seed = [0u8; 32];
        rng.fill(&mut lab_seed);
        let max_total = a0_cols + 3 * a1_cols * GENERAL_LIMBS + a2_cols * GENERAL_LIMBS + 64;
        let labrador_crs = LabradorCrs::setup(max_total.div_ceil(64) * GENERAL_LIMBS + 64, lab_seed);

        Some(Self { shape, a2_ntt, a1_ntt, a0_ntt, a2_bit_add, labrador_crs })
    }
}

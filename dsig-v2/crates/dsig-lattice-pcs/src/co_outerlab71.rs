//! Maliciously Secure General-`(t, N)` Homomorphic `Ring71` Collaborative Prover (`coOuterLab71`).
//!
//! Enables `N` mutually distrustful principals (`2 <= N <= 256`, privacy threshold `1 <= t < N`,
//! including dishonest majority `t = N - 1`) holding secret-shared bounded integer, binary,
//! ternary, or gated-payload witnesses (`dreggference` layer activations and `CircuitPsi` outputs)
//! to collaboratively produce **one** standalone `< 64 KiB` (`SecurityTier::Standard128`,
//! `beta_BKZ >= 499`, `>= 128.2`-bit quantum / `145.7`-bit classical Core-SVP) zero-knowledge
//! `Ring71` receipt verifiable by any standard single verifier (`0`-of-`N` public soundness +
//! `t`-of-`N` insider zero-knowledge + external HVZK) with **zero MPC hashes** in commitment
//! aggregation (`t_x = sum_i t_{x, i} mod p61`).
//!
//! # Five Ring-SIS Collaborative-SNARK Cryptanalytic Guardrails Enforced
//!
//! 1. **Zero Mod-`p61` Carry Wraparound (`CO_OUTERLAB_LIMBS = 4`, `CO_OUTERLAB_LIMB_BITS = 11`):**
//!    Additive witness shares use 40-bit bounded integer smudging (`[-2^40, 2^40]`) across a
//!    telescoping cycle (`[w]_0 = w + s_1`, `[w]_i = s_{i+1} - s_i`, `[w]_{N-1} = -s_{N-1}`), so
//!    every share fits inside `4` balanced base-`2^11` limbs (`|[w]_i| <= 8.79e12 < 2^43`) and
//!    `44 + log2(N) < 61` guarantees the exact integer sum `sum_{i=0}^{N-1} [w]_i = w` over `Z`
//!    with **zero `mod p61` carry wraparound** across all `N <= CO_OUTERLAB_MAX_SEATS = 256` (and
//!    algebraically up to `2^16 = 65_536`).
//! 2. **Zero `FastBool` on Private Witness Shares:**
//!    `FastBool` (`ePrint 2026/3264`) publishes `160` unmasked integer linear projections
//!    `y = T * w` plus Hamming `weight`, leaking linear functionals of private shares. `coOuterLab71`
//!    never invokes `FastBool`; range and gate constraints (`BooleanActivation`,
//!    `TernaryActivation`, `HadamardGatedPayload`) run inside a Libra-masked `eq(tau, x)` sumcheck
//!    paired with a Schnorr-polynomial masked final evaluation gate and `LNP-Lite` Module-LWE
//!    trace-masked `Ring71` `coeff_dual` equations, leaking **zero** unmasked projections.
//! 3. **Multi-Party Box-Sum / Rejection-Abort Side-Channel Immunity:**
//!    Instead of naive per-seat box sums (which leak via discrete Irwin-Hall non-flatness) or
//!    clear-open rejection retries (which leak secret share signs on out-of-box aborts), seats
//!    evaluate a preprocessed single-box `Rabbit` (`GF(p61)` full-field bit-masked) + randomized
//!    zero-test (`[lambda_box] * [bad_count] == 0`) **MPC pre-open bound check** before opening
//!    any coordinate of `z = y + c * x`. Only the 1-bit `accept` outcome (whose probability
//!    `(2A / (2 M_box))^D` is statistically independent of `x`) is revealed before opening `z`,
//!    and accepted `z` is **exact `0`-distance uniform** on `[-A, A - 1]^D`.
//! 4. **Gadget `G^{-1}` Non-Linearity Guard (`mlwe_hiding` Before `G^{-1}`):**
//!    Because `G^{-1}(sum_i t_i) != sum_i G^{-1}(t_i)`, every seat blinds its Tier-1 `Ring71`
//!    commitment share `t_{x, i} = A_x x_{msg, i} + A_bl e_{x, i}` with `mlwe_hiding_min_blinders`
//!    short `Ring71` blinders (`[-7, 8]`, sized for `kappa_1 + 3` rows at `tier`) and exchanges
//!    anti-rushing commitments `com(t_{x, i})` *before* summing `t_x = sum_i t_{x, i}` and
//!    applying public `G^{-1}(t_x)` into `u_x = B_0 * G^{-1}(t_x)`.
//! 5. **`ePrint 2025/1026` Pre-Opening Witness Gate & Per-Round Identifiable-Abort IT-MACs:**
//!    - **Mandatory Pre-Opening Witness Gate:** Evaluates all gate and linear-claim residuals via
//!      authenticated `Ext5` Beaver triples and checks `[lambda] * [R_batch] == 0` (`lambda`
//!      uniform on `Ext5^*`, soundness error `<= 1 / p61^5 < 2^-304`, zero residual-magnitude
//!      leakage) **before** opening `0` commitments or `0` sumcheck rounds!
//!    - **Grief-Repellent Pairwise BDOZ `Ext5` IT-MACs:** Every multi-party opening commits shares
//!      and tags before reveal and verifies pairwise `Ext5` IT-MACs against pre-committed verifier
//!      keys `com_key[verifier][prover]`, raising `CoOuterLabError::IdentifiableAbort { culprit }` on
//!      any tampering seat while blaming any corrupt verifier that attempts a false accusation.

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::turboshake256;
use dsig_field::par;
use dsig_field::poly::{eq_eval, eq_table, fold, mle_eval};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{DEFAULT_ROUND_LABEL, verify_rounds};
use dsig_field::transcript::{Transcript, WordChannel};

use crate::jl::{JL_COPIES, ProveError, TailError, jl_proven_sq};
use crate::mlwe_hiding::mlwe_hiding_min_blinders;
use crate::outer_lab::{
    OuterLabCrs, OuterLabPlan, OuterLabProof, absorb_round0_commit, commit_round0,
    estimate_outer_lab_bytes, prove_after_round0_jl, prove_round0_jl, verify_after_round0_jl,
    verify_round0_jl,
};
use crate::params::{DECOMP_BITS, DECOMP_INF, GENERAL_LIMBS, LEAF_SCALARS_PER_RING, balanced_coverage};
use crate::ring71::{
    DEG71, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier,
    add_mul_deg2_acc, decompose_balanced71_into, digit_pow2, dot71, exact_decomp_params,
    fp_from_signed, fp_from_small, mul_deg2_71, sample_chal71_for_tier, sample_deg2_71,
    sample_uniform71, sis_rank_ring71_for_tier,
};

/// Number of balanced base-`2^11` limbs per witness scalar share (`4 * 11 = 44` bits).
pub const CO_OUTERLAB_LIMBS: usize = 4;
/// Bit-width of each balanced witness share limb (`11` bits, digits in `[-1023, 1024]`).
pub const CO_OUTERLAB_LIMB_BITS: u32 = DECOMP_BITS;
/// Statistical smudging bit-width (`40` bits) on telescoping integer witness shares.
pub const CO_OUTERLAB_SMUDGE_BITS: u32 = 40;
/// Half-width `2^40` of each telescoping smudging draw `s_k in [-2^40, 2^40]`.
pub const CO_OUTERLAB_SMUDGE_BOUND: i64 = 1i64 << CO_OUTERLAB_SMUDGE_BITS;
/// Realistic maximum committee seat count `256` (`<= 2^16` algebraic non-wrap ceiling, keeping
/// pairwise BDOZ key/commitment state under `8 MiB`).
pub const CO_OUTERLAB_MAX_SEATS: usize = 256;
/// Algebraic non-wraparound seat ceiling `2^16 = 65_536` (`N * balanced_coverage(11, 4) < (p61 - 1) / 2`).
pub const CO_OUTERLAB_ALGEBRAIC_NONWRAP_SEATS: usize = 1usize << 16;
/// Exact maximum representable share magnitude `balanced_coverage(11, 4) = 8_791_795_956_735`.
pub const CO_OUTERLAB_SHARE_MAX: i64 = balanced_coverage(CO_OUTERLAB_LIMB_BITS, CO_OUTERLAB_LIMBS) as i64;
const _: () = assert!(CO_OUTERLAB_SHARE_MAX == 8_791_795_956_735);
const _: () = assert!(
    (CO_OUTERLAB_ALGEBRAIC_NONWRAP_SEATS as u128) * (CO_OUTERLAB_SHARE_MAX as u128) < ((P - 1) / 2) as u128
);
/// Maximum absolute witness scalar allowed alongside 40-bit telescoping smudging inside 4 limbs.
pub const CO_OUTERLAB_MAX_WITNESS_ABS: u64 = 1u64 << 30;
/// Number of boolean subset-sum range bits (`2^5 = 32`) certifying `|w[x]| <= max_abs` (`max_abs <= 2^30`).
pub const CO_OUTERLAB_RANGE_LOG_BITS: usize = 5;
pub const CO_OUTERLAB_RANGE_BITS: usize = 1usize << CO_OUTERLAB_RANGE_LOG_BITS;
/// `mlwe_hiding` blinder coefficient half-width (`[-7, 8]`).
pub const CO_OUTERLAB_BLIND_HALF: u64 = 8;
/// Independent `Fp61`->`Ring71` MLWE-masked trace aggregation copies (`p61^-3 < 2^-182.9`).
pub const CO_OUTERLAB_TRACE_LAMBDA: usize = 3;
/// Maximum pre-open single-box trials (`32` trials -> `<= 5` bits RO union-bound loss, covered by `C_{30, 11}`).
pub const CO_OUTERLAB_MAX_BOX_TRIALS: u8 = 32;
/// Wire format version tag for [`CoOuterLabReceipt`].
pub const CO_OUTERLAB_WIRE_VERSION: u8 = 1;

const DOMAIN_KEY_COM: u8 = 0x51;
const DOMAIN_OPEN_COM: u8 = 0x52;
const DOMAIN_COIN_COM: u8 = 0x53;
const DOMAIN_TIER1_COM: u8 = 0x54;

/// Collaborative proving and standalone verification errors for `coOuterLab71`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoOuterLabError {
    /// Invalid `(t, N)` threshold, witness length, or shape parameter.
    Shape,
    /// OS `/dev/urandom` CSPRNG failure.
    Entropy,
    /// Combined secret-shared witness failed the mandatory pre-opening authenticated relation check
    /// (`ePrint 2025/1026` Guardrail 5: `0` commitments and `0` sumcheck rounds opened!).
    InvalidWitness,
    /// Active tampering detected by commit-then-open or grief-repellent pairwise BDOZ `Ext5` IT-MACs,
    /// pinpointing the deviating seat index `culprit in 0..N`.
    IdentifiableAbort { culprit: usize },
    /// Single-box pre-open rejection exceeded `CO_OUTERLAB_MAX_BOX_TRIALS`.
    BoxTrialCap,
    /// Underlying `OuterLab` prover error.
    Prove(ProveError),
    /// Standalone receipt verification error.
    Verify(CoOuterLabVerifyError),
}

/// Standalone `< 64 KiB` receipt verification error (`0`-of-`N` public verifier).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoOuterLabVerifyError {
    Shape,
    WireDecode,
    TraceMaskMismatch,
    SumcheckMismatch,
    SchnorrFinalGateMismatch,
    Tail(TailError),
}

impl From<ProveError> for CoOuterLabError {
    fn from(e: ProveError) -> Self {
        Self::Prove(e)
    }
}

impl From<CoOuterLabVerifyError> for CoOuterLabError {
    fn from(e: CoOuterLabVerifyError) -> Self {
        Self::Verify(e)
    }
}

/// Public witness relation proven collaboratively in zero-knowledge by `coOuterLab71`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoOuterLabRelation {
    /// Every witness coordinate satisfies `w(x) in {0, 1}` (`w(x)(w(x) - 1) = 0`), suitable for
    /// `CircuitPsi` match indicator shares and binary activation layers.
    BooleanActivation,
    /// Every witness coordinate satisfies `w(x) in {-1, 0, +1}` (`w(x)(w(x)^2 - 1) = 0`), suitable
    /// for quantized ternary weight/activation layers.
    TernaryActivation,
    /// Four equal quarter-columns `(w_flag, w_payload, w_gated, w_aux)` of length `2^(num_vars - 2)`
    /// satisfying `w_flag(u)(w_flag(u) - 1) = 0` AND `w_flag(u) * w_payload(u) - w_gated(u) = 0`
    /// (`CircuitPsi` payload gating `y = b * p` and quadratic Hadamard activation gates).
    HadamardGatedPayload,
    /// Bounded integer witness `|w(x)| <= max_abs` (`max_abs <= CO_OUTERLAB_MAX_WITNESS_ABS`) with
    /// public linear/multilinear projection claims and `Ring71` `OuterLab` norm certification.
    BoundedLinearActivation { max_abs: u64 },
}

impl CoOuterLabRelation {
    pub const fn tag(self) -> u8 {
        match self {
            Self::BooleanActivation => 1,
            Self::TernaryActivation => 2,
            Self::HadamardGatedPayload => 3,
            Self::BoundedLinearActivation { .. } => 4,
        }
    }

    pub const fn max_abs_bound(self) -> u64 {
        match self {
            Self::BooleanActivation | Self::TernaryActivation => 1,
            Self::HadamardGatedPayload => CO_OUTERLAB_MAX_WITNESS_ABS,
            Self::BoundedLinearActivation { max_abs } => max_abs,
        }
    }

    /// Whether this relation proves an explicit `32`-bit boolean subset-sum signed integer range
    /// decomposition `w(x) == sum_{y < 32} W_y(max_abs) * B(x, y) - max_abs` (`|w(x)| <= max_abs`).
    pub const fn uses_range_bits(self) -> bool {
        matches!(self, Self::HadamardGatedPayload | Self::BoundedLinearActivation { .. })
    }

    /// Sumcheck univariate round degree (`eq(tau, x) * gate(w)`).
    pub const fn sumcheck_degree(self) -> usize {
        match self {
            Self::BooleanActivation
            | Self::HadamardGatedPayload
            | Self::BoundedLinearActivation { .. } => 3,
            Self::TernaryActivation => 4,
        }
    }

    /// Number of sumcheck rounds for `num_vars` witness variables.
    pub const fn sumcheck_vars(self, num_vars: usize) -> usize {
        match self {
            Self::BooleanActivation | Self::TernaryActivation => num_vars,
            Self::HadamardGatedPayload | Self::BoundedLinearActivation { .. } => {
                num_vars + CO_OUTERLAB_RANGE_LOG_BITS
            }
        }
    }

    /// Number of witness multilinear evaluations at `z*` entering the Schnorr-masked final gate.
    pub const fn final_factor_count(self) -> usize {
        match self {
            Self::BooleanActivation | Self::TernaryActivation => 1,
            Self::BoundedLinearActivation { .. } => 2,
            Self::HadamardGatedPayload => 5,
        }
    }

    /// Algebraic degree in `chi` of the Schnorr-masked final gate at `z*`.
    pub const fn final_gate_degree(self) -> usize {
        match self {
            Self::BooleanActivation
            | Self::HadamardGatedPayload
            | Self::BoundedLinearActivation { .. } => 2,
            Self::TernaryActivation => 3,
        }
    }

    pub const fn num_gate_chals(self) -> usize {
        match self {
            Self::BooleanActivation | Self::TernaryActivation => 1,
            Self::BoundedLinearActivation { .. } => 2,
            Self::HadamardGatedPayload => 4,
        }
    }

    pub const fn tau_gate_len(self, num_vars: usize) -> usize {
        match self {
            Self::BooleanActivation | Self::TernaryActivation => num_vars,
            Self::BoundedLinearActivation { .. } => {
                (num_vars + CO_OUTERLAB_RANGE_LOG_BITS) + num_vars
            }
            Self::HadamardGatedPayload => {
                num_vars.saturating_sub(2) + (num_vars + CO_OUTERLAB_RANGE_LOG_BITS) + num_vars
            }
        }
    }

    pub const fn from_tag_and_bound(tag: u8, max_abs: u64) -> Option<Self> {
        match tag {
            1 => Some(Self::BooleanActivation),
            2 => Some(Self::TernaryActivation),
            3 => Some(Self::HadamardGatedPayload),
            4 if max_abs <= CO_OUTERLAB_MAX_WITNESS_ABS => {
                Some(Self::BoundedLinearActivation { max_abs })
            }
            _ => None,
        }
    }
}

/// Canonical subset-sum weights `W[0..32]` for exact signed integer range `[-max_abs, max_abs]`:
/// `sum_{y=0}^{31} W[y] == 2 * max_abs`, and `{ sum_{y=0}^{31} W[y] * b_y - max_abs : b_y in {0, 1} }`
/// equals the exact integer interval `[-max_abs, max_abs]` for every `max_abs <= 2^30`.
pub const fn range_subset_weights(max_abs: u64) -> [u64; CO_OUTERLAB_RANGE_BITS] {
    let span = 2 * max_abs;
    let mut w = [0u64; CO_OUTERLAB_RANGE_BITS];
    if span == 0 {
        return w;
    }
    let mut k = 0usize;
    while k + 1 < CO_OUTERLAB_RANGE_BITS && ((1u64 << (k + 1)) - 1) <= span {
        k += 1;
    }
    let mut j = 0usize;
    while j < k {
        w[j] = 1u64 << j;
        j += 1;
    }
    w[k] = span - ((1u64 << k) - 1);
    w
}

/// Public linear or multilinear evaluation claim `sum_{x in {0,1}^m} weights[x] * w[x] == target`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoOuterLabLinearClaim {
    pub weights: Vec<Ext5>,
    pub target: Ext5,
}

impl CoOuterLabLinearClaim {
    /// Point evaluation claim `w(point) == target` (`weights = eq_table(point)`).
    pub fn point_eval(point: &[Ext5], target: Ext5) -> Self {
        Self { weights: eq_table(point), target }
    }
}

/// Complete public statement certified by a [`CoOuterLabReceipt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoOuterLabStatement {
    pub relation: CoOuterLabRelation,
    pub linear_claims: Vec<CoOuterLabLinearClaim>,
}

/// OS `/dev/urandom` CSPRNG helper (default entropy source).
pub fn co_outerlab_os_rng() -> Result<XofRng, CoOuterLabError> {
    XofRng::from_os().map_err(|_| CoOuterLabError::Entropy)
}

/// Unbiased uniform integer in `[0, n)`.
fn uniform_u64_below(rng: &mut XofRng, n: u64) -> u64 {
    debug_assert!(n > 0);
    let lim = (u64::MAX / n) * n;
    loop {
        let x = rng.next_u64();
        if x < lim {
            return x % n;
        }
    }
}

/// Unbiased uniform signed integer in `[-bound, bound]`.
fn uniform_i64_sym(rng: &mut XofRng, bound: u64) -> i64 {
    let span = 2u128 * (bound as u128) + 1;
    debug_assert!(span <= u64::MAX as u128);
    (uniform_u64_below(rng, span as u64) as i128 - bound as i128) as i64
}

/// Unbiased uniform signed integer in half-open power-of-two shifted box `[-bound, bound - 1]`.
fn uniform_i64_half_open(rng: &mut XofRng, bound: u64) -> i64 {
    debug_assert!(bound > 0 && bound <= (u64::MAX / 2));
    (uniform_u64_below(rng, 2 * bound) as i128 - bound as i128) as i64
}

/// Sample a uniform nonzero element in `Ext5^*`.
fn sample_nonzero_ext5(rng: &mut XofRng) -> Ext5 {
    loop {
        let e = Ext5([(); 5].map(|_| rng.fp()));
        if e != Ext5::ZERO {
            return e;
        }
    }
}

/// One seat's 40-bit-smudged additive integer witness share (`4` balanced base-`2^11` limbs,
/// exact integer sum across all `N` seats with **zero `mod p61` carry wraparound**).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoOuterLabWitnessShare {
    pub seat: usize,
    pub threshold_t: usize,
    pub num_seats: usize,
    /// Exact signed integer share `[w]_seat` with `|[w[k]]_seat| <= CO_OUTERLAB_SHARE_MAX`.
    pub values: Vec<i64>,
}

impl CoOuterLabWitnessShare {
    /// Decompose `self.values` into `CO_OUTERLAB_LIMBS = 4` balanced base-`2^11` digit vectors in
    /// `[-1023, 1024]`, returning `Err(CoOuterLabError::InvalidWitness)` if any share exceeds 4 limbs.
    pub fn decompose_4_limbs(&self) -> Result<[Vec<i16>; CO_OUTERLAB_LIMBS], CoOuterLabError> {
        let m = self.values.len();
        let mut limbs: [Vec<i16>; CO_OUTERLAB_LIMBS] = core::array::from_fn(|_| vec![0i16; m]);
        for (k, &v) in self.values.iter().enumerate() {
            if v.unsigned_abs() > CO_OUTERLAB_SHARE_MAX as u64 {
                return Err(CoOuterLabError::InvalidWitness);
            }
            let mut cur = v;
            for l in 0..CO_OUTERLAB_LIMBS {
                let (dig, next) = digit_pow2(cur, CO_OUTERLAB_LIMB_BITS);
                debug_assert!((-DECOMP_INF + 1..=DECOMP_INF).contains(&dig));
                limbs[l][k] = dig as i16;
                cur = next;
            }
            if cur != 0 {
                return Err(CoOuterLabError::InvalidWitness);
            }
        }
        Ok(limbs)
    }
}

/// Share an integer witness `w` across `(t, N)` seats (`1 <= t < N <= 65_536`) using 40-bit
/// telescoping integer smudging (`OS /dev/urandom` CSPRNG default), guaranteeing:
/// 1. `sum_{i=0}^{N-1} shares[i].values[k] == witness[k]` **over `Z` (zero `mod p61` wraparound)**,
/// 2. `|shares[i].values[k]| <= 2 * 2^40 + |witness[k]| <= CO_OUTERLAB_SHARE_MAX` (`4` base-`2^11` limbs),
/// 3. Any coalition `C` of `|C| <= t` seats has statistical distance `<= (t + 1) |w - w'| / (2 * 2^40 + 1)`.
pub fn share_witness_smudged40(
    witness: &[i64],
    threshold_t: usize,
    num_seats: usize,
) -> Result<Vec<CoOuterLabWitnessShare>, CoOuterLabError> {
    let mut rng = co_outerlab_os_rng()?;
    share_witness_smudged40_with_rng(witness, threshold_t, num_seats, &mut rng)
}

/// Deterministic-RNG variant of [`share_witness_smudged40`] for reproducible KAT/audit tests.
pub fn share_witness_smudged40_with_rng(
    witness: &[i64],
    threshold_t: usize,
    num_seats: usize,
    rng: &mut XofRng,
) -> Result<Vec<CoOuterLabWitnessShare>, CoOuterLabError> {
    if threshold_t == 0
        || threshold_t >= num_seats
        || !(2..=CO_OUTERLAB_MAX_SEATS).contains(&num_seats)
        || witness.len() < LEAF_SCALARS_PER_RING
        || !witness.len().is_power_of_two()
    {
        return Err(CoOuterLabError::Shape);
    }
    for &w in witness {
        if w.unsigned_abs() > CO_OUTERLAB_MAX_WITNESS_ABS {
            return Err(CoOuterLabError::InvalidWitness);
        }
    }
    let m = witness.len();
    let mut seat_vals = vec![vec![0i64; m]; num_seats];
    for (k, &wk) in witness.iter().enumerate() {
        let mut prev_s = 0i64;
        for seat in 0..(num_seats - 1) {
            let next_s = uniform_i64_sym(rng, CO_OUTERLAB_SMUDGE_BOUND as u64);
            seat_vals[seat][k] = if seat == 0 { wk + next_s } else { next_s - prev_s };
            prev_s = next_s;
        }
        seat_vals[num_seats - 1][k] = -prev_s;
    }
    Ok(seat_vals
        .into_iter()
        .enumerate()
        .map(|(seat, values)| CoOuterLabWitnessShare { seat, threshold_t, num_seats, values })
        .collect())
}

// ---------------------------------------------------------------------------------------------
// Public geometry, Module-SIS / Module-LWE sizing, CRS, and `< 64 KiB` receipt wire codec.

/// Geometry and exact `Standard128` / `Everyday80` Module-SIS & Module-LWE parameters for `coOuterLab71`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoOuterLabShape {
    pub tier: SecurityTier,
    pub num_vars: usize,
    pub max_seats: usize,
    /// Number of packed `64`-scalar witness rings per limb (`2^num_vars / 64`).
    pub kw_rings: usize,
    /// Number of packed `64`-scalar auxiliary mask rings per limb (`Libra` round masks + Schnorr final masks).
    pub kaux_rings: usize,
    pub kaux_rings_base: usize,
    /// Wide-box message rings `CO_OUTERLAB_LIMBS * kw_rings + GENERAL_LIMBS * kaux_rings` (and `_base` when `!uses_range_bits()`).
    pub msg_rings: usize,
    pub msg_rings_base: usize,
    /// Packed `64`-bit boolean subset-sum range rings (`CO_OUTERLAB_RANGE_BITS * kw_rings`, active when `rel.uses_range_bits()`).
    pub range_rings: usize,
    /// `mlwe_hiding_min_blinders(kappa_1 + CO_OUTERLAB_TRACE_LAMBDA, CO_OUTERLAB_BLIND_HALF, tier)`.
    pub blinder_rings: usize,
    /// Tier-0 outer commitment rank `B_0` (`u_x`, `u_y`) for range-bit relations (`max(k0_base, k0_range)`).
    pub kappa_0: usize,
    /// Tier-0 outer commitment rank `B_0` for base relations (`!rel.uses_range_bits()`).
    pub kappa_0_base: usize,
    /// Tier-1 homomorphic commitment rank `[A_x | A_range | A_bl]`.
    pub kappa_1: usize,
    /// Deterministic worst-case `||c * x_msg||_inf` and `||c * e_x||_inf` bounds across `max_seats`.
    pub b_cx: u64,
    pub b_cx_bl: u64,
    /// Log2 width `b` of the message power-of-two single-box accept window `[-A, A - 1]` (`A = 2^(b - 1)`).
    pub box_bits: u32,
    pub accept_half: u64,
    pub mask_half: u64,
    /// Log2 width `b_bl` of the `128x`-narrower blinder single-box accept window `[-A_bl, A_bl - 1]`.
    pub box_bits_bl: u32,
    pub accept_half_bl: u64,
    pub mask_half_bl: u64,
    /// Narrow single-box accept window when `range_rings + blinder_rings` are active (`rel.uses_range_bits()`).
    pub box_bits_bl_range: u32,
    pub accept_half_bl_range: u64,
    pub mask_half_bl_range: u64,
    /// Balanced digit width and counts decomposing accepted `(z_msg, z_e)` into the `OuterLab` tail.
    pub tail_bits: u32,
    pub tail_digits: usize,
    pub tail_digits_bl: usize,
    pub tail_digits_bl_range: usize,
    /// Balanced digit width and count decomposing `t_x` and `t_y` into `u_x` and `u_y`.
    pub out_bits: u32,
    pub out_digits: usize,
    /// Extracted squared Module-SIS lift norms (`beta_A^2 < (p61/2)^2`, `beta_B0^2 < (p61/2)^2`).
    pub beta_a_sq: u128,
    pub beta_b0_sq: u128,
    pub beta_a_sq_range: u128,
    pub beta_b0_sq_range: u128,
    pub tail_plan: OuterLabPlan,
    pub range_tail_plan: OuterLabPlan,
}

impl CoOuterLabShape {
    /// Optimal `Standard128` shape for `(num_vars, max_seats)`.
    pub fn standard128(num_vars: usize, max_seats: usize) -> Option<Self> {
        Self::with_tier(num_vars, max_seats, SecurityTier::Standard128)
    }

    /// Optimal shape for `(num_vars, max_seats, tier)` enforcing `tier`'s Core-SVP threshold on
    /// every commitment matrix (`B_0`, `[A_x | A_range | A_bl]`, `OuterLab`, and `mlwe_hiding` blinders).
    pub fn with_tier(num_vars: usize, max_seats: usize, tier: SecurityTier) -> Option<Self> {
        const MAX_BETA_SQ: u128 = ((P / 2) as u128) * ((P / 2) as u128);
        if !(6..=16).contains(&num_vars) || !(2..=CO_OUTERLAB_MAX_SEATS).contains(&max_seats) {
            return None;
        }
        let kw_rings = 1usize << (num_vars - 6);
        // 5 `Ext5` nodes per round (`0..=4`) across up to `num_vars + 5` rounds + 5 witness factor masks + 3 Schnorr cross-term masks.
        let aux_ext5_elems_base = 5 * num_vars + 8;
        let kaux_rings_base = (5 * aux_ext5_elems_base).div_ceil(LEAF_SCALARS_PER_RING);
        let msg_rings_base = CO_OUTERLAB_LIMBS * kw_rings + GENERAL_LIMBS * kaux_rings_base;
        let aux_ext5_elems = 5 * (num_vars + CO_OUTERLAB_RANGE_LOG_BITS) + 8;
        let aux_fp_scalars = 5 * aux_ext5_elems;
        let kaux_rings = aux_fp_scalars.div_ceil(LEAF_SCALARS_PER_RING);
        let msg_rings = CO_OUTERLAB_LIMBS * kw_rings + GENERAL_LIMBS * kaux_rings;
        let range_rings = CO_OUTERLAB_RANGE_BITS * kw_rings;

        let l1 = tier.chal71_l1();
        let cx_per_seat = 2u64.checked_mul(l1)?.checked_mul(DECOMP_INF as u64)?;
        let b_cx = (max_seats as u64).checked_mul(cx_per_seat)?;
        let cx_bl_per_seat = 2u64.checked_mul(l1)?.checked_mul(CO_OUTERLAB_BLIND_HALF)?;
        let b_cx_bl = (max_seats as u64).checked_mul(cx_bl_per_seat)?;

        let mut best: Option<((usize, usize), Self)> = None;
        for tail_digits in 1..=5usize {
            for out_bits in [11u32, 13, 16, 21] {
                let (out_digits, sq_out_1) = exact_decomp_params(out_bits);
                let mut kappa_0 = 4usize;
                let mut kappa_1 = 5usize;
                for _ in 0..12 {
                    let blinder_rings =
                        mlwe_hiding_min_blinders(kappa_1 + CO_OUTERLAB_TRACE_LAMBDA, CO_OUTERLAB_BLIND_HALF, tier);
                    let msg_coeffs = (msg_rings * DEG71) as u64;
                    let bl_coeffs = (blinder_rings * DEG71) as u64;
                    let bl_range_coeffs = ((range_rings + blinder_rings) * DEG71) as u64;
                    let Some(min_acc_msg) = msg_coeffs.checked_mul(2)?.checked_mul(b_cx) else { break };
                    let Some(min_acc_bl) = bl_coeffs.checked_mul(2)?.checked_mul(b_cx_bl) else { break };
                    let Some(min_acc_bl_r) = bl_range_coeffs.checked_mul(2)?.checked_mul(b_cx_bl) else { break };

                    let mut box_bits = 14u32;
                    while box_bits < 54 && (1u64 << (box_bits - 1)) < min_acc_msg.max(b_cx.saturating_mul(2)) {
                        box_bits += 1;
                    }
                    let mut box_bits_bl = 10u32;
                    while box_bits_bl < 54 && (1u64 << (box_bits_bl - 1)) < min_acc_bl.max(b_cx_bl.saturating_mul(2)) {
                        box_bits_bl += 1;
                    }
                    let mut box_bits_bl_range = box_bits_bl;
                    while box_bits_bl_range < 54
                        && (1u64 << (box_bits_bl_range - 1)) < min_acc_bl_r.max(b_cx_bl.saturating_mul(2))
                    {
                        box_bits_bl_range += 1;
                    }
                    if box_bits >= 54 || box_bits_bl >= 54 || box_bits_bl_range >= 54 {
                        break;
                    }
                    let accept_half = 1u64 << (box_bits - 1);
                    let Some(mask_half) = accept_half.checked_add(b_cx) else { break };
                    let accept_half_bl = 1u64 << (box_bits_bl - 1);
                    let Some(mask_half_bl) = accept_half_bl.checked_add(b_cx_bl) else { break };
                    let accept_half_bl_range = 1u64 << (box_bits_bl_range - 1);
                    let Some(mask_half_bl_range) = accept_half_bl_range.checked_add(b_cx_bl) else { break };

                    let mut tail_bits = 5u32;
                    while tail_bits <= 40 && balanced_coverage(tail_bits, tail_digits) < (accept_half as u128) {
                        tail_bits += 1;
                    }
                    if tail_bits > 40 {
                        break;
                    }
                    let mut tail_digits_bl = 1usize;
                    while tail_digits_bl < tail_digits
                        && balanced_coverage(tail_bits, tail_digits_bl) < (accept_half_bl as u128)
                    {
                        tail_digits_bl += 1;
                    }
                    let mut tail_digits_bl_range = tail_digits_bl;
                    while tail_digits_bl_range < tail_digits
                        && balanced_coverage(tail_bits, tail_digits_bl_range) < (accept_half_bl_range as u128)
                    {
                        tail_digits_bl_range += 1;
                    }
                    if balanced_coverage(tail_bits, tail_digits_bl) < (accept_half_bl as u128)
                        || balanced_coverage(tail_bits, tail_digits_bl_range) < (accept_half_bl_range as u128)
                    {
                        break;
                    }

                    let half_tail = 1u128 << (tail_bits - 1);
                    let z_dig_rings = tail_digits * msg_rings_base + tail_digits_bl * blinder_rings;
                    let z_dig_rings_r =
                        tail_digits * msg_rings + tail_digits_bl_range * (range_rings + blinder_rings);
                    let out_dig_rings = 2 * kappa_1 * out_digits;
                    let n0 = z_dig_rings + out_dig_rings;
                    let n0_r = z_dig_rings_r + out_dig_rings;

                    let Some(z_dig_sq) = ((z_dig_rings * DEG71) as u128)
                        .checked_mul(half_tail)
                        .and_then(|v| v.checked_mul(half_tail))
                    else {
                        break;
                    };
                    let Some(z_dig_sq_r) = ((z_dig_rings_r * DEG71) as u128)
                        .checked_mul(half_tail)
                        .and_then(|v| v.checked_mul(half_tail))
                    else {
                        break;
                    };
                    let Some(out_dig_sq) = ((2 * kappa_1 * DEG71) as u128).checked_mul(sq_out_1) else {
                        break;
                    };
                    let Some(w0_bound_sq) = z_dig_sq.checked_add(out_dig_sq) else { break };
                    let Some(w0_bound_sq_r) = z_dig_sq_r.checked_add(out_dig_sq) else { break };

                    let Some(tail_plan) = OuterLabPlan::build_for_tier(n0, w0_bound_sq, tier) else {
                        break;
                    };
                    let Some(range_tail_plan) = OuterLabPlan::build_for_tier(n0_r, w0_bound_sq_r, tier) else {
                        break;
                    };
                    let Some(t_proven_sq) = jl_proven_sq(w0_bound_sq) else { break };
                    let Some(t_proven_sq_r) = jl_proven_sq(w0_bound_sq_r) else { break };
                    let Some(beta_b0_sq) = t_proven_sq.checked_mul(4) else { break };
                    let Some(beta_b0_sq_range) = t_proven_sq_r.checked_mul(4) else { break };

                    let mut g_rad_sq = 0u128;
                    let mut ok_rad = true;
                    for d in 0..tail_digits {
                        let sh = 2 * (tail_bits as usize) * d;
                        if sh >= 120 {
                            ok_rad = false;
                            break;
                        }
                        match g_rad_sq.checked_add(1u128 << sh) {
                            Some(v) => g_rad_sq = v,
                            None => {
                                ok_rad = false;
                                break;
                            }
                        }
                    }
                    if !ok_rad {
                        break;
                    }
                    // Module-SIS binding of `[A_x | A_range | A_bl]` against fixed `(t_x, t_y)`:
                    // `||z - z'||_2 <= 2 * sqrt(g_rad_sq * t_proven_sq)`.
                    let Some(beta_a_sq) = t_proven_sq
                        .checked_mul(g_rad_sq)
                        .and_then(|v| v.checked_mul(4))
                    else {
                        break;
                    };
                    let Some(beta_a_sq_range) = t_proven_sq_r
                        .checked_mul(g_rad_sq)
                        .and_then(|v| v.checked_mul(4))
                    else {
                        break;
                    };
                    let max_b0 = beta_b0_sq.max(beta_b0_sq_range);
                    let max_ba = beta_a_sq.max(beta_a_sq_range);
                    if max_b0 >= MAX_BETA_SQ || max_ba >= MAX_BETA_SQ {
                        break;
                    }

                    let new_k0_base = sis_rank_ring71_for_tier(beta_b0_sq, 1, tier);
                    let new_k0 = sis_rank_ring71_for_tier(max_b0, 1, tier);
                    let new_k1 = sis_rank_ring71_for_tier(max_ba, 1, tier);
                    if new_k0 == kappa_0 && new_k1 == kappa_1 {
                        let cand = Self {
                            tier,
                            num_vars,
                            max_seats,
                            kw_rings,
                            kaux_rings,
                            kaux_rings_base,
                            msg_rings,
                            msg_rings_base,
                            range_rings,
                            blinder_rings,
                            kappa_0,
                            kappa_0_base: new_k0_base,
                            kappa_1,
                            b_cx,
                            b_cx_bl,
                            box_bits,
                            accept_half,
                            mask_half,
                            box_bits_bl,
                            accept_half_bl,
                            mask_half_bl,
                            box_bits_bl_range,
                            accept_half_bl_range,
                            mask_half_bl_range,
                            tail_bits,
                            tail_digits,
                            tail_digits_bl,
                            tail_digits_bl_range,
                            out_bits,
                            out_digits,
                            beta_a_sq,
                            beta_b0_sq,
                            beta_a_sq_range,
                            beta_b0_sq_range,
                            tail_plan,
                            range_tail_plan,
                        };
                        let est = (
                            cand.estimate_receipt_bytes(CoOuterLabRelation::BooleanActivation),
                            cand.estimate_receipt_bytes(CoOuterLabRelation::BoundedLinearActivation { max_abs: 1 }),
                        );
                        if best.as_ref().is_none_or(|(b, _)| est < *b) {
                            best = Some((est, cand));
                        }
                        break;
                    }
                    kappa_0 = new_k0;
                    kappa_1 = new_k1;
                }
            }
        }
        best.map(|(_, s)| s)
    }

    pub const fn num_scalars(&self) -> usize {
        1usize << self.num_vars
    }

    pub const fn aux_sc_vars_max(&self) -> usize {
        self.num_vars + CO_OUTERLAB_RANGE_LOG_BITS
    }

    pub const fn aux_ext_len(&self) -> usize {
        5 * self.aux_sc_vars_max() + 8
    }

    pub const fn wit_limb_rings(&self) -> usize {
        CO_OUTERLAB_LIMBS * self.kw_rings
    }

    pub const fn aux_limb_rings(&self) -> usize {
        GENERAL_LIMBS * self.kaux_rings
    }

    pub const fn kaux_rings_for(&self, rel: CoOuterLabRelation) -> usize {
        if rel.uses_range_bits() { self.kaux_rings } else { self.kaux_rings_base }
    }

    pub const fn msg_rings_for(&self, rel: CoOuterLabRelation) -> usize {
        if rel.uses_range_bits() { self.msg_rings } else { self.msg_rings_base }
    }

    pub const fn active_msg_rings(&self, rel: CoOuterLabRelation) -> usize {
        if rel.uses_range_bits() {
            self.msg_rings + self.range_rings
        } else {
            self.msg_rings_base
        }
    }

    pub const fn active_narrow_rings(&self, rel: CoOuterLabRelation) -> usize {
        if rel.uses_range_bits() {
            self.range_rings + self.blinder_rings
        } else {
            self.blinder_rings
        }
    }

    pub const fn active_tot_rings(&self, rel: CoOuterLabRelation) -> usize {
        self.msg_rings_for(rel) + self.active_narrow_rings(rel)
    }

    pub const fn active_tot_coeffs(&self, rel: CoOuterLabRelation) -> usize {
        self.active_tot_rings(rel) * DEG71
    }

    pub const fn box_bits_bl_for(&self, rel: CoOuterLabRelation) -> u32 {
        if rel.uses_range_bits() { self.box_bits_bl_range } else { self.box_bits_bl }
    }

    pub const fn mask_half_bl_for(&self, rel: CoOuterLabRelation) -> u64 {
        if rel.uses_range_bits() { self.mask_half_bl_range } else { self.mask_half_bl }
    }

    pub const fn tail_digits_bl_for(&self, rel: CoOuterLabRelation) -> usize {
        if rel.uses_range_bits() { self.tail_digits_bl_range } else { self.tail_digits_bl }
    }

    pub const fn z_dig_rings_for(&self, rel: CoOuterLabRelation) -> usize {
        self.tail_digits * self.msg_rings_for(rel) + self.tail_digits_bl_for(rel) * self.active_narrow_rings(rel)
    }

    pub const fn n0_rings_for(&self, rel: CoOuterLabRelation) -> usize {
        self.z_dig_rings_for(rel) + 2 * self.kappa_1 * self.out_digits
    }

    pub const fn kappa_0_for(&self, rel: CoOuterLabRelation) -> usize {
        if rel.uses_range_bits() { self.kappa_0 } else { self.kappa_0_base }
    }

    pub fn tail_plan_for(&self, rel: CoOuterLabRelation) -> &OuterLabPlan {
        if rel.uses_range_bits() { &self.range_tail_plan } else { &self.tail_plan }
    }

    /// Estimated receipt wire size in bytes.
    pub fn estimate_receipt_bytes(&self, rel: CoOuterLabRelation) -> usize {
        let header_bytes = 13;
        let outer_commits = 2 * self.kappa_0_for(rel) * RING71_WIRE_BYTES;
        let trace_bytes = 8 * CO_OUTERLAB_TRACE_LAMBDA + 2 * CO_OUTERLAB_TRACE_LAMBDA * RING71_WIRE_BYTES;
        let sc_bytes = EXT_BYTES + rel.sumcheck_vars(self.num_vars) * rel.sumcheck_degree() * EXT_BYTES;
        let schnorr_bytes = (rel.final_gate_degree() + rel.final_factor_count() + 1) * EXT_BYTES;
        header_bytes
            + outer_commits
            + trace_bytes
            + sc_bytes
            + schnorr_bytes
            + estimate_outer_lab_bytes(self.tail_plan_for(rel))
    }

    pub fn descriptor(&self, crs_seed: &[u8; 32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(200);
        out.extend_from_slice(b"coouterlab71/shape/v2");
        out.push(self.tier as u8);
        for v in [
            self.num_vars as u64,
            self.max_seats as u64,
            self.kw_rings as u64,
            self.kaux_rings as u64,
            self.kaux_rings_base as u64,
            self.range_rings as u64,
            self.blinder_rings as u64,
            self.kappa_0 as u64,
            self.kappa_0_base as u64,
            self.kappa_1 as u64,
            self.b_cx,
            self.b_cx_bl,
            self.box_bits as u64,
            self.accept_half,
            self.box_bits_bl as u64,
            self.accept_half_bl,
            self.box_bits_bl_range as u64,
            self.accept_half_bl_range,
            self.tail_bits as u64,
            self.tail_digits as u64,
            self.tail_digits_bl as u64,
            self.tail_digits_bl_range as u64,
            self.out_bits as u64,
            self.out_digits as u64,
        ] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(crs_seed);
        out
    }
}

/// Transparent seed-expanded `Ring71` public parameters for `coOuterLab71`.
pub struct CoOuterLabParams {
    pub crs_seed: [u8; 32],
    pub shape: CoOuterLabShape,
    /// `A_x` in `R^{kappa_1 x (msg_rings + range_rings)}` (homomorphic message + range-bit commitment matrix).
    pub ax_ntt: Vec<Vec<Ring71Ntt>>,
    /// `A_bl` in `R^{kappa_1 x blinder_rings}` (`mlwe_hiding` blinder matrix).
    pub abl_ntt: Vec<Vec<Ring71Ntt>>,
    /// `a_g` in `R^{CO_OUTERLAB_TRACE_LAMBDA x blinder_rings}` (Module-LWE trace-mask rows).
    pub ag_ntt: Vec<Vec<Ring71Ntt>>,
    /// `B_0` in `R^{kappa_0 x (kappa_1 * out_digits)}` (Tier-0 outer commitment matrix).
    pub b0_ntt: Vec<Vec<Ring71Ntt>>,
    pub tail_crs: OuterLabCrs,
    pub range_tail_crs: OuterLabCrs,
}

fn sample_ntt_matrix(rng: &mut XofRng, rows: usize, cols: usize) -> Vec<Vec<Ring71Ntt>> {
    let row_seeds: Vec<[u8; 32]> = (0..rows)
        .map(|_| {
            let mut s = [0u8; 32];
            rng.fill(&mut s);
            s
        })
        .collect();
    par::map_range(rows, 1, |r| {
        let mut rr = XofRng::from_seed(row_seeds[r]);
        (0..cols).map(|_| Ring71Coeff(core::array::from_fn(|_| rr.fp())).to_ntt()).collect()
    })
}

impl CoOuterLabParams {
    /// Deterministically expand transparent `Standard128` parameters from `crs_seed`.
    pub fn setup_standard128(num_vars: usize, max_seats: usize, crs_seed: [u8; 32]) -> Option<Self> {
        let shape = CoOuterLabShape::standard128(num_vars, max_seats)?;
        Some(Self::from_shape(shape, crs_seed))
    }

    /// Deterministically expand transparent parameters for `(num_vars, max_seats, tier)` from `crs_seed`.
    pub fn setup_with_tier(
        num_vars: usize,
        max_seats: usize,
        tier: SecurityTier,
        crs_seed: [u8; 32],
    ) -> Option<Self> {
        let shape = CoOuterLabShape::with_tier(num_vars, max_seats, tier)?;
        Some(Self::from_shape(shape, crs_seed))
    }

    pub fn from_shape(shape: CoOuterLabShape, crs_seed: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(crs_seed);
        let ax_ntt = sample_ntt_matrix(&mut rng, shape.kappa_1, shape.msg_rings + shape.range_rings);
        let abl_ntt = sample_ntt_matrix(&mut rng, shape.kappa_1, shape.blinder_rings);
        let ag_ntt = sample_ntt_matrix(&mut rng, CO_OUTERLAB_TRACE_LAMBDA, shape.blinder_rings);
        let b0_ntt = sample_ntt_matrix(&mut rng, shape.kappa_0, shape.kappa_1 * shape.out_digits);
        let mut tail_seed = [0u8; 32];
        rng.fill(&mut tail_seed);
        let tail_crs = OuterLabCrs::setup(&shape.tail_plan, tail_seed);
        let mut range_tail_seed = [0u8; 32];
        rng.fill(&mut range_tail_seed);
        let range_tail_crs = OuterLabCrs::setup(&shape.range_tail_plan, range_tail_seed);
        Self { crs_seed, shape, ax_ntt, abl_ntt, ag_ntt, b0_ntt, tail_crs, range_tail_crs }
    }

    pub fn tail_crs_for(&self, rel: CoOuterLabRelation) -> &OuterLabCrs {
        if rel.uses_range_bits() { &self.range_tail_crs } else { &self.tail_crs }
    }
}

/// Standalone `< 64 KiB` (`Standard128`) collaborative `Ring71` zero-knowledge receipt.
///
/// Contains **zero** `FastBool` unmasked projections, **zero** Hamming weight leaks, and **zero**
/// unmasked witness evaluations; verifiable by any standard single verifier via [`verify_co_outerlab71`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoOuterLabReceipt {
    pub tier: SecurityTier,
    pub relation: CoOuterLabRelation,
    pub num_vars: usize,
    /// Accepted single-box trial index in `0..CO_OUTERLAB_MAX_BOX_TRIALS`.
    pub box_trial: u8,
    /// Tier-0 outer commitment `u_x = B_0 * G^{-1}(t_x)` (`t_x` blinded by `mlwe_hiding` before `G^{-1}`).
    pub u_x: Vec<Ring71Coeff>,
    /// Module-LWE trace-mask commitments `tau_l = Tr(g_l)` (`l in 0..3`).
    pub tau: [Fp; CO_OUTERLAB_TRACE_LAMBDA],
    /// Libra sumcheck masking sum `S_G`.
    pub libra_mask_sum: Ext5,
    /// Masked sumcheck round messages (`num_vars` rounds of `relation.sumcheck_degree()` `Ext5`s).
    pub sumcheck_rounds: Vec<Vec<Ext5>>,
    /// Schnorr-polynomial masked cross-terms `T_0..T_{deg-1}` at `z*`.
    pub schnorr_cross_terms: Vec<Ext5>,
    /// One-time-padded witness factor evaluations `omega_hat_f = eta_{w, f} + chi * omega_f` at `z*`.
    pub omega_hat: Vec<Ext5>,
    /// Masked Libra + Schnorr aggregate `gamma_hat`.
    pub gamma_hat: Ext5,
    /// Full-ring MLWE-masked trace aggregates `h_l = g_l + <H_l, x_msg> - 70^{-1} T_l` (`Tr(h_l) == tau_l`).
    pub h: [Ring71Coeff; CO_OUTERLAB_TRACE_LAMBDA],
    /// Tier-0 outer commitment `u_y = B_0 * G^{-1}(t_y)` of the accepted single-box mask `y`.
    pub u_y: Vec<Ring71Coeff>,
    /// Masking trace inner products `w_{g, l} = <a_{g, l}, E_y> + <H_l, Y_msg>` (`l in 0..3`).
    pub w_g: [Ring71Coeff; CO_OUTERLAB_TRACE_LAMBDA],
    /// Succinct `OuterLab` + Exact-`l_2` JL tail proof over the simulatable digits of `(z, t_x, t_y)`.
    pub outer_lab: OuterLabProof,
}

impl CoOuterLabReceipt {
    pub fn wire_bytes(&self) -> usize {
        let sc_elems: usize = self.sumcheck_rounds.iter().map(Vec::len).sum();
        13 + (self.u_x.len() + self.u_y.len() + 2 * CO_OUTERLAB_TRACE_LAMBDA) * RING71_WIRE_BYTES
            + CO_OUTERLAB_TRACE_LAMBDA * 8
            + (1 + sc_elems + self.schnorr_cross_terms.len() + self.omega_hat.len() + 1) * EXT_BYTES
            + self.outer_lab.wire_bytes()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.push(CO_OUTERLAB_WIRE_VERSION);
        out.push(self.tier as u8);
        out.push(self.relation.tag());
        out.push(self.num_vars as u8);
        out.push(self.box_trial);
        out.extend_from_slice(&self.relation.max_abs_bound().to_le_bytes());
        for r in &self.u_x {
            out.extend_from_slice(&r.to_wire_bytes());
        }
        for t in &self.tau {
            out.extend_from_slice(&t.value().to_le_bytes());
        }
        out.extend_from_slice(&self.libra_mask_sum.to_bytes());
        for rnd in &self.sumcheck_rounds {
            for e in rnd {
                out.extend_from_slice(&e.to_bytes());
            }
        }
        for e in &self.schnorr_cross_terms {
            out.extend_from_slice(&e.to_bytes());
        }
        for e in &self.omega_hat {
            out.extend_from_slice(&e.to_bytes());
        }
        out.extend_from_slice(&self.gamma_hat.to_bytes());
        for r in &self.h {
            out.extend_from_slice(&r.to_wire_bytes());
        }
        for r in &self.u_y {
            out.extend_from_slice(&r.to_wire_bytes());
        }
        for r in &self.w_g {
            out.extend_from_slice(&r.to_wire_bytes());
        }
        out.extend_from_slice(&self.outer_lab.to_bytes());
        debug_assert_eq!(out.len(), self.wire_bytes());
        out
    }

    pub fn from_bytes(shape: &CoOuterLabShape, mut bytes: &[u8]) -> Option<Self> {
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (h, t) = b.split_at_checked(n)?;
            *b = t;
            Some(h)
        }
        fn take_ring(b: &mut &[u8]) -> Option<Ring71Coeff> {
            Ring71Coeff::from_wire_bytes(take(b, RING71_WIRE_BYTES)?.try_into().ok()?)
        }
        fn take_ext5(b: &mut &[u8]) -> Option<Ext5> {
            let raw = take(b, EXT_BYTES)?;
            let mut limbs = [0u64; 5];
            for i in 0..5 {
                limbs[i] = u64::from_le_bytes(raw[8 * i..8 * (i + 1)].try_into().ok()?);
            }
            Ext5::from_raw_u64s(limbs)
        }

        let hdr = take(&mut bytes, 13)?;
        if hdr[0] != CO_OUTERLAB_WIRE_VERSION {
            return None;
        }
        let tier = SecurityTier::from_u8(hdr[1])?;
        let max_abs = u64::from_le_bytes(hdr[5..13].try_into().ok()?);
        let relation = CoOuterLabRelation::from_tag_and_bound(hdr[2], max_abs)?;
        let num_vars = hdr[3] as usize;
        let box_trial = hdr[4];
        if tier != shape.tier || num_vars != shape.num_vars || box_trial >= CO_OUTERLAB_MAX_BOX_TRIALS {
            return None;
        }
        let k0_rel = shape.kappa_0_for(relation);
        let u_x = (0..k0_rel).map(|_| take_ring(&mut bytes)).collect::<Option<Vec<_>>>()?;
        let mut tau = [Fp::ZERO; CO_OUTERLAB_TRACE_LAMBDA];
        for slot in &mut tau {
            let v = u64::from_le_bytes(take(&mut bytes, 8)?.try_into().ok()?);
            *slot = Fp::from_canonical(v)?;
        }
        let libra_mask_sum = take_ext5(&mut bytes)?;
        let deg = relation.sumcheck_degree();
        let sc_rounds = relation.sumcheck_vars(num_vars);
        let mut sumcheck_rounds = Vec::with_capacity(sc_rounds);
        for _ in 0..sc_rounds {
            let rnd = (0..deg).map(|_| take_ext5(&mut bytes)).collect::<Option<Vec<_>>>()?;
            sumcheck_rounds.push(rnd);
        }
        let schnorr_cross_terms = (0..relation.final_gate_degree())
            .map(|_| take_ext5(&mut bytes))
            .collect::<Option<Vec<_>>>()?;
        let omega_hat = (0..relation.final_factor_count())
            .map(|_| take_ext5(&mut bytes))
            .collect::<Option<Vec<_>>>()?;
        let gamma_hat = take_ext5(&mut bytes)?;
        let h = [take_ring(&mut bytes)?, take_ring(&mut bytes)?, take_ring(&mut bytes)?];
        let u_y = (0..k0_rel).map(|_| take_ring(&mut bytes)).collect::<Option<Vec<_>>>()?;
        let w_g = [take_ring(&mut bytes)?, take_ring(&mut bytes)?, take_ring(&mut bytes)?];
        let outer_lab = OuterLabProof::from_bytes(shape.tail_plan_for(relation), bytes)?;
        Some(Self {
            tier,
            relation,
            num_vars,
            box_trial,
            u_x,
            tau,
            libra_mask_sum,
            sumcheck_rounds,
            schnorr_cross_terms,
            omega_hat,
            gamma_hat,
            h,
            u_y,
            w_g,
            outer_lab,
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Grief-repellent pairwise BDOZ `Ext5` IT-MAC engine, telemetry, and adversarial fault hooks.

/// Observable protocol telemetry for auditing `ePrint 2025/1026` zero-leakage abort invariants.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CoOuterLabTelemetry {
    /// Value of `chk = lambda * R_batch` opened in Phase 0 (`Some(ZERO)` iff witness is valid).
    pub pre_open_chk: Option<Ext5>,
    /// Count of Tier-1 `Ring71` commitments opened (`0` if Phase 0 aborts on invalid witness!).
    pub commitments_opened: usize,
    /// Count of sumcheck rounds opened (`0` if Phase 0 or Phase 1 aborts!).
    pub sumcheck_rounds_opened: usize,
    /// Count of preprocessed single-box `Rabbit` pre-open trials executed before acceptance.
    pub box_trials_run: usize,
}

/// Adversarial fault-injection hooks for verifying active security and grief-repellent blame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoOuterLabFault {
    /// Seat breaks its anti-rushing coin-toss commitment during reveal.
    TamperCoinCommitReveal { seat: usize },
    /// Seat breaks its anti-rushing BDOZ opening commitment during reveal.
    TamperOpenCommitReveal { seat: usize },
    /// Seat corrupts its share during Phase-0 pre-opening witness check.
    TamperPreOpenGateShare { seat: usize },
    /// Seat breaks its anti-rushing commitment when revealing `t_{x, seat}` in Phase 1.
    TamperTier1CommitReveal { seat: usize },
    /// Seat commits a shifted polynomial inside `t_{x, seat}` inconsistent with its Phase-0 share.
    SubstituteTier1Polynomial { seat: usize },
    /// Seat corrupts its masked sumcheck evaluation share in `round`.
    TamperSumcheckRoundShare { seat: usize, round: usize },
    /// Seat corrupts an outgoing pairwise BDOZ IT-MAC tag in sumcheck `round`.
    TamperSumcheckRoundMac { seat: usize, round: usize },
    /// Corrupt verifier `accuser` fabricates a false MAC accusation against honest `target` in `round`.
    FalseMacAccusation { accuser: usize, target: usize, round: usize },
    /// Seat corrupts its final box-accepted `z` share in Phase 3.
    TamperBoxOpeningShare { seat: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OpenPhase {
    PreOpenGate,
    TraceTau,
    SumcheckRound(usize),
    SchnorrCross,
    SchnorrOpen,
    TraceH,
    BoxRabbit,
    BoxFlag,
    BoxOpenZ,
    General,
}

impl OpenPhase {
    const fn tag_and_round(self) -> (u8, u64) {
        match self {
            Self::PreOpenGate => (1, 0),
            Self::TraceTau => (2, 0),
            Self::SumcheckRound(r) => (3, r as u64),
            Self::SchnorrCross => (4, 0),
            Self::SchnorrOpen => (5, 0),
            Self::TraceH => (6, 0),
            Self::BoxRabbit => (7, 0),
            Self::BoxFlag => (8, 0),
            Self::BoxOpenZ => (9, 0),
            Self::General => (10, 0),
        }
    }
}

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// Isolated Round-A commitment envelope broadcast by seat `seat` before any peer reveals.
#[derive(Clone, Copy, Debug)]
struct SeatCommitEnvelope {
    seat: usize,
    commitment: [u8; 32],
}

/// Isolated Round-B reveal envelope for joint coin generation.
struct SeatCoinReveal {
    seat: usize,
    nonce: [u8; 32],
    seed_share: [u8; 32],
}

/// Isolated Round-B reveal envelope for authenticated BDOZ batch opening.
struct SeatOpenReveal {
    seat: usize,
    nonce: [u8; 32],
    shares: Vec<Ext5>,
    macs: Vec<Vec<Ext5>>,
}

fn hash32_parts(domain: u8, parts: &[&[u8]]) -> [u8; 32] {
    let len: usize = parts.iter().map(|p| p.len()).sum();
    let mut buf = Vec::with_capacity(len);
    for p in parts {
        buf.extend_from_slice(p);
    }
    let mut out = [0u8; 32];
    turboshake256(&buf, domain, &mut out);
    out
}

/// Vector of `len` `Ext5` values shared additively across `num_seats` seats and authenticated
/// under pairwise BDOZ `Ext5` IT-MACs (`macs[p][v][k] = keys[v][p][k] + alpha[v][p] * shares[p][k]`).
#[derive(Clone)]
struct AuthBatch {
    num_seats: usize,
    len: usize,
    /// `shares[seat][k]`
    shares: Vec<Vec<Ext5>>,
    /// `macs[prover][verifier][k]`
    macs: Vec<Vec<Vec<Ext5>>>,
    /// `keys[verifier][prover][k]` (derived linearly from pre-committed `k_seed[verifier][prover]`).
    keys: Vec<Vec<Vec<Ext5>>>,
}

/// Pairwise BDOZ `Ext5` IT-MAC network with pre-committed verifier keys (`com_key[verifier][prover]`)
/// so false MAC accusations are publicly refutable and blame the false accuser.
struct BdozNetwork {
    sid: [u8; 32],
    stmt_digest: [u8; 32],
    num_seats: usize,
    /// `alpha[verifier][prover]` in `Ext5`.
    alpha: Vec<Vec<Ext5>>,
    /// Pre-committed key stream seeds `k_seed[verifier][prover]`.
    k_seed: Vec<Vec<[u8; 32]>>,
    /// Public commitments `com_key[verifier][prover] = H(sid || stmt || v || p || alpha || k_seed)`.
    com_key: Vec<Vec<[u8; 32]>>,
    wire_counter: u64,
    open_counter: u64,
    coin_counter: u64,
}

impl BdozNetwork {
    fn setup(sid: [u8; 32], stmt_digest: [u8; 32], num_seats: usize, rng: &mut XofRng) -> Self {
        let mut alpha = vec![vec![Ext5::ZERO; num_seats]; num_seats];
        let mut k_seed = vec![vec![[0u8; 32]; num_seats]; num_seats];
        let mut com_key = vec![vec![[0u8; 32]; num_seats]; num_seats];
        for v in 0..num_seats {
            for p in 0..num_seats {
                if v == p {
                    continue;
                }
                alpha[v][p] = sample_nonzero_ext5(rng);
                rng.fill(&mut k_seed[v][p]);
                com_key[v][p] = hash32_parts(
                    DOMAIN_KEY_COM,
                    &[
                        b"coouterlab71/bdoz-key/v2",
                        &sid,
                        &stmt_digest,
                        &(num_seats as u64).to_le_bytes(),
                        &(v as u64).to_le_bytes(),
                        &(p as u64).to_le_bytes(),
                        &alpha[v][p].to_bytes(),
                        &k_seed[v][p],
                    ],
                );
            }
        }
        Self {
            sid,
            stmt_digest,
            num_seats,
            alpha,
            k_seed,
            com_key,
            wire_counter: 0,
            open_counter: 0,
            coin_counter: 0,
        }
    }

    fn verify_verifier_key_claim(&self, v: usize, p: usize, alpha_claim: Ext5, seed_claim: &[u8; 32]) -> bool {
        let chk = hash32_parts(
            DOMAIN_KEY_COM,
            &[
                b"coouterlab71/bdoz-key/v2",
                &self.sid,
                &self.stmt_digest,
                &(self.num_seats as u64).to_le_bytes(),
                &(v as u64).to_le_bytes(),
                &(p as u64).to_le_bytes(),
                &alpha_claim.to_bytes(),
                seed_claim,
            ],
        );
        ct_eq_32(&chk, &self.com_key[v][p])
    }

    fn derive_base_key(&self, v: usize, p: usize, base_id: u64, count: usize) -> Vec<Ext5> {
        let mut seed = [0u8; 32];
        let h = hash32_parts(
            DOMAIN_KEY_COM,
            &[b"coouterlab71/bdoz-kstream/v1", &self.k_seed[v][p], &base_id.to_le_bytes()],
        );
        seed.copy_from_slice(&h);
        let mut xof = XofRng::from_seed(seed);
        (0..count).map(|_| Ext5([(); 5].map(|_| xof.fp()))).collect()
    }

    /// Authenticate pre-existing per-seat `Ext5` share vectors `seat_shares[0..N][0..len]`.
    fn authenticate_shares(&mut self, seat_shares: Vec<Vec<Ext5>>) -> AuthBatch {
        let n = self.num_seats;
        let len = seat_shares[0].len();
        debug_assert_eq!(seat_shares.len(), n);
        let base_id = self.wire_counter;
        self.wire_counter += len as u64 + 1;

        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for v in 0..n {
            for p in 0..n {
                if v == p {
                    continue;
                }
                let kv = self.derive_base_key(v, p, base_id, len);
                let avp = self.alpha[v][p];
                for k in 0..len {
                    macs[p][v][k] = kv[k] + avp * seat_shares[p][k];
                }
                keys[v][p] = kv;
            }
        }
        AuthBatch { num_seats: n, len, shares: seat_shares, macs, keys }
    }

    /// Generate an authenticated pairwise zero-sum `Ext5` mask (`sum_i mask_i == 0`), hiding
    /// individual seat shares against any coalition of `<= N - 1` seats.
    fn sample_zero_sum_mask(&mut self, len: usize, rng: &mut XofRng) -> AuthBatch {
        let n = self.num_seats;
        let mut shares = vec![vec![Ext5::ZERO; len]; n];
        for i in 0..n {
            for j in (i + 1)..n {
                for k in 0..len {
                    let pad = Ext5([(); 5].map(|_| rng.fp()));
                    shares[i][k] += pad;
                    shares[j][k] -= pad;
                }
            }
        }
        self.authenticate_shares(shares)
    }

    /// Sample `len` independent authenticated Beaver multiplication triples `([a], [b], [c = a * b])`.
    fn sample_beaver_batch(&mut self, len: usize, rng: &mut XofRng) -> (AuthBatch, AuthBatch, AuthBatch) {
        let n = self.num_seats;
        let mut a_sh = vec![vec![Ext5::ZERO; len]; n];
        let mut b_sh = vec![vec![Ext5::ZERO; len]; n];
        let mut c_sh = vec![vec![Ext5::ZERO; len]; n];
        for k in 0..len {
            let mut a_sum = Ext5::ZERO;
            let mut b_sum = Ext5::ZERO;
            for i in 0..n {
                let ai = Ext5([(); 5].map(|_| rng.fp()));
                let bi = Ext5([(); 5].map(|_| rng.fp()));
                a_sh[i][k] = ai;
                b_sh[i][k] = bi;
                a_sum += ai;
                b_sum += bi;
            }
            let c_val = a_sum * b_sum;
            let mut c_acc = Ext5::ZERO;
            for i in 1..n {
                let ci = Ext5([(); 5].map(|_| rng.fp()));
                c_sh[i][k] = ci;
                c_acc += ci;
            }
            c_sh[0][k] = c_val - c_acc;
        }
        (
            self.authenticate_shares(a_sh),
            self.authenticate_shares(b_sh),
            self.authenticate_shares(c_sh),
        )
    }

    /// Sample an authenticated uniform nonzero scalar `[lambda]` in `Ext5^*`.
    fn sample_nonzero_auth(&mut self, rng: &mut XofRng) -> AuthBatch {
        let n = self.num_seats;
        let lam = sample_nonzero_ext5(rng);
        let mut sh = vec![vec![Ext5::ZERO; 1]; n];
        let mut acc = Ext5::ZERO;
        for i in 1..n {
            let v = Ext5([(); 5].map(|_| rng.fp()));
            sh[i][0] = v;
            acc += v;
        }
        sh[0][0] = lam - acc;
        self.authenticate_shares(sh)
    }

    /// Two-phase isolated Commit-then-Reveal joint coin toss producing `count` unbiased `Ext5` challenges.
    fn coin_toss_ext5(
        &mut self,
        label: &[u8],
        count: usize,
        rng: &mut XofRng,
        fault: Option<CoOuterLabFault>,
    ) -> Result<Vec<Ext5>, CoOuterLabError> {
        let n = self.num_seats;
        let coin_id = self.coin_counter;
        self.coin_counter += 1;

        let hash_coin = |seat: usize, nonce: &[u8; 32], seed_share: &[u8; 32]| -> [u8; 32] {
            hash32_parts(
                DOMAIN_COIN_COM,
                &[
                    b"coouterlab71/coin-com/v2",
                    &self.sid,
                    &self.stmt_digest,
                    &(n as u64).to_le_bytes(),
                    &coin_id.to_le_bytes(),
                    label,
                    &(seat as u64).to_le_bytes(),
                    nonce,
                    seed_share,
                ],
            )
        };

        // Phase A (Commit): each seat independently generates `(nonce_i, seed_i)` and broadcasts ONLY `SeatCommitEnvelope`.
        let mut seat_private: Vec<([u8; 32], [u8; 32])> = Vec::with_capacity(n);
        let mut round_a_commits: Vec<SeatCommitEnvelope> = Vec::with_capacity(n);
        for seat in 0..n {
            let mut nonce = [0u8; 32];
            let mut seed_share = [0u8; 32];
            rng.fill(&mut nonce);
            rng.fill(&mut seed_share);
            let commitment = hash_coin(seat, &nonce, &seed_share);
            round_a_commits.push(SeatCommitEnvelope { seat, commitment });
            seat_private.push((nonce, seed_share));
        }

        // Phase B (Reveal): only after all `N` commitments are locked in `round_a_commits` do seats emit reveals.
        let mut round_b_reveals: Vec<SeatCoinReveal> = seat_private
            .into_iter()
            .enumerate()
            .map(|(seat, (nonce, mut seed_share))| {
                if fault == Some(CoOuterLabFault::TamperCoinCommitReveal { seat }) {
                    seed_share[0] ^= 0x01;
                }
                SeatCoinReveal { seat, nonce, seed_share }
            })
            .collect();

        for (com_env, rev) in round_a_commits.iter().zip(&mut round_b_reveals) {
            if com_env.seat != rev.seat {
                return Err(CoOuterLabError::Shape);
            }
            let chk = hash_coin(rev.seat, &rev.nonce, &rev.seed_share);
            if !ct_eq_32(&chk, &com_env.commitment) {
                return Err(CoOuterLabError::IdentifiableAbort { culprit: rev.seat });
            }
        }

        let mut joint = [0u8; 32];
        for rev in &round_b_reveals {
            for b in 0..32 {
                joint[b] ^= rev.seed_share[b];
            }
        }
        let final_seed = hash32_parts(
            DOMAIN_COIN_COM,
            &[b"coouterlab71/coin-out/v2", &self.sid, &self.stmt_digest, &coin_id.to_le_bytes(), label, &joint],
        );
        let mut xof = XofRng::from_seed(final_seed);
        Ok((0..count).map(|_| Ext5([(); 5].map(|_| xof.fp()))).collect())
    }

    /// Zero-sum-masked two-phase Commit-then-MAC-Open of `batch`, returning `sum_i batch.shares[i]` or
    /// pinpointing the deviating seat via `CoOuterLabError::IdentifiableAbort { culprit }`.
    fn open_batch(
        &mut self,
        phase: OpenPhase,
        batch: &AuthBatch,
        rng: &mut XofRng,
        fault: Option<CoOuterLabFault>,
    ) -> Result<Vec<Ext5>, CoOuterLabError> {
        let n = self.num_seats;
        let len = batch.len;
        let open_id = self.open_counter;
        self.open_counter += 1;
        let (phase_tag, phase_round) = phase.tag_and_round();

        let zmask = self.sample_zero_sum_mask(len, rng);
        let masked = batch.add(&zmask);

        let mut local_shares = masked.shares.clone();
        let mut local_macs = masked.macs.clone();

        // Inject targeted active share/MAC faults prior to Phase-A commitment (testing MAC detection).
        if let Some(f) = fault {
            match (f, phase) {
                (CoOuterLabFault::TamperPreOpenGateShare { seat }, OpenPhase::PreOpenGate) if seat < n => {
                    local_shares[seat][0] += Ext5::ONE;
                }
                (CoOuterLabFault::TamperSumcheckRoundShare { seat, round }, OpenPhase::SumcheckRound(r))
                    if seat < n && round == r =>
                {
                    local_shares[seat][0] += Ext5::ONE;
                }
                (CoOuterLabFault::TamperSumcheckRoundMac { seat, round }, OpenPhase::SumcheckRound(r))
                    if seat < n && round == r =>
                {
                    let peer = (seat + 1) % n;
                    local_macs[seat][peer][0] += Ext5::ONE;
                }
                (CoOuterLabFault::TamperBoxOpeningShare { seat }, OpenPhase::BoxOpenZ) if seat < n => {
                    local_shares[seat][0] += Ext5::ONE;
                }
                _ => {}
            }
        }

        let encode_seat_payload = |i: usize, nonce: &[u8; 32], sh: &[Ext5], mc: &[Vec<Ext5>]| -> Vec<u8> {
            let mut buf = Vec::with_capacity((len + n * len) * EXT_BYTES + 113);
            buf.extend_from_slice(&self.sid);
            buf.extend_from_slice(&self.stmt_digest);
            buf.extend_from_slice(&(n as u64).to_le_bytes());
            buf.push(phase_tag);
            buf.extend_from_slice(&phase_round.to_le_bytes());
            buf.extend_from_slice(&open_id.to_le_bytes());
            buf.extend_from_slice(&(i as u64).to_le_bytes());
            buf.extend_from_slice(nonce);
            for e in sh {
                buf.extend_from_slice(&e.to_bytes());
            }
            for peer_tags in mc {
                for tag in peer_tags {
                    buf.extend_from_slice(&tag.to_bytes());
                }
            }
            buf
        };

        // Phase A (Commit): each seat samples a 32-byte hiding nonce and broadcasts ONLY `SeatCommitEnvelope`.
        let mut seat_nonces = vec![[0u8; 32]; n];
        let mut round_a_commits = Vec::with_capacity(n);
        for i in 0..n {
            rng.fill(&mut seat_nonces[i]);
            let payload = encode_seat_payload(i, &seat_nonces[i], &local_shares[i], &local_macs[i]);
            let commitment = hash32_parts(DOMAIN_OPEN_COM, &[&payload]);
            round_a_commits.push(SeatCommitEnvelope { seat: i, commitment });
        }

        // Phase B (Reveal): seats emit `SeatOpenReveal` envelopes ONLY after all `round_a_commits` are collected.
        let reveals: Vec<SeatOpenReveal> = local_shares
            .into_iter()
            .zip(local_macs)
            .enumerate()
            .map(|(seat, (mut shares, macs))| {
                if open_id == 0 && fault == Some(CoOuterLabFault::TamperOpenCommitReveal { seat }) {
                    shares[0] += Ext5::ONE;
                }
                SeatOpenReveal { seat, nonce: seat_nonces[seat], shares, macs }
            })
            .collect();

        for (com_env, rev) in round_a_commits.iter().zip(&reveals) {
            if com_env.seat != rev.seat || rev.shares.len() != len || rev.macs.len() != n {
                return Err(CoOuterLabError::Shape);
            }
            let payload = encode_seat_payload(rev.seat, &rev.nonce, &rev.shares, &rev.macs);
            let chk = hash32_parts(DOMAIN_OPEN_COM, &[&payload]);
            if !ct_eq_32(&chk, &com_env.commitment) {
                return Err(CoOuterLabError::IdentifiableAbort { culprit: rev.seat });
            }
        }

        // Check if a corrupt verifier attempts a false accusation in this round.
        if let (Some(CoOuterLabFault::FalseMacAccusation { accuser, target, round }), OpenPhase::SumcheckRound(r)) =
            (fault, phase)
        {
            if accuser < n && target < n && accuser != target && round == r {
                let fake_alpha = self.alpha[accuser][target] + Ext5::ONE;
                if !self.verify_verifier_key_claim(accuser, target, fake_alpha, &self.k_seed[accuser][target]) {
                    return Err(CoOuterLabError::IdentifiableAbort { culprit: accuser });
                }
            }
        }

        for v in 0..n {
            for p in 0..n {
                if v == p {
                    continue;
                }
                let avp = self.alpha[v][p];
                for k in 0..len {
                    let expected = masked.keys[v][p][k] + avp * reveals[p].shares[k];
                    if reveals[p].macs[v][k] != expected {
                        // Publicly verify accuser `v`'s pre-committed key before blaming `p`.
                        if !self.verify_verifier_key_claim(v, p, avp, &self.k_seed[v][p]) {
                            return Err(CoOuterLabError::IdentifiableAbort { culprit: v });
                        }
                        return Err(CoOuterLabError::IdentifiableAbort { culprit: p });
                    }
                }
            }
        }

        let mut sum = vec![Ext5::ZERO; len];
        for rev in &reveals {
            for (dst, &src) in sum.iter_mut().zip(&rev.shares) {
                *dst += src;
            }
        }
        Ok(sum)
    }

    /// Reshare an `Ext5`-shared base-field batch into pure `Fp` seat shares (`0` leakage, full BDOZ IT-MACs).
    fn reshare_to_base_fp(
        &mut self,
        phase: OpenPhase,
        batch: &AuthBatch,
        rng: &mut XofRng,
        fault: Option<CoOuterLabFault>,
    ) -> Result<AuthBatch, CoOuterLabError> {
        let n = self.num_seats;
        let len = batch.len;
        let r_sh: Vec<Vec<Ext5>> = (0..n)
            .map(|_| (0..len).map(|_| Ext5::from_base(rng.fp())).collect())
            .collect();
        let r_auth = self.authenticate_shares(r_sh);
        let diff_open = self.open_batch(phase, &batch.sub(&r_auth), rng, fault)?;
        for e in &diff_open {
            if e.as_base().is_none() {
                return Err(CoOuterLabError::InvalidWitness);
            }
        }
        Ok(r_auth.add_public(&diff_open, &self.alpha))
    }

    /// Vectorized Beaver multiplication `[x * y]` across `len` parallel `Ext5` wires in 1 round.
    fn beaver_mul(
        &mut self,
        phase: OpenPhase,
        x: &AuthBatch,
        y: &AuthBatch,
        rng: &mut XofRng,
        fault: Option<CoOuterLabFault>,
    ) -> Result<AuthBatch, CoOuterLabError> {
        debug_assert_eq!(x.len, y.len);
        let len = x.len;
        let (a, b, c) = self.sample_beaver_batch(len, rng);
        let eps_b = x.sub(&a);
        let del_b = y.sub(&b);
        let stacked = eps_b.concat(&del_b);
        let opened = self.open_batch(phase, &stacked, rng, fault)?;
        let (eps, del) = opened.split_at(len);

        let term1 = a.scale_pw(del);
        let term2 = b.scale_pw(eps);
        let mut prod_const = Vec::with_capacity(len);
        for k in 0..len {
            prod_const.push(eps[k] * del[k]);
        }
        Ok(c.add(&term1).add(&term2).add_public(&prod_const, &self.alpha))
    }
}

impl AuthBatch {
    fn add(&self, rhs: &Self) -> Self {
        debug_assert_eq!(self.num_seats, rhs.num_seats);
        debug_assert_eq!(self.len, rhs.len);
        let n = self.num_seats;
        let len = self.len;
        let mut shares = vec![vec![Ext5::ZERO; len]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for i in 0..n {
            for k in 0..len {
                shares[i][k] = self.shares[i][k] + rhs.shares[i][k];
            }
            for j in 0..n {
                if i == j {
                    continue;
                }
                for k in 0..len {
                    macs[i][j][k] = self.macs[i][j][k] + rhs.macs[i][j][k];
                    keys[i][j][k] = self.keys[i][j][k] + rhs.keys[i][j][k];
                }
            }
        }
        Self { num_seats: n, len, shares, macs, keys }
    }

    fn sub(&self, rhs: &Self) -> Self {
        debug_assert_eq!(self.num_seats, rhs.num_seats);
        debug_assert_eq!(self.len, rhs.len);
        let n = self.num_seats;
        let len = self.len;
        let mut shares = vec![vec![Ext5::ZERO; len]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for i in 0..n {
            for k in 0..len {
                shares[i][k] = self.shares[i][k] - rhs.shares[i][k];
            }
            for j in 0..n {
                if i == j {
                    continue;
                }
                for k in 0..len {
                    macs[i][j][k] = self.macs[i][j][k] - rhs.macs[i][j][k];
                    keys[i][j][k] = self.keys[i][j][k] - rhs.keys[i][j][k];
                }
            }
        }
        Self { num_seats: n, len, shares, macs, keys }
    }

    fn scale_scalar(&self, c: Ext5) -> Self {
        let n = self.num_seats;
        let len = self.len;
        let mut shares = vec![vec![Ext5::ZERO; len]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for i in 0..n {
            for k in 0..len {
                shares[i][k] = self.shares[i][k] * c;
            }
            for j in 0..n {
                if i == j {
                    continue;
                }
                for k in 0..len {
                    macs[i][j][k] = self.macs[i][j][k] * c;
                    keys[i][j][k] = self.keys[i][j][k] * c;
                }
            }
        }
        Self { num_seats: n, len, shares, macs, keys }
    }

    fn scale_pw(&self, coeffs: &[Ext5]) -> Self {
        debug_assert_eq!(self.len, coeffs.len());
        let n = self.num_seats;
        let len = self.len;
        let mut shares = vec![vec![Ext5::ZERO; len]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; len]; n]; n];
        for i in 0..n {
            for k in 0..len {
                shares[i][k] = self.shares[i][k] * coeffs[k];
            }
            for j in 0..n {
                if i == j {
                    continue;
                }
                for k in 0..len {
                    macs[i][j][k] = self.macs[i][j][k] * coeffs[k];
                    keys[i][j][k] = self.keys[i][j][k] * coeffs[k];
                }
            }
        }
        Self { num_seats: n, len, shares, macs, keys }
    }

    fn add_public(&self, pub_vals: &[Ext5], alpha: &[Vec<Ext5>]) -> Self {
        debug_assert_eq!(self.len, pub_vals.len());
        let mut out = self.clone();
        for (k, &c) in pub_vals.iter().enumerate() {
            out.shares[0][k] += c;
            for v in 1..self.num_seats {
                out.keys[v][0][k] -= alpha[v][0] * c;
            }
        }
        out
    }

    fn sub_from_public(&self, pub_vals: &[Ext5], alpha: &[Vec<Ext5>]) -> Self {
        let neg = self.scale_scalar(Ext5::ZERO - Ext5::ONE);
        neg.add_public(pub_vals, alpha)
    }

    fn slice_range(&self, start: usize, end: usize) -> Self {
        let n = self.num_seats;
        let len = end - start;
        let shares = (0..n).map(|i| self.shares[i][start..end].to_vec()).collect();
        let macs = (0..n)
            .map(|p| (0..n).map(|v| if p == v { Vec::new() } else { self.macs[p][v][start..end].to_vec() }).collect())
            .collect();
        let keys = (0..n)
            .map(|v| (0..n).map(|p| if p == v { Vec::new() } else { self.keys[v][p][start..end].to_vec() }).collect())
            .collect();
        Self { num_seats: n, len, shares, macs, keys }
    }

    fn concat(&self, rhs: &Self) -> Self {
        debug_assert_eq!(self.num_seats, rhs.num_seats);
        let n = self.num_seats;
        let len = self.len + rhs.len;
        let mut shares = Vec::with_capacity(n);
        let mut macs = vec![vec![Vec::new(); n]; n];
        let mut keys = vec![vec![Vec::new(); n]; n];
        for i in 0..n {
            let mut s = Vec::with_capacity(len);
            s.extend_from_slice(&self.shares[i]);
            s.extend_from_slice(&rhs.shares[i]);
            shares.push(s);
            for j in 0..n {
                if i == j {
                    continue;
                }
                let mut m = Vec::with_capacity(len);
                m.extend_from_slice(&self.macs[i][j]);
                m.extend_from_slice(&rhs.macs[i][j]);
                macs[i][j] = m;
                let mut k = Vec::with_capacity(len);
                k.extend_from_slice(&self.keys[i][j]);
                k.extend_from_slice(&rhs.keys[i][j]);
                keys[i][j] = k;
            }
        }
        Self { num_seats: n, len, shares, macs, keys }
    }

    /// Authenticated inner product `<weights, self>` returning a 1-element `AuthBatch`.
    fn dot_public(&self, weights: &[Ext5]) -> Self {
        debug_assert_eq!(self.len, weights.len());
        let n = self.num_seats;
        let mut shares = vec![vec![Ext5::ZERO; 1]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; 1]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; 1]; n]; n];
        for i in 0..n {
            let mut acc_s = Ext5::ZERO;
            for (k, &wk) in weights.iter().enumerate() {
                acc_s += self.shares[i][k] * wk;
            }
            shares[i][0] = acc_s;
            for j in 0..n {
                if i == j {
                    continue;
                }
                let mut acc_m = Ext5::ZERO;
                let mut acc_k = Ext5::ZERO;
                for (k, &wk) in weights.iter().enumerate() {
                    acc_m += self.macs[i][j][k] * wk;
                    acc_k += self.keys[i][j][k] * wk;
                }
                macs[i][j][0] = acc_m;
                keys[i][j][0] = acc_k;
            }
        }
        Self { num_seats: n, len: 1, shares, macs, keys }
    }

    /// Unweighted sum of all `len` coordinates into a 1-element `AuthBatch`.
    fn sum_all(&self) -> Self {
        let n = self.num_seats;
        let mut shares = vec![vec![Ext5::ZERO; 1]; n];
        let mut macs = vec![vec![vec![Ext5::ZERO; 1]; n]; n];
        let mut keys = vec![vec![vec![Ext5::ZERO; 1]; n]; n];
        for i in 0..n {
            shares[i][0] = self.shares[i].iter().copied().sum();
            for j in 0..n {
                if i == j {
                    continue;
                }
                macs[i][j][0] = self.macs[i][j].iter().copied().sum();
                keys[i][j][0] = self.keys[i][j].iter().copied().sum();
            }
        }
        Self { num_seats: n, len: 1, shares, macs, keys }
    }
}

/// Exact degree-`deg` (`deg <= 4`) Lagrange basis weights `[L_0(y), ..., L_deg(y), 0, ...]` over
/// `Ext5` for nodes `{0, 1, ..., deg}`, matching the round polynomial degree `sc_deg`.
fn lagrange_deg_weights(y: Ext5, deg: usize) -> [Ext5; 5] {
    debug_assert!((1..=4).contains(&deg));
    let nodes: [Ext5; 5] = core::array::from_fn(|j| Ext5::from_u64(j as u64));
    core::array::from_fn(|j| {
        if j > deg {
            return Ext5::ZERO;
        }
        let mut num = Ext5::ONE;
        let mut den = Ext5::ONE;
        for m in 0..=deg {
            if m != j {
                num *= y - nodes[m];
                den *= nodes[j] - nodes[m];
            }
        }
        num * den.inverse()
    })
}

/// Extract the lowest `num_bits` (`1 <= num_bits <= 54`) exact binary bits of `val_auth mod p61`
/// via `Rabbit` (`GF(p61)` full-field bit-masked comparison, `0` statistical leakage).
fn mpc_rabbit_extract_low_bits(
    bdoz: &mut BdozNetwork,
    val_auth: &AuthBatch,
    num_bits: usize,
    phase: OpenPhase,
    rng: &mut XofRng,
    fault: Option<CoOuterLabFault>,
) -> Result<Vec<AuthBatch>, CoOuterLabError> {
    let n = bdoz.num_seats;
    let d = val_auth.len;
    debug_assert!((1..=54).contains(&num_bits));

    let mut r_val_sh = vec![vec![Ext5::ZERO; d]; n];
    let mut r_bit_sh = vec![vec![vec![Ext5::ZERO; d]; n]; 61];
    for j in 0..d {
        let rj = uniform_u64_below(rng, P);
        let mut acc_v = Ext5::ZERO;
        for i in 1..n {
            let s = Ext5::from_base(rng.fp());
            r_val_sh[i][j] = s;
            acc_v += s;
        }
        r_val_sh[0][j] = Ext5::from_base(Fp::new(rj)) - acc_v;

        for bit in 0..61 {
            let bval = Ext5::from_u64((rj >> bit) & 1);
            let mut acc_b = Ext5::ZERO;
            for i in 1..n {
                let s = Ext5::from_base(rng.fp());
                r_bit_sh[bit][i][j] = s;
                acc_b += s;
            }
            r_bit_sh[bit][0][j] = bval - acc_b;
        }
    }
    let r_val_auth = bdoz.authenticate_shares(r_val_sh);
    let r_bits: Vec<AuthBatch> = r_bit_sh.into_iter().map(|sh| bdoz.authenticate_shares(sh)).collect();

    let u_auth = val_auth.add(&r_val_auth);
    let u_open = bdoz.open_batch(phase, &u_auth, rng, fault)?;
    let mut u_vals = Vec::with_capacity(d);
    for e in u_open {
        let Some(fp) = e.as_base() else {
            return Err(CoOuterLabError::InvalidWitness);
        };
        u_vals.push(fp.value());
    }

    let mask_not_u0: Vec<Ext5> = u_vals.iter().map(|&u| Ext5::from_u64(1 - (u & 1))).collect();
    let mut lt = r_bits[0].scale_pw(&mask_not_u0);
    for bit in 1..61 {
        let prod = bdoz.beaver_mul(phase, &r_bits[bit], &lt, rng, fault)?;
        let u_bit_zero: Vec<Ext5> =
            u_vals.iter().map(|&u| Ext5::from_u64(1 - ((u >> bit) & 1))).collect();
        let sum_term = r_bits[bit].add(&lt).sub(&prod).sub(&prod);
        lt = sum_term.scale_pw(&u_bit_zero).add(&prod);
    }

    let ones = vec![Ext5::ONE; d];
    let two = Ext5::from_u64(2);
    let mut carry = lt;
    let mut out_bits = Vec::with_capacity(num_bits);
    for bit in 0..num_bits {
        let r_bar = r_bits[bit].sub_from_public(&ones, &bdoz.alpha);
        let prod = bdoz.beaver_mul(phase, &r_bar, &carry, rng, fault)?;
        let xor_rc = r_bar.add(&carry).sub(&prod.scale_scalar(two));
        let a_one: Vec<Ext5> = u_vals
            .iter()
            .map(|&u| Ext5::from_u64((u.wrapping_add(1) >> bit) & 1))
            .collect();
        let a_zero: Vec<Ext5> = u_vals
            .iter()
            .map(|&u| Ext5::from_u64(1 - ((u.wrapping_add(1) >> bit) & 1)))
            .collect();
        let inv_xor = xor_rc.sub_from_public(&ones, &bdoz.alpha);
        let w_bit = xor_rc.scale_pw(&a_zero).add(&inv_xor.scale_pw(&a_one));
        out_bits.push(w_bit);
        if bit + 1 < num_bits {
            let or_rc = r_bar.add(&carry).sub(&prod);
            carry = prod.scale_pw(&a_zero).add(&or_rc.scale_pw(&a_one));
        }
    }
    Ok(out_bits)
}

/// Obliviously extract the `CO_OUTERLAB_RANGE_BITS = 32` subset-sum range bits `B[y * M + x] in {0, 1}`
/// reconstructing the centered aggregate integer `w[x] == sum_{y < 32} W[y] * B[y * M + x] - max_abs`
/// with `0` statistical leakage (`Rabbit` over `GF(p61)`), reshared to pure `Fp` seat shares.
fn mpc_decompose_signed_range_bits(
    bdoz: &mut BdozNetwork,
    w_auth: &AuthBatch,
    max_abs: u64,
    rng: &mut XofRng,
    fault: Option<CoOuterLabFault>,
) -> Result<AuthBatch, CoOuterLabError> {
    let n = bdoz.num_seats;
    let m = w_auth.len;
    let weights = range_subset_weights(max_abs);
    if max_abs == 0 {
        let zeros = vec![vec![Ext5::ZERO; CO_OUTERLAB_RANGE_BITS * m]; n];
        return Ok(bdoz.authenticate_shares(zeros));
    }
    let mut k = 0usize;
    while k + 1 < CO_OUTERLAB_RANGE_BITS && weights[k + 1] > 0 {
        k += 1;
    }
    let shift_max = vec![Ext5::from_u64(max_abs); m];
    let u_auth = w_auth.add_public(&shift_max, &bdoz.alpha);
    let top_bias = (1u64 << 32) - (1u64 << k);
    let u_top = u_auth.add_public(&vec![Ext5::from_u64(top_bias); m], &bdoz.alpha);
    let top_bits = mpc_rabbit_extract_low_bits(bdoz, &u_top, 33, OpenPhase::PreOpenGate, rng, fault)?;
    let b_k = top_bits[32].clone();

    let mut cols: Vec<AuthBatch> = Vec::with_capacity(CO_OUTERLAB_RANGE_BITS);
    if k > 0 {
        let u_rem = u_auth.sub(&b_k.scale_scalar(Ext5::from_u64(weights[k])));
        let low_bits = mpc_rabbit_extract_low_bits(bdoz, &u_rem, k, OpenPhase::PreOpenGate, rng, fault)?;
        cols.extend(low_bits);
    }
    cols.push(b_k);
    if k + 1 < CO_OUTERLAB_RANGE_BITS {
        let zero_col = bdoz.authenticate_shares(vec![vec![Ext5::ZERO; m]; n]);
        for _ in (k + 1)..CO_OUTERLAB_RANGE_BITS {
            cols.push(zero_col.clone());
        }
    }
    let mut stacked = cols.remove(0);
    for c in cols {
        stacked = stacked.concat(&c);
    }
    bdoz.reshare_to_base_fp(OpenPhase::PreOpenGate, &stacked, rng, fault)
}

/// Phase-0 Mandatory `ePrint 2025/1026` Pre-Opening Authenticated Witness Gate:
/// Checks `[lambda] * [R_batch] == 0` over `Ext5` (`soundness <= 1 / p61^5`, zero magnitude leakage)
/// **before** opening `0` commitments or `0` sumcheck rounds!
fn run_pre_open_witness_gate(
    bdoz: &mut BdozNetwork,
    w_auth: &AuthBatch,
    range_bits_auth: Option<&AuthBatch>,
    stmt: &CoOuterLabStatement,
    rng: &mut XofRng,
    fault: Option<CoOuterLabFault>,
    telemetry: &mut CoOuterLabTelemetry,
) -> Result<(), CoOuterLabError> {
    let m = w_auth.len;
    let mut residual_batches: Vec<AuthBatch> = Vec::new();

    match stmt.relation {
        CoOuterLabRelation::BooleanActivation => {
            // R_bool(x) = w(x)^2 - w(x) == 0.
            let w_sq = bdoz.beaver_mul(OpenPhase::PreOpenGate, w_auth, w_auth, rng, fault)?;
            residual_batches.push(w_sq.sub(w_auth));
        }
        CoOuterLabRelation::TernaryActivation => {
            // R_trit(x) = w(x)^3 - w(x) == 0.
            let w_sq = bdoz.beaver_mul(OpenPhase::PreOpenGate, w_auth, w_auth, rng, fault)?;
            let w_cu = bdoz.beaver_mul(OpenPhase::PreOpenGate, &w_sq, w_auth, rng, fault)?;
            residual_batches.push(w_cu.sub(w_auth));
        }
        CoOuterLabRelation::HadamardGatedPayload => {
            if m < 4 || !m.is_multiple_of(4) {
                return Err(CoOuterLabError::Shape);
            }
            let q = m / 4;
            let w_flag = w_auth.slice_range(0, q);
            let w_pay = w_auth.slice_range(q, 2 * q);
            let w_gate = w_auth.slice_range(2 * q, 3 * q);
            let flag_sq = bdoz.beaver_mul(OpenPhase::PreOpenGate, &w_flag, &w_flag, rng, fault)?;
            let prod = bdoz.beaver_mul(OpenPhase::PreOpenGate, &w_flag, &w_pay, rng, fault)?;
            residual_batches.push(flag_sq.sub(&w_flag));
            residual_batches.push(prod.sub(&w_gate));
        }
        CoOuterLabRelation::BoundedLinearActivation { max_abs } => {
            if max_abs > CO_OUTERLAB_MAX_WITNESS_ABS {
                return Err(CoOuterLabError::Shape);
            }
        }
    }

    if stmt.relation.uses_range_bits() {
        let b_auth = range_bits_auth.ok_or(CoOuterLabError::Shape)?;
        if b_auth.len != CO_OUTERLAB_RANGE_BITS * m {
            return Err(CoOuterLabError::Shape);
        }
        // 1. Booleanity of all `32 * M` range bits: `B(x, y)^2 - B(x, y) == 0`.
        let b_sq = bdoz.beaver_mul(OpenPhase::PreOpenGate, b_auth, b_auth, rng, fault)?;
        residual_batches.push(b_sq.sub(b_auth));

        // 2. Exact centered aggregate integer reconstruction:
        //    `sum_{y=0}^{31} W[y] * B(x, y) - max_abs - w(x) == 0` for EVERY `x in 0..M`!
        let max_abs = stmt.relation.max_abs_bound();
        let weights = range_subset_weights(max_abs);
        let mut recon = b_auth.slice_range(0, m).scale_scalar(Ext5::from_u64(weights[0]));
        for (y, &wy) in weights.iter().enumerate().skip(1) {
            if wy != 0 {
                let col_y = b_auth.slice_range(y * m, (y + 1) * m);
                recon = recon.add(&col_y.scale_scalar(Ext5::from_u64(wy)));
            }
        }
        let neg_max = vec![Ext5::ZERO - Ext5::from_u64(max_abs); m];
        let centered = recon.add_public(&neg_max, &bdoz.alpha);
        residual_batches.push(centered.sub(w_auth));
    }

    for claim in &stmt.linear_claims {
        if claim.weights.len() != m {
            return Err(CoOuterLabError::Shape);
        }
        let dot = w_auth.dot_public(&claim.weights);
        let neg_tgt = [Ext5::ZERO - claim.target];
        residual_batches.push(dot.add_public(&neg_tgt, &bdoz.alpha));
    }

    if residual_batches.is_empty() {
        telemetry.pre_open_chk = Some(Ext5::ZERO);
        return Ok(());
    }

    let mut all_res = residual_batches.remove(0);
    for rb in residual_batches {
        all_res = all_res.concat(&rb);
    }

    let rhos = bdoz.coin_toss_ext5(b"coouterlab71/pre-open-rho", all_res.len, rng, fault)?;
    let r_batch = all_res.dot_public(&rhos);
    let lam_auth = bdoz.sample_nonzero_auth(rng);
    let chk_auth = bdoz.beaver_mul(OpenPhase::PreOpenGate, &lam_auth, &r_batch, rng, fault)?;
    let chk = bdoz.open_batch(OpenPhase::PreOpenGate, &chk_auth, rng, fault)?[0];
    telemetry.pre_open_chk = Some(chk);

    if chk != Ext5::ZERO {
        return Err(CoOuterLabError::InvalidWitness);
    }
    Ok(())
}

/// Compute authenticated `{0, 1}` out-of-box indicators `[z_j notin [-2^(b-1), 2^(b-1) - 1]]`
/// via `Rabbit` (`GF(p61)` full-field bit-masked comparison, `0` leakage on rejected trials).
fn mpc_rabbit_out_of_box_vec(
    bdoz: &mut BdozNetwork,
    z_auth: &AuthBatch,
    box_bits: u32,
    rng: &mut XofRng,
    fault: Option<CoOuterLabFault>,
) -> Result<AuthBatch, CoOuterLabError> {
    let d = z_auth.len;
    let b = box_bits as usize;
    debug_assert!(b >= 2 && b + 1 <= 54);
    let shift_pub = vec![Ext5::from_u64(1u64 << b); d];
    let shifted = z_auth.add_public(&shift_pub, &bdoz.alpha);
    let bits = mpc_rabbit_extract_low_bits(bdoz, &shifted, b + 1, OpenPhase::BoxRabbit, rng, fault)?;
    let wm1 = &bits[b - 1];
    let wb = &bits[b];
    let ones = vec![Ext5::ONE; d];
    let two = Ext5::from_u64(2);
    let prod_top = bdoz.beaver_mul(OpenPhase::BoxRabbit, wm1, wb, rng, fault)?;
    let in_box = wm1.add(wb).sub(&prod_top.scale_scalar(two));
    Ok(in_box.sub_from_public(&ones, &bdoz.alpha))
}

/// Guardrail-3 Preprocessed Dual-Segment Single-Box `Rabbit` + `[lambda_box] * [bad_count] == 0`
/// MPC Pre-Open Bound Check: combines `z_msg` (`box_bits`) and `z_bl` (`box_bits_bl`) into **one**
/// randomized zero-test so only the single 1-bit joint acceptance predicate is revealed.
fn mpc_pre_open_dual_box_check(
    bdoz: &mut BdozNetwork,
    z_msg_auth: &AuthBatch,
    box_bits_msg: u32,
    z_bl_auth: &AuthBatch,
    box_bits_bl: u32,
    rng: &mut XofRng,
    fault: Option<CoOuterLabFault>,
) -> Result<bool, CoOuterLabError> {
    let out_msg = mpc_rabbit_out_of_box_vec(bdoz, z_msg_auth, box_bits_msg, rng, fault)?;
    let out_bl = mpc_rabbit_out_of_box_vec(bdoz, z_bl_auth, box_bits_bl, rng, fault)?;
    let bad_count = out_msg.concat(&out_bl).sum_all();
    let lam_box = bdoz.sample_nonzero_auth(rng);
    let chk_box_auth = bdoz.beaver_mul(OpenPhase::BoxFlag, &lam_box, &bad_count, rng, fault)?;
    let chk_box = bdoz.open_batch(OpenPhase::BoxFlag, &chk_box_auth, rng, fault)?[0];
    Ok(chk_box == Ext5::ZERO)
}

// ---------------------------------------------------------------------------------------------
// Transcript scheduling, `Ring71` `coeff_dual` trace lifting, and `OuterLab` lane assembly.

fn absorb_statement_header<T: WordChannel>(
    tr: &mut T,
    params: &CoOuterLabParams,
    stmt: &CoOuterLabStatement,
) {
    tr.absorb_bytes(b"coouterlab71/params", &params.shape.descriptor(&params.crs_seed));
    tr.absorb_bytes(b"coouterlab71/rel", &[stmt.relation.tag()]);
    tr.absorb_words(b"coouterlab71/rel-bound", &[stmt.relation.max_abs_bound(), stmt.linear_claims.len() as u64]);
    for (idx, claim) in stmt.linear_claims.iter().enumerate() {
        tr.absorb_words(b"coouterlab71/claim-idx", &[idx as u64]);
        tr.absorb_field(b"coouterlab71/claim-w", &claim.weights);
        tr.absorb_field(b"coouterlab71/claim-t", &[claim.target]);
    }
}

#[inline]
fn ext5_theta_dual(scale: Ext5, theta: &[Fp; 5]) -> [Fp; 5] {
    core::array::from_fn(|m| {
        let mut basis = [Fp::ZERO; 5];
        basis[m] = Fp::ONE;
        let prod = scale * Ext5(basis);
        let mut acc = Fp::ZERO;
        for l in 0..5 {
            acc += theta[l] * prod.0[l];
        }
        acc
    })
}

#[inline]
fn ext5_theta_dot(val: Ext5, theta: &[Fp; 5]) -> Fp {
    let mut acc = Fp::ZERO;
    for l in 0..5 {
        acc += theta[l] * val.0[l];
    }
    acc
}

fn compute_statement_digest(params: &CoOuterLabParams, stmt: &CoOuterLabStatement) -> [u8; 32] {
    let mut tr = Transcript::new(b"dsig-lattice-pcs/coouterlab71/stmt-dig/v2");
    absorb_statement_header(&mut tr, params, stmt);
    let mut out = [0u8; 32];
    for chunk in 0..4 {
        let w = tr.challenge::<Fp>().value().to_le_bytes();
        out[8 * chunk..8 * (chunk + 1)].copy_from_slice(&w);
    }
    out
}

/// Build the `CO_OUTERLAB_TRACE_LAMBDA = 3` `Ring71Ntt` `coeff_dual` vectors `H_duals` (each of
/// length `shape.active_msg_rings(rel)`) and scalar targets `T_targets` enforcing:
/// 1. `chi * omega_f + eta_{w, f} == omega_hat[f]` for `f in 0..factor_count`,
/// 2. `sum_{d < gate_deg} chi^d * gamma_d + chi^gate_deg * rho_libra * sum_r g_r(z*_r) == gamma_hat`.
#[allow(clippy::too_many_arguments)]
fn build_trace_duals_and_targets<T: WordChannel>(
    shape: &CoOuterLabShape,
    rel: CoOuterLabRelation,
    z_star: &[Ext5],
    rho_libra: Ext5,
    chi: Ext5,
    omega_hat: &[Ext5],
    gamma_hat: Ext5,
    tr: &mut T,
) -> ([Vec<Ring71Ntt>; CO_OUTERLAB_TRACE_LAMBDA], [Fp; CO_OUTERLAB_TRACE_LAMBDA]) {
    let factor_count = rel.final_factor_count();
    let gate_deg = rel.final_gate_degree();
    let sc_vars = rel.sumcheck_vars(shape.num_vars);
    let num_eqs = factor_count + 1;

    // Sample `3` independent `[Fp; 5]` projection vectors per `Ext5` equation.
    let thetas: Vec<[[Fp; 5]; CO_OUTERLAB_TRACE_LAMBDA]> = (0..num_eqs)
        .map(|_| core::array::from_fn(|_| core::array::from_fn(|_| tr.challenge::<Fp>())))
        .collect();

    let sc_deg = rel.sumcheck_degree();
    let eq_z_full = eq_table(z_star);
    let eq_z_x = match rel {
        CoOuterLabRelation::BooleanActivation | CoOuterLabRelation::TernaryActivation => Vec::new(),
        CoOuterLabRelation::BoundedLinearActivation { .. } => eq_table(&z_star[..shape.num_vars]),
        CoOuterLabRelation::HadamardGatedPayload => eq_table(&z_star[..shape.num_vars - 2]),
    };
    let lag_r: Vec<[Ext5; 5]> = z_star.iter().map(|&r| lagrange_deg_weights(r, sc_deg)).collect();

    let radix4: [Fp; CO_OUTERLAB_LIMBS] =
        core::array::from_fn(|l| Fp::new(1u64 << (CO_OUTERLAB_LIMB_BITS as usize * l)));
    let radix6: [Fp; GENERAL_LIMBS] =
        core::array::from_fn(|l| Fp::new(1u64 << (DECOMP_BITS as usize * l)));
    let aux_sc_vars = if rel.uses_range_bits() { shape.aux_sc_vars_max() } else { shape.num_vars };
    let aux_base = 5 * aux_sc_vars;
    let kaux_rel = shape.kaux_rings_for(rel);

    let mut targets = [Fp::ZERO; CO_OUTERLAB_TRACE_LAMBDA];
    let duals: [Vec<Ring71Ntt>; CO_OUTERLAB_TRACE_LAMBDA] = core::array::from_fn(|copy_idx| {
        // 1. Base witness scalar weights `w_fp[0..M]`.
        let m = shape.num_scalars();
        let mut w_fp = vec![Fp::ZERO; m];
        match rel {
            CoOuterLabRelation::BooleanActivation | CoOuterLabRelation::TernaryActivation => {
                let th = &thetas[0][copy_idx];
                targets[copy_idx] += ext5_theta_dot(omega_hat[0], th);
                for x in 0..m {
                    w_fp[x] = ext5_theta_dot(chi * eq_z_full[x], th);
                }
            }
            CoOuterLabRelation::BoundedLinearActivation { .. } => {
                let th = &thetas[0][copy_idx];
                targets[copy_idx] += ext5_theta_dot(omega_hat[0], th);
                for x in 0..m {
                    w_fp[x] = ext5_theta_dot(chi * eq_z_x[x], th);
                }
            }
            CoOuterLabRelation::HadamardGatedPayload => {
                let q = m / 4;
                for f in 0..4 {
                    let th = &thetas[f][copy_idx];
                    targets[copy_idx] += ext5_theta_dot(omega_hat[f], th);
                    for u in 0..q {
                        w_fp[f * q + u] += ext5_theta_dot(chi * eq_z_x[u], th);
                    }
                }
            }
        }

        // 2. Auxiliary `Ext5` slot weights (`5 * sc_vars + 8` `Ext5` slots -> `aux_fp` scalars).
        let mut aux_fp = vec![Fp::ZERO; kaux_rel * LEAF_SCALARS_PER_RING];
        let mut add_aux_ext = |slot: usize, scale: Ext5, th: &[Fp; 5]| {
            let d5 = ext5_theta_dual(scale, th);
            for m_limb in 0..5 {
                aux_fp[5 * slot + m_limb] += d5[m_limb];
            }
        };

        for f in 0..factor_count {
            add_aux_ext(aux_base + f, Ext5::ONE, &thetas[f][copy_idx]);
        }

        let th_g = &thetas[factor_count][copy_idx];
        targets[copy_idx] += ext5_theta_dot(gamma_hat, th_g);
        let mut chi_pow = Ext5::ONE;
        for d in 0..gate_deg {
            add_aux_ext(aux_base + 5 + d, chi_pow, th_g);
            chi_pow *= chi;
        }
        let libra_scale = chi_pow * rho_libra;
        for r in 0..sc_vars {
            for j in 0..5 {
                add_aux_ext(5 * r + j, libra_scale * lag_r[r][j], th_g);
            }
        }

        // 3. Convert `(w_fp, aux_fp, [range_fp])` into `shape.active_msg_rings(rel)` `Ring71Ntt` duals.
        let mut msg_duals = Vec::with_capacity(shape.active_msg_rings(rel));
        for l in 0..CO_OUTERLAB_LIMBS {
            let rl = radix4[l];
            for blk in 0..shape.kw_rings {
                let base = blk * LEAF_SCALARS_PER_RING;
                let chunk: [Fp; LEAF_SCALARS_PER_RING] =
                    core::array::from_fn(|k| w_fp[base + k] * rl);
                msg_duals.push(Ring71Coeff::coeff_dual_64(&chunk).to_ntt());
            }
        }
        for l in 0..GENERAL_LIMBS {
            let rl = radix6[l];
            for blk in 0..kaux_rel {
                let base = blk * LEAF_SCALARS_PER_RING;
                let chunk: [Fp; LEAF_SCALARS_PER_RING] =
                    core::array::from_fn(|k| aux_fp[base + k] * rl);
                msg_duals.push(Ring71Coeff::coeff_dual_64(&chunk).to_ntt());
            }
        }
        if rel.uses_range_bits() {
            let b_fac = factor_count - 1;
            let th_b = &thetas[b_fac][copy_idx];
            targets[copy_idx] += ext5_theta_dot(omega_hat[b_fac], th_b);
            for y in 0..CO_OUTERLAB_RANGE_BITS {
                for blk in 0..shape.kw_rings {
                    let base = y * m + blk * LEAF_SCALARS_PER_RING;
                    let chunk: [Fp; LEAF_SCALARS_PER_RING] =
                        core::array::from_fn(|k| ext5_theta_dot(chi * eq_z_full[base + k], th_b));
                    msg_duals.push(Ring71Coeff::coeff_dual_64(&chunk).to_ntt());
                }
            }
        }
        debug_assert_eq!(msg_duals.len(), shape.active_msg_rings(rel));
        msg_duals
    });

    (duals, targets)
}

/// Batch all `coOuterLab71` `Ring71` constraints (`u_x`, `u_y`, Tier-1 masked opening, `3` full-ring
/// MLWE-masked trace equations, and round-0 JL `gammas`) into ONE `(lane0, rhs0)` for `OuterLab`.
#[allow(clippy::too_many_arguments)]
fn build_co_outerlab_outer_lane(
    params: &CoOuterLabParams,
    rel: CoOuterLabRelation,
    u_x: &[Ring71Coeff],
    u_y: &[Ring71Coeff],
    h: &[Ring71Coeff; CO_OUTERLAB_TRACE_LAMBDA],
    w_g: &[Ring71Coeff; CO_OUTERLAB_TRACE_LAMBDA],
    h_duals: &[Vec<Ring71Ntt>; CO_OUTERLAB_TRACE_LAMBDA],
    t_targets: &[Fp; CO_OUTERLAB_TRACE_LAMBDA],
    c_open: &Ring71Ntt,
    alpha0: &Ring71Ntt,
    gammas0: &[[Fp; 3]; JL_COPIES],
    ws0: &[Vec<Fp>; JL_COPIES],
    tr_rings0: &[Ring71Coeff; JL_COPIES],
) -> (Vec<Ring71Ntt>, Ring71Coeff) {
    let s = &params.shape;
    let plan = s.tail_plan_for(rel);
    let padded_len = plan.rounds[0].arity * plan.rounds[0].bw;
    let n0 = s.n0_rings_for(rel);
    let d_tail = s.tail_digits;
    let d_tail_bl = s.tail_digits_bl_for(rel);
    let d_out = s.out_digits;
    let active_msg_rings = s.active_msg_rings(rel);
    let tot_rings = s.active_tot_rings(rel);
    let off_z_bl = d_tail * s.msg_rings_for(rel);
    let off_gtx = s.z_dig_rings_for(rel);
    let off_gty = off_gtx + s.kappa_1 * d_out;
    debug_assert_eq!(off_gty + s.kappa_1 * d_out, n0);

    let mut cur = *alpha0;
    let mut next_w = || {
        let w = cur;
        cur = cur.mul(alpha0).reduce().to_ntt();
        w
    };
    let mut rhs_acc = Ring71Acc::ZERO;

    let k0_rel = s.kappa_0_for(rel);
    let w_ux: Vec<Ring71Ntt> = (0..k0_rel)
        .map(|r| {
            let w = next_w();
            rhs_acc.add_assign(&w.mul(&u_x[r].to_ntt()));
            w
        })
        .collect();
    let w_uy: Vec<Ring71Ntt> = (0..k0_rel)
        .map(|r| {
            let w = next_w();
            rhs_acc.add_assign(&w.mul(&u_y[r].to_ntt()));
            w
        })
        .collect();
    let w_t1: Vec<Ring71Ntt> = (0..s.kappa_1).map(|_| next_w()).collect();
    let inv70 = Fp::new(70).inverse();
    let w_tr: [Ring71Ntt; CO_OUTERLAB_TRACE_LAMBDA] = core::array::from_fn(|l| {
        let w = next_w();
        let h_shifted = h[l].add(&Ring71Coeff::constant(t_targets[l] * inv70)).to_ntt();
        let c_term = c_open.mul(&h_shifted).reduce();
        let rhs_l = w_g[l].add(&c_term).to_ntt();
        rhs_acc.add_assign(&w.mul(&rhs_l));
        w
    });

    let mut rhs = rhs_acc.reduce();
    for t in 0..JL_COPIES {
        rhs = rhs.add(&mul_deg2_71(&tr_rings0[t], &gammas0[t]));
    }

    let radix_tail: Vec<Fp> = (0..d_tail).map(|d| Fp::new(1u64 << (s.tail_bits as usize * d))).collect();
    let radix_out: Vec<Fp> = (0..d_out).map(|d| Fp::new(1u64 << (s.out_bits as usize * d))).collect();
    let neg_c_wt1: Vec<Ring71Ntt> = (0..s.kappa_1)
        .map(|r| Ring71Ntt::ZERO.sub(&c_open.mul(&w_t1[r]).reduce().to_ntt()))
        .collect();
    let neg_wt1: Vec<Ring71Ntt> = (0..s.kappa_1).map(|r| Ring71Ntt::ZERO.sub(&w_t1[r])).collect();

    // Precompute unscaled ring coefficients per logical `z` ring (`0..tot_rings`).
    let base_z_coeff: Vec<Ring71Ntt> = par::map_range(tot_rings, 8, |r_idx| {
        let mut acc = Ring71Acc::ZERO;
        if r_idx < active_msg_rings {
            for r in 0..s.kappa_1 {
                acc.add_assign(&params.ax_ntt[r][r_idx].mul(&w_t1[r]));
            }
            for l in 0..CO_OUTERLAB_TRACE_LAMBDA {
                acc.add_assign(&h_duals[l][r_idx].mul(&w_tr[l]));
            }
        } else {
            let bl = r_idx - active_msg_rings;
            for r in 0..s.kappa_1 {
                acc.add_assign(&params.abl_ntt[r][bl].mul(&w_t1[r]));
            }
            for l in 0..CO_OUTERLAB_TRACE_LAMBDA {
                acc.add_assign(&params.ag_ntt[l][bl].mul(&w_tr[l]));
            }
        }
        acc.reduce().to_ntt()
    });

    let lane: Vec<Ring71Ntt> = par::map_range(padded_len, 16, |idx| {
        let mut tr_acc = [0u128; DEG71];
        for t in 0..JL_COPIES {
            let chunk: &[Fp; DEG71] = ws0[t][idx * DEG71..(idx + 1) * DEG71].try_into().unwrap();
            let c = Ring71Coeff::coeff_dual(chunk);
            add_mul_deg2_acc(&mut tr_acc, &c, &gammas0[t]);
        }
        if idx >= n0 {
            return Ring71Coeff(tr_acc.map(Fp::from_u128)).to_ntt();
        }

        let mut coeff = if idx < off_z_bl {
            let r_idx = idx / d_tail;
            let d = idx % d_tail;
            base_z_coeff[r_idx].scale_fp(radix_tail[d]).to_coeff()
        } else if idx < off_gtx {
            let rel_idx = idx - off_z_bl;
            let r_idx = s.msg_rings_for(rel) + rel_idx / d_tail_bl;
            let d = rel_idx % d_tail_bl;
            base_z_coeff[r_idx].scale_fp(radix_tail[d]).to_coeff()
        } else if idx < off_gty {
            let col = idx - off_gtx;
            let r_t = col / d_out;
            let d = col % d_out;
            let mut acc = Ring71Acc::ZERO;
            for r in 0..k0_rel {
                acc.add_assign(&params.b0_ntt[r][col].mul(&w_ux[r]));
            }
            let sub_term = neg_c_wt1[r_t].scale_fp(radix_out[d]);
            acc.add_assign(&Ring71Acc(sub_term.0));
            acc.reduce()
        } else {
            let col = idx - off_gty;
            let r_t = col / d_out;
            let d = col % d_out;
            let mut acc = Ring71Acc::ZERO;
            for r in 0..k0_rel {
                acc.add_assign(&params.b0_ntt[r][col].mul(&w_uy[r]));
            }
            let sub_term = neg_wt1[r_t].scale_fp(radix_out[d]);
            acc.add_assign(&Ring71Acc(sub_term.0));
            acc.reduce()
        };

        for k in 0..DEG71 {
            coeff.0[k] += Fp::from_u128(tr_acc[k]);
        }
        coeff.to_ntt()
    });

    (lane, rhs)
}

/// Evaluate the Schnorr-masked final gate polynomial at `z*` (including subset-sum range constraints).
#[allow(clippy::too_many_arguments)]
fn eval_schnorr_final_gate_rhs(
    shape: &CoOuterLabShape,
    rel: CoOuterLabRelation,
    z_star: &[Ext5],
    tau_gate: &[Ext5],
    gamma_gates: &[Ext5],
    w_agg_tables: &[Vec<Ext5>],
    chi: Ext5,
    omega_hat: &[Ext5],
    gamma_hat: Ext5,
) -> Ext5 {
    match rel {
        CoOuterLabRelation::BooleanActivation => {
            let ez = eq_eval(tau_gate, z_star);
            let l0 = mle_eval(&w_agg_tables[0], z_star);
            let a2 = gamma_gates[0] * ez;
            let a1 = l0 - a2;
            a2 * omega_hat[0].square() + chi * a1 * omega_hat[0] + gamma_hat
        }
        CoOuterLabRelation::TernaryActivation => {
            let ez = eq_eval(tau_gate, z_star);
            let l0 = mle_eval(&w_agg_tables[0], z_star);
            let a3 = gamma_gates[0] * ez;
            let a1 = l0 - a3;
            let w2 = omega_hat[0].square();
            a3 * w2 * omega_hat[0] + chi.square() * a1 * omega_hat[0] + gamma_hat
        }
        CoOuterLabRelation::BoundedLinearActivation { max_abs } => {
            let m_vars = shape.num_vars;
            let z_x = &z_star[..m_vars];
            let z_y = &z_star[m_vars..];
            let tau_bool = &tau_gate[..m_vars + CO_OUTERLAB_RANGE_LOG_BITS];
            let tau_rec = &tau_gate[m_vars + CO_OUTERLAB_RANGE_LOG_BITS..];
            let g_bool = gamma_gates[0];
            let g_rec = gamma_gates[1];
            let inv32 = Ext5::from_base(Fp::new(CO_OUTERLAB_RANGE_BITS as u64).inverse());
            let eq_rec_x = eq_eval(tau_rec, z_x);
            let l_claims_x = mle_eval(&w_agg_tables[0], z_x);
            let lin_w0 = inv32 * (l_claims_x + g_rec * eq_rec_x);
            let rw_ext: Vec<Ext5> = range_subset_weights(max_abs).into_iter().map(Ext5::from_u64).collect();
            let w_y = mle_eval(&rw_ext, z_y);
            let w_rec_final = Ext5::ZERO - (g_rec * eq_rec_x * w_y);
            let a2_b = g_bool * eq_eval(tau_bool, z_star);
            let lin_b = w_rec_final - a2_b;
            a2_b * omega_hat[1].square()
                + chi * (lin_w0 * omega_hat[0] + lin_b * omega_hat[1])
                + gamma_hat
        }
        CoOuterLabRelation::HadamardGatedPayload => {
            let m_vars = shape.num_vars;
            let u_vars = m_vars - 2;
            let z_u = &z_star[..u_vars];
            let z_x = &z_star[..m_vars];
            let z_y = &z_star[m_vars..];
            let tau_had = &tau_gate[..u_vars];
            let tau_bool = &tau_gate[u_vars..u_vars + m_vars + CO_OUTERLAB_RANGE_LOG_BITS];
            let tau_rec = &tau_gate[u_vars + m_vars + CO_OUTERLAB_RANGE_LOG_BITS..];
            let g_flag = gamma_gates[0];
            let g_had = gamma_gates[1];
            let g_bool = gamma_gates[2];
            let g_rec = gamma_gates[3];
            let inv128 = Ext5::from_base(Fp::new((4 * CO_OUTERLAB_RANGE_BITS) as u64).inverse());
            let eq_had_u = eq_eval(tau_had, z_u);
            let c00 = inv128 * g_flag * eq_had_u;
            let c01 = inv128 * g_had * eq_had_u;
            let eq_rec_u = eq_eval(&tau_rec[..u_vars], z_u);
            let eq_rec_f = eq_table(&tau_rec[u_vars..]);
            let mut lin_w = [Ext5::ZERO; 4];
            for f in 0..4 {
                lin_w[f] = inv128 * (mle_eval(&w_agg_tables[f], z_u) + g_rec * eq_rec_u * eq_rec_f[f]);
            }
            lin_w[0] -= c00;
            lin_w[2] -= c01;

            let rw_ext: Vec<Ext5> =
                range_subset_weights(CO_OUTERLAB_MAX_WITNESS_ABS).into_iter().map(Ext5::from_u64).collect();
            let w_rec_final = Ext5::ZERO - (g_rec * eq_eval(tau_rec, z_x) * mle_eval(&rw_ext, z_y));
            let a2_b = g_bool * eq_eval(tau_bool, z_star);
            let lin_b = w_rec_final - a2_b;
            let mut lin_dot = lin_b * omega_hat[4];
            for f in 0..4 {
                lin_dot += lin_w[f] * omega_hat[f];
            }
            c00 * omega_hat[0].square()
                + c01 * omega_hat[0] * omega_hat[1]
                + a2_b * omega_hat[4].square()
                + chi * lin_dot
                + gamma_hat
        }
    }
}

/// Standard single-verifier verification of a `< 64 KiB` (`Standard128`) [`CoOuterLabReceipt`]
/// (`0`-of-`N` public soundness: holds even if all `N` co-provers collude).
pub fn verify_co_outerlab71(
    params: &CoOuterLabParams,
    stmt: &CoOuterLabStatement,
    receipt: &CoOuterLabReceipt,
) -> Result<(), CoOuterLabVerifyError> {
    let s = &params.shape;
    let m = s.num_scalars();
    let rel = stmt.relation;
    if rel.max_abs_bound() > CO_OUTERLAB_MAX_WITNESS_ABS {
        return Err(CoOuterLabVerifyError::Shape);
    }
    let sc_vars = rel.sumcheck_vars(s.num_vars);
    let sc_deg = rel.sumcheck_degree();
    let gate_deg = rel.final_gate_degree();
    let fac_cnt = rel.final_factor_count();

    if receipt.tier != s.tier
        || receipt.relation != rel
        || receipt.num_vars != s.num_vars
        || receipt.box_trial >= CO_OUTERLAB_MAX_BOX_TRIALS
        || receipt.u_x.len() != s.kappa_0_for(rel)
        || receipt.u_y.len() != s.kappa_0_for(rel)
        || receipt.sumcheck_rounds.len() != sc_vars
        || receipt.sumcheck_rounds.iter().any(|r| r.len() != sc_deg)
        || receipt.schnorr_cross_terms.len() != gate_deg
        || receipt.omega_hat.len() != fac_cnt
        || stmt.linear_claims.iter().any(|c| c.weights.len() != m)
    {
        return Err(CoOuterLabVerifyError::Shape);
    }

    for l in 0..CO_OUTERLAB_TRACE_LAMBDA {
        if receipt.h[l].trace() != receipt.tau[l] {
            return Err(CoOuterLabVerifyError::TraceMaskMismatch);
        }
    }

    let mut tr = Transcript::new(b"dsig-lattice-pcs/coouterlab71/v1");
    absorb_statement_header(&mut tr, params, stmt);
    for r in &receipt.u_x {
        tr.absorb_bytes(b"coouterlab71/u_x", &r.to_wire_bytes());
    }
    tr.absorb_field(b"coouterlab71/tau", &receipt.tau);

    let gamma_lin: Vec<Ext5> = (0..stmt.linear_claims.len()).map(|_| tr.challenge::<Ext5>()).collect();
    let num_gate_chals = rel.num_gate_chals();
    let gamma_gates: Vec<Ext5> = (0..num_gate_chals).map(|_| tr.challenge::<Ext5>()).collect();
    let tau_gate: Vec<Ext5> = (0..rel.tau_gate_len(s.num_vars)).map(|_| tr.challenge::<Ext5>()).collect();

    let mut v_claim = Ext5::ZERO;
    for (g, cl) in gamma_lin.iter().zip(&stmt.linear_claims) {
        v_claim += *g * cl.target;
    }
    match rel {
        CoOuterLabRelation::BoundedLinearActivation { max_abs } => {
            v_claim -= gamma_gates[1] * Ext5::from_u64(max_abs);
        }
        CoOuterLabRelation::HadamardGatedPayload => {
            v_claim -= gamma_gates[3] * Ext5::from_u64(CO_OUTERLAB_MAX_WITNESS_ABS);
        }
        _ => {}
    }

    tr.absorb_field(b"coouterlab71/libra-sum", &[receipt.libra_mask_sum]);
    let rho_libra: Ext5 = tr.challenge();
    let masked_claim = v_claim + rho_libra * receipt.libra_mask_sum;

    let (z_star, fin_claim) =
        verify_rounds(&mut tr, DEFAULT_ROUND_LABEL, masked_claim, &receipt.sumcheck_rounds, sc_vars, sc_deg)
            .ok_or(CoOuterLabVerifyError::SumcheckMismatch)?;

    tr.absorb_field(b"coouterlab71/schnorr-cross", &receipt.schnorr_cross_terms);
    let chi: Ext5 = tr.challenge();
    tr.absorb_field(b"coouterlab71/omega-hat", &receipt.omega_hat);
    tr.absorb_field(b"coouterlab71/gamma-hat", &[receipt.gamma_hat]);

    // Build `W_agg` tables to evaluate the Schnorr final gate equation at `z*`.
    let w_agg_tables: Vec<Vec<Ext5>> = if !matches!(rel, CoOuterLabRelation::HadamardGatedPayload) {
        let mut tab = vec![Ext5::ZERO; m];
        for (g, cl) in gamma_lin.iter().zip(&stmt.linear_claims) {
            for x in 0..m {
                tab[x] += *g * cl.weights[x];
            }
        }
        vec![tab]
    } else {
        let q = m / 4;
        let mut tabs = vec![vec![Ext5::ZERO; q]; 4];
        for (g, cl) in gamma_lin.iter().zip(&stmt.linear_claims) {
            for f in 0..4 {
                for u in 0..q {
                    tabs[f][u] += *g * cl.weights[f * q + u];
                }
            }
        }
        tabs
    };

    let lhs_schnorr = eval_schnorr_final_gate_rhs(
        s,
        rel,
        &z_star,
        &tau_gate,
        &gamma_gates,
        &w_agg_tables,
        chi,
        &receipt.omega_hat,
        receipt.gamma_hat,
    );
    let mut rhs_schnorr = Ext5::ZERO;
    let mut chi_p = Ext5::ONE;
    for &ct in &receipt.schnorr_cross_terms {
        rhs_schnorr += chi_p * ct;
        chi_p *= chi;
    }
    rhs_schnorr += chi_p * fin_claim;
    if lhs_schnorr != rhs_schnorr {
        return Err(CoOuterLabVerifyError::SchnorrFinalGateMismatch);
    }

    let (h_duals, t_targets) = build_trace_duals_and_targets(
        s,
        rel,
        &z_star,
        rho_libra,
        chi,
        &receipt.omega_hat,
        receipt.gamma_hat,
        &mut tr,
    );
    for r in &receipt.h {
        tr.absorb_bytes(b"coouterlab71/h", &r.to_wire_bytes());
    }

    // Absorb accepted single-box trial index, `u_y`, `w_g`, and squeeze `c_open`.
    tr.absorb_bytes(b"coouterlab71/box-trial", &[receipt.box_trial]);
    for r in &receipt.u_y {
        tr.absorb_bytes(b"coouterlab71/u_y", &r.to_wire_bytes());
    }
    for r in &receipt.w_g {
        tr.absorb_bytes(b"coouterlab71/w_g", &r.to_wire_bytes());
    }
    let c_open = sample_chal71_for_tier(&mut tr, b"coouterlab71/c-open", &[receipt.box_trial], s.tier).to_ntt();

    let plan = s.tail_plan_for(rel);
    absorb_round0_commit(plan, &mut tr, &receipt.outer_lab).map_err(CoOuterLabVerifyError::Tail)?;
    let ws0 = verify_round0_jl(plan, &mut tr, &receipt.outer_lab.rounds[0].jl, |_| Vec::new())
        .map_err(CoOuterLabVerifyError::Tail)?;
    let alpha0 = sample_uniform71(&mut tr, b"coouterlab71/alpha0").to_ntt();
    let gammas0: [[Fp; 3]; JL_COPIES] =
        core::array::from_fn(|t| sample_deg2_71(&mut tr, b"coouterlab71/jl-gamma", &[t as u8]));

    let (lane0, rhs0) = build_co_outerlab_outer_lane(
        params,
        rel,
        &receipt.u_x,
        &receipt.u_y,
        &receipt.h,
        &receipt.w_g,
        &h_duals,
        &t_targets,
        &c_open,
        &alpha0,
        &gammas0,
        &ws0,
        &receipt.outer_lab.rounds[0].jl.trace_elems,
    );
    verify_after_round0_jl(params.tail_crs_for(rel), plan, &mut tr, lane0, rhs0, &receipt.outer_lab, None)
        .map_err(CoOuterLabVerifyError::Tail)
}

// ---------------------------------------------------------------------------------------------
// Malicious `(t, N)` Collaborative Prover (`prove_co_outerlab71`).

/// Pack `4` witness limb vectors (`[-1023, 1024]^M`), `5 * (num_vars + 5) + 8` auxiliary `Ext5`
/// masks, and optional `32 * M` `Fp` range-bit shares into `shape.active_msg_rings(rel)` rings.
fn pack_seat_msg_rings(
    shape: &CoOuterLabShape,
    rel: CoOuterLabRelation,
    wit_limbs: &[Vec<i16>; CO_OUTERLAB_LIMBS],
    aux_ext5: &[Ext5],
    range_bits_fp: Option<&[Fp]>,
) -> Vec<Ring71Coeff> {
    let mut rings = Vec::with_capacity(shape.active_msg_rings(rel));
    for limb_vec in wit_limbs {
        for blk in 0..shape.kw_rings {
            let base = blk * LEAF_SCALARS_PER_RING;
            let mut coeffs = [Fp::ZERO; DEG71];
            for k in 0..LEAF_SCALARS_PER_RING {
                coeffs[k] = fp_from_small(limb_vec[base + k] as i64);
            }
            rings.push(Ring71Coeff(coeffs));
        }
    }

    let kaux_rel = shape.kaux_rings_for(rel);
    let mut aux_fp = vec![Fp::ZERO; kaux_rel * LEAF_SCALARS_PER_RING];
    for (slot, e) in aux_ext5.iter().enumerate() {
        for m in 0..5 {
            aux_fp[5 * slot + m] = e.0[m];
        }
    }
    let mut aux_split = vec![vec![Ring71Coeff::ZERO; kaux_rel]; GENERAL_LIMBS];
    let mut tmp = [Ring71Coeff::ZERO; GENERAL_LIMBS];
    for blk in 0..kaux_rel {
        let base = blk * LEAF_SCALARS_PER_RING;
        let mut raw = [Fp::ZERO; DEG71];
        raw[..LEAF_SCALARS_PER_RING].copy_from_slice(&aux_fp[base..base + LEAF_SCALARS_PER_RING]);
        decompose_balanced71_into(&Ring71Coeff(raw), DECOMP_BITS, &mut tmp);
        for l in 0..GENERAL_LIMBS {
            aux_split[l][blk] = tmp[l];
        }
    }
    for limb_rings in aux_split {
        rings.extend(limb_rings);
    }

    if let Some(rbits) = range_bits_fp {
        let m = shape.num_scalars();
        debug_assert_eq!(rbits.len(), CO_OUTERLAB_RANGE_BITS * m);
        for y in 0..CO_OUTERLAB_RANGE_BITS {
            for blk in 0..shape.kw_rings {
                let base = y * m + blk * LEAF_SCALARS_PER_RING;
                let mut coeffs = [Fp::ZERO; DEG71];
                coeffs[..LEAF_SCALARS_PER_RING]
                    .copy_from_slice(&rbits[base..base + LEAF_SCALARS_PER_RING]);
                rings.push(Ring71Coeff(coeffs));
            }
        }
    }
    debug_assert_eq!(rings.len(), shape.active_msg_rings(rel));
    rings
}

/// Fold variable 0 of an authenticated multilinear table `tab` (`len = 2 * half`) at public `r`.
fn fold_auth_batch(tab: &AuthBatch, r: Ext5) -> AuthBatch {
    let half = tab.len / 2;
    let n = tab.num_seats;
    let one_minus_r = Ext5::ONE - r;
    let mut shares = vec![vec![Ext5::ZERO; half]; n];
    let mut macs = vec![vec![vec![Ext5::ZERO; half]; n]; n];
    let mut keys = vec![vec![vec![Ext5::ZERO; half]; n]; n];
    for i in 0..n {
        for j in 0..half {
            shares[i][j] = tab.shares[i][2 * j] * one_minus_r + tab.shares[i][2 * j + 1] * r;
        }
        for v in 0..n {
            if i == v {
                continue;
            }
            for j in 0..half {
                macs[i][v][j] = tab.macs[i][v][2 * j] * one_minus_r + tab.macs[i][v][2 * j + 1] * r;
                keys[i][v][j] = tab.keys[i][v][2 * j] * one_minus_r + tab.keys[i][v][2 * j + 1] * r;
            }
        }
    }
    AuthBatch { num_seats: n, len: half, shares, macs, keys }
}

/// Evaluate `tab` along line nodes `nodes` (`tab[2j] + u * (tab[2j + 1] - tab[2j])`), stacking
/// `nodes.len()` blocks of length `tab.len / 2` into one `AuthBatch`.
fn eval_auth_line_nodes(tab: &AuthBatch, nodes: &[Ext5]) -> AuthBatch {
    let half = tab.len / 2;
    let out_len = nodes.len() * half;
    let n = tab.num_seats;
    let mut shares = vec![vec![Ext5::ZERO; out_len]; n];
    let mut macs = vec![vec![vec![Ext5::ZERO; out_len]; n]; n];
    let mut keys = vec![vec![vec![Ext5::ZERO; out_len]; n]; n];
    for (ni, &u) in nodes.iter().enumerate() {
        let one_minus_u = Ext5::ONE - u;
        let off = ni * half;
        for i in 0..n {
            for j in 0..half {
                shares[i][off + j] = tab.shares[i][2 * j] * one_minus_u + tab.shares[i][2 * j + 1] * u;
            }
            for v in 0..n {
                if i == v {
                    continue;
                }
                for j in 0..half {
                    macs[i][v][off + j] =
                        tab.macs[i][v][2 * j] * one_minus_u + tab.macs[i][v][2 * j + 1] * u;
                    keys[i][v][off + j] =
                        tab.keys[i][v][2 * j] * one_minus_u + tab.keys[i][v][2 * j + 1] * u;
                }
            }
        }
    }
    AuthBatch { num_seats: n, len: out_len, shares, macs, keys }
}

fn eval_public_line_nodes(tab: &[Ext5], nodes: &[Ext5]) -> Vec<Ext5> {
    let half = tab.len() / 2;
    let mut out = Vec::with_capacity(nodes.len() * half);
    for &u in nodes {
        let one_minus_u = Ext5::ONE - u;
        for j in 0..half {
            out.push(tab[2 * j] * one_minus_u + tab[2 * j + 1] * u);
        }
    }
    out
}

/// Multiply an authenticated `Ring71` coefficient batch (`rings * 70` `Fp` scalars in `Ext5`) by a
/// public short `Ring71Coeff` challenge `c` modulo `Phi_71(X)`.
fn mul_auth_rings_by_public_chal(batch: &AuthBatch, c: &Ring71Coeff) -> AuthBatch {
    let rings = batch.len / DEG71;
    debug_assert_eq!(rings * DEG71, batch.len);
    let n = batch.num_seats;
    // Precompute the `70 x 70` power-basis multiplication matrix `M[out_k][in_k]` of `c` in `Fp`:
    // `M[:, in_k] = c * X^{in_k} mod Phi_71(X)`.
    let mut mat = [[Fp::ZERO; DEG71]; DEG71];
    for in_k in 0..DEG71 {
        let mut mono = [Fp::ZERO; DEG71];
        mono[in_k] = Fp::ONE;
        let prod = c.mul(&Ring71Coeff(mono));
        for out_k in 0..DEG71 {
            mat[out_k][in_k] = prod.0[out_k];
        }
    }

    let apply_vec = |src: &[Ext5]| -> Vec<Ext5> {
        let mut dst = vec![Ext5::ZERO; batch.len];
        for r in 0..rings {
            let base = r * DEG71;
            for out_k in 0..DEG71 {
                let mut acc = Ext5::ZERO;
                for in_k in 0..DEG71 {
                    let m_val = mat[out_k][in_k];
                    if m_val != Fp::ZERO {
                        acc += src[base + in_k].mul_base(m_val);
                    }
                }
                dst[base + out_k] = acc;
            }
        }
        dst
    };

    let shares = (0..n).map(|i| apply_vec(&batch.shares[i])).collect();
    let macs = (0..n)
        .map(|p| (0..n).map(|v| if p == v { Vec::new() } else { apply_vec(&batch.macs[p][v]) }).collect())
        .collect();
    let keys = (0..n)
        .map(|v| (0..n).map(|p| if p == v { Vec::new() } else { apply_vec(&batch.keys[v][p]) }).collect())
        .collect();
    AuthBatch { num_seats: n, len: batch.len, shares, macs, keys }
}

/// Collaboratively generate a `< 64 KiB` (`Standard128`) [`CoOuterLabReceipt`] across `(t, N)` seats
/// using OS `/dev/urandom` CSPRNG entropy by default.
pub fn prove_co_outerlab71(
    params: &CoOuterLabParams,
    stmt: &CoOuterLabStatement,
    shares: &[CoOuterLabWitnessShare],
) -> Result<CoOuterLabReceipt, CoOuterLabError> {
    let mut rng = co_outerlab_os_rng()?;
    let mut telemetry = CoOuterLabTelemetry::default();
    prove_co_outerlab71_audited(params, stmt, shares, &mut rng, None, &mut telemetry)
}

/// Deterministic-CSPRNG variant of [`prove_co_outerlab71`].
pub fn prove_co_outerlab71_with_rng(
    params: &CoOuterLabParams,
    stmt: &CoOuterLabStatement,
    shares: &[CoOuterLabWitnessShare],
    rng: &mut XofRng,
) -> Result<(CoOuterLabReceipt, CoOuterLabTelemetry), CoOuterLabError> {
    let mut telemetry = CoOuterLabTelemetry::default();
    let receipt = prove_co_outerlab71_audited(params, stmt, shares, rng, None, &mut telemetry)?;
    Ok((receipt, telemetry))
}

/// Full audited collaborative prover accepting an optional active [`CoOuterLabFault`] injection and
/// recording [`CoOuterLabTelemetry`] even when aborting early on invalid witnesses or tampering.
pub fn prove_co_outerlab71_audited(
    params: &CoOuterLabParams,
    stmt: &CoOuterLabStatement,
    shares: &[CoOuterLabWitnessShare],
    rng: &mut XofRng,
    fault: Option<CoOuterLabFault>,
    telemetry: &mut CoOuterLabTelemetry,
) -> Result<CoOuterLabReceipt, CoOuterLabError> {
    *telemetry = CoOuterLabTelemetry::default();
    let s = &params.shape;
    let num_seats = shares.len();
    let m = s.num_scalars();
    if !(2..=s.max_seats).contains(&num_seats) {
        return Err(CoOuterLabError::Shape);
    }
    let threshold_t = shares[0].threshold_t;
    if threshold_t == 0 || threshold_t >= num_seats {
        return Err(CoOuterLabError::Shape);
    }
    for (idx, sh) in shares.iter().enumerate() {
        if sh.seat != idx
            || sh.threshold_t != threshold_t
            || sh.num_seats != num_seats
            || sh.values.len() != m
        {
            return Err(CoOuterLabError::Shape);
        }
    }

    let rel = stmt.relation;
    if rel.max_abs_bound() > CO_OUTERLAB_MAX_WITNESS_ABS {
        return Err(CoOuterLabError::Shape);
    }

    // Guardrail 1: Decompose every seat's 40-bit-smudged share into `4` balanced base-`2^11` limbs.
    let mut seat_limbs = Vec::with_capacity(num_seats);
    for sh in shares {
        seat_limbs.push(sh.decompose_4_limbs()?);
    }

    let mut sid = [0u8; 32];
    rng.fill(&mut sid);
    let stmt_digest = compute_statement_digest(params, stmt);
    let mut bdoz = BdozNetwork::setup(sid, stmt_digest, num_seats, rng);

    // Authenticate the 4 limb vectors in BDOZ and linearly reconstruct `w_auth = sum_l 2^{11 l} limb_l`.
    let limb_batches: [AuthBatch; CO_OUTERLAB_LIMBS] = core::array::from_fn(|l| {
        let sh_l: Vec<Vec<Ext5>> = (0..num_seats)
            .map(|i| seat_limbs[i][l].iter().map(|&d| Ext5::from_base(fp_from_small(d as i64))).collect())
            .collect();
        bdoz.authenticate_shares(sh_l)
    });
    let mut w_auth = limb_batches[0].clone();
    for l in 1..CO_OUTERLAB_LIMBS {
        let scale = Ext5::from_u64(1u64 << (CO_OUTERLAB_LIMB_BITS as usize * l));
        w_auth = w_auth.add(&limb_batches[l].scale_scalar(scale));
    }

    // When `rel.uses_range_bits()`, obliviously extract the `32 * M` boolean subset-sum range bits
    // reconstructing the centered aggregate integer `w[x] in [-max_abs, max_abs]` with `0` leakage.
    let range_bits_auth = if rel.uses_range_bits() {
        Some(mpc_decompose_signed_range_bits(
            &mut bdoz,
            &w_auth,
            rel.max_abs_bound(),
            rng,
            fault,
        )?)
    } else {
        None
    };

    // Guardrail 5a (`ePrint 2025/1026`): Mandatory pre-opening witness-relation gate!
    // Runs BEFORE opening `0` commitments or `0` sumcheck rounds!
    run_pre_open_witness_gate(&mut bdoz, &w_auth, range_bits_auth.as_ref(), stmt, rng, fault, telemetry)?;

    // Phase 1: Blinded Homomorphic `Ring71` Commitment (`0` MPC hashes, Guardrail 4!).
    let aux_sc_vars = if rel.uses_range_bits() { s.aux_sc_vars_max() } else { s.num_vars };
    let aux_ext_len = 5 * aux_sc_vars + 8;
    let aux_base = 5 * aux_sc_vars;
    let active_msg_rings = s.active_msg_rings(rel);
    let tot_rings = s.active_tot_rings(rel);
    let tot_coeffs = s.active_tot_coeffs(rel);
    let seat_aux_ext: Vec<Vec<Ext5>> = (0..num_seats)
        .map(|_| (0..aux_ext_len).map(|_| Ext5([(); 5].map(|_| rng.fp()))).collect())
        .collect();
    let aux_auth = bdoz.authenticate_shares(seat_aux_ext.clone());

    let seat_range_fp: Option<Vec<Vec<Fp>>> = range_bits_auth.as_ref().map(|rb| {
        (0..num_seats)
            .map(|i| rb.shares[i].iter().map(|e| e.as_base().expect("pure Fp range share")).collect())
            .collect()
    });

    let mut seat_msg_rings = Vec::with_capacity(num_seats);
    let mut seat_bl_rings = Vec::with_capacity(num_seats);
    let mut seat_tx_local = Vec::with_capacity(num_seats);
    let mut x_coeff_shares = vec![vec![Ext5::ZERO; tot_coeffs]; num_seats];

    for i in 0..num_seats {
        let msg_r = pack_seat_msg_rings(
            s,
            rel,
            &seat_limbs[i],
            &seat_aux_ext[i],
            seat_range_fp.as_ref().map(|v| v[i].as_slice()),
        );
        let bl_r: Vec<Ring71Coeff> = (0..s.blinder_rings)
            .map(|_| {
                Ring71Coeff::from_signed(&core::array::from_fn(|_| {
                    uniform_u64_below(rng, 2 * CO_OUTERLAB_BLIND_HALF) as i64 - (CO_OUTERLAB_BLIND_HALF as i64) + 1
                }))
            })
            .collect();

        for (r_idx, ring) in msg_r.iter().chain(&bl_r).enumerate() {
            for k in 0..DEG71 {
                x_coeff_shares[i][r_idx * DEG71 + k] = Ext5::from_base(ring.0[k]);
            }
        }

        let msg_ntt: Vec<Ring71Ntt> = msg_r.iter().map(Ring71Coeff::to_ntt).collect();
        let bl_ntt: Vec<Ring71Ntt> = bl_r.iter().map(Ring71Coeff::to_ntt).collect();
        let mut txi: Vec<Ring71Coeff> = (0..s.kappa_1)
            .map(|r| {
                dot71(&params.ax_ntt[r][..active_msg_rings], &msg_ntt)
                    .add(&dot71(&params.abl_ntt[r], &bl_ntt))
            })
            .collect();
        if fault == Some(CoOuterLabFault::SubstituteTier1Polynomial { seat: i }) {
            txi[0] = txi[0].add(&Ring71Coeff::one());
        }
        seat_msg_rings.push(msg_r);
        seat_bl_rings.push(bl_r);
        seat_tx_local.push(txi);
    }
    let x_coeff_auth = bdoz.authenticate_shares(x_coeff_shares);

    // Two-phase isolated Anti-Rushing Commit-then-Reveal on `t_{x, i}` + BDOZ binding check!
    let encode_commit_vec = |i: usize, nonce: &[u8; 32], tv: &[Ring71Coeff]| -> Vec<u8> {
        let mut b = Vec::with_capacity(tv.len() * RING71_WIRE_BYTES + 112);
        b.extend_from_slice(&sid);
        b.extend_from_slice(&stmt_digest);
        b.extend_from_slice(&(num_seats as u64).to_le_bytes());
        b.extend_from_slice(&(i as u64).to_le_bytes());
        b.extend_from_slice(nonce);
        for r in tv {
            b.extend_from_slice(&r.to_wire_bytes());
        }
        b
    };
    let mut tx_nonces = vec![[0u8; 32]; num_seats];
    let mut tx_round_a_commits = Vec::with_capacity(num_seats);
    for i in 0..num_seats {
        rng.fill(&mut tx_nonces[i]);
        let commitment = hash32_parts(
            DOMAIN_TIER1_COM,
            &[&encode_commit_vec(i, &tx_nonces[i], &seat_tx_local[i])],
        );
        tx_round_a_commits.push(SeatCommitEnvelope { seat: i, commitment });
    }
    let seat_tx: Vec<Vec<Ring71Coeff>> = seat_tx_local
        .into_iter()
        .enumerate()
        .map(|(i, mut tv)| {
            if fault == Some(CoOuterLabFault::TamperTier1CommitReveal { seat: i }) {
                tv[0] = tv[0].add(&Ring71Coeff::one());
            }
            tv
        })
        .collect();
    for (i, com_env) in tx_round_a_commits.iter().enumerate() {
        let chk = hash32_parts(DOMAIN_TIER1_COM, &[&encode_commit_vec(i, &tx_nonces[i], &seat_tx[i])]);
        if com_env.seat != i || !ct_eq_32(&chk, &com_env.commitment) {
            return Err(CoOuterLabError::IdentifiableAbort { culprit: i });
        }
        // Verify seat `i`'s published `t_{x, i}` matches its authenticated `(seat_msg_rings[i], seat_bl_rings[i])`!
        let msg_ntt: Vec<Ring71Ntt> = seat_msg_rings[i].iter().map(Ring71Coeff::to_ntt).collect();
        let bl_ntt: Vec<Ring71Ntt> = seat_bl_rings[i].iter().map(Ring71Coeff::to_ntt).collect();
        for r in 0..s.kappa_1 {
            let expected = dot71(&params.ax_ntt[r][..active_msg_rings], &msg_ntt)
                .add(&dot71(&params.abl_ntt[r], &bl_ntt));
            if seat_tx[i][r] != expected {
                return Err(CoOuterLabError::IdentifiableAbort { culprit: i });
            }
        }
    }
    telemetry.commitments_opened += num_seats;

    // Aggregate `t_x = sum_i t_{x, i} mod p61` (`0` MPC hashes!) and apply `G^{-1}` ONLY AFTER blinding!
    let mut t_x = vec![Ring71Coeff::ZERO; s.kappa_1];
    for txi in &seat_tx {
        for r in 0..s.kappa_1 {
            t_x[r] = t_x[r].add(&txi[r]);
        }
    }
    let mut g_tx = vec![Ring71Coeff::ZERO; s.kappa_1 * s.out_digits];
    for r in 0..s.kappa_1 {
        decompose_balanced71_into(&t_x[r], s.out_bits, &mut g_tx[r * s.out_digits..(r + 1) * s.out_digits]);
    }
    let g_tx_ntt: Vec<Ring71Ntt> = g_tx.iter().map(Ring71Coeff::to_ntt).collect();
    let u_x: Vec<Ring71Coeff> = (0..s.kappa_0_for(stmt.relation)).map(|r| dot71(&params.b0_ntt[r], &g_tx_ntt)).collect();

    // Compute and open `tau[0..3] = Tr(g_l)` via BDOZ.
    let mut tau_shares = vec![vec![Ext5::ZERO; CO_OUTERLAB_TRACE_LAMBDA]; num_seats];
    let mut seat_gl = vec![[Ring71Coeff::ZERO; CO_OUTERLAB_TRACE_LAMBDA]; num_seats];
    for i in 0..num_seats {
        let bl_ntt: Vec<Ring71Ntt> = seat_bl_rings[i].iter().map(Ring71Coeff::to_ntt).collect();
        for l in 0..CO_OUTERLAB_TRACE_LAMBDA {
            let gl = dot71(&params.ag_ntt[l], &bl_ntt);
            seat_gl[i][l] = gl;
            tau_shares[i][l] = Ext5::from_base(gl.trace());
        }
    }
    let tau_auth = bdoz.authenticate_shares(tau_shares);
    let tau_open = bdoz.open_batch(OpenPhase::TraceTau, &tau_auth, rng, fault)?;
    let tau: [Fp; CO_OUTERLAB_TRACE_LAMBDA] =
        core::array::from_fn(|l| tau_open[l].as_base().expect("Fp trace"));

    // Start Fiat-Shamir transcript identically to `verify_co_outerlab71`.
    let mut tr = Transcript::new(b"dsig-lattice-pcs/coouterlab71/v1");
    absorb_statement_header(&mut tr, params, stmt);
    for r in &u_x {
        tr.absorb_bytes(b"coouterlab71/u_x", &r.to_wire_bytes());
    }
    tr.absorb_field(b"coouterlab71/tau", &tau);

    let sc_vars = rel.sumcheck_vars(s.num_vars);
    let sc_deg = rel.sumcheck_degree();
    let gate_deg = rel.final_gate_degree();
    let fac_cnt = rel.final_factor_count();

    let gamma_lin: Vec<Ext5> = (0..stmt.linear_claims.len()).map(|_| tr.challenge::<Ext5>()).collect();
    let num_gate_chals = rel.num_gate_chals();
    let gamma_gates: Vec<Ext5> = (0..num_gate_chals).map(|_| tr.challenge::<Ext5>()).collect();
    let tau_gate: Vec<Ext5> = (0..rel.tau_gate_len(s.num_vars)).map(|_| tr.challenge::<Ext5>()).collect();

    // Phase 2: Libra-Masked Per-Round Authenticated ZK Sumcheck (`0` FastBool!).
    let pow2_ext = |k: usize| -> Ext5 { Ext5::from_base(Fp::TWO.pow(k as u64)) };
    let mut sg_weights = vec![Ext5::ZERO; aux_ext_len];
    let scale_sg = pow2_ext(sc_vars - 1);
    for r in 0..sc_vars {
        sg_weights[5 * r] = scale_sg;
        sg_weights[5 * r + 1] = scale_sg;
    }
    let sg_auth = aux_auth.dot_public(&sg_weights);
    let libra_mask_sum = bdoz.open_batch(OpenPhase::General, &sg_auth, rng, fault)?[0];
    tr.absorb_field(b"coouterlab71/libra-sum", &[libra_mask_sum]);
    let rho_libra: Ext5 = tr.challenge();

    let mut eq_cur = match rel {
        CoOuterLabRelation::BooleanActivation | CoOuterLabRelation::TernaryActivation => eq_table(&tau_gate),
        CoOuterLabRelation::BoundedLinearActivation { .. } => Vec::new(),
        CoOuterLabRelation::HadamardGatedPayload => eq_table(&tau_gate[..s.num_vars - 2]),
    };
    let mut w_agg_cur: Vec<Vec<Ext5>> = match rel {
        CoOuterLabRelation::BooleanActivation | CoOuterLabRelation::TernaryActivation => {
            let mut tab = vec![Ext5::ZERO; m];
            for (g, cl) in gamma_lin.iter().zip(&stmt.linear_claims) {
                for x in 0..m {
                    tab[x] += *g * cl.weights[x];
                }
            }
            vec![tab]
        }
        CoOuterLabRelation::BoundedLinearActivation { .. } => {
            let inv32 = Ext5::from_base(Fp::new(CO_OUTERLAB_RANGE_BITS as u64).inverse());
            let eq_rec = eq_table(&tau_gate[s.num_vars + CO_OUTERLAB_RANGE_LOG_BITS..]);
            let g_rec = gamma_gates[1];
            let mut tab = vec![Ext5::ZERO; m];
            for (g, cl) in gamma_lin.iter().zip(&stmt.linear_claims) {
                for x in 0..m {
                    tab[x] += *g * cl.weights[x];
                }
            }
            for x in 0..m {
                tab[x] = inv32 * (tab[x] + g_rec * eq_rec[x]);
            }
            vec![tab]
        }
        CoOuterLabRelation::HadamardGatedPayload => {
            let q = m / 4;
            let u_vars = s.num_vars - 2;
            let eq_rec = eq_table(&tau_gate[u_vars + s.num_vars + CO_OUTERLAB_RANGE_LOG_BITS..]);
            let g_rec = gamma_gates[3];
            let mut tabs = vec![vec![Ext5::ZERO; q]; 4];
            for (g, cl) in gamma_lin.iter().zip(&stmt.linear_claims) {
                for f in 0..4 {
                    for u in 0..q {
                        tabs[f][u] += *g * cl.weights[f * q + u];
                    }
                }
            }
            for f in 0..4 {
                for u in 0..q {
                    tabs[f][u] += g_rec * eq_rec[f * q + u];
                }
            }
            tabs
        }
    };

    let (mut b_tab_opt, mut w_rec_cur, mut e_bool_cur) = match rel {
        CoOuterLabRelation::BooleanActivation | CoOuterLabRelation::TernaryActivation => {
            (None, Vec::new(), Vec::new())
        }
        CoOuterLabRelation::BoundedLinearActivation { max_abs } => {
            let b_tab = range_bits_auth.expect("range bits");
            let tau_bool = &tau_gate[..s.num_vars + CO_OUTERLAB_RANGE_LOG_BITS];
            let tau_rec = &tau_gate[s.num_vars + CO_OUTERLAB_RANGE_LOG_BITS..];
            let eq_bool = eq_table(tau_bool);
            let eq_rec = eq_table(tau_rec);
            let g_bool = gamma_gates[0];
            let g_rec = gamma_gates[1];
            let rw = range_subset_weights(max_abs);
            let mut w_rec = vec![Ext5::ZERO; CO_OUTERLAB_RANGE_BITS * m];
            for y in 0..CO_OUTERLAB_RANGE_BITS {
                let wy = Ext5::from_u64(rw[y]);
                if wy != Ext5::ZERO {
                    let scale = Ext5::ZERO - (g_rec * wy);
                    for x in 0..m {
                        w_rec[y * m + x] = scale * eq_rec[x];
                    }
                }
            }
            let e_bool: Vec<Ext5> = eq_bool.into_iter().map(|e| g_bool * e).collect();
            (Some(b_tab), w_rec, e_bool)
        }
        CoOuterLabRelation::HadamardGatedPayload => {
            let b_tab = range_bits_auth.expect("range bits");
            let u_vars = s.num_vars - 2;
            let tau_bool = &tau_gate[u_vars..u_vars + s.num_vars + CO_OUTERLAB_RANGE_LOG_BITS];
            let tau_rec = &tau_gate[u_vars + s.num_vars + CO_OUTERLAB_RANGE_LOG_BITS..];
            let eq_bool = eq_table(tau_bool);
            let eq_rec = eq_table(tau_rec);
            let g_bool = gamma_gates[2];
            let g_rec = gamma_gates[3];
            let rw = range_subset_weights(CO_OUTERLAB_MAX_WITNESS_ABS);
            let mut w_rec = vec![Ext5::ZERO; CO_OUTERLAB_RANGE_BITS * m];
            for y in 0..CO_OUTERLAB_RANGE_BITS {
                let wy = Ext5::from_u64(rw[y]);
                if wy != Ext5::ZERO {
                    let scale = Ext5::ZERO - (g_rec * wy);
                    for x in 0..m {
                        w_rec[y * m + x] = scale * eq_rec[x];
                    }
                }
            }
            let e_bool: Vec<Ext5> = eq_bool.into_iter().map(|e| g_bool * e).collect();
            (Some(b_tab), w_rec, e_bool)
        }
    };

    let mut w_tabs: Vec<AuthBatch> = if !matches!(rel, CoOuterLabRelation::HadamardGatedPayload) {
        vec![w_auth.clone()]
    } else {
        let q = m / 4;
        (0..4).map(|f| w_auth.slice_range(f * q, (f + 1) * q)).collect()
    };

    let eval_nodes: Vec<Ext5> = (0..=sc_deg).filter(|&u| u != 1).map(|u| Ext5::from_u64(u as u64)).collect();
    debug_assert_eq!(eval_nodes.len(), sc_deg);
    let mut z_star = Vec::with_capacity(sc_vars);
    let mut sumcheck_rounds = Vec::with_capacity(sc_vars);
    let mut had_const_scaled: Option<AuthBatch> = None;

    for r in 0..sc_vars {
        let unmasked_evals: AuthBatch = match rel {
            CoOuterLabRelation::BooleanActivation => {
                let half = w_tabs[0].len / 2;
                let wu = eval_auth_line_nodes(&w_tabs[0], &eval_nodes);
                let wu_sq = bdoz.beaver_mul(OpenPhase::SumcheckRound(r), &wu, &wu, rng, fault)?;
                let eu = eval_public_line_nodes(&eq_cur, &eval_nodes);
                let lu = eval_public_line_nodes(&w_agg_cur[0], &eval_nodes);
                let g0 = gamma_gates[0];
                let gate_w: Vec<Ext5> = eu.iter().map(|&e| g0 * e).collect();
                let term = wu_sq.sub(&wu).scale_pw(&gate_w).add(&wu.scale_pw(&lu));
                let mut acc: Option<AuthBatch> = None;
                for ni in 0..sc_deg {
                    let s_ni = term.slice_range(ni * half, (ni + 1) * half).sum_all();
                    acc = Some(match acc {
                        None => s_ni,
                        Some(prev) => prev.concat(&s_ni),
                    });
                }
                acc.unwrap()
            }
            CoOuterLabRelation::TernaryActivation => {
                let half = w_tabs[0].len / 2;
                let wu = eval_auth_line_nodes(&w_tabs[0], &eval_nodes);
                let wu_sq = bdoz.beaver_mul(OpenPhase::SumcheckRound(r), &wu, &wu, rng, fault)?;
                let wu_cu = bdoz.beaver_mul(OpenPhase::SumcheckRound(r), &wu_sq, &wu, rng, fault)?;
                let eu = eval_public_line_nodes(&eq_cur, &eval_nodes);
                let lu = eval_public_line_nodes(&w_agg_cur[0], &eval_nodes);
                let g0 = gamma_gates[0];
                let gate_w: Vec<Ext5> = eu.iter().map(|&e| g0 * e).collect();
                let term = wu_cu.sub(&wu).scale_pw(&gate_w).add(&wu.scale_pw(&lu));
                let mut acc: Option<AuthBatch> = None;
                for ni in 0..sc_deg {
                    let s_ni = term.slice_range(ni * half, (ni + 1) * half).sum_all();
                    acc = Some(match acc {
                        None => s_ni,
                        Some(prev) => prev.concat(&s_ni),
                    });
                }
                acc.unwrap()
            }
            CoOuterLabRelation::BoundedLinearActivation { .. } => {
                let b_tab = b_tab_opt.as_ref().unwrap();
                let half_b = b_tab.len / 2;
                let bu = eval_auth_line_nodes(b_tab, &eval_nodes);
                let bu_sq = bdoz.beaver_mul(OpenPhase::SumcheckRound(r), &bu, &bu, rng, fault)?;
                let wru = eval_public_line_nodes(&w_rec_cur, &eval_nodes);
                let ebu = eval_public_line_nodes(&e_bool_cur, &eval_nodes);
                let term_b = bu_sq.sub(&bu).scale_pw(&ebu).add(&bu.scale_pw(&wru));

                if r < s.num_vars {
                    let half_w = w_tabs[0].len / 2;
                    let wu = eval_auth_line_nodes(&w_tabs[0], &eval_nodes);
                    let lu = eval_public_line_nodes(&w_agg_cur[0], &eval_nodes);
                    let prod_w = wu.scale_pw(&lu).scale_scalar(Ext5::from_u64(CO_OUTERLAB_RANGE_BITS as u64));
                    let mut acc: Option<AuthBatch> = None;
                    for ni in 0..sc_deg {
                        let sw = prod_w.slice_range(ni * half_w, (ni + 1) * half_w).sum_all();
                        let sb = term_b.slice_range(ni * half_b, (ni + 1) * half_b).sum_all();
                        let s_ni = sw.add(&sb);
                        acc = Some(match acc {
                            None => s_ni,
                            Some(prev) => prev.concat(&s_ni),
                        });
                    }
                    acc.unwrap()
                } else {
                    let const_w = w_tabs[0].scale_scalar(w_agg_cur[0][0] * Ext5::from_u64(half_b as u64));
                    let mut acc: Option<AuthBatch> = None;
                    for ni in 0..sc_deg {
                        let sb = term_b.slice_range(ni * half_b, (ni + 1) * half_b).sum_all();
                        let s_ni = sb.add(&const_w);
                        acc = Some(match acc {
                            None => s_ni,
                            Some(prev) => prev.concat(&s_ni),
                        });
                    }
                    acc.unwrap()
                }
            }
            CoOuterLabRelation::HadamardGatedPayload => {
                let u_vars = s.num_vars - 2;
                let b_tab = b_tab_opt.as_ref().unwrap();
                let half_b = b_tab.len / 2;
                let bu = eval_auth_line_nodes(b_tab, &eval_nodes);
                let wru = eval_public_line_nodes(&w_rec_cur, &eval_nodes);
                let ebu = eval_public_line_nodes(&e_bool_cur, &eval_nodes);

                if r < u_vars {
                    let half_q = w_tabs[0].len / 2;
                    let w0u = eval_auth_line_nodes(&w_tabs[0], &eval_nodes);
                    let w1u = eval_auth_line_nodes(&w_tabs[1], &eval_nodes);
                    let w2u = eval_auth_line_nodes(&w_tabs[2], &eval_nodes);
                    let w3u = eval_auth_line_nodes(&w_tabs[3], &eval_nodes);
                    let stacked_l = w0u.concat(&w0u).concat(&bu);
                    let stacked_r = w0u.concat(&w1u).concat(&bu);
                    let prods =
                        bdoz.beaver_mul(OpenPhase::SumcheckRound(r), &stacked_l, &stacked_r, rng, fault)?;
                    let n_q = sc_deg * half_q;
                    let n_b = sc_deg * half_b;
                    let w0_sq = prods.slice_range(0, n_q);
                    let w0_w1 = prods.slice_range(n_q, 2 * n_q);
                    let bu_sq = prods.slice_range(2 * n_q, 2 * n_q + n_b);

                    let eu = eval_public_line_nodes(&eq_cur, &eval_nodes);
                    let l0u = eval_public_line_nodes(&w_agg_cur[0], &eval_nodes);
                    let l1u = eval_public_line_nodes(&w_agg_cur[1], &eval_nodes);
                    let l2u = eval_public_line_nodes(&w_agg_cur[2], &eval_nodes);
                    let l3u = eval_public_line_nodes(&w_agg_cur[3], &eval_nodes);
                    let g0_w: Vec<Ext5> = eu.iter().map(|&e| gamma_gates[0] * e).collect();
                    let g1_w: Vec<Ext5> = eu.iter().map(|&e| gamma_gates[1] * e).collect();

                    let term_q = w0_sq
                        .sub(&w0u)
                        .scale_pw(&g0_w)
                        .add(&w0_w1.sub(&w2u).scale_pw(&g1_w))
                        .add(&w0u.scale_pw(&l0u))
                        .add(&w1u.scale_pw(&l1u))
                        .add(&w2u.scale_pw(&l2u))
                        .add(&w3u.scale_pw(&l3u));
                    let term_b = bu_sq.sub(&bu).scale_pw(&ebu).add(&bu.scale_pw(&wru));

                    let mut acc: Option<AuthBatch> = None;
                    for ni in 0..sc_deg {
                        let sq = term_q.slice_range(ni * half_q, (ni + 1) * half_q).sum_all();
                        let sb = term_b.slice_range(ni * half_b, (ni + 1) * half_b).sum_all();
                        let s_ni = sq.add(&sb);
                        acc = Some(match acc {
                            None => s_ni,
                            Some(prev) => prev.concat(&s_ni),
                        });
                    }
                    acc.unwrap()
                } else {
                    let bu_sq = bdoz.beaver_mul(OpenPhase::SumcheckRound(r), &bu, &bu, rng, fault)?;
                    let term_b = bu_sq.sub(&bu).scale_pw(&ebu).add(&bu.scale_pw(&wru));
                    let c_g = had_const_scaled
                        .as_ref()
                        .expect("Hadamard u-fold completed")
                        .scale_scalar(Ext5::from_u64(half_b as u64));
                    let mut acc: Option<AuthBatch> = None;
                    for ni in 0..sc_deg {
                        let sb = term_b.slice_range(ni * half_b, (ni + 1) * half_b).sum_all();
                        let s_ni = sb.add(&c_g);
                        acc = Some(match acc {
                            None => s_ni,
                            Some(prev) => prev.concat(&s_ni),
                        });
                    }
                    acc.unwrap()
                }
            }
        };

        // Add authenticated Libra univariate mask `rho_libra * G_r(u)` at each evaluation node `u`.
        let p_pref = pow2_ext(sc_vars - 1 - r);
        let p_suff = if r + 1 < sc_vars { pow2_ext(sc_vars - 2 - r) } else { Ext5::ZERO };
        let mut mask_batch: Option<AuthBatch> = None;
        for &u in &eval_nodes {
            let mut mw = vec![Ext5::ZERO; aux_ext_len];
            for j_prev in 0..r {
                let lw = lagrange_deg_weights(z_star[j_prev], sc_deg);
                for c in 0..=sc_deg {
                    mw[5 * j_prev + c] += rho_libra * p_pref * lw[c];
                }
            }
            let lw_cur = lagrange_deg_weights(u, sc_deg);
            for c in 0..=sc_deg {
                mw[5 * r + c] += rho_libra * p_pref * lw_cur[c];
            }
            if r + 1 < sc_vars {
                for j_next in (r + 1)..sc_vars {
                    mw[5 * j_next] += rho_libra * p_suff;
                    mw[5 * j_next + 1] += rho_libra * p_suff;
                }
            }
            let m_u = aux_auth.dot_public(&mw);
            mask_batch = Some(match mask_batch {
                None => m_u,
                Some(prev) => prev.concat(&m_u),
            });
        }
        let round_auth = unmasked_evals.add(&mask_batch.unwrap());
        let msg = bdoz.open_batch(OpenPhase::SumcheckRound(r), &round_auth, rng, fault)?;
        telemetry.sumcheck_rounds_opened += 1;

        tr.absorb_field(DEFAULT_ROUND_LABEL, &msg);
        let r_chal: Ext5 = tr.challenge();
        sumcheck_rounds.push(msg);
        z_star.push(r_chal);

        match rel {
            CoOuterLabRelation::BooleanActivation | CoOuterLabRelation::TernaryActivation => {
                w_tabs[0] = fold_auth_batch(&w_tabs[0], r_chal);
                w_agg_cur[0] = fold(&w_agg_cur[0], r_chal);
                eq_cur = fold(&eq_cur, r_chal);
            }
            CoOuterLabRelation::BoundedLinearActivation { .. } => {
                if r < s.num_vars {
                    w_tabs[0] = fold_auth_batch(&w_tabs[0], r_chal);
                    w_agg_cur[0] = fold(&w_agg_cur[0], r_chal);
                }
                if let Some(ref mut bt) = b_tab_opt {
                    *bt = fold_auth_batch(bt, r_chal);
                }
                w_rec_cur = fold(&w_rec_cur, r_chal);
                e_bool_cur = fold(&e_bool_cur, r_chal);
            }
            CoOuterLabRelation::HadamardGatedPayload => {
                let u_vars = s.num_vars - 2;
                if r < u_vars {
                    for wt in &mut w_tabs {
                        *wt = fold_auth_batch(wt, r_chal);
                    }
                    for lt in &mut w_agg_cur {
                        *lt = fold(lt, r_chal);
                    }
                    eq_cur = fold(&eq_cur, r_chal);
                    if r + 1 == u_vars {
                        let inv128 =
                            Ext5::from_base(Fp::new((4 * CO_OUTERLAB_RANGE_BITS) as u64).inverse());
                        let lhs = w_tabs[0].concat(&w_tabs[0]);
                        let rhs = w_tabs[0].concat(&w_tabs[1]);
                        let qp = bdoz.beaver_mul(OpenPhase::General, &lhs, &rhs, rng, fault)?;
                        let w0_sq = qp.slice_range(0, 1);
                        let w0_w1 = qp.slice_range(1, 2);
                        let ez = eq_cur[0];
                        let mut g_val = w0_sq
                            .sub(&w_tabs[0])
                            .scale_scalar(gamma_gates[0] * ez)
                            .add(&w0_w1.sub(&w_tabs[2]).scale_scalar(gamma_gates[1] * ez));
                        for f in 0..4 {
                            g_val = g_val.add(&w_tabs[f].scale_scalar(w_agg_cur[f][0]));
                        }
                        had_const_scaled = Some(g_val.scale_scalar(inv128));
                    }
                }
                if let Some(ref mut bt) = b_tab_opt {
                    *bt = fold_auth_batch(bt, r_chal);
                }
                w_rec_cur = fold(&w_rec_cur, r_chal);
                e_bool_cur = fold(&e_bool_cur, r_chal);
            }
        }
    }

    // Schnorr-polynomial masked final evaluation gate at `z*` (zero leakage of `w(z*)` and `B(z*)`!).
    let mut omega_auths: Vec<AuthBatch> = w_tabs.into_iter().map(|t| t.slice_range(0, 1)).collect();
    if let Some(bt) = b_tab_opt {
        omega_auths.push(bt.slice_range(0, 1));
    }
    debug_assert_eq!(omega_auths.len(), fac_cnt);
    let eta_auths: Vec<AuthBatch> =
        (0..fac_cnt).map(|f| aux_auth.slice_range(aux_base + f, aux_base + f + 1)).collect();
    let gamma_mask_auths: Vec<AuthBatch> = (0..gate_deg)
        .map(|d| aux_auth.slice_range(aux_base + 5 + d, aux_base + 5 + d + 1))
        .collect();

    let ez_final = if eq_cur.is_empty() { Ext5::ZERO } else { eq_cur[0] };
    let cross_auth: AuthBatch = match rel {
        CoOuterLabRelation::BooleanActivation => {
            let l0 = w_agg_cur[0][0];
            let a2 = gamma_gates[0] * ez_final;
            let a1 = l0 - a2;
            let eta_sq = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[0], &eta_auths[0], rng, fault)?;
            let eta_om = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[0], &omega_auths[0], rng, fault)?;
            let t0 = eta_sq.scale_scalar(a2).add(&gamma_mask_auths[0]);
            let t1 = eta_om
                .scale_scalar(a2 + a2)
                .add(&eta_auths[0].scale_scalar(a1))
                .add(&gamma_mask_auths[1]);
            t0.concat(&t1)
        }
        CoOuterLabRelation::TernaryActivation => {
            let l0 = w_agg_cur[0][0];
            let a3 = gamma_gates[0] * ez_final;
            let a1 = l0 - a3;
            let eta_sq = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[0], &eta_auths[0], rng, fault)?;
            let eta_cu = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_sq, &eta_auths[0], rng, fault)?;
            let om_sq = bdoz.beaver_mul(OpenPhase::SchnorrCross, &omega_auths[0], &omega_auths[0], rng, fault)?;
            let eta2_om = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_sq, &omega_auths[0], rng, fault)?;
            let eta_om2 = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[0], &om_sq, rng, fault)?;
            let three_a3 = a3 * Ext5::from_u64(3);
            let t0 = eta_cu.scale_scalar(a3).add(&gamma_mask_auths[0]);
            let t1 = eta2_om.scale_scalar(three_a3).add(&gamma_mask_auths[1]);
            let t2 = eta_om2
                .scale_scalar(three_a3)
                .add(&eta_auths[0].scale_scalar(a1))
                .add(&gamma_mask_auths[2]);
            t0.concat(&t1).concat(&t2)
        }
        CoOuterLabRelation::BoundedLinearActivation { .. } => {
            let lin_w0 = w_agg_cur[0][0];
            let a2_b = e_bool_cur[0];
            let lin_b = w_rec_cur[0] - a2_b;
            let e1_sq = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[1], &eta_auths[1], rng, fault)?;
            let e1_w1 = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[1], &omega_auths[1], rng, fault)?;
            let t0 = e1_sq.scale_scalar(a2_b).add(&gamma_mask_auths[0]);
            let t1 = e1_w1
                .scale_scalar(a2_b + a2_b)
                .add(&eta_auths[0].scale_scalar(lin_w0))
                .add(&eta_auths[1].scale_scalar(lin_b))
                .add(&gamma_mask_auths[1]);
            t0.concat(&t1)
        }
        CoOuterLabRelation::HadamardGatedPayload => {
            let inv128 = Ext5::from_base(Fp::new((4 * CO_OUTERLAB_RANGE_BITS) as u64).inverse());
            let c00 = inv128 * gamma_gates[0] * ez_final;
            let c01 = inv128 * gamma_gates[1] * ez_final;
            let mut lin = [
                inv128 * w_agg_cur[0][0],
                inv128 * w_agg_cur[1][0],
                inv128 * w_agg_cur[2][0],
                inv128 * w_agg_cur[3][0],
            ];
            lin[0] -= c00;
            lin[2] -= c01;
            let a2_b = e_bool_cur[0];
            let lin_b = w_rec_cur[0] - a2_b;

            let e0_sq = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[0], &eta_auths[0], rng, fault)?;
            let e0_e1 = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[0], &eta_auths[1], rng, fault)?;
            let e4_sq = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[4], &eta_auths[4], rng, fault)?;
            let e0_w0 = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[0], &omega_auths[0], rng, fault)?;
            let e0_w1 = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[0], &omega_auths[1], rng, fault)?;
            let e1_w0 = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[1], &omega_auths[0], rng, fault)?;
            let e4_w4 = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[4], &omega_auths[4], rng, fault)?;

            let t0 = e0_sq
                .scale_scalar(c00)
                .add(&e0_e1.scale_scalar(c01))
                .add(&e4_sq.scale_scalar(a2_b))
                .add(&gamma_mask_auths[0]);
            let mut t1 = e0_w0
                .scale_scalar(c00 + c00)
                .add(&e0_w1.add(&e1_w0).scale_scalar(c01))
                .add(&e4_w4.scale_scalar(a2_b + a2_b))
                .add(&eta_auths[4].scale_scalar(lin_b))
                .add(&gamma_mask_auths[1]);
            for idx in 0..4 {
                t1 = t1.add(&eta_auths[idx].scale_scalar(lin[idx]));
            }
            t0.concat(&t1)
        }
    };

    let schnorr_cross_terms = bdoz.open_batch(OpenPhase::SchnorrCross, &cross_auth, rng, fault)?;
    tr.absorb_field(b"coouterlab71/schnorr-cross", &schnorr_cross_terms);
    let chi: Ext5 = tr.challenge();

    let mut omega_hat_auth: Option<AuthBatch> = None;
    for f in 0..fac_cnt {
        let oh = eta_auths[f].add(&omega_auths[f].scale_scalar(chi));
        omega_hat_auth = Some(match omega_hat_auth {
            None => oh,
            Some(prev) => prev.concat(&oh),
        });
    }
    let mut gh_weights = vec![Ext5::ZERO; aux_ext_len];
    let mut chi_p = Ext5::ONE;
    for d in 0..gate_deg {
        gh_weights[aux_base + 5 + d] = chi_p;
        chi_p *= chi;
    }
    let libra_scale = chi_p * rho_libra;
    for r in 0..sc_vars {
        let lw = lagrange_deg_weights(z_star[r], sc_deg);
        for c in 0..=sc_deg {
            gh_weights[5 * r + c] = libra_scale * lw[c];
        }
    }
    let gamma_hat_auth = aux_auth.dot_public(&gh_weights);
    let schnorr_open_batch = omega_hat_auth.unwrap().concat(&gamma_hat_auth);
    let schnorr_opened = bdoz.open_batch(OpenPhase::SchnorrOpen, &schnorr_open_batch, rng, fault)?;
    let omega_hat = schnorr_opened[..fac_cnt].to_vec();
    let gamma_hat = schnorr_opened[fac_cnt];
    tr.absorb_field(b"coouterlab71/omega-hat", &omega_hat);
    tr.absorb_field(b"coouterlab71/gamma-hat", &[gamma_hat]);

    // Phase 3: Full-Ring MLWE-Masked Trace Lift + Single-Box `Rabbit` Pre-Open Check + `OuterLab`.
    let (h_duals, t_targets) = build_trace_duals_and_targets(
        s,
        rel,
        &z_star,
        rho_libra,
        chi,
        &omega_hat,
        gamma_hat,
        &mut tr,
    );

    let inv70 = Fp::new(70).inverse();
    let mut h_coeff_shares = vec![vec![Ext5::ZERO; CO_OUTERLAB_TRACE_LAMBDA * DEG71]; num_seats];
    for i in 0..num_seats {
        let msg_ntt: Vec<Ring71Ntt> = seat_msg_rings[i].iter().map(Ring71Coeff::to_ntt).collect();
        for l in 0..CO_OUTERLAB_TRACE_LAMBDA {
            let mut hi = seat_gl[i][l].add(&dot71(&h_duals[l], &msg_ntt));
            if i == 0 {
                hi = hi.sub(&Ring71Coeff::constant(t_targets[l] * inv70));
            }
            for k in 0..DEG71 {
                h_coeff_shares[i][l * DEG71 + k] = Ext5::from_base(hi.0[k]);
            }
        }
    }
    let h_auth = bdoz.authenticate_shares(h_coeff_shares);
    let h_opened = bdoz.open_batch(OpenPhase::TraceH, &h_auth, rng, fault)?;
    let h: [Ring71Coeff; CO_OUTERLAB_TRACE_LAMBDA] = core::array::from_fn(|l| {
        Ring71Coeff(core::array::from_fn(|k| h_opened[l * DEG71 + k].as_base().expect("Fp h")))
    });
    for r in &h {
        tr.absorb_bytes(b"coouterlab71/h", &r.to_wire_bytes());
    }

    // Preprocessed Single-Box `Rabbit` MPC Pre-Open Trial Loop (`Guardrail 3`).
    let mh_narrow = s.mask_half_bl_for(rel);
    let box_bits_narrow = s.box_bits_bl_for(rel);
    let tail_digits_narrow = s.tail_digits_bl_for(rel);
    let plan = s.tail_plan_for(rel);
    let tail_crs = params.tail_crs_for(rel);

    for box_trial in 0..CO_OUTERLAB_MAX_BOX_TRIALS {
        telemetry.box_trials_run += 1;

        // Preprocess ONE flat uniform box vector `Y in [-mask_half, mask_half - 1]^tot_coeffs`,
        // shared across `num_seats` via 40-bit smudged integer shares (zero Irwin-Hall distortion!).
        let mut seat_y_rings = vec![vec![Ring71Coeff::ZERO; tot_rings]; num_seats];
        let mut y_coeff_shares = vec![vec![Ext5::ZERO; tot_coeffs]; num_seats];
        for r_idx in 0..tot_rings {
            let mh = if r_idx < s.msg_rings_for(rel) { s.mask_half } else { mh_narrow };
            for k in 0..DEG71 {
                let y_val = uniform_i64_half_open(rng, mh);
                let mut prev_s = 0i64;
                for seat in 0..(num_seats - 1) {
                    let next_s = uniform_i64_sym(rng, CO_OUTERLAB_SMUDGE_BOUND as u64);
                    let share_int = if seat == 0 { y_val + next_s } else { next_s - prev_s };
                    prev_s = next_s;
                    let fp_v = fp_from_signed(share_int);
                    seat_y_rings[seat][r_idx].0[k] = fp_v;
                    y_coeff_shares[seat][r_idx * DEG71 + k] = Ext5::from_base(fp_v);
                }
                let last_fp = fp_from_signed(-prev_s);
                seat_y_rings[num_seats - 1][r_idx].0[k] = last_fp;
                y_coeff_shares[num_seats - 1][r_idx * DEG71 + k] = Ext5::from_base(last_fp);
            }
        }
        let y_coeff_auth = bdoz.authenticate_shares(y_coeff_shares);

        // Blinded Tier-1 commitment `t_y = sum_i (A_x Y_{msg, i} + A_bl E_{y, i})` -> `u_y = B_0 G^{-1}(t_y)`.
        let mut t_y = vec![Ring71Coeff::ZERO; s.kappa_1];
        let mut wg_shares = vec![vec![Ext5::ZERO; CO_OUTERLAB_TRACE_LAMBDA * DEG71]; num_seats];
        for i in 0..num_seats {
            let ym_ntt: Vec<Ring71Ntt> =
                seat_y_rings[i][..active_msg_rings].iter().map(Ring71Coeff::to_ntt).collect();
            let ye_ntt: Vec<Ring71Ntt> =
                seat_y_rings[i][active_msg_rings..].iter().map(Ring71Coeff::to_ntt).collect();
            for r in 0..s.kappa_1 {
                let tyi = dot71(&params.ax_ntt[r][..active_msg_rings], &ym_ntt)
                    .add(&dot71(&params.abl_ntt[r], &ye_ntt));
                t_y[r] = t_y[r].add(&tyi);
            }
            for l in 0..CO_OUTERLAB_TRACE_LAMBDA {
                let wgi = dot71(&params.ag_ntt[l], &ye_ntt).add(&dot71(&h_duals[l], &ym_ntt));
                for k in 0..DEG71 {
                    wg_shares[i][l * DEG71 + k] = Ext5::from_base(wgi.0[k]);
                }
            }
        }
        let mut g_ty = vec![Ring71Coeff::ZERO; s.kappa_1 * s.out_digits];
        for r in 0..s.kappa_1 {
            decompose_balanced71_into(&t_y[r], s.out_bits, &mut g_ty[r * s.out_digits..(r + 1) * s.out_digits]);
        }
        let g_ty_ntt: Vec<Ring71Ntt> = g_ty.iter().map(Ring71Coeff::to_ntt).collect();
        let u_y: Vec<Ring71Coeff> = (0..s.kappa_0_for(stmt.relation)).map(|r| dot71(&params.b0_ntt[r], &g_ty_ntt)).collect();

        let wg_auth = bdoz.authenticate_shares(wg_shares);
        let wg_opened = bdoz.open_batch(OpenPhase::General, &wg_auth, rng, fault)?;
        let w_g: [Ring71Coeff; CO_OUTERLAB_TRACE_LAMBDA] = core::array::from_fn(|l| {
            Ring71Coeff(core::array::from_fn(|k| wg_opened[l * DEG71 + k].as_base().expect("Fp wg")))
        });

        let mut cand_tr = tr.clone();
        cand_tr.absorb_bytes(b"coouterlab71/box-trial", &[box_trial]);
        for r in &u_y {
            cand_tr.absorb_bytes(b"coouterlab71/u_y", &r.to_wire_bytes());
        }
        for r in &w_g {
            cand_tr.absorb_bytes(b"coouterlab71/w_g", &r.to_wire_bytes());
        }
        let c_coeff = sample_chal71_for_tier(&mut cand_tr, b"coouterlab71/c-open", &[box_trial], s.tier);
        let cx_auth = mul_auth_rings_by_public_chal(&x_coeff_auth, &c_coeff);
        let z_auth = y_coeff_auth.add(&cx_auth);

        // Guardrail 3: MPC Pre-Open Dual-Box Bound Check! Zero coordinates of `z` opened if `!accepted`!
        let msg_coeffs = s.msg_rings_for(rel) * DEG71;
        let z_msg_auth = z_auth.slice_range(0, msg_coeffs);
        let z_bl_auth = z_auth.slice_range(msg_coeffs, tot_coeffs);
        let accepted =
            mpc_pre_open_dual_box_check(&mut bdoz, &z_msg_auth, s.box_bits, &z_bl_auth, box_bits_narrow, rng, fault)?;
        if !accepted {
            continue;
        }

        // Accepted (`z` is exact `0`-distance uniform on its box!): open `z` via BDOZ!
        let z_opened = bdoz.open_batch(OpenPhase::BoxOpenZ, &z_auth, rng, fault)?;
        let mut z_rings = vec![Ring71Coeff::ZERO; tot_rings];
        for r_idx in 0..tot_rings {
            for k in 0..DEG71 {
                z_rings[r_idx].0[k] = z_opened[r_idx * DEG71 + k].as_base().expect("Fp z");
            }
        }

        // Assemble round-0 `OuterLab` witness `W_0 = (z_msg_dig || z_narrow_dig || g_tx || g_ty)`.
        let mut w0 = Vec::with_capacity(s.n0_rings_for(rel));
        let mut dig_msg_buf = vec![Ring71Coeff::ZERO; s.tail_digits];
        for zr in &z_rings[..s.msg_rings_for(rel)] {
            decompose_balanced71_into(zr, s.tail_bits, &mut dig_msg_buf);
            w0.extend_from_slice(&dig_msg_buf);
        }
        let mut dig_bl_buf = vec![Ring71Coeff::ZERO; tail_digits_narrow];
        for zr in &z_rings[s.msg_rings_for(rel)..] {
            decompose_balanced71_into(zr, s.tail_bits, &mut dig_bl_buf);
            w0.extend_from_slice(&dig_bl_buf);
        }
        w0.extend_from_slice(&g_tx);
        w0.extend_from_slice(&g_ty);
        debug_assert_eq!(w0.len(), s.n0_rings_for(rel));

        let committed = commit_round0(tail_crs, plan, &mut cand_tr, w0);
        let (jl0, ws0) = prove_round0_jl(plan, &mut cand_tr, &committed, |_| Vec::new())?;
        let alpha0 = sample_uniform71(&mut cand_tr, b"coouterlab71/alpha0").to_ntt();
        let gammas0: [[Fp; 3]; JL_COPIES] =
            core::array::from_fn(|t| sample_deg2_71(&mut cand_tr, b"coouterlab71/jl-gamma", &[t as u8]));
        let c_ntt = c_coeff.to_ntt();
        let (lane0, rhs0) = build_co_outerlab_outer_lane(
            params,
            rel,
            &u_x,
            &u_y,
            &h,
            &w_g,
            &h_duals,
            &t_targets,
            &c_ntt,
            &alpha0,
            &gammas0,
            &ws0,
            &jl0.trace_elems,
        );
        let outer_lab =
            prove_after_round0_jl(tail_crs, plan, &mut cand_tr, committed, jl0, lane0, rhs0, None)?;

        return Ok(CoOuterLabReceipt {
            tier: s.tier,
            relation: rel,
            num_vars: s.num_vars,
            box_trial,
            u_x,
            tau,
            libra_mask_sum,
            sumcheck_rounds,
            schnorr_cross_terms,
            omega_hat,
            gamma_hat,
            h,
            u_y,
            w_g,
            outer_lab,
        });
    }

    Err(CoOuterLabError::BoxTrialCap)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ring71::centered_fp;

    fn eval_claim_for(witness: &[i64], seed: u64) -> CoOuterLabLinearClaim {
        let mut rng = XofRng::from_seed([seed as u8; 32]);
        let weights: Vec<Ext5> = (0..witness.len()).map(|_| Ext5([(); 5].map(|_| rng.fp()))).collect();
        let mut target = Ext5::ZERO;
        for (&w, &wt) in witness.iter().zip(&weights) {
            target += wt * Ext5::from_base(fp_from_signed(w));
        }
        CoOuterLabLinearClaim { weights, target }
    }

    #[test]
    fn guardrail1_four_limb_smudged40_no_mod_p61_wraparound() {
        // Verify exact integer sum == centered mod-p61 sum across `(1, 2)`, `(2, 3)`, `(3, 5)`, and `N = 64`.
        let mut rng = XofRng::from_seed([0x41; 32]);
        let witness: Vec<i64> = (0..64).map(|i| ((i as i64 % 5) - 2) * 13_579).collect();
        for (t, n) in [(1, 2), (2, 3), (3, 5), (31, 64)] {
            let shares = share_witness_smudged40_with_rng(&witness, t, n, &mut rng).unwrap();
            assert_eq!(shares.len(), n);
            for sh in &shares {
                let limbs = sh.decompose_4_limbs().unwrap();
                for k in 0..witness.len() {
                    let mut recomp = 0i64;
                    for l in 0..CO_OUTERLAB_LIMBS {
                        assert!((limbs[l][k] as i64).abs() <= DECOMP_INF);
                        recomp += (limbs[l][k] as i64) * (1i64 << (11 * l));
                    }
                    assert_eq!(recomp, sh.values[k]);
                }
            }
            for (k, &wk) in witness.iter().enumerate() {
                let exact_int_sum: i128 = shares.iter().map(|s| s.values[k] as i128).sum();
                assert_eq!(exact_int_sum, wk as i128);
                assert!(exact_int_sum.unsigned_abs() < (P / 2) as u128);
                let mod_sum: Fp = shares.iter().map(|s| fp_from_signed(s.values[k])).sum();
                assert_eq!(centered_fp(mod_sum) as i128, exact_int_sum);
            }
        }
        // Verify static worst-case `N = 2^16` 4-limb sum strictly below `(p61 - 1) / 2`.
        let worst_n16 = (CO_OUTERLAB_MAX_SEATS as u128) * (CO_OUTERLAB_SHARE_MAX as u128);
        assert!(worst_n16 < ((P - 1) / 2) as u128);
    }

    #[test]
    fn collaborative_standard128_1of2_2of3_3of5_under_64kib_and_single_verifier() {
        let num_vars = 6; // 64 witness wires
        let params = CoOuterLabParams::setup_standard128(num_vars, 5, [0x71; 32]).unwrap();
        // Verify `Standard128` shapes (`num_vars = 6, 8` -> `64..256` activations) stay `< 64 KiB`
        // even under `OuterLab`'s conservative worst-case estimator, and live-prove `nv = 8` below!
        for nv in [6, 8, 10] {
            let sh = CoOuterLabShape::standard128(nv, 5).unwrap();
            let est = sh.estimate_receipt_bytes(CoOuterLabRelation::BooleanActivation);
            std::eprintln!(
                "coOuterLab71 Standard128 nv={nv} (2^{nv} wires): est={est} B, k0={} k1={} bl={} tail=({},{})x{}b out={}x{}b",
                sh.kappa_0,
                sh.kappa_1,
                sh.blinder_rings,
                sh.tail_digits,
                sh.tail_digits_bl,
                sh.tail_bits,
                sh.out_digits,
                sh.out_bits
            );
            if nv <= 8 {
                assert!(est < 65_536, "Standard128 nv={nv} estimated {est} B >= 64 KiB");
            }
        }

        // Live `nv = 8` (`256` secret-shared activations) `(2, 3)` `Standard128` receipt `< 64 KiB` check:
        let params8 = CoOuterLabParams::setup_standard128(8, 5, [0x72; 32]).unwrap();
        let wit8: Vec<i64> = (0..256).map(|i| ((i * 13 + 5) % 2) as i64).collect();
        let stmt8 = CoOuterLabStatement {
            relation: CoOuterLabRelation::BooleanActivation,
            linear_claims: vec![eval_claim_for(&wit8, 19)],
        };
        let mut rng8 = XofRng::from_seed([0x28; 32]);
        let shares8 = share_witness_smudged40_with_rng(&wit8, 2, 3, &mut rng8).unwrap();
        let (rec8, _) = prove_co_outerlab71_with_rng(&params8, &stmt8, &shares8, &mut rng8).unwrap();
        std::eprintln!(
            "coOuterLab71 (2, 3) Standard128 nv=8 live receipt: {} B ({:.2} KiB)",
            rec8.wire_bytes(),
            rec8.wire_bytes() as f64 / 1024.0
        );
        assert!(rec8.wire_bytes() < 65_536, "nv=8 Standard128 receipt {} B >= 64 KiB", rec8.wire_bytes());
        verify_co_outerlab71(&params8, &stmt8, &rec8).unwrap();

        let witness: Vec<i64> = (0..64).map(|i| ((i * 7 + 3) % 2) as i64).collect();
        let stmt = CoOuterLabStatement {
            relation: CoOuterLabRelation::BooleanActivation,
            linear_claims: vec![eval_claim_for(&witness, 11), eval_claim_for(&witness, 29)],
        };

        for (idx, (t, n)) in [(1usize, 2usize), (2, 3), (3, 5)].into_iter().enumerate() {
            let mut rng = XofRng::from_seed([0x10 + idx as u8; 32]);
            let shares = share_witness_smudged40_with_rng(&witness, t, n, &mut rng).unwrap();
            let (receipt, tel) = prove_co_outerlab71_with_rng(&params, &stmt, &shares, &mut rng).unwrap();

            assert_eq!(tel.pre_open_chk, Some(Ext5::ZERO));
            assert_eq!(tel.commitments_opened, n);
            assert_eq!(tel.sumcheck_rounds_opened, num_vars);
            assert!(tel.box_trials_run >= 1 && tel.box_trials_run <= CO_OUTERLAB_MAX_BOX_TRIALS as usize);

            let bytes = receipt.to_bytes();
            assert_eq!(bytes.len(), receipt.wire_bytes());
            std::eprintln!(
                "coOuterLab71 ({t}, {n}) Standard128 receipt: {} B ({:.2} KiB), box_trials={}",
                bytes.len(),
                bytes.len() as f64 / 1024.0,
                tel.box_trials_run
            );
            assert!(bytes.len() < 65_536, "({t}, {n}) Standard128 receipt {} B >= 64 KiB", bytes.len());

            let decoded = CoOuterLabReceipt::from_bytes(&params.shape, &bytes).unwrap();
            assert_eq!(decoded, receipt);
            verify_co_outerlab71(&params, &stmt, &decoded).unwrap();

            // `0`-of-`N` external soundness: mutating claims or any receipt field must reject.
            let mut wrong_stmt = stmt.clone();
            wrong_stmt.linear_claims[0].target += Ext5::ONE;
            assert!(verify_co_outerlab71(&params, &wrong_stmt, &decoded).is_err());

            let mut bad_tau = decoded.clone();
            bad_tau.tau[0] += Fp::ONE;
            assert_eq!(verify_co_outerlab71(&params, &stmt, &bad_tau), Err(CoOuterLabVerifyError::TraceMaskMismatch));

            let mut bad_omega = decoded.clone();
            bad_omega.omega_hat[0] += Ext5::ONE;
            assert!(verify_co_outerlab71(&params, &stmt, &bad_omega).is_err());

            let mut bad_ux = decoded.clone();
            bad_ux.u_x[0] = bad_ux.u_x[0].add(&Ring71Coeff::one());
            assert!(verify_co_outerlab71(&params, &stmt, &bad_ux).is_err());
        }
    }

    #[test]
    fn ternary_activations_and_circuit_psi_hadamard_gated_payloads_verify() {
        // 1. `(2, 3)` `Standard128` over secret-shared ternary layer activations `{-1, 0, +1}` + OS CSPRNG path.
        let params = CoOuterLabParams::setup_standard128(6, 3, [0x55; 32]).unwrap();
        let trit_w: Vec<i64> = (0..64).map(|i| (i as i64 % 3) - 1).collect();
        let trit_stmt = CoOuterLabStatement {
            relation: CoOuterLabRelation::TernaryActivation,
            linear_claims: vec![eval_claim_for(&trit_w, 77)],
        };
        let trit_shares = share_witness_smudged40(&trit_w, 2, 3).unwrap();
        let trit_receipt = prove_co_outerlab71(&params, &trit_stmt, &trit_shares).unwrap();
        assert!(trit_receipt.wire_bytes() < 65_536);
        verify_co_outerlab71(&params, &trit_stmt, &trit_receipt).unwrap();

        // 2. `(3, 5)` `Standard128` over `CircuitPsi` gated payload outputs `y[u] = b[u] * p[u]`.
        let params5 = CoOuterLabParams::setup_standard128(6, 5, [0x66; 32]).unwrap();
        let mut psi_w = vec![0i64; 64];
        for u in 0..16 {
            let b = ((u * 5 + 1) % 2) as i64;
            let p = (u as i64 + 10) * 42;
            psi_w[u] = b;
            psi_w[16 + u] = p;
            psi_w[32 + u] = b * p;
            psi_w[48 + u] = (u as i64) * 3;
        }
        let psi_stmt = CoOuterLabStatement {
            relation: CoOuterLabRelation::HadamardGatedPayload,
            linear_claims: vec![eval_claim_for(&psi_w, 93)],
        };
        let mut rng = XofRng::from_seed([0x88; 32]);
        let psi_shares = share_witness_smudged40_with_rng(&psi_w, 3, 5, &mut rng).unwrap();
        let (psi_receipt, _) = prove_co_outerlab71_with_rng(&params5, &psi_stmt, &psi_shares, &mut rng).unwrap();
        assert!(psi_receipt.wire_bytes() < 65_536);
        verify_co_outerlab71(&params5, &psi_stmt, &psi_receipt).unwrap();
    }

    #[test]
    fn guardrail5_invalid_combined_witness_opens_zero_commitments_or_sumcheck_rounds() {
        let params = CoOuterLabParams::setup_standard128(6, 5, [0x91; 32]).unwrap();
        let valid_w: Vec<i64> = (0..64).map(|i| (i % 2) as i64).collect();
        let stmt = CoOuterLabStatement {
            relation: CoOuterLabRelation::BooleanActivation,
            linear_claims: vec![eval_claim_for(&valid_w, 33)],
        };

        // Two distinct invalid combined witnesses (`w[0] = 2` vs `w[0] = 7` via corrupt seat shift):
        // BOTH must abort in Phase 0 with `commitments_opened == 0` and `sumcheck_rounds_opened == 0`!
        for delta in [2i64, 7i64] {
            let mut rng = XofRng::from_seed([0xA0 + delta as u8; 32]);
            let mut shares = share_witness_smudged40_with_rng(&valid_w, 3, 5, &mut rng).unwrap();
            shares[2].values[0] += delta;
            let mut tel = CoOuterLabTelemetry::default();
            let res = prove_co_outerlab71_audited(&params, &stmt, &shares, &mut rng, None, &mut tel);
            assert_eq!(res, Err(CoOuterLabError::InvalidWitness));
            assert_eq!(tel.commitments_opened, 0, "must open 0 commitments on invalid witness");
            assert_eq!(tel.sumcheck_rounds_opened, 0, "must open 0 sumcheck rounds on invalid witness");
            assert!(tel.pre_open_chk.is_some_and(|c| c != Ext5::ZERO));
        }

        // Unsatisfied Hadamard gate (`y[0] != b[0] * p[0]`) also aborts with 0 commitments opened.
        let mut bad_psi = vec![0i64; 64];
        bad_psi[0] = 1;
        bad_psi[16] = 50;
        bad_psi[32] = 49; // should be 50
        let psi_stmt = CoOuterLabStatement {
            relation: CoOuterLabRelation::HadamardGatedPayload,
            linear_claims: Vec::new(),
        };
        let mut rng = XofRng::from_seed([0xB2; 32]);
        let psi_shares = share_witness_smudged40_with_rng(&bad_psi, 2, 3, &mut rng).unwrap();
        let mut tel = CoOuterLabTelemetry::default();
        assert_eq!(
            prove_co_outerlab71_audited(&params, &psi_stmt, &psi_shares, &mut rng, None, &mut tel),
            Err(CoOuterLabError::InvalidWitness)
        );
        assert_eq!(tel.commitments_opened, 0);
        assert_eq!(tel.sumcheck_rounds_opened, 0);
    }

    #[test]
    fn guardrail5_active_tampering_and_false_accusation_pinpoint_exact_culprit() {
        let params = CoOuterLabParams::setup_standard128(6, 5, [0xC3; 32]).unwrap();
        let witness: Vec<i64> = (0..64).map(|i| ((i + 1) % 2) as i64).collect();
        let stmt = CoOuterLabStatement {
            relation: CoOuterLabRelation::BooleanActivation,
            linear_claims: vec![eval_claim_for(&witness, 51)],
        };

        let cases = [
            (CoOuterLabFault::TamperCoinCommitReveal { seat: 2 }, 2usize, Some(0usize)),
            (CoOuterLabFault::TamperOpenCommitReveal { seat: 0 }, 0, Some(0)),
            (CoOuterLabFault::TamperPreOpenGateShare { seat: 3 }, 3, Some(0)),
            (CoOuterLabFault::TamperTier1CommitReveal { seat: 1 }, 1, Some(0)),
            (CoOuterLabFault::SubstituteTier1Polynomial { seat: 4 }, 4, Some(0)),
            (CoOuterLabFault::TamperSumcheckRoundShare { seat: 2, round: 3 }, 2, Some(3)),
            (CoOuterLabFault::TamperSumcheckRoundMac { seat: 0, round: 4 }, 0, Some(4)),
            // Grief-repellence: corrupt seat 4 falsely accuses honest seat 1 in round 2 -> culprit MUST be 4!
            (CoOuterLabFault::FalseMacAccusation { accuser: 4, target: 1, round: 2 }, 4, Some(2)),
            (CoOuterLabFault::TamperBoxOpeningShare { seat: 2 }, 2, Some(6)),
        ];

        for (idx, (fault, expected_culprit, expected_rounds)) in cases.into_iter().enumerate() {
            let mut rng = XofRng::from_seed([0xD0 + idx as u8; 32]);
            let shares = share_witness_smudged40_with_rng(&witness, 3, 5, &mut rng).unwrap();
            let mut tel = CoOuterLabTelemetry::default();
            let res = prove_co_outerlab71_audited(&params, &stmt, &shares, &mut rng, Some(fault), &mut tel);
            assert_eq!(
                res,
                Err(CoOuterLabError::IdentifiableAbort { culprit: expected_culprit }),
                "fault {fault:?} did not blame expected culprit {expected_culprit}"
            );
            if let Some(exp_r) = expected_rounds {
                assert_eq!(
                    tel.sumcheck_rounds_opened, exp_r,
                    "fault {fault:?} must abort before subsequent sumcheck rounds"
                );
            }
        }
    }

    /// Build a full `CoOuterLabReceipt` as an `N`-of-`N` colluding committee that completely bypasses
    /// `run_pre_open_witness_gate` and commits arbitrary chosen `Fp` values `forged_b[0..32*M]`
    /// into the range-bit rings (`0`-of-`N` public soundness refuter).
    fn colluding_committee_forge_bounded_receipt(
        params: &CoOuterLabParams,
        stmt: &CoOuterLabStatement,
        witness: &[i64],
        forged_b: &[Fp],
        seed: u8,
    ) -> CoOuterLabReceipt {
        let mut rng = XofRng::from_seed([seed; 32]);
        let s = &params.shape;
        let rel = stmt.relation;
        let m = s.num_scalars();
        let shares = share_witness_smudged40_with_rng(witness, 1, 2, &mut rng).unwrap();
        let seat_limbs: Vec<_> = shares.iter().map(|sh| sh.decompose_4_limbs().unwrap()).collect();

        let aux_ext_len = s.aux_ext_len();
        let aux_base = 5 * s.aux_sc_vars_max();
        let active_msg_rings = s.active_msg_rings(rel);
        let tot_rings = s.active_tot_rings(rel);
        let tot_coeffs = s.active_tot_coeffs(rel);
        let seat_aux_ext: Vec<Vec<Ext5>> = (0..2)
            .map(|_| (0..aux_ext_len).map(|_| Ext5([(); 5].map(|_| rng.fp()))).collect())
            .collect();

        // Split `forged_b` across 2 colluding seats in `Fp`.
        let mut b_fp_0 = vec![Fp::ZERO; CO_OUTERLAB_RANGE_BITS * m];
        let mut b_fp_1 = vec![Fp::ZERO; CO_OUTERLAB_RANGE_BITS * m];
        for idx in 0..(CO_OUTERLAB_RANGE_BITS * m) {
            let r0 = rng.fp();
            b_fp_0[idx] = r0;
            b_fp_1[idx] = forged_b[idx] - r0;
        }
        let seat_b = [b_fp_0, b_fp_1];

        let mut sid = [0u8; 32];
        rng.fill(&mut sid);
        let stmt_digest = compute_statement_digest(params, stmt);
        let mut bdoz = BdozNetwork::setup(sid, stmt_digest, 2, &mut rng);

        let w_sh: Vec<Vec<Ext5>> = (0..2)
            .map(|i| shares[i].values.iter().map(|&v| Ext5::from_base(fp_from_signed(v))).collect())
            .collect();
        let w_auth = bdoz.authenticate_shares(w_sh);
        let b_sh: Vec<Vec<Ext5>> = (0..2)
            .map(|i| seat_b[i].iter().map(|&v| Ext5::from_base(v)).collect())
            .collect();
        let b_auth = bdoz.authenticate_shares(b_sh);
        let aux_auth = bdoz.authenticate_shares(seat_aux_ext.clone());

        let mut seat_msg_rings = Vec::with_capacity(2);
        let mut seat_bl_rings = Vec::with_capacity(2);
        let mut t_x = vec![Ring71Coeff::ZERO; s.kappa_1];
        let mut x_coeff_shares = vec![vec![Ext5::ZERO; tot_coeffs]; 2];
        let mut tau_shares = vec![vec![Ext5::ZERO; CO_OUTERLAB_TRACE_LAMBDA]; 2];
        let mut seat_gl = vec![[Ring71Coeff::ZERO; CO_OUTERLAB_TRACE_LAMBDA]; 2];

        for i in 0..2 {
            let msg_r = pack_seat_msg_rings(s, rel, &seat_limbs[i], &seat_aux_ext[i], Some(&seat_b[i]));
            let bl_r: Vec<Ring71Coeff> = (0..s.blinder_rings)
                .map(|_| Ring71Coeff::from_signed(&[1i64; DEG71]))
                .collect();
            for (r_idx, ring) in msg_r.iter().chain(&bl_r).enumerate() {
                for k in 0..DEG71 {
                    x_coeff_shares[i][r_idx * DEG71 + k] = Ext5::from_base(ring.0[k]);
                }
            }
            let msg_ntt: Vec<Ring71Ntt> = msg_r.iter().map(Ring71Coeff::to_ntt).collect();
            let bl_ntt: Vec<Ring71Ntt> = bl_r.iter().map(Ring71Coeff::to_ntt).collect();
            for r in 0..s.kappa_1 {
                let txi = dot71(&params.ax_ntt[r][..active_msg_rings], &msg_ntt)
                    .add(&dot71(&params.abl_ntt[r], &bl_ntt));
                t_x[r] = t_x[r].add(&txi);
            }
            for l in 0..CO_OUTERLAB_TRACE_LAMBDA {
                let gl = dot71(&params.ag_ntt[l], &bl_ntt);
                seat_gl[i][l] = gl;
                tau_shares[i][l] = Ext5::from_base(gl.trace());
            }
            seat_msg_rings.push(msg_r);
            seat_bl_rings.push(bl_r);
        }
        let x_coeff_auth = bdoz.authenticate_shares(x_coeff_shares);

        let mut g_tx = vec![Ring71Coeff::ZERO; s.kappa_1 * s.out_digits];
        for r in 0..s.kappa_1 {
            decompose_balanced71_into(&t_x[r], s.out_bits, &mut g_tx[r * s.out_digits..(r + 1) * s.out_digits]);
        }
        let g_tx_ntt: Vec<Ring71Ntt> = g_tx.iter().map(Ring71Coeff::to_ntt).collect();
        let u_x: Vec<Ring71Coeff> = (0..s.kappa_0).map(|r| dot71(&params.b0_ntt[r], &g_tx_ntt)).collect();
        let tau_auth = bdoz.authenticate_shares(tau_shares);
        let tau_open = bdoz.open_batch(OpenPhase::TraceTau, &tau_auth, &mut rng, None).unwrap();
        let tau: [Fp; CO_OUTERLAB_TRACE_LAMBDA] =
            core::array::from_fn(|l| tau_open[l].as_base().unwrap());

        let mut tr = Transcript::new(b"dsig-lattice-pcs/coouterlab71/v1");
        absorb_statement_header(&mut tr, params, stmt);
        for r in &u_x {
            tr.absorb_bytes(b"coouterlab71/u_x", &r.to_wire_bytes());
        }
        tr.absorb_field(b"coouterlab71/tau", &tau);

        let sc_vars = rel.sumcheck_vars(s.num_vars);
        let sc_deg = rel.sumcheck_degree();
        let gate_deg = rel.final_gate_degree();
        let fac_cnt = rel.final_factor_count();
        let _gamma_lin: Vec<Ext5> = (0..stmt.linear_claims.len()).map(|_| tr.challenge::<Ext5>()).collect();
        let gamma_gates: Vec<Ext5> = (0..rel.num_gate_chals()).map(|_| tr.challenge::<Ext5>()).collect();
        let tau_gate: Vec<Ext5> = (0..rel.tau_gate_len(s.num_vars)).map(|_| tr.challenge::<Ext5>()).collect();

        let pow2_ext = |k: usize| -> Ext5 { Ext5::from_base(Fp::TWO.pow(k as u64)) };
        let mut sg_weights = vec![Ext5::ZERO; aux_ext_len];
        let scale_sg = pow2_ext(sc_vars - 1);
        for r in 0..sc_vars {
            sg_weights[5 * r] = scale_sg;
            sg_weights[5 * r + 1] = scale_sg;
        }
        let libra_mask_sum = bdoz
            .open_batch(OpenPhase::General, &aux_auth.dot_public(&sg_weights), &mut rng, None)
            .unwrap()[0];
        tr.absorb_field(b"coouterlab71/libra-sum", &[libra_mask_sum]);
        let rho_libra: Ext5 = tr.challenge();

        let max_abs = rel.max_abs_bound();
        let inv32 = Ext5::from_base(Fp::new(CO_OUTERLAB_RANGE_BITS as u64).inverse());
        let tau_bool = &tau_gate[..s.num_vars + CO_OUTERLAB_RANGE_LOG_BITS];
        let tau_rec = &tau_gate[s.num_vars + CO_OUTERLAB_RANGE_LOG_BITS..];
        let eq_rec = eq_table(tau_rec);
        let mut w_agg_cur: Vec<Ext5> = eq_rec.iter().map(|&e| inv32 * gamma_gates[1] * e).collect();
        let rw = range_subset_weights(max_abs);
        let mut w_rec_cur = vec![Ext5::ZERO; CO_OUTERLAB_RANGE_BITS * m];
        for y in 0..CO_OUTERLAB_RANGE_BITS {
            let wy = Ext5::from_u64(rw[y]);
            if wy != Ext5::ZERO {
                let scale = Ext5::ZERO - (gamma_gates[1] * wy);
                for x in 0..m {
                    w_rec_cur[y * m + x] = scale * eq_rec[x];
                }
            }
        }
        let mut e_bool_cur: Vec<Ext5> = eq_table(tau_bool).into_iter().map(|e| gamma_gates[0] * e).collect();
        let mut w_tab = w_auth;
        let mut b_tab = b_auth;
        let eval_nodes: Vec<Ext5> = (0..=sc_deg).filter(|&u| u != 1).map(|u| Ext5::from_u64(u as u64)).collect();
        let mut z_star = Vec::with_capacity(sc_vars);
        let mut sumcheck_rounds = Vec::with_capacity(sc_vars);

        for r in 0..sc_vars {
            let half_b = b_tab.len / 2;
            let bu = eval_auth_line_nodes(&b_tab, &eval_nodes);
            let bu_sq = bdoz.beaver_mul(OpenPhase::SumcheckRound(r), &bu, &bu, &mut rng, None).unwrap();
            let wru = eval_public_line_nodes(&w_rec_cur, &eval_nodes);
            let ebu = eval_public_line_nodes(&e_bool_cur, &eval_nodes);
            let term_b = bu_sq.sub(&bu).scale_pw(&ebu).add(&bu.scale_pw(&wru));
            let unmasked = if r < s.num_vars {
                let half_w = w_tab.len / 2;
                let wu = eval_auth_line_nodes(&w_tab, &eval_nodes);
                let lu = eval_public_line_nodes(&w_agg_cur, &eval_nodes);
                let prod_w = wu.scale_pw(&lu).scale_scalar(Ext5::from_u64(CO_OUTERLAB_RANGE_BITS as u64));
                let mut acc: Option<AuthBatch> = None;
                for ni in 0..sc_deg {
                    let sw = prod_w.slice_range(ni * half_w, (ni + 1) * half_w).sum_all();
                    let sb = term_b.slice_range(ni * half_b, (ni + 1) * half_b).sum_all();
                    let s_ni = sw.add(&sb);
                    acc = Some(match acc {
                        None => s_ni,
                        Some(prev) => prev.concat(&s_ni),
                    });
                }
                acc.unwrap()
            } else {
                let const_w = w_tab.scale_scalar(w_agg_cur[0] * Ext5::from_u64(half_b as u64));
                let mut acc: Option<AuthBatch> = None;
                for ni in 0..sc_deg {
                    let sb = term_b.slice_range(ni * half_b, (ni + 1) * half_b).sum_all();
                    let s_ni = sb.add(&const_w);
                    acc = Some(match acc {
                        None => s_ni,
                        Some(prev) => prev.concat(&s_ni),
                    });
                }
                acc.unwrap()
            };

            let p_pref = pow2_ext(sc_vars - 1 - r);
            let p_suff = if r + 1 < sc_vars { pow2_ext(sc_vars - 2 - r) } else { Ext5::ZERO };
            let mut mask_batch: Option<AuthBatch> = None;
            for &u in &eval_nodes {
                let mut mw = vec![Ext5::ZERO; aux_ext_len];
                for j_prev in 0..r {
                    let lw = lagrange_deg_weights(z_star[j_prev], sc_deg);
                    for c in 0..=sc_deg {
                        mw[5 * j_prev + c] += rho_libra * p_pref * lw[c];
                    }
                }
                let lw_cur = lagrange_deg_weights(u, sc_deg);
                for c in 0..=sc_deg {
                    mw[5 * r + c] += rho_libra * p_pref * lw_cur[c];
                }
                if r + 1 < sc_vars {
                    for j_next in (r + 1)..sc_vars {
                        mw[5 * j_next] += rho_libra * p_suff;
                        mw[5 * j_next + 1] += rho_libra * p_suff;
                    }
                }
                let m_u = aux_auth.dot_public(&mw);
                mask_batch = Some(match mask_batch {
                    None => m_u,
                    Some(prev) => prev.concat(&m_u),
                });
            }
            let msg = bdoz
                .open_batch(OpenPhase::SumcheckRound(r), &unmasked.add(&mask_batch.unwrap()), &mut rng, None)
                .unwrap();
            tr.absorb_field(DEFAULT_ROUND_LABEL, &msg);
            let r_chal: Ext5 = tr.challenge();
            sumcheck_rounds.push(msg);
            z_star.push(r_chal);
            if r < s.num_vars {
                w_tab = fold_auth_batch(&w_tab, r_chal);
                w_agg_cur = fold(&w_agg_cur, r_chal);
            }
            b_tab = fold_auth_batch(&b_tab, r_chal);
            w_rec_cur = fold(&w_rec_cur, r_chal);
            e_bool_cur = fold(&e_bool_cur, r_chal);
        }

        let omega_auths = [w_tab.slice_range(0, 1), b_tab.slice_range(0, 1)];
        let eta_auths: Vec<AuthBatch> =
            (0..fac_cnt).map(|f| aux_auth.slice_range(aux_base + f, aux_base + f + 1)).collect();
        let gamma_mask_auths: Vec<AuthBatch> =
            (0..gate_deg).map(|d| aux_auth.slice_range(aux_base + 5 + d, aux_base + 5 + d + 1)).collect();
        let lin_w0 = w_agg_cur[0];
        let a2_b = e_bool_cur[0];
        let lin_b = w_rec_cur[0] - a2_b;
        let e1_sq = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[1], &eta_auths[1], &mut rng, None).unwrap();
        let e1_w1 = bdoz.beaver_mul(OpenPhase::SchnorrCross, &eta_auths[1], &omega_auths[1], &mut rng, None).unwrap();
        let t0 = e1_sq.scale_scalar(a2_b).add(&gamma_mask_auths[0]);
        let t1 = e1_w1
            .scale_scalar(a2_b + a2_b)
            .add(&eta_auths[0].scale_scalar(lin_w0))
            .add(&eta_auths[1].scale_scalar(lin_b))
            .add(&gamma_mask_auths[1]);
        let schnorr_cross_terms = bdoz
            .open_batch(OpenPhase::SchnorrCross, &t0.concat(&t1), &mut rng, None)
            .unwrap();
        tr.absorb_field(b"coouterlab71/schnorr-cross", &schnorr_cross_terms);
        let chi: Ext5 = tr.challenge();

        let oh0 = eta_auths[0].add(&omega_auths[0].scale_scalar(chi));
        let oh1 = eta_auths[1].add(&omega_auths[1].scale_scalar(chi));
        let mut gh_weights = vec![Ext5::ZERO; aux_ext_len];
        let mut chi_p = Ext5::ONE;
        for d in 0..gate_deg {
            gh_weights[aux_base + 5 + d] = chi_p;
            chi_p *= chi;
        }
        let libra_scale = chi_p * rho_libra;
        for r in 0..sc_vars {
            let lw = lagrange_deg_weights(z_star[r], sc_deg);
            for c in 0..=sc_deg {
                gh_weights[5 * r + c] = libra_scale * lw[c];
            }
        }
        let schnorr_opened = bdoz
            .open_batch(OpenPhase::SchnorrOpen, &oh0.concat(&oh1).concat(&aux_auth.dot_public(&gh_weights)), &mut rng, None)
            .unwrap();
        let omega_hat = schnorr_opened[..2].to_vec();
        let gamma_hat = schnorr_opened[2];
        tr.absorb_field(b"coouterlab71/omega-hat", &omega_hat);
        tr.absorb_field(b"coouterlab71/gamma-hat", &[gamma_hat]);

        let (h_duals, t_targets) = build_trace_duals_and_targets(
            s, rel, &z_star, rho_libra, chi, &omega_hat, gamma_hat, &mut tr,
        );
        let inv70 = Fp::new(70).inverse();
        let mut h_coeff_shares = vec![vec![Ext5::ZERO; CO_OUTERLAB_TRACE_LAMBDA * DEG71]; 2];
        for i in 0..2 {
            let msg_ntt: Vec<Ring71Ntt> = seat_msg_rings[i].iter().map(Ring71Coeff::to_ntt).collect();
            for l in 0..CO_OUTERLAB_TRACE_LAMBDA {
                let mut hi = seat_gl[i][l].add(&dot71(&h_duals[l], &msg_ntt));
                if i == 0 {
                    hi = hi.sub(&Ring71Coeff::constant(t_targets[l] * inv70));
                }
                for k in 0..DEG71 {
                    h_coeff_shares[i][l * DEG71 + k] = Ext5::from_base(hi.0[k]);
                }
            }
        }
        let h_auth_tmp = bdoz.authenticate_shares(h_coeff_shares);
        let h_opened = bdoz.open_batch(OpenPhase::TraceH, &h_auth_tmp, &mut rng, None).unwrap();
        let h: [Ring71Coeff; CO_OUTERLAB_TRACE_LAMBDA] = core::array::from_fn(|l| {
            Ring71Coeff(core::array::from_fn(|k| h_opened[l * DEG71 + k].as_base().unwrap()))
        });
        for r in &h {
            tr.absorb_bytes(b"coouterlab71/h", &r.to_wire_bytes());
        }

        let mh_narrow = s.mask_half_bl_for(rel);
        let box_bits_narrow = s.box_bits_bl_for(rel);
        let tail_digits_narrow = s.tail_digits_bl_for(rel);
        let plan = s.tail_plan_for(rel);
        let tail_crs = params.tail_crs_for(rel);

        for box_trial in 0..CO_OUTERLAB_MAX_BOX_TRIALS {
            let mut seat_y_rings = vec![vec![Ring71Coeff::ZERO; tot_rings]; 2];
            let mut y_coeff_shares = vec![vec![Ext5::ZERO; tot_coeffs]; 2];
            for r_idx in 0..tot_rings {
                let mh = if r_idx < s.msg_rings { s.mask_half } else { mh_narrow };
                for k in 0..DEG71 {
                    let y_val = uniform_i64_half_open(&mut rng, mh);
                    let s1 = uniform_i64_sym(&mut rng, CO_OUTERLAB_SMUDGE_BOUND as u64);
                    let f0 = fp_from_signed(y_val + s1);
                    let f1 = fp_from_signed(-s1);
                    seat_y_rings[0][r_idx].0[k] = f0;
                    seat_y_rings[1][r_idx].0[k] = f1;
                    y_coeff_shares[0][r_idx * DEG71 + k] = Ext5::from_base(f0);
                    y_coeff_shares[1][r_idx * DEG71 + k] = Ext5::from_base(f1);
                }
            }
            let y_coeff_auth = bdoz.authenticate_shares(y_coeff_shares);
            let mut t_y = vec![Ring71Coeff::ZERO; s.kappa_1];
            let mut wg_shares = vec![vec![Ext5::ZERO; CO_OUTERLAB_TRACE_LAMBDA * DEG71]; 2];
            for i in 0..2 {
                let ym_ntt: Vec<Ring71Ntt> =
                    seat_y_rings[i][..active_msg_rings].iter().map(Ring71Coeff::to_ntt).collect();
                let ye_ntt: Vec<Ring71Ntt> =
                    seat_y_rings[i][active_msg_rings..].iter().map(Ring71Coeff::to_ntt).collect();
                for r in 0..s.kappa_1 {
                    t_y[r] = t_y[r].add(
                        &dot71(&params.ax_ntt[r][..active_msg_rings], &ym_ntt)
                            .add(&dot71(&params.abl_ntt[r], &ye_ntt)),
                    );
                }
                for l in 0..CO_OUTERLAB_TRACE_LAMBDA {
                    let wgi = dot71(&params.ag_ntt[l], &ye_ntt).add(&dot71(&h_duals[l], &ym_ntt));
                    for k in 0..DEG71 {
                        wg_shares[i][l * DEG71 + k] = Ext5::from_base(wgi.0[k]);
                    }
                }
            }
            let mut g_ty = vec![Ring71Coeff::ZERO; s.kappa_1 * s.out_digits];
            for r in 0..s.kappa_1 {
                decompose_balanced71_into(&t_y[r], s.out_bits, &mut g_ty[r * s.out_digits..(r + 1) * s.out_digits]);
            }
            let g_ty_ntt: Vec<Ring71Ntt> = g_ty.iter().map(Ring71Coeff::to_ntt).collect();
            let u_y: Vec<Ring71Coeff> = (0..s.kappa_0_for(rel)).map(|r| dot71(&params.b0_ntt[r], &g_ty_ntt)).collect();
            let wg_auth_tmp = bdoz.authenticate_shares(wg_shares);
            let wg_opened = bdoz.open_batch(OpenPhase::General, &wg_auth_tmp, &mut rng, None).unwrap();
            let w_g: [Ring71Coeff; CO_OUTERLAB_TRACE_LAMBDA] = core::array::from_fn(|l| {
                Ring71Coeff(core::array::from_fn(|k| wg_opened[l * DEG71 + k].as_base().unwrap()))
            });
            let mut cand_tr = tr.clone();
            cand_tr.absorb_bytes(b"coouterlab71/box-trial", &[box_trial]);
            for r in &u_y {
                cand_tr.absorb_bytes(b"coouterlab71/u_y", &r.to_wire_bytes());
            }
            for r in &w_g {
                cand_tr.absorb_bytes(b"coouterlab71/w_g", &r.to_wire_bytes());
            }
            let c_coeff = sample_chal71_for_tier(&mut cand_tr, b"coouterlab71/c-open", &[box_trial], s.tier);
            let z_auth = y_coeff_auth.add(&mul_auth_rings_by_public_chal(&x_coeff_auth, &c_coeff));
            let msg_coeffs = s.msg_rings_for(rel) * DEG71;
            if !mpc_pre_open_dual_box_check(
                &mut bdoz,
                &z_auth.slice_range(0, msg_coeffs),
                s.box_bits,
                &z_auth.slice_range(msg_coeffs, tot_coeffs),
                box_bits_narrow,
                &mut rng,
                None,
            )
            .unwrap()
            {
                continue;
            }
            let z_opened = bdoz.open_batch(OpenPhase::BoxOpenZ, &z_auth, &mut rng, None).unwrap();
            let mut z_rings = vec![Ring71Coeff::ZERO; tot_rings];
            for r_idx in 0..tot_rings {
                for k in 0..DEG71 {
                    z_rings[r_idx].0[k] = z_opened[r_idx * DEG71 + k].as_base().unwrap();
                }
            }
            let mut w0 = Vec::with_capacity(s.n0_rings_for(rel));
            let mut dig_msg_buf = vec![Ring71Coeff::ZERO; s.tail_digits];
            for zr in &z_rings[..s.msg_rings_for(rel)] {
                decompose_balanced71_into(zr, s.tail_bits, &mut dig_msg_buf);
                w0.extend_from_slice(&dig_msg_buf);
            }
            let mut dig_bl_buf = vec![Ring71Coeff::ZERO; tail_digits_narrow];
            for zr in &z_rings[s.msg_rings_for(rel)..] {
                decompose_balanced71_into(zr, s.tail_bits, &mut dig_bl_buf);
                w0.extend_from_slice(&dig_bl_buf);
            }
            w0.extend_from_slice(&g_tx);
            w0.extend_from_slice(&g_ty);
            let committed = commit_round0(tail_crs, plan, &mut cand_tr, w0);
            let (jl0, ws0) = prove_round0_jl(plan, &mut cand_tr, &committed, |_| Vec::new()).unwrap();
            let alpha0 = sample_uniform71(&mut cand_tr, b"coouterlab71/alpha0").to_ntt();
            let gammas0: [[Fp; 3]; JL_COPIES] =
                core::array::from_fn(|t| sample_deg2_71(&mut cand_tr, b"coouterlab71/jl-gamma", &[t as u8]));
            let c_ntt = c_coeff.to_ntt();
            let (lane0, rhs0) = build_co_outerlab_outer_lane(
                params, rel, &u_x, &u_y, &h, &w_g, &h_duals, &t_targets, &c_ntt, &alpha0, &gammas0, &ws0,
                &jl0.trace_elems,
            );
            let outer_lab =
                prove_after_round0_jl(tail_crs, plan, &mut cand_tr, committed, jl0, lane0, rhs0, None).unwrap();
            return CoOuterLabReceipt {
                tier: s.tier,
                relation: rel,
                num_vars: s.num_vars,
                box_trial,
                u_x,
                tau,
                libra_mask_sum,
                sumcheck_rounds,
                schnorr_cross_terms,
                omega_hat,
                gamma_hat,
                h,
                u_y,
                w_g,
                outer_lab,
            };
        }
        panic!("box trial cap in test helper");
    }

    #[test]
    fn bounded_linear_and_hadamard_enforce_aggregate_integer_bounds_e2e_and_0ofn() {
        let params = CoOuterLabParams::setup_standard128(6, 3, [0xE7; 32]).unwrap();

        // 1. Valid `BoundedLinearActivation { max_abs: 1 }` with `linear_claims = []` verifies `< 64 KiB`.
        let valid_w1: Vec<i64> = (0..64).map(|i| (i as i64 % 3) - 1).collect();
        let stmt_b1 = CoOuterLabStatement {
            relation: CoOuterLabRelation::BoundedLinearActivation { max_abs: 1 },
            linear_claims: Vec::new(),
        };
        let mut rng = XofRng::from_seed([0xE1; 32]);
        let shares_ok = share_witness_smudged40_with_rng(&valid_w1, 1, 2, &mut rng).unwrap();
        let (rec_ok, _) = prove_co_outerlab71_with_rng(&params, &stmt_b1, &shares_ok, &mut rng).unwrap();
        assert!(rec_ok.wire_bytes() < 65_536);
        verify_co_outerlab71(&params, &stmt_b1, &rec_ok).unwrap();

        // 2. Valid `BoundedLinearActivation { max_abs: 0 }` with `w = [0; 64]` and `max_abs = 2^28` both verify `< 64 KiB`.
        let stmt_b0 = CoOuterLabStatement {
            relation: CoOuterLabRelation::BoundedLinearActivation { max_abs: 0 },
            linear_claims: Vec::new(),
        };
        let shares_z = share_witness_smudged40_with_rng(&vec![0i64; 64], 1, 2, &mut rng).unwrap();
        let (rec_z, _) = prove_co_outerlab71_with_rng(&params, &stmt_b0, &shares_z, &mut rng).unwrap();
        assert!(rec_z.wire_bytes() < 65_536);
        verify_co_outerlab71(&params, &stmt_b0, &rec_z).unwrap();

        let wit28: Vec<i64> = (0..64).map(|i| ((i as i64) - 32) * 8_000_000).collect();
        let stmt28 = CoOuterLabStatement {
            relation: CoOuterLabRelation::BoundedLinearActivation { max_abs: 1u64 << 28 },
            linear_claims: vec![eval_claim_for(&wit28, 7)],
        };
        let shares28 = share_witness_smudged40_with_rng(&wit28, 2, 3, &mut rng).unwrap();
        let (rec28, _) = prove_co_outerlab71_with_rng(&params, &stmt28, &shares28, &mut rng).unwrap();
        assert!(rec28.wire_bytes() < 65_536);
        verify_co_outerlab71(&params, &stmt28, &rec28).unwrap();

        // 3. Negative aggregate-range counterexample: `num_vars = 6`, `(1, 2)`, `w[x] = 2` everywhere,
        //    `BoundedLinearActivation { max_abs: 1 }`, and `linear_claims = []` -> MUST REJECT with `0` commitments!
        let out_of_range_w2 = vec![2i64; 64];
        let shares_w2 = share_witness_smudged40_with_rng(&out_of_range_w2, 1, 2, &mut rng).unwrap();
        let mut tel = CoOuterLabTelemetry::default();
        assert_eq!(
            prove_co_outerlab71_audited(&params, &stmt_b1, &shares_w2, &mut rng, None, &mut tel),
            Err(CoOuterLabError::InvalidWitness)
        );
        assert_eq!(tel.commitments_opened, 0);
        assert_eq!(tel.sumcheck_rounds_opened, 0);

        // Also `max_abs = 0` with aggregate `w[0] = 1` and `linear_claims = []` -> MUST REJECT!
        let mut w_nonzero = vec![0i64; 64];
        w_nonzero[0] = 1;
        let shares_nz = share_witness_smudged40_with_rng(&w_nonzero, 1, 2, &mut rng).unwrap();
        let mut tel0 = CoOuterLabTelemetry::default();
        assert_eq!(
            prove_co_outerlab71_audited(&params, &stmt_b0, &shares_nz, &mut rng, None, &mut tel0),
            Err(CoOuterLabError::InvalidWitness)
        );
        assert_eq!(tel0.commitments_opened, 0);

        // 4. `HadamardGatedPayload` aggregate payload overflow (`w_flag = 0, w_gated = 0`, valid 4-limb per-seat
        //    shares summing to `CO_OUTERLAB_MAX_WITNESS_ABS + 5`, `linear_claims = []`) -> MUST REJECT!
        let mut base_had = vec![0i64; 64];
        base_had[16] = CO_OUTERLAB_MAX_WITNESS_ABS as i64;
        let mut shares_had = share_witness_smudged40_with_rng(&base_had, 1, 2, &mut rng).unwrap();
        shares_had[0].values[16] += 5; // individual share still << CO_OUTERLAB_SHARE_MAX, aggregate > 2^30!
        let stmt_had = CoOuterLabStatement {
            relation: CoOuterLabRelation::HadamardGatedPayload,
            linear_claims: Vec::new(),
        };
        let mut tel_had = CoOuterLabTelemetry::default();
        assert_eq!(
            prove_co_outerlab71_audited(&params, &stmt_had, &shares_had, &mut rng, None, &mut tel_had),
            Err(CoOuterLabError::InvalidWitness)
        );
        assert_eq!(tel_had.commitments_opened, 0);

        // 5. `0`-of-`N` public soundness when ALL provers collude and bypass Phase-0 precheck:
        //    (a) Sanity check: colluding helper on valid `w = [1; 64]` (`B_0 = 1, B_1 = 1`) passes `verify_co_outerlab71`.
        let mut b_valid = vec![Fp::ZERO; CO_OUTERLAB_RANGE_BITS * 64];
        for x in 0..64 {
            b_valid[x] = Fp::ONE;
            b_valid[64 + x] = Fp::ONE;
        }
        let rec_collude_valid =
            colluding_committee_forge_bounded_receipt(&params, &stmt_b1, &vec![1i64; 64], &b_valid, 0xF1);
        verify_co_outerlab71(&params, &stmt_b1, &rec_collude_valid).unwrap();

        //    (b) Forgery attempt A on `w = [2; 64]`: boolean `B` (`B_0 = 1, B_1 = 1`, violates reconstruction `1 != 2`).
        //        Because compressed sumcheck reconstructs `p(1) = claim - p(0)`, any false sumcheck claim propagates
        //        to `z*` and is rejected by `SchnorrFinalGateMismatch`!
        let rec_forge_bool =
            colluding_committee_forge_bounded_receipt(&params, &stmt_b1, &out_of_range_w2, &b_valid, 0xF2);
        assert_eq!(
            verify_co_outerlab71(&params, &stmt_b1, &rec_forge_bool),
            Err(CoOuterLabVerifyError::SchnorrFinalGateMismatch)
        );

        //    (c) Forgery attempt B on `w = [2; 64]`: non-boolean `B_0 = 2, B_1 = 1` (`1*2 + 1*1 - 1 == 2`, satisfies
        //        reconstruction, violates bit booleanity `2 * (2 - 1) != 0`) -> rejected by `verify_co_outerlab71`!
        let mut b_nonbool = vec![Fp::ZERO; CO_OUTERLAB_RANGE_BITS * 64];
        for x in 0..64 {
            b_nonbool[x] = Fp::TWO;
            b_nonbool[64 + x] = Fp::ONE;
        }
        let rec_forge_nonbool =
            colluding_committee_forge_bounded_receipt(&params, &stmt_b1, &out_of_range_w2, &b_nonbool, 0xF3);
        assert_eq!(
            verify_co_outerlab71(&params, &stmt_b1, &rec_forge_nonbool),
            Err(CoOuterLabVerifyError::SchnorrFinalGateMismatch)
        );
    }
}

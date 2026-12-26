//! The hiding mode of the PIOP for any [`PiopDescriptor`]: `Libra` univariate-sum sumcheck masking,
//! hypercube column blinding and the hiding mode of `dsig-whir`. It is designed to be
//! honest-verifier zero-knowledge; **no composed zero-knowledge theorem exists**.
//!
//! What is proved, per component:
//! * The Libra-masked sumcheck (the algebra is [`dsig_field::libra`]): Lean has a simulator
//!   bijection at fixed coins, relative to a shared final value
//!   (`Dsig.Crypto.HalfDimRingSwitch.libra_masked_sumcheck_simulator_bijection`).
//! * The column blinding and the blinded denominator inverses of the fractional sum: no
//!   theorem.
//! * The hiding of `dsig-whir`: not stated in Lean.
//! * The composition of these into one simulator for the whole transcript: not proved.
//!
//! Soundness of [`verify_zk`] is likewise not proved against `Dsig.Ir.Sat` (the theorem-chain
//! action list in `notes/theorem-chain.md`, item 3).
//!
//! # Why PCS-only masking was insufficient
//!
//! Plain [`crate::prove`] sends unmasked sumcheck round evaluations, unmasked column evaluations at
//! challenge points, and unmasked per-table LogUp-GKR intermediate/root fractions (which evaluate
//! each table's witness rational generating function in the clear).
//!
//! # The construction (`prove_zk` / `verify_zk`)
//!
//! 1. **Hypercube column blinding** extends an `n`-variable column to
//!    `m = max(n + 2, 5)` variables. Its first `2^n` cells contain the witness. Each
//!    remaining cell is independently uniform in the base field. This reserves at least
//!    24 base-field blinders for up to three extension-field openings (15 scalar equations).
//!    The prover checks full base-field row rank on the actual joint opening points before release.
//! 2. **Committed Libra Univariate-Sum Masks (`[XZZPS19]`)**: For every sumcheck of `m` rounds and
//!    padded degree `d_zk = 2^ell - 1`, a random univariate-sum mask `G(X_0, ..., X_{m-1}) =
//!    sum_{i=0..m-1} g_i(X_i)` is committed in Round 1 inside a single hiding WHIR oracle via
//!    `g_i(X) = H_i~(X, X^2, ..., X^(2^(ell-1)), 0, ...)`. The prover sends `S_G = sum_{x} G(x)`,
//!    draws `rho != 0`, and runs sumcheck on `F + rho * G`, making every round message uniform and
//!    witness-independent. The proof then carries one `E` value `g_i(r_i)` per round, and each is
//!    bound to the commitment by a single WHIR claim (see [`libra_claim`]).
//! 3. **Zero-Leakage Cross-Table Fractional Sum**: After `(alpha, beta)` are drawn, the prover
//!    commits blinded denominator inverses `psi_hat(x, z)` (`psi_hat(x, 0) = q(x)^-1`,
//!    random off that face), one per group of at most [`psi_group_size`] bus terms of a
//!    table, `q` the product of the group's denominators ([`PsiGroups`]), checks
//!    `row_selector(z) (q * psi_hat - 1) = 0` per table (enforcing both `q(x) != 0` and exact
//!    inversion), and runs **one** Libra-masked global
//!    sumcheck over `{0,1}^(n_max + 2)` across all fractional channels simultaneously, revealing
//!    zero per-table sums and zero intermediate GKR tree layers.
//! 4. **Second phase** (a descriptor with a [`crate::ir::SecondPhase`]): after the batch
//!    commitment, which holds only the first-phase committed columns, the transcript absorbs bytes
//!    the caller supplies (another proof's commitment), draws the second-phase challenge `c`,
//!    absorbs the second-phase public columns (the verifier's caller computes them from `c`; they
//!    are never read from the proof) and a second hiding commitment to the second-phase committed
//!    columns, blinded like the batch. The descriptor selects a joint or separate WHIR opening
//!    for the second commitment. The prover is resumable
//!    ([`commit_zk`], [`ZkCommitted::draw_phase2`], [`ZkPhase2::finish`]); the verifier is
//!    [`verify_zk2_closed`]. The interactive statement is
//!    `Dsig.Piop.Verifier.piop_sound_phase2` (for the plain PIOP's run structure: first-phase
//!    columns fixed before `c`, second-phase ones any function of it); the transcript order is the
//!    Lean model's (`Dsig.Piop.ZkVerifier.phase2Z`). That model uses `n + 2` variables per
//!    column, so its table geometry corresponds to this implementation for `n >= 3`.

use dsig_field::libra::{self, LIMB_SLOT_VARS, LibraRounds, LimbMaskBank, limb_mask_opening_point, power_mask_degree};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, line_round_evals_by};
use dsig_field::{Ext5, Fp, Transcript, memstat, poly};
use dsig_whir::pair::{PairParams, PairProof};
use dsig_whir::{Commitment as WhirCommitment, SecurityTier, WhirError, WhirParams, WhirProof, column_vars};

use crate::ir::ColumnKind;
use crate::oracle::KeccakObligation;
use crate::protocol::{self, Schedule};
use crate::witness::{Phase2Public, PublicInputs, Witness, WitnessError};

mod ring71_tail;
mod unified;
pub use ring71_tail::Ring71TailProof;
pub(crate) use unified::LINKED_PSI_GROUP;
pub use unified::{CollapseProof, InnerProdProof, ProdCollapseProof, UnifiedLinkedProof};

const MIN_WHIR_VARS: usize = 10;
const MIN_BLINDED_ROW_VARS: usize = 3;

/// Number of variables in a committed witness column or inverse limb, including its blinding face.
pub fn blinded_column_vars(log_rows: usize) -> usize {
    log_rows.max(MIN_BLINDED_ROW_VARS) + 2
}

/// Check a sufficient minor of the joint evaluation map at the actual challenges.
/// Each of the three nonzero top-bit faces contributes eight independent base
/// cells (low three bits free, intermediate coordinates zero). Rank on these
/// cells alone suffices to hide an arbitrary change to all original rows.
fn opening_masks_span(points: &[Vec<Ext5>]) -> bool {
    const SCALARS: usize = 5;
    const MAX_POINTS: usize = 3;
    const CELLS: usize = 24;
    if points.len() > MAX_POINTS {
        return false;
    }
    let equations = SCALARS * points.len();
    let mut matrix = [[Fp::ZERO; CELLS]; MAX_POINTS * SCALARS];
    for (i, pt) in points.iter().enumerate() {
        if pt.len() < 5 {
            return false;
        }
        let high = pt.len() - 2;
        let low_weights = poly::eq_table(&pt[..3]);
        let fixed = pt[3..high].iter().fold(Ext5::ONE, |w, &x| w * (Ext5::ONE - x));
        for (face, w) in poly::eq_table(&pt[high..]).into_iter().skip(1).enumerate() {
            for (x, &lo) in low_weights.iter().enumerate() {
                let coeff = fixed * w * lo;
                for l in 0..SCALARS {
                    matrix[i * SCALARS + l][face * 8 + x] = coeff.0[l];
                }
            }
        }
    }
    let mut rank = 0;
    for col in 0..CELLS {
        if rank == equations {
            break;
        }
        if let Some(pivot) = (rank..equations).find(|&i| matrix[i][col] != Fp::ZERO) {
            matrix.swap(rank, pivot);
            let pivot = matrix[rank];
            let inv = pivot[col].inverse();
            for row in &mut matrix[rank + 1..equations] {
                let factor = row[col] * inv;
                for (v, &p) in row[col..].iter_mut().zip(&pivot[col..]) {
                    *v -= factor * p;
                }
            }
            rank += 1;
        }
    }
    rank == equations
}

/// Project a global channel challenge onto a table. The gap between its low
/// coordinates and the common top two coordinates is replicated in the sum.
fn channel_point(log_rows: usize, global: &[Ext5]) -> Vec<Ext5> {
    let mut point = global[..log_rows.max(MIN_BLINDED_ROW_VARS)].to_vec();
    point.extend_from_slice(&global[global.len() - 2..]);
    point
}

/// Multilinear selector of the original rows inside a blinded column.
fn row_selector(log_rows: usize, point: &[Ext5]) -> Ext5 {
    point[log_rows..].iter().fold(Ext5::ONE, |acc, &z| acc * (Ext5::ONE - z))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkVerifyError {
    PublicInputs(WitnessError),
    Shape,
    DenominatorZero,
    Zerocheck { table: String },
    InverseCheck { table: String },
    ChannelBalance,
    Whir(WhirError),
    /// The proof verified but leaves Keccak relations that the closed verifier cannot check
    /// ([`verify_zk_closed`]); use [`verify_zk_open`] and discharge them.
    UndischargedKeccak { count: usize },
    /// The descriptor has a second phase and the entry point has none, or the other way round:
    /// a descriptor with a [`crate::ir::SecondPhase`] is verified by [`verify_zk2_closed`] or
    /// [`verify_zk2_open`].
    SecondPhase,
}

/// The Keccak-f relations a verified hiding-mode proof leaves to the caller: [`verify_zk`]
/// checks the descriptor's constraints but not that the Keccak call tables hold real
/// permutations. Nothing in the hiding path can discharge them yet (no hiding-mode Keccak
/// coprocessor exists), so there is deliberately no way to turn this value into acceptance: the
/// obligations can be inspected, or taken by name with [`Self::into_obligations`], which makes
/// the caller responsible for them. A `discharge` taking the coprocessor's verified evidence
/// belongs here once that coprocessor exists; a closure-taking one would let `|_| true` waive
/// them. Dropping a value that still holds obligations panics: a verifier that forgets them
/// fails closed instead of accepting.
#[must_use = "a proof with Keccak obligations is not verified until they are discharged"]
#[derive(Debug, PartialEq, Eq)]
pub struct KeccakPending {
    obligations: Vec<KeccakObligation>,
}

impl KeccakPending {
    pub fn obligations(&self) -> &[KeccakObligation] {
        &self.obligations
    }

    /// Take the obligations; the caller is now responsible for checking them. A caller that
    /// forwards them should keep them in a `KeccakPending` rather than a bare `Vec`.
    #[must_use = "returned Keccak obligations must be discharged or explicitly rejected"]
    pub fn into_obligations(mut self) -> Vec<KeccakObligation> {
        std::mem::take(&mut self.obligations)
    }
}

impl Drop for KeccakPending {
    fn drop(&mut self) {
        if !self.obligations.is_empty() && !std::thread::panicking() {
            panic!("{} Keccak obligation(s) of a verified proof were dropped undischarged", self.obligations.len());
        }
    }
}

/// [`verify_zk`] for descriptors whose proofs must leave no Keccak obligation: any remaining
/// obligation is an error.
pub fn verify_zk_closed(public: &PublicInputs, proof: &ZkPiopProof, t: &mut Transcript) -> Result<(), ZkVerifyError> {
    verify_zk_closed_with_tier(public, proof, SecurityTier::Standard128, t)
}

/// [`verify_zk_closed`] at an explicit [`SecurityTier`] (`Everyday80` default or `Standard128`
/// reference). Because the WHIR schedule descriptor is absorbed into the Fiat–Shamir transcript,
/// proofs produced under one tier are rejected under the other.
pub fn verify_zk_closed_with_tier(
    public: &PublicInputs,
    proof: &ZkPiopProof,
    tier: SecurityTier,
    t: &mut Transcript,
) -> Result<(), ZkVerifyError> {
    let pending = verify_zk_open_with_tier(public, proof, tier, t)?;
    match pending.into_obligations().len() {
        0 => Ok(()),
        count => Err(ZkVerifyError::UndischargedKeccak { count }),
    }
}

/// The caller's side of the second phase: given the challenge the verifier drew, assign every
/// second-phase public column (and nothing else) of the [`Phase2Public`].
pub type Phase2Values<'a, 'd> = &'a mut dyn FnMut(Ext5, &mut Phase2Public<'d>) -> Result<(), WitnessError>;

/// [`verify_zk_closed`] for a descriptor with a second phase. `public` holds the first-phase
/// public columns. The verifier binds them, absorbs the batch commitment and `external` (the
/// same bytes the prover gave [`ZkCommitted::draw_phase2`]), draws the second-phase challenge
/// and hands it to `phase2_public`, which assigns the second-phase public columns as functions
/// of it; they are never read from the proof. Then it absorbs them and the second-phase
/// commitment and checks the rest of the proof over all columns.
pub fn verify_zk2_closed<'d>(
    public: &PublicInputs<'d>,
    proof: &ZkPiopProof,
    external: &[u8],
    phase2_public: impl FnOnce(Ext5, &mut Phase2Public<'d>) -> Result<(), WitnessError>,
    t: &mut Transcript,
) -> Result<(), ZkVerifyError> {
    verify_zk2_closed_with_target(public, proof, LinkedTailTarget::Qrom128, external, phase2_public, t)
}

/// [`verify_zk2_closed`] with an explicit [`LinkedTailTarget`] for unified linked circuits.
/// Callers requiring 128-bit QROM soundness MUST use [`LinkedTailTarget::Qrom128`] (the default).
pub fn verify_zk2_closed_with_target<'d>(
    public: &PublicInputs<'d>,
    proof: &ZkPiopProof,
    target: LinkedTailTarget,
    external: &[u8],
    phase2_public: impl FnOnce(Ext5, &mut Phase2Public<'d>) -> Result<(), WitnessError>,
    t: &mut Transcript,
) -> Result<(), ZkVerifyError> {
    let pending = verify_zk2_open_with_target(public, proof, target, external, phase2_public, t)?;
    match pending.into_obligations().len() {
        0 => Ok(()),
        count => Err(ZkVerifyError::UndischargedKeccak { count }),
    }
}

/// [`verify_zk2_closed`] returning the Keccak obligations as a [`KeccakPending`].
pub fn verify_zk2_open<'d>(
    public: &PublicInputs<'d>,
    proof: &ZkPiopProof,
    external: &[u8],
    phase2_public: impl FnOnce(Ext5, &mut Phase2Public<'d>) -> Result<(), WitnessError>,
    t: &mut Transcript,
) -> Result<KeccakPending, ZkVerifyError> {
    verify_zk2_open_with_target(public, proof, LinkedTailTarget::Qrom128, external, phase2_public, t)
}

/// [`verify_zk2_open`] with an explicit [`LinkedTailTarget`] for unified linked circuits.
pub fn verify_zk2_open_with_target<'d>(
    public: &PublicInputs<'d>,
    proof: &ZkPiopProof,
    target: LinkedTailTarget,
    external: &[u8],
    phase2_public: impl FnOnce(Ext5, &mut Phase2Public<'d>) -> Result<(), WitnessError>,
    t: &mut Transcript,
) -> Result<KeccakPending, ZkVerifyError> {
    let mut once = Some(phase2_public);
    let mut values = |c: Ext5, p: &mut Phase2Public<'d>| once.take().expect("the challenge is drawn once")(c, p);
    verify_zk(public, proof, psi_group_size(public.descriptor()), target, SecurityTier::Standard128, Some((external, &mut values)), t)
        .map(|obligations| KeccakPending { obligations })
}

/// [`verify_zk`] returning the Keccak obligations as a [`KeccakPending`] the caller must
/// discharge.
pub fn verify_zk_open(public: &PublicInputs, proof: &ZkPiopProof, t: &mut Transcript) -> Result<KeccakPending, ZkVerifyError> {
    verify_zk_open_with_tier(public, proof, SecurityTier::Standard128, t)
}

/// [`verify_zk_open`] at an explicit [`SecurityTier`] (`Everyday80` default or `Standard128` reference).
pub fn verify_zk_open_with_tier(
    public: &PublicInputs,
    proof: &ZkPiopProof,
    tier: SecurityTier,
    t: &mut Transcript,
) -> Result<KeccakPending, ZkVerifyError> {
    verify_zk(public, proof, psi_group_size(public.descriptor()), LinkedTailTarget::Qrom128, tier, None, t)
        .map(|obligations| KeccakPending { obligations })
}

/// [`verify_zk_closed`] of a proof made by [`prove_zk_grouped`] with `k` bus terms per committed
/// inverse. For measuring the grouping. Panics unless `1 <= k <= PSI_GROUP_MAX`.
#[doc(hidden)]
pub fn verify_zk_closed_grouped(public: &PublicInputs, proof: &ZkPiopProof, k: usize, t: &mut Transcript) -> Result<(), ZkVerifyError> {
    let pending = KeccakPending {
        obligations: verify_zk(public, proof, k, LinkedTailTarget::Qrom128, SecurityTier::Standard128, None, t)?,
    };
    match pending.into_obligations().len() {
        0 => Ok(()),
        count => Err(ZkVerifyError::UndischargedKeccak { count }),
    }
}

#[derive(Clone, Debug)]
pub struct MaskedSumcheckProof {
    pub mask_sum: Ext5,
    /// `rounds` entries, each of length `d_zk` (`evals[0], evals[2..=d_zk]`).
    pub rounds: Vec<Vec<Ext5>>,
    /// `g_i(r_i)` for each round `i`: one `E` value per round, opened by one WHIR claim.
    pub mask_evals: Vec<Ext5>,
}

#[derive(Clone, Debug)]
pub struct TableRoundProof {
    pub sumcheck: MaskedSumcheckProof,
    pub committed_evals: Vec<Ext5>,
}

#[derive(Clone, Debug)]
pub struct InverseRoundProof {
    pub sumcheck: MaskedSumcheckProof,
    pub committed_evals: Vec<Ext5>,
    pub psi_evals: Vec<Ext5>,
}

#[derive(Clone, Debug)]
pub struct GlobalChannelProof {
    pub sumcheck: MaskedSumcheckProof,
    /// Per `plan.gkrs` entry: `(committed_evals, psi_evals)` at `(r_bus[..n_t], zeta_0, zeta_1)`.
    pub table_evals: Vec<(Vec<Ext5>, Vec<Ext5>)>,
}

/// A complete proof of the hiding-mode PIOP and its WHIR openings.
#[derive(Clone, Debug)]
pub struct ZkPiopProof {
    /// Primary commitment to first-phase committed columns and Libra masks ([`SplitBatchLayout`]).
    pub batch_commit: WhirCommitment,
    /// Optional power-of-two remainder batch commitment for large circuits where power-of-two
    /// padding would waste >25% of cells, opened in the same staggered WHIR tree.
    pub batch_rem_commit: Option<WhirCommitment>,
    pub psi_commit: Option<WhirCommitment>,
    pub zerochecks: Vec<TableRoundProof>,
    pub inv_checks: Vec<InverseRoundProof>,
    pub channel_check: Option<GlobalChannelProof>,
    /// Anchor cell for the primary batch, sent only when it has no other claim to open.
    pub anchor_eval: Option<Ext5>,
    /// Anchor cell for the remainder batch, sent only when `batch_rem_commit` has no other claim.
    pub batch_rem_anchor: Option<Ext5>,
    pub whir: WhirOpenings,
    /// The second-phase commitment and its opening, present exactly when the descriptor has a
    /// second-phase committed column. Serialized after everything else, so a proof without it
    /// has the bytes it had before second phases existed.
    pub phase2: Option<Phase2Opening>,
    /// Unified single-sumcheck + collapsed-evaluation payload when `supports_unified_linked`.
    pub unified: Option<UnifiedLinkedProof>,
}

/// The commitment to the second-phase committed columns (absorbed after the second-phase
/// challenge) and its WHIR opening.
#[derive(Clone, Debug)]
pub struct Phase2Opening {
    pub commit: WhirCommitment,
    /// The first blinding cell of the first block, sent only when there is no other claim.
    pub anchor_eval: Option<Ext5>,
    /// Absent when the three-commitment opening authenticates this commitment and its claims.
    pub proof: Option<WhirProof>,
}

/// Security target for unified linked two-phase opening tails (`desc.supports_unified_linked()`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum LinkedTailTarget {
    /// Default 128-bit QROM target (`[CDHZ25]` + `[DKT26]`): closes all three 400-bit Merkle
    /// commitments with pure staggered hiding WHIR ([`WhirOpenings::Pair`], magic `"ZKU1"`).
    #[default]
    Qrom128,
    /// Explicit opt-in classical / heuristic-Fiat-Shamir target ONLY ([`WhirOpenings::Ring71Tail`],
    /// magic `"ZKU2"`): closes WHIR Round-0 with `dsig-lattice-pcs` (`Ring71` + Outer-Committed
    /// `LaBRADOR`) at `SecurityTier::Standard128` (`delta_0 <= 1.003409`: `145.7`-bit classical /
    /// `128.2`-bit quantum Core-SVP; `C_{30,11}` folds of `2^-131.69` a round; two JL projections
    /// a round). Those are bounds of an interactive argument under Fiat-Shamir, so this mode is
    /// NOT 128-bit QROM sound and is rejected by [`Self::Qrom128`] verifiers.
    ClassicalHeuristicFs,
}

/// The WHIR openings of the batch and `psi` commitments ([`whir_plan`] decides which form a
/// descriptor uses).
#[derive(Clone, Debug)]
pub enum WhirOpenings {
    /// Each commitment opened by its own proof (`psi` absent without buses).
    Separate { batch: WhirProof, psi: Option<WhirProof> },
    /// Both opened by one shared-rounds proof ([`dsig_whir::pair`]).
    Pair(PairProof),
    /// Classical / heuristic-FS opt-in only: three hiding WHIR Round-0 openings closed by one
    /// `Ring71` + Outer-Committed `LaBRADOR` tail (NOT 128-bit QROM).
    Ring71Tail(Ring71TailProof),
}

/// How a descriptor's commitments are made and opened: a single staggered-folding WHIR tree
/// ([`WhirPlan::Pair`]) whenever `psi` exists (equal or unequal sizes, plus optional split-batch
/// remainder), a hybrid Round-0 WHIR + `Ring71` tail ([`WhirPlan::Ring71Tail`]) on unified linked
/// two-phase circuits, and a single shipped schedule ([`WhirPlan::Separate`]) when there are no buses.
/// Prover and verifier both derive the schedule from the descriptor.
enum WhirPlan {
    Separate { batch: WhirParams, psi: Option<WhirParams> },
    Pair { params: PairParams, swapped: bool },
    Ring71Tail(&'static ring71_tail::Ring71TailPlan),
}

#[cfg(test)]
fn whir_plan(batch_hi_vars: usize, batch_rem_vars: Option<usize>, psi_vars: Option<usize>) -> Result<WhirPlan, usize> {
    whir_plan_for_tier(batch_hi_vars, batch_rem_vars, psi_vars, SecurityTier::Standard128)
}

fn whir_plan_for_tier(
    batch_hi_vars: usize,
    batch_rem_vars: Option<usize>,
    psi_vars: Option<usize>,
    tier: SecurityTier,
) -> Result<WhirPlan, usize> {
    whir_plan_with_tier(batch_hi_vars, batch_rem_vars, psi_vars, tier, |na, nb, rem| {
        PairParams::staggered_for_tier(na, nb, rem, tier)
    })
}

/// [`whir_plan`] with the staggered pair lookup as a parameter.
fn whir_plan_with<E>(
    batch_hi_vars: usize,
    batch_rem_vars: Option<usize>,
    psi_vars: Option<usize>,
    pair: impl Fn(usize, usize, Option<usize>) -> Result<PairParams, E>,
) -> Result<WhirPlan, usize> {
    whir_plan_with_tier(batch_hi_vars, batch_rem_vars, psi_vars, SecurityTier::Standard128, pair)
}

fn whir_plan_with_tier<E>(
    batch_hi_vars: usize,
    batch_rem_vars: Option<usize>,
    psi_vars: Option<usize>,
    tier: SecurityTier,
    pair: impl Fn(usize, usize, Option<usize>) -> Result<PairParams, E>,
) -> Result<WhirPlan, usize> {
    if let Some(pv) = psi_vars {
        let (na, nb, swapped) = if batch_hi_vars >= pv {
            (batch_hi_vars, pv, false)
        } else {
            (pv, batch_hi_vars, true)
        };
        return pair(na, nb, batch_rem_vars)
            .map(|params| WhirPlan::Pair { params, swapped })
            .map_err(|_| na);
    }
    if let Some(rv) = batch_rem_vars {
        return Err(rv);
    }
    Ok(WhirPlan::Separate {
        batch: WhirParams::for_tier(batch_hi_vars, true, tier).map_err(|_| batch_hi_vars)?,
        psi: None,
    })
}

impl WhirPlan {
    fn batch(&self) -> WhirParams {
        match self {
            WhirPlan::Separate { batch, .. } => batch.clone(),
            WhirPlan::Pair { params, swapped: false } => params.single(),
            WhirPlan::Pair { params, swapped: true } => params.b_single(),
            WhirPlan::Ring71Tail(plan) => plan.whir[0].clone(),
        }
    }
    fn third(&self) -> Option<WhirParams> {
        match self {
            WhirPlan::Separate { .. } => None,
            WhirPlan::Pair { params, .. } => params.rem_single(),
            WhirPlan::Ring71Tail(plan) => Some(plan.whir[2].clone()),
        }
    }
    fn psi(&self) -> Option<WhirParams> {
        match self {
            WhirPlan::Separate { psi, .. } => psi.clone(),
            WhirPlan::Pair { params, swapped: false } => Some(params.b_single()),
            WhirPlan::Pair { params, swapped: true } => Some(params.single()),
            WhirPlan::Ring71Tail(plan) => Some(plan.whir[1].clone()),
        }
    }
}

impl ZkPiopProof {
    /// Encoded lengths of the WHIR openings: `(batch, psi)` when separate, `(pair, 0)` when the
    /// two commitments share one opening.
    pub fn whir_bytes(&self) -> (usize, usize) {
        match &self.whir {
            WhirOpenings::Separate { batch, psi } => (batch.to_bytes().len(), psi.as_ref().map_or(0, |w| w.to_bytes().len())),
            WhirOpenings::Pair(pp) if self.unified.is_some() => (pp.to_packed_bytes().len(), 0),
            WhirOpenings::Pair(pp) => (pp.to_bytes().len(), 0),
            WhirOpenings::Ring71Tail(tp) => (tp.to_packed_bytes().len(), 0),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        if let Some(u) = &self.unified {
            return unified::to_unified_bytes(self, u);
        }
        let mut out = Vec::new();
        let put_u32 = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&(x as u32).to_le_bytes());
        let put_exts = |out: &mut Vec<u8>, xs: &[Ext5]| {
            put_u32(out, xs.len());
            for x in xs {
                out.extend_from_slice(&x.to_bytes());
            }
        };
        let put_sc = |out: &mut Vec<u8>, sc: &MaskedSumcheckProof| {
            out.extend_from_slice(&sc.mask_sum.to_bytes());
            put_u32(out, sc.rounds.len());
            for r in &sc.rounds {
                put_exts(out, r);
            }
            put_exts(out, &sc.mask_evals);
        };
        let put_comm = |out: &mut Vec<u8>, c: &WhirCommitment| {
            let b = c.to_bytes();
            put_u32(out, b.len());
            out.extend_from_slice(&b);
        };
        let put_whir = |out: &mut Vec<u8>, p: &WhirProof| {
            let b = p.to_bytes();
            put_u32(out, b.len());
            out.extend_from_slice(&b);
        };

        let put_phase2 = |out: &mut Vec<u8>, p2: &Phase2Opening| {
            put_comm(out, &p2.commit);
            out.push(u8::from(p2.anchor_eval.is_some()));
            if let Some(v) = p2.anchor_eval {
                out.extend_from_slice(&v.to_bytes());
            }
            if let Some(w) = &p2.proof {
                put_whir(out, w);
            } else {
                // A standalone WHIR proof always has a nonempty encoding.
                put_u32(out, 0);
            }
        };

        put_comm(&mut out, &self.batch_commit);
        match &self.psi_commit {
            Some(c) => {
                out.push(1);
                put_comm(&mut out, c);
            }
            None => out.push(0),
        }
        put_u32(&mut out, self.zerochecks.len());
        for z in &self.zerochecks {
            put_sc(&mut out, &z.sumcheck);
            put_exts(&mut out, &z.committed_evals);
        }
        put_u32(&mut out, self.inv_checks.len());
        for ic in &self.inv_checks {
            put_sc(&mut out, &ic.sumcheck);
            put_exts(&mut out, &ic.committed_evals);
            put_exts(&mut out, &ic.psi_evals);
        }
        match &self.channel_check {
            Some(cc) => {
                out.push(1);
                put_sc(&mut out, &cc.sumcheck);
                put_u32(&mut out, cc.table_evals.len());
                for (ce, pe) in &cc.table_evals {
                    put_exts(&mut out, ce);
                    put_exts(&mut out, pe);
                }
            }
            None => out.push(0),
        }
        match &self.anchor_eval {
            Some(v) => {
                out.push(1);
                out.extend_from_slice(&v.to_bytes());
            }
            None => out.push(0),
        }
        match &self.whir {
            WhirOpenings::Separate { batch, psi } => {
                out.push(0);
                put_whir(&mut out, batch);
                match psi {
                    Some(wp) => {
                        out.push(1);
                        put_whir(&mut out, wp);
                    }
                    None => out.push(0),
                }
            }
            WhirOpenings::Pair(pp) => {
                out.push(1);
                let b = pp.to_bytes();
                put_u32(&mut out, b.len());
                out.extend_from_slice(&b);
            }
            WhirOpenings::Ring71Tail(_) => unreachable!("Ring71Tail serializes via unified format"),
        }
        if let Some(rc) = &self.batch_rem_commit {
            // Sentinel `u32::MAX` distinguishes a split-batch trailer from a plain `phase2` blob
            // (whose leading `u32` is a `WhirCommitment` length of 65 bytes).
            out.extend_from_slice(&u32::MAX.to_le_bytes());
            put_comm(&mut out, rc);
            match &self.batch_rem_anchor {
                Some(v) => {
                    out.push(1);
                    out.extend_from_slice(&v.to_bytes());
                }
                None => out.push(0),
            }
            match &self.phase2 {
                Some(p2) => {
                    out.push(1);
                    put_phase2(&mut out, p2);
                }
                None => out.push(0),
            }
        } else if let Some(p2) = &self.phase2 {
            put_phase2(&mut out, p2);
        }
        out
    }

    /// The inverse of [`ZkPiopProof::to_bytes`]. Rejects truncated input, trailing bytes,
    /// non-canonical field limbs, flag bytes other than `0`/`1`, and lengths that exceed the
    /// remaining input. Shape against a descriptor is checked by [`verify_zk`], not here.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ZkVerifyError> {
        if bytes.len() >= 4 {
            if bytes[..4] == unified::UNIFIED_MAGIC.to_le_bytes() {
                return unified::from_unified_bytes(&bytes[4..], false);
            }
            if bytes[..4] == unified::UNIFIED_RING71_MAGIC.to_le_bytes() {
                return unified::from_unified_bytes(&bytes[4..], true);
            }
        }
        let mut r = ProofReader(bytes);
        let batch_commit = r.commitment()?;
        let psi_commit = if r.flag()? { Some(r.commitment()?) } else { None };
        let n = r.count(4)?;
        let mut zerochecks = Vec::with_capacity(n);
        for _ in 0..n {
            let sumcheck = r.sumcheck()?;
            zerochecks.push(TableRoundProof { sumcheck, committed_evals: r.exts()? });
        }
        let n = r.count(4)?;
        let mut inv_checks = Vec::with_capacity(n);
        for _ in 0..n {
            let sumcheck = r.sumcheck()?;
            let committed_evals = r.exts()?;
            inv_checks.push(InverseRoundProof { sumcheck, committed_evals, psi_evals: r.exts()? });
        }
        let channel_check = if r.flag()? {
            let sumcheck = r.sumcheck()?;
            let n = r.count(8)?;
            let mut table_evals = Vec::with_capacity(n);
            for _ in 0..n {
                let ce = r.exts()?;
                table_evals.push((ce, r.exts()?));
            }
            Some(GlobalChannelProof { sumcheck, table_evals })
        } else {
            None
        };
        let anchor_eval = if r.flag()? { Some(r.ext()?) } else { None };
        let whir = if r.flag()? {
            WhirOpenings::Pair(PairProof::from_bytes(r.blob()?).map_err(ZkVerifyError::Whir)?)
        } else {
            let batch = r.whir()?;
            let psi = if r.flag()? { Some(r.whir()?) } else { None };
            WhirOpenings::Separate { batch, psi }
        };
        let (batch_rem_commit, batch_rem_anchor, phase2) = if r.0.is_empty() {
            (None, None, None)
        } else if r.0.len() >= 4 && r.0[..4] == u32::MAX.to_le_bytes() {
            let _ = r.take(4)?;
            let rc = r.commitment()?;
            let ra = if r.flag()? { Some(r.ext()?) } else { None };
            let p2 = if r.flag()? {
                Some(r.phase2()?)
            } else {
                None
            };
            (Some(rc), ra, p2)
        } else {
            (None, None, Some(r.phase2()?))
        };
        if !r.0.is_empty() {
            return Err(ZkVerifyError::Whir(WhirError::Encoding));
        }
        Ok(Self {
            batch_commit,
            batch_rem_commit,
            psi_commit,
            zerochecks,
            inv_checks,
            channel_check,
            anchor_eval,
            batch_rem_anchor,
            whir,
            phase2,
            unified: None,
        })
    }
}

/// Cursor over [`ZkPiopProof::to_bytes`] output.
struct ProofReader<'a>(&'a [u8]);

impl<'a> ProofReader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], ZkVerifyError> {
        if self.0.len() < n {
            return Err(ZkVerifyError::Whir(WhirError::Encoding));
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Ok(head)
    }

    fn u32(&mut self) -> Result<usize, ZkVerifyError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize)
    }

    /// A length prefix for items of at least `min_item` bytes each, bounded by the input left.
    fn count(&mut self, min_item: usize) -> Result<usize, ZkVerifyError> {
        let n = self.u32()?;
        if n.saturating_mul(min_item) > self.0.len() {
            return Err(ZkVerifyError::Whir(WhirError::Encoding));
        }
        Ok(n)
    }

    fn flag(&mut self) -> Result<bool, ZkVerifyError> {
        match self.take(1)?[0] {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(ZkVerifyError::Whir(WhirError::Encoding)),
        }
    }

    fn ext(&mut self) -> Result<Ext5, ZkVerifyError> {
        let b: &[u8; dsig_field::ext5::EXT_BYTES] = self.take(dsig_field::ext5::EXT_BYTES)?.try_into().unwrap();
        Ext5::from_bytes(b).ok_or(ZkVerifyError::Whir(WhirError::Encoding))
    }

    fn exts(&mut self) -> Result<Vec<Ext5>, ZkVerifyError> {
        let n = self.count(dsig_field::ext5::EXT_BYTES)?;
        (0..n).map(|_| self.ext()).collect()
    }

    fn sumcheck(&mut self) -> Result<MaskedSumcheckProof, ZkVerifyError> {
        let mask_sum = self.ext()?;
        let n = self.count(4)?;
        let mut rounds = Vec::with_capacity(n);
        for _ in 0..n {
            rounds.push(self.exts()?);
        }
        Ok(MaskedSumcheckProof { mask_sum, rounds, mask_evals: self.exts()? })
    }

    fn blob(&mut self) -> Result<&'a [u8], ZkVerifyError> {
        let n = self.count(1)?;
        self.take(n)
    }

    fn commitment(&mut self) -> Result<WhirCommitment, ZkVerifyError> {
        WhirCommitment::from_bytes(self.blob()?).map_err(ZkVerifyError::Whir)
    }

    fn phase2(&mut self) -> Result<Phase2Opening, ZkVerifyError> {
        let commit = self.commitment()?;
        let anchor_eval = if self.flag()? { Some(self.ext()?) } else { None };
        let blob = self.blob()?;
        let proof = if blob.is_empty() { None } else { Some(WhirProof::from_bytes(blob).map_err(ZkVerifyError::Whir)?) };
        Ok(Phase2Opening { commit, anchor_eval, proof })
    }

    fn whir(&mut self) -> Result<WhirProof, ZkVerifyError> {
        WhirProof::from_bytes(self.blob()?).map_err(ZkVerifyError::Whir)
    }
}

fn padded_whir_vars(raw_vars: usize) -> usize {
    raw_vars.max(MIN_WHIR_VARS)
}

fn batch_inverse(values: &mut [Ext5]) {
    let mut products = Vec::with_capacity(values.len() + 1);
    products.push(Ext5::ONE);
    for &v in values.iter() {
        products.push(if v == Ext5::ZERO { products.last().copied().unwrap() } else { products.last().copied().unwrap() * v });
    }
    let mut inverse = products.last().copied().unwrap().inverse();
    for i in (0..values.len()).rev() {
        let v = values[i];
        if v != Ext5::ZERO {
            values[i] = inverse * products[i];
            inverse *= v;
        }
    }
}

/// The batched commitment's layout: block `b` holds `2^width` cells from `offset`, inside
/// `2^vars` cells. Every blinded column `C_hat` is one block, in table and
/// column order, and the last block is the Libra masks.
///
/// The blocks are packed largest first (stably, in block order), so every offset is a multiple
/// of its block's size (`Dsig.Piop.Batch.packFrom_aligned`) and a claim at `pt` on block `b` is the
/// claim at `pt` followed by the Boolean bits of `offset / 2^width` on the batch
/// (`Dsig.Piop.Batch.mle_batchPoint`); [`BatchLayout::point`] is that map.
#[derive(Clone, Debug, PartialEq, Eq)]
struct BatchLayout {
    vars: usize,
    /// `(width, offset)` per block.
    blocks: Vec<(usize, usize)>,
}

impl BatchLayout {
    fn new(widths: &[usize]) -> Self {
        let mut order: Vec<usize> = (0..widths.len()).collect();
        order.sort_by(|&a, &b| widths[b].cmp(&widths[a]));
        let mut blocks = vec![(0, 0); widths.len()];
        let mut end = 0usize;
        for &b in &order {
            blocks[b] = (widths[b], end);
            end += 1 << widths[b];
        }
        let vars = padded_whir_vars(end.max(1).next_power_of_two().trailing_zeros() as usize);
        Self { vars, blocks }
    }

    /// One block per first-phase committed column of the descriptor, then the Libra masks of
    /// `total_sc_rounds` slots; with, per table and column, the column's block.
    #[cfg(test)]
    fn for_descriptor(desc: &crate::ir::PiopDescriptor, total_sc_rounds: usize) -> (Self, Vec<Vec<Option<usize>>>) {
        let (widths, col_block) = first_phase_block_widths(desc, total_sc_rounds);
        (Self::new(&widths), col_block)
    }

    fn range(&self, b: usize) -> core::ops::Range<usize> {
        let (w, off) = self.blocks[b];
        off..off + (1 << w)
    }

    /// The batched point of the claim at `pt` on block `b`.
    fn point(&self, b: usize, pt: &[Ext5]) -> Vec<Ext5> {
        let (w, off) = self.blocks[b];
        assert_eq!(pt.len(), w, "a block claim has one coordinate per block variable");
        let idx = off >> w;
        let mut out = pt.to_vec();
        out.extend((0..self.vars - w).map(|i| Ext5::from_u64((idx >> i) as u64 & 1)));
        out
    }
}

/// Widths of all first-phase committed blocks (each first-phase committed column, then the Libra
/// mask bank), together with per-table/column block indices.
fn first_phase_block_widths(desc: &crate::ir::PiopDescriptor, total_sc_rounds: usize) -> (Vec<usize>, Vec<Vec<Option<usize>>>) {
    let mut widths = Vec::new();
    let col_block = desc
        .tables()
        .iter()
        .map(|table| {
            table
                .columns()
                .iter()
                .map(|c| {
                    (c.kind() == ColumnKind::Committed && !c.second_phase()).then(|| {
                        widths.push(blinded_column_vars(table.log_rows()));
                        widths.len() - 1
                    })
                })
                .collect()
        })
        .collect();
    let slot_vars = total_sc_rounds.max(1).next_power_of_two().trailing_zeros() as usize;
    widths.push(LIMB_SLOT_VARS + slot_vars + column_vars(5));
    (widths, col_block)
}

/// Which first-phase commitment holds a logical block: primary (`Hi`) or split remainder (`Rem`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BatchPart {
    Hi(usize),
    Rem(usize),
}

/// Power-of-two + remainder layout for first-phase committed blocks.
///
/// When `allow_split` is set and the total cells fall in `(2^(full-1), 2^(full-1) + 2^(full-2)]`
/// with `full >= 20`, blocks are greedily packed largest-first into `hi` (capacity `2^(full-1)`,
/// filled cleanly with power-of-two alignment) and the leftover blocks into `rem` (at most
/// `2^(full-2)` cells), cutting padded cells and WHIR prover RAM by up to ~44%.
#[derive(Clone, Debug, PartialEq, Eq)]
struct SplitBatchLayout {
    hi: BatchLayout,
    rem: Option<BatchLayout>,
    place: Vec<BatchPart>,
}

impl SplitBatchLayout {
    fn new(widths: &[usize], allow_split: bool) -> Self {
        let total_cells: usize = widths.iter().map(|&w| 1usize << w).sum();
        let full_pow2 = total_cells.max(1).next_power_of_two();
        let full_vars = padded_whir_vars(full_pow2.trailing_zeros() as usize);
        if allow_split
            && full_vars >= 20
            && total_cells > (full_pow2 >> 1)
            && total_cells <= (full_pow2 >> 1) + (full_pow2 >> 2)
        {
            let hi_cap = full_pow2 >> 1;
            let mut order: Vec<usize> = (0..widths.len()).collect();
            order.sort_by(|&a, &b| widths[b].cmp(&widths[a]));
            let mut hi_ids = Vec::new();
            let mut rem_ids = Vec::new();
            let mut hi_end = 0usize;
            for &b in &order {
                let sz = 1usize << widths[b];
                if hi_end + sz <= hi_cap {
                    hi_ids.push(b);
                    hi_end += sz;
                } else {
                    rem_ids.push(b);
                }
            }
            if !hi_ids.is_empty() && !rem_ids.is_empty() {
                let hi_widths: Vec<usize> = hi_ids.iter().map(|&b| widths[b]).collect();
                let rem_widths: Vec<usize> = rem_ids.iter().map(|&b| widths[b]).collect();
                let hi = BatchLayout::new(&hi_widths);
                let rem = BatchLayout::new(&rem_widths);
                if hi.vars < full_vars && rem.vars < hi.vars {
                    let mut place = vec![BatchPart::Hi(0); widths.len()];
                    for (local, &b) in hi_ids.iter().enumerate() {
                        place[b] = BatchPart::Hi(local);
                    }
                    for (local, &b) in rem_ids.iter().enumerate() {
                        place[b] = BatchPart::Rem(local);
                    }
                    return Self { hi, rem: Some(rem), place };
                }
            }
        }
        Self {
            hi: BatchLayout::new(widths),
            rem: None,
            place: (0..widths.len()).map(BatchPart::Hi).collect(),
        }
    }

    fn for_descriptor_with_plan(
        desc: &crate::ir::PiopDescriptor,
        total_sc_rounds: usize,
        psi_vars: Option<usize>,
        joint_late: bool,
        tier: SecurityTier,
    ) -> Result<(Self, Vec<Vec<Option<usize>>>, WhirPlan), usize> {
        let (widths, col_block) = first_phase_block_widths(desc, total_sc_rounds);
        if joint_late {
            let layout = Self::new(&widths, false);
            let late = late_layout(desc).expect("linked descriptor has a second phase");
            let plan = whir_plan_for_tier(layout.hi.vars, Some(late.vars), psi_vars, tier)?;
            return Ok((layout, col_block, plan));
        }
        let split = Self::new(&widths, psi_vars.is_some());
        if let Some(ref rem) = split.rem {
            if let Ok(wp) = whir_plan_for_tier(split.hi.vars, Some(rem.vars), psi_vars, tier) {
                return Ok((split, col_block, wp));
            }
            let unsplit = Self::new(&widths, false);
            let wp = whir_plan_for_tier(unsplit.hi.vars, None, psi_vars, tier)?;
            return Ok((unsplit, col_block, wp));
        }
        let wp = whir_plan_for_tier(split.hi.vars, None, psi_vars, tier)?;
        Ok((split, col_block, wp))
    }

    fn num_blocks(&self) -> usize {
        self.place.len()
    }

    fn block_width(&self, b: usize) -> usize {
        match self.place[b] {
            BatchPart::Hi(i) => self.hi.blocks[i].0,
            BatchPart::Rem(i) => self.rem.as_ref().expect("rem layout").blocks[i].0,
        }
    }

    fn slice<'a>(&self, hi: &'a [Fp], rem: Option<&'a [Fp]>, b: usize) -> &'a [Fp] {
        match self.place[b] {
            BatchPart::Hi(i) => &hi[self.hi.range(i)],
            BatchPart::Rem(i) => &rem.expect("rem stack")[self.rem.as_ref().expect("rem layout").range(i)],
        }
    }

    fn slice_mut<'a>(&self, hi: &'a mut [Fp], rem: Option<&'a mut [Fp]>, b: usize) -> &'a mut [Fp] {
        match self.place[b] {
            BatchPart::Hi(i) => &mut hi[self.hi.range(i)],
            BatchPart::Rem(i) => &mut rem.expect("rem stack")[self.rem.as_ref().expect("rem layout").range(i)],
        }
    }
}

/// Group sizes used in the original inverse-grouping experiments, largest first.
pub const PSI_GROUP_SIZES: [usize; 3] = [4, 2, 1];

/// How many bus terms of one table share one committed blinded inverse ([`PsiGroups`]) in
/// [`prove_zk`], [`commit_zk`] and the `verify_zk_*` entry points on `desc`, determined from
/// [`PiopDescriptor::default_psi_group_size`] (eight for joint phase-2 circuits, otherwise four).
/// The staggered single-tree WHIR ([`whir_plan`]) folds unequal `batch` and `psi` commitments into
/// one combined oracle without needing to bloat `psi` down to `k = 1` just to match the batch size.
pub fn psi_group_size(desc: &crate::ir::PiopDescriptor) -> usize {
    desc.default_psi_group_size()
}

/// The rounds of every masked sum-check (zerochecks, inverse checks, the channel check): the
/// Libra mask bank's slots.
fn total_sc_rounds(desc: &crate::ir::PiopDescriptor, plan: &Schedule) -> usize {
    let zc_rounds: usize = plan.zerochecks.iter().map(|zc| blinded_column_vars(desc.tables()[zc.table].log_rows())).sum();
    let inv_rounds: usize = plan.gkrs.iter().map(|g| blinded_column_vars(desc.tables()[g.table].log_rows())).sum();
    let n_max = desc.tables().iter().map(|tb| tb.log_rows()).max().unwrap_or(0).max(MIN_BLINDED_ROW_VARS);
    let bus_rounds = if plan.gkrs.is_empty() && plan.evals.is_empty() { 0 } else { n_max + 2 };
    zc_rounds + inv_rounds + bus_rounds
}

/// The largest group size: the inverse check of a group of `k` terms has degree `k + 3`, and a
/// Libra slot masks rounds of degree at most `2^LIMB_SLOT_VARS - 1`.
pub const PSI_GROUP_MAX: usize = (1 << LIMB_SLOT_VARS) - 4;

/// The bus terms of each `plan.gkrs` table, cut into consecutive runs of at most `k` terms in
/// `g.terms` order; each run (a group) has one committed blinded inverse `psi`.
///
/// For a group with numerators `n_i` and denominators `d_i` (affine in the columns),
/// `psi = 1 / D` on the rows, `D = prod_i d_i`. The inverse check is `D psi = 1` on every row
/// (so no `d_i` vanishes), and the channel reads the group's `sum_i w_i n_i / d_i` as
/// `psi sum_i w_i n_i prod_{j != i} d_j` (`Dsig.Piop.ZkGroup`). With `k = 1` every group is one
/// term: one `psi` per term, the inverse check of degree `4` and the channel of degree `3`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct PsiGroups {
    /// Per `plan.gkrs` entry, its groups as ranges of `g.terms`.
    tables: Vec<Vec<core::ops::Range<usize>>>,
    /// Per `plan.gkrs` entry, the global index of its first group.
    first: Vec<usize>,
}

impl PsiGroups {
    /// Panics unless `1 <= k <= PSI_GROUP_MAX`: `k` is the caller's protocol parameter, never
    /// read from a proof.
    fn new(plan: &Schedule, k: usize) -> Self {
        assert!((1..=PSI_GROUP_MAX).contains(&k), "a psi group has 1 to {PSI_GROUP_MAX} terms, not {k}");
        let tables: Vec<Vec<core::ops::Range<usize>>> = plan
            .gkrs
            .iter()
            .map(|g| (0..g.terms.len()).step_by(k).map(|s| s..(s + k).min(g.terms.len())).collect())
            .collect();
        let first = tables
            .iter()
            .scan(0usize, |acc, gs| {
                let f = *acc;
                *acc += gs.len();
                Some(f)
            })
            .collect();
        Self { tables, first }
    }

    /// The degree of the inverse check of `plan.gkrs[gi]`: `eq`, the slice mask, the product of
    /// its largest group's denominators, and `psi`.
    fn inverse_degree(&self, gi: usize) -> usize {
        3 + self.tables[gi].iter().map(|r| r.len()).max().unwrap_or(1)
    }

    /// The degree of the channel sum-check: the slice mask, `psi`, and a group's numerator
    /// `sum_i w_i n_i prod_{j != i} d_j` of degree `|group|` (numerators have degree at most 1);
    /// at least `3` (an eval group's `mask value W`).
    fn channel_degree(&self) -> usize {
        2 + self.tables.iter().flatten().map(|r| r.len()).max().unwrap_or(1)
    }
}

/// The `psi` commitment's layout: one block per group of bus terms ([`PsiGroups`], in
/// `plan.gkrs` order) and limb, with its table's [`blinded_column_vars`] variables, packed like [`BatchLayout`].
/// `None` without bus terms.
fn psi_layout(desc: &crate::ir::PiopDescriptor, plan: &Schedule, groups: &PsiGroups) -> Option<BatchLayout> {
    let widths: Vec<usize> = plan
        .gkrs
        .iter()
        .zip(&groups.tables)
        .flat_map(|(g, gs)| core::iter::repeat_n(blinded_column_vars(desc.tables()[g.table].log_rows()), 5 * gs.len()))
        .collect();
    (!widths.is_empty()).then(|| BatchLayout::new(&widths))
}

/// One part of the channel sum-check's summand, without the slice mask, on the tables' values `v`.
enum ChanPart<'a> {
    /// `w v[a] v[b]`: a one-term group (`w num psi`) or an eval group (`w value W`).
    Pair { w: Ext5, a: usize, b: usize },
    /// `v[psi_at] sum_i w_i n_i prod_{j != i} d_j` for a group of several terms, their leaves read
    /// from the table's referenced columns at `v[refs_at + slot[c]]`.
    Group { terms: Vec<(&'a crate::ir::BusTerm, Ext5)>, slot: Vec<usize>, refs_at: usize, psi_at: usize },
}

impl ChanPart<'_> {
    fn eval(&self, v: &[Ext5], alpha: Ext5, bpows: &[Ext5]) -> Ext5 {
        match self {
            ChanPart::Pair { w, a, b } => *w * v[*a] * v[*b],
            ChanPart::Group { terms, slot, refs_at, psi_at } => {
                let leaves = terms.iter().map(|&(term, w)| (w, protocol::leaf(term, alpha, bpows, |c| v[refs_at + slot[c]])));
                group_fraction(leaves).0 * v[*psi_at]
            }
        }
    }
}

/// `(N, D)` of one group at one row or point: `D = prod_i d_i` and
/// `N = sum_i w_i n_i prod_{j != i} d_j`, from the terms' leaves `(n_i, d_i)` and weights `w_i`.
fn group_fraction(leaves: impl Iterator<Item = (Ext5, (Ext5, Ext5))>) -> (Ext5, Ext5) {
    // `N / D + w n / d = (N d + w n D) / (D d)`.
    leaves.fold((Ext5::ZERO, Ext5::ONE), |(num, den), (w, (n, d))| (num * d + w * n * den, den * d))
}

/// The claims of the `psi` opening, tagged with their block until here.
fn psi_claims(tagged: Vec<(usize, Vec<Ext5>, Ext5)>) -> Vec<(Vec<Ext5>, Ext5)> {
    #[cfg(test)]
    let drop = fault_hooks::DROP_PSI_BLOCK.get();
    #[cfg(not(test))]
    let drop: Option<usize> = None;
    tagged.into_iter().filter(|(b, _, _)| Some(*b) != drop).map(|(_, z, v)| (z, v)).collect()
}

/// Choose a uniform blinding anchor cell `(point, cell_index)` on `lay` when a commitment has no
/// claims yet: if the Libra block lives at `libra_local` inside `lay`, use its first cell (matching
/// the unsplit protocol); otherwise use block 0's first blinding cell `(x = 0, z_0 = 1, z_1 = 0)`.
fn part_anchor(lay: &BatchLayout, libra_local: Option<usize>) -> (Vec<Ext5>, usize) {
    if let Some(li) = libra_local {
        return (lay.point(li, &vec![Ext5::ZERO; lay.blocks[li].0]), lay.range(li).start);
    }
    let w = lay.blocks[0].0;
    let mut z = vec![Ext5::ZERO; w];
    z[w - 2] = Ext5::ONE;
    (lay.point(0, &z), lay.range(0).start + (1 << (w - 2)))
}

/// The claims of the batched opening(s): each committed column's claims (points on its block), then
/// the Libra claims, routed to `hi` and (when split) `rem`. If either part has no claims, returns a
/// uniform anchor cell `(point, cell_index)` for that part.
fn batched_claims(
    layout: &SplitBatchLayout,
    #[cfg_attr(not(test), allow(unused_mut))] mut per_column: Vec<Vec<(Vec<Ext5>, Ext5)>>,
    #[cfg_attr(not(test), allow(unused_mut))] mut libra: Vec<(Vec<Ext5>, Ext5)>,
) -> (
    Vec<(Vec<Ext5>, Ext5)>,
    Option<(Vec<Ext5>, usize)>,
    Vec<(Vec<Ext5>, Ext5)>,
    Option<(Vec<Ext5>, usize)>,
) {
    let libra_block = per_column.len();
    assert_eq!(layout.num_blocks(), libra_block + 1);
    #[cfg(test)]
    if let Some(b) = fault_hooks::DROP_BLOCK.get() {
        if b < libra_block { per_column[b].clear() } else { libra.clear() }
    }
    let mut hi_claims = Vec::new();
    let mut rem_claims = Vec::new();
    let mut push = |b: usize, z: Vec<Ext5>, v: Ext5| match layout.place[b] {
        BatchPart::Hi(i) => hi_claims.push((layout.hi.point(i, &z), v)),
        BatchPart::Rem(i) => rem_claims.push((layout.rem.as_ref().expect("rem layout").point(i, &z), v)),
    };
    for (pos, cs) in per_column.into_iter().enumerate() {
        for (z, v) in cs {
            push(pos, z, v);
        }
    }
    for (z, v) in libra {
        push(libra_block, z, v);
    }
    let (hi_libra, rem_libra) = match layout.place[libra_block] {
        BatchPart::Hi(li) => (Some(li), None),
        BatchPart::Rem(li) => (None, Some(li)),
    };
    let hi_anchor = hi_claims.is_empty().then(|| part_anchor(&layout.hi, hi_libra));
    let rem_anchor = layout.rem.as_ref().and_then(|rem| rem_claims.is_empty().then(|| part_anchor(rem, rem_libra)));
    (hi_claims, hi_anchor, rem_claims, rem_anchor)
}

/// Where each committed column's blinded extension is: its block of the batch (first phase) or of
/// the second-phase commitment, per table and column.
struct Blocks {
    batch: Vec<Vec<Option<usize>>>,
    late: Vec<Vec<Option<usize>>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Block {
    Batch(usize),
    Late(usize),
}

impl Blocks {
    fn of(&self, ti: usize, ci: usize) -> Option<Block> {
        self.batch[ti][ci].map(Block::Batch).or(self.late[ti][ci].map(Block::Late))
    }
}

/// The claims on committed columns, per block of the batch and of the second-phase commitment.
struct ColClaims {
    batch: Vec<Vec<(Vec<Ext5>, Ext5)>>,
    late: Vec<Vec<(Vec<Ext5>, Ext5)>>,
}

impl ColClaims {
    fn new(batch: &SplitBatchLayout, late: Option<&BatchLayout>) -> Self {
        Self { batch: vec![Vec::new(); batch.num_blocks() - 1], late: vec![Vec::new(); late.map_or(0, |l| l.blocks.len())] }
    }

    fn push(&mut self, b: Block, pt: Vec<Ext5>, v: Ext5) {
        match b {
            Block::Batch(b) => self.batch[b].push((pt, v)),
            Block::Late(b) => self.late[b].push((pt, v)),
        }
    }
}

/// The second-phase commitment's layout: one block of [`blinded_column_vars`] variables per second-phase
/// committed column, in table and column order, packed like [`BatchLayout`]. `None` when the
/// second phase has no committed column.
fn late_layout(desc: &crate::ir::PiopDescriptor) -> Option<BatchLayout> {
    let widths: Vec<usize> = late_columns(desc).map(|(ti, _)| blinded_column_vars(desc.tables()[ti].log_rows())).collect();
    (!widths.is_empty()).then(|| BatchLayout::new(&widths))
}

/// The second-phase committed columns, in table and column order.
fn late_columns(desc: &crate::ir::PiopDescriptor) -> impl Iterator<Item = (usize, usize)> + '_ {
    desc.second_phase()
        .into_iter()
        .flat_map(|sp| sp.columns().iter().copied())
        .filter(|&(ti, ci)| desc.tables()[ti].columns()[ci].kind() == ColumnKind::Committed)
}

/// Per table and column, the second-phase committed column's block of [`late_layout`].
fn late_blocks(desc: &crate::ir::PiopDescriptor) -> Vec<Vec<Option<usize>>> {
    let mut out: Vec<Vec<Option<usize>>> = desc.tables().iter().map(|t| vec![None; t.columns().len()]).collect();
    for (b, (ti, ci)) in late_columns(desc).enumerate() {
        out[ti][ci] = Some(b);
    }
    out
}

/// The claims of the second-phase opening, mapped onto its layout. With none, the opening needs
/// one: the returned anchor is the point and cell index of block 0's first blinding cell
/// (`x = 0, z_0 = 1, z_1 = 0`), a uniform value the caller opens.
fn late_claims(layout: &BatchLayout, #[cfg_attr(not(test), allow(unused_mut))] mut per_block: Vec<Vec<(Vec<Ext5>, Ext5)>>) -> (Vec<(Vec<Ext5>, Ext5)>, Option<(Vec<Ext5>, usize)>) {
    #[cfg(test)]
    if let Some(b) = fault_hooks::DROP_LATE_BLOCK.get() {
        per_block[b].clear();
    }
    let claims: Vec<(Vec<Ext5>, Ext5)> = per_block
        .into_iter()
        .enumerate()
        .flat_map(|(b, cs)| cs.into_iter().map(move |(z, v)| (layout.point(b, &z), v)))
        .collect();
    let anchor = claims.is_empty().then(|| {
        let w = layout.blocks[0].0;
        let mut z = vec![Ext5::ZERO; w];
        z[w - 2] = Ext5::ONE;
        (layout.point(0, &z), layout.range(0).start + (1 << (w - 2)))
    });
    (claims, anchor)
}

/// The blinded columns `C_hat` of every table: committed columns are their blocks of the batch or
/// of the second-phase commitment, the others equal the raw values on the original face and zero elsewhere.
struct ColumnHats<'a> {
    batch: &'a [Fp],
    batch_rem: Option<&'a [Fp]>,
    layout: &'a SplitBatchLayout,
    /// The second-phase stack and its layout.
    late: Option<(&'a [Fp], &'a BatchLayout)>,
    blocks: &'a Blocks,
    raw: &'a [Vec<Vec<Fp>>],
}

impl ColumnHats<'_> {
    /// All cells of blinded column `ci` of table `ti`.
    fn committed(&self, ti: usize, ci: usize) -> Option<&[Fp]> {
        match self.blocks.of(ti, ci)? {
            Block::Batch(b) => Some(self.layout.slice(self.batch, self.batch_rem, b)),
            Block::Late(b) => {
                let (stack, layout) = self.late.expect("a second-phase block has a second-phase stack");
                Some(&stack[layout.range(b)])
            }
        }
    }

    /// Cell `i` of the blinded extension.
    fn get(&self, ti: usize, ci: usize, i: usize) -> Fp {
        match self.committed(ti, ci) {
            Some(hat) => hat[i],
            None => self.raw[ti][ci].get(i).copied().unwrap_or(Fp::ZERO),
        }
    }

    /// `C_hat` as a sumcheck table, read in place.
    fn table(&self, ti: usize, ci: usize) -> SumTable<'_> {
        let len = 1 << blinded_column_vars(self.raw[ti][ci].len().ilog2() as usize);
        SumTable::plain(Cells::Base { vals: self.committed(ti, ci).unwrap_or(&self.raw[ti][ci]), len })
    }
}

fn pad_point(mut pt: Vec<Ext5>, target_vars: usize) -> Vec<Ext5> {
    assert!(pt.len() <= target_vars, "padding never drops coordinates");
    pt.resize(target_vars, Ext5::ZERO);
    pt
}

/// `(ell, d_zk)`: the width of the power mask that covers a round of degree `raw_deg`, and the
/// masked round degree `2^ell - 1`.
fn zk_degree_params(raw_deg: usize) -> (usize, usize) {
    let (ell, d_zk) = power_mask_degree(raw_deg);
    assert!(ell <= LIMB_SLOT_VARS);
    (ell, d_zk)
}

/// The Libra mask bank and the next unused slot.
struct LibraPool {
    bank: LimbMaskBank,
    cursor: usize,
}

impl LibraPool {
    fn new(total_rounds: usize, rng: &mut XofRng) -> Self {
        Self { bank: LimbMaskBank::sample(total_rounds, rng), cursor: 0 }
    }
}

/// The WHIR claim on the Libra commitment that opens `g_slot(r_i)` and nothing else.
///
/// The committed stack is `M(u, s, l) = limbs[l][16 s + u]`, with the 3 column bits `l` padded to
/// 8 columns (columns `5..8` are zero). At [`limb_mask_opening_point`], `M~ = c * g_slot(r_i)`.
/// Opening each limb separately at its own stacked point would reveal the 5 values
/// `limbs[l]~(pt_u(r_i)) in E`, i.e. 25 `F_p` equations on the mask where Libra reveals 5; for
/// `2^ell <= 4` they determine every limb polynomial of the slot and hence `g_slot`.
fn libra_claim(slot: usize, slot_vars: usize, r_i: Ext5, ell: usize, g_ri: Ext5, whir_vars: usize) -> (Vec<Ext5>, Ext5) {
    let (pt, c) = limb_mask_opening_point(slot_vars, slot, r_i, ell);
    (pad_point(pt, whir_vars), g_ri * c)
}

/// `sum_l X^l limb_vals[l]`: the `E` value whose 5 base-field limb columns evaluate to `limb_vals`.
fn combine_ext5_limbs(limb_vals: &[Ext5; 5]) -> Ext5 {
    let mut total = Ext5::ZERO;
    for (limb, &v) in limb_vals.iter().enumerate() {
        let mut basis = [Fp::ZERO; 5];
        basis[limb] = Fp::ONE;
        total += v * Ext5(basis);
    }
    total
}

/// After the bus weights: `rho`, `eps` and the eval weights `W` of every eval table and group,
/// with check `c` weighted by `eps^(c + 1)`. Draws nothing when there are no eval checks.
fn eval_channel_weights(desc: &crate::ir::PiopDescriptor, cols: &[Vec<Vec<Fp>>], plan: &Schedule, t: &mut Transcript) -> Vec<Vec<Vec<Ext5>>> {
    if plan.evals.is_empty() {
        return Vec::new();
    }
    let rho = t.challenge_ext();
    let cw = protocol::powers(t.challenge_ext(), desc.eval_checks().len() + 1).split_off(1);
    protocol::eval_weights(desc, cols, &plan.evals, rho, &cw)
}

fn eval_line(
    lo: &[Ext5],
    step: &[Ext5],
    degree: usize,
    f: impl Fn(&[Ext5]) -> Ext5,
    out: &mut [Ext5],
    work: &mut [Ext5],
) {
    let k = lo.len();
    for x in 0..=degree {
        for c in 0..k {
            work[x * k + c] = if x == 0 { lo[c] } else { work[(x - 1) * k + c] + step[c] };
        }
    }
    for x in 0..=degree {
        if x != 1 {
            out[x] += f(&work[x * k..(x + 1) * k]);
        }
    }
}

/// The cells of a sumcheck table. Borrowed cells are read in place and lifted to `E` pair by
/// pair; the first fold replaces them with owned `E` cells of half the length.
enum Cells<'a> {
    /// `vals` then zeros up to `len`.
    Base { vals: &'a [Fp], len: usize },
    /// `E` cells stored as their 5 base-field limbs, limb `l` of cell `i` at `stack[starts[l] + i]`.
    Limbs { stack: &'a [Fp], starts: [usize; 5], len: usize },
    Owned(Vec<Ext5>),
}

impl Cells<'_> {
    fn len(&self) -> usize {
        match self {
            Cells::Base { len, .. } => *len,
            Cells::Limbs { len, .. } => *len,
            Cells::Owned(v) => v.len(),
        }
    }

    /// `(c[i], c[i+1] - c[i])`.
    #[inline]
    fn pair(&self, i: usize) -> (Ext5, Ext5) {
        match self {
            Cells::Base { vals, .. } => {
                let lo = vals.get(i).copied().unwrap_or(Fp::ZERO);
                let hi = vals.get(i + 1).copied().unwrap_or(Fp::ZERO);
                (Ext5::from_base(lo), Ext5::from_base(hi - lo))
            }
            Cells::Limbs { .. } => {
                let (lo, hi) = (self.at(i), self.at(i + 1));
                (lo, hi - lo)
            }
            Cells::Owned(v) => (v[i], v[i + 1] - v[i]),
        }
    }

    #[inline]
    fn at(&self, i: usize) -> Ext5 {
        match self {
            Cells::Base { vals, .. } => Ext5::from_base(vals.get(i).copied().unwrap_or(Fp::ZERO)),
            Cells::Limbs { stack, starts, len } => {
                debug_assert!(i < *len, "a limb read past its block would read the next block");
                Ext5(starts.map(|s| stack[s + i]))
            }
            Cells::Owned(v) => v[i],
        }
    }

    fn fold(&self, r: Ext5) -> Vec<Ext5> {
        match self {
            Cells::Base { vals, len } => {
                let at = |i: usize| vals.get(i).copied().unwrap_or(Fp::ZERO);
                dsig_field::par::map_range(len / 2, 1 << 13, |j| {
                    let (lo, hi) = (at(2 * j), at(2 * j + 1));
                    if lo == hi { Ext5::from_base(lo) } else { r * (hi - lo) + lo }
                })
            }
            Cells::Limbs { len, .. } => dsig_field::par::map_range(len / 2, 1 << 13, |j| {
                let (lo, hi) = (self.at(2 * j), self.at(2 * j + 1));
                if lo == hi { lo } else { lo + r * (hi - lo) }
            }),
            Cells::Owned(v) => poly::fold(v, r),
        }
    }
}

/// A sumcheck table, possibly a table of `2^n_t` rows lifted to `2^n_max` rows by replication.
///
/// The logical table has index `(z * hi + h) * lo + x` (`x < lo` lowest) and its value there is
/// `cells[z * lo + x]`: it does not depend on `h < hi`. Rounds bind the lowest variable first, so
/// the `x` rounds fold `cells`, the `h` rounds see equal pairs (a zero step, and folding leaves the
/// values alone), and once `lo = hi = 1` the cells are the logical table. A table that is not
/// lifted has `hi = 1` and `lo` its length.
struct SumTable<'a> {
    cells: Cells<'a>,
    lo: usize,
    hi: usize,
}

impl<'a> SumTable<'a> {
    fn plain(cells: Cells<'a>) -> Self {
        let lo = cells.len();
        Self { cells, lo, hi: 1 }
    }

    /// `cells` laid out as `z * rows + x`, replicated `rep` times along the variables between `x`
    /// and `z`.
    fn lifted(cells: Cells<'a>, rows: usize, rep: usize) -> Self {
        assert!(rows.is_power_of_two() && rep.is_power_of_two() && cells.len() % rows == 0);
        Self { cells, lo: rows, hi: rep }
    }

    fn len(&self) -> usize {
        self.cells.len() * self.hi
    }

    /// `(T[2j], T[2j+1] - T[2j])` of the logical table.
    #[inline]
    fn pair(&self, j: usize) -> (Ext5, Ext5) {
        let l = 2 * j;
        if self.hi == 1 {
            self.cells.pair(l)
        } else if self.lo >= 2 {
            // `lo` and `hi` are powers of two: `z = l / (hi lo)`, `x = l % lo`.
            let (lo_bits, hi_bits) = (self.lo.trailing_zeros(), self.hi.trailing_zeros());
            self.cells.pair(((l >> (lo_bits + hi_bits)) << lo_bits) | (l & (self.lo - 1)))
        } else {
            (self.cells.at(l >> self.hi.trailing_zeros()), Ext5::ZERO)
        }
    }

    /// Bind the lowest variable to `r`.
    fn fold(&mut self, r: Ext5) {
        if self.lo >= 2 || self.hi == 1 {
            self.cells = Cells::Owned(self.cells.fold(r));
            self.lo = (self.lo / 2).max(1);
        } else {
            self.hi /= 2;
        }
    }

    /// The value once every variable is bound.
    fn last(&self) -> Ext5 {
        assert_eq!(self.len(), 1);
        self.cells.at(0)
    }
}

/// Run a Libra-masked `m`-round sumcheck on `sum_x f(T_0(x), ..., T_{k-1}(x)) = 0`, pushing one
/// [`libra_claim`] per round onto `libra_claims`.
/// If the entire summand has the public selector for the first `rows` cells
/// as a factor, `selector_rows` can be `Some(rows)`.
fn prove_masked_sumcheck(
    mut tables: Vec<SumTable<'_>>,
    selector_rows: Option<usize>,
    raw_deg: usize,
    f: impl Fn(&[Ext5], &[Ext5], usize, &mut [Ext5], &mut [Ext5]) + Sync,
    pool: &mut LibraPool,
    whir_vars: usize,
    libra_claims: &mut Vec<(Vec<Ext5>, Ext5)>,
    t: &mut Transcript,
) -> (Vec<Ext5>, Vec<Ext5>, MaskedSumcheckProof) {
    let (ell, d_zk) = zk_degree_params(raw_deg);
    let m = tables[0].len().trailing_zeros() as usize;
    assert!(m >= 1 && tables.iter().all(|tab| tab.len() == 1 << m));
    let rows = selector_rows.unwrap_or(1 << m);
    assert!(rows.is_power_of_two() && rows <= 1 << m);
    let start_slot = pool.cursor;
    pool.cursor += m;

    let mask = pool.bank.view(start_slot, m, ell);
    let mask_sum = libra::mask_sum(&mask);
    t.absorb_ext(b"dsig-piop/zk/mask-sum", &[mask_sum]);
    let rho_mask = t.challenge_ext();

    let k = tables.len();
    let mut point = Vec::with_capacity(m);
    let mut round_msgs = Vec::with_capacity(m);
    let mut mask_evals = Vec::with_capacity(m);
    let mut libra = LibraRounds::new(&mask);
    let mut f_claim = Ext5::ZERO;

    for i in 0..m {
        let line = |lo: &[Ext5], step: &[Ext5], out: &mut [Ext5], work: &mut [Ext5]| f(lo, step, raw_deg, out, work);
        let gather = |j: usize, lo: &mut [Ext5], step: &mut [Ext5]| {
            for (c, tab) in tables.iter().enumerate() {
                (lo[c], step[c]) = tab.pair(j);
            }
        };
        // Pair j covers 2^(i+1) consecutive original cells. Past this
        // prefix both selector endpoints are zero, so the whole line is
        // zero. Still fold every cell for the final evaluations.
        let pairs = (rows >> (i + 1)).max(1);
        let mut f_evals = line_round_evals_by(pairs, k, raw_deg, (raw_deg + 1) * (k + 1), &gather, &line);
        f_evals.resize(d_zk + 1, Ext5::ZERO);
        f_evals[1] = f_claim - f_evals[0];
        for x in raw_deg + 1..=d_zk {
            f_evals[x] = poly::interpolate_at(&f_evals[..=raw_deg], Ext5::from_u64(x as u64));
        }

        let mut msg = encode_round_evals(&f_evals);
        libra.mask_message(&mask, rho_mask, &mut msg);
        t.absorb_ext(b"dsig-piop/zk/sc-round", &msg);
        let r_i = t.challenge_ext();
        f_claim = poly::interpolate_at(&f_evals[..=raw_deg], r_i);
        for tab in &mut tables {
            tab.fold(r_i);
        }
        let gi_ri = libra.bind(&mask, r_i);
        libra_claims.push(libra_claim(start_slot + i, pool.bank.slot_vars, r_i, ell, gi_ri, whir_vars));
        mask_evals.push(gi_ri);
        point.push(r_i);
        round_msgs.push(msg);
    }
    t.absorb_ext(b"dsig-piop/zk/libra-evals", &mask_evals);

    (point, tables.iter().map(SumTable::last).collect(), MaskedSumcheckProof { mask_sum, rounds: round_msgs, mask_evals })
}

/// Replay a Libra-masked sumcheck on the verifier side, returning `(point, reduced_F)`. The
/// verifier derives each round's [`libra_claim`] from the sent `g_i(r_i)` and its own `r_i`.
fn replay_masked_sumcheck(
    rounds: usize,
    raw_deg: usize,
    sc: &MaskedSumcheckProof,
    slot_start: &mut usize,
    slot_vars: usize,
    whir_vars: usize,
    libra_claims: &mut Vec<(Vec<Ext5>, Ext5)>,
    t: &mut Transcript,
) -> Result<(Vec<Ext5>, Ext5), ZkVerifyError> {
    let (ell, d_zk) = zk_degree_params(raw_deg);
    if sc.rounds.len() != rounds || sc.mask_evals.len() != rounds {
        return Err(ZkVerifyError::Shape);
    }
    t.absorb_ext(b"dsig-piop/zk/mask-sum", &[sc.mask_sum]);
    let rho_mask = t.challenge_ext();
    let mut claim = rho_mask * sc.mask_sum;
    let mut point = Vec::with_capacity(rounds);
    for msg in &sc.rounds {
        if msg.len() != d_zk {
            return Err(ZkVerifyError::Shape);
        }
        t.absorb_ext(b"dsig-piop/zk/sc-round", msg);
        let mut evals = Vec::with_capacity(d_zk + 1);
        evals.push(msg[0]);
        evals.push(claim - msg[0]);
        evals.extend_from_slice(&msg[1..]);
        let r_i = t.challenge_ext();
        claim = poly::interpolate_at(&evals, r_i);
        point.push(r_i);
    }
    for (&r_i, &g_ri) in point.iter().zip(&sc.mask_evals) {
        libra_claims.push(libra_claim(*slot_start, slot_vars, r_i, ell, g_ri, whir_vars));
        *slot_start += 1;
    }
    t.absorb_ext(b"dsig-piop/zk/libra-evals", &sc.mask_evals);
    Ok((point, libra::unmask(claim, rho_mask, &sc.mask_evals)))
}

/// Produce a hiding-mode proof using fresh OS entropy (`XofRng::from_os()`).
pub fn prove_zk_os(
    witness: &Witness,
    t: &mut Transcript,
) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    prove_zk_os_with_tier(witness, SecurityTier::Standard128, t)
}

/// Produce a hiding-mode proof at an explicit [`SecurityTier`] (`Everyday80` default or
/// `Standard128` reference) using fresh OS entropy.
pub fn prove_zk_os_with_tier(
    witness: &Witness,
    tier: SecurityTier,
    t: &mut Transcript,
) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    let mut rng = XofRng::from_os().expect("OS CSPRNG entropy");
    prove_zk_with_tier(witness, tier, &mut rng, t)
}

/// Produce a hiding-mode proof (`Libra` + column blinding + hiding `dsig-whir`) for `witness`.
/// A descriptor with a second phase is refused ([`WitnessError::SecondPhase`]): it is proved by
/// [`commit_zk`], [`ZkCommitted::draw_phase2`] and [`ZkPhase2::finish`].
pub fn prove_zk(
    witness: &Witness,
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    prove_zk_with_tier(witness, SecurityTier::Standard128, rng, t)
}

/// Produce a hiding-mode proof at an explicit [`SecurityTier`] (`Everyday80` default or
/// `Standard128` reference).
pub fn prove_zk_with_tier(
    witness: &Witness,
    tier: SecurityTier,
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    prove_zk_grouped_with_tier(witness, psi_group_size(witness.descriptor()), tier, rng, t)
}

/// [`prove_zk`] with `k` bus terms per committed inverse ([`PsiGroups`]) instead of
/// [`psi_group_size`]; verified by [`verify_zk_closed_grouped`] with the same `k`. For measuring the
/// grouping. Panics unless `1 <= k <= PSI_GROUP_MAX`.
#[doc(hidden)]
pub fn prove_zk_grouped(
    witness: &Witness,
    k: usize,
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    prove_zk_grouped_with_tier(witness, k, SecurityTier::Standard128, rng, t)
}

fn prove_zk_grouped_with_tier(
    witness: &Witness,
    k: usize,
    tier: SecurityTier,
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    witness.check()?;
    if witness.descriptor().second_phase().is_some() {
        return Err(WitnessError::SecondPhase);
    }
    let committed = zk_commit(witness, k, LinkedTailTarget::Qrom128, tier, rng, t)?;
    zk_finish(committed, None, witness.columns(), rng, t)
}

/// Commit the first phase of a two-phase hiding-mode proof: bind the statement (the first-phase
/// public columns), commit every first-phase committed column and the Libra masks, and absorb
/// the commitment. The second-phase columns of `witness` are not read and need not be set.
/// Only for a descriptor with a second phase ([`WitnessError::SecondPhase`] otherwise).
/// Uses [`LinkedTailTarget::Qrom128`] (pure 400-bit QROM WHIR [`WhirOpenings::Pair`]) on unified
/// linked descriptors.
pub fn commit_zk<'d>(witness: &Witness<'d>, rng: &mut XofRng, t: &mut Transcript) -> Result<ZkCommitted<'d>, WitnessError> {
    commit_zk_with_target(witness, LinkedTailTarget::Qrom128, rng, t)
}

/// [`commit_zk`] with an explicit [`LinkedTailTarget`] for unified linked descriptors.
/// Callers requiring 128-bit QROM soundness MUST use [`LinkedTailTarget::Qrom128`] (the default).
pub fn commit_zk_with_target<'d>(
    witness: &Witness<'d>,
    target: LinkedTailTarget,
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<ZkCommitted<'d>, WitnessError> {
    witness.check_first_phase()?;
    if witness.descriptor().second_phase().is_none() {
        return Err(WitnessError::SecondPhase);
    }
    zk_commit(witness, psi_group_size(witness.descriptor()), target, SecurityTier::Standard128, rng, t)
}

/// A hiding-mode proof whose first-phase commitment is made and absorbed ([`commit_zk`]).
pub struct ZkCommitted<'d> {
    desc: &'d crate::ir::PiopDescriptor,
    plan: Schedule,
    tier: SecurityTier,
    layout: SplitBatchLayout,
    blocks: Blocks,
    batch: Vec<Fp>,
    batch_rem: Option<Vec<Fp>>,
    pool: LibraPool,
    groups: PsiGroups,
    psi_lay: Option<BatchLayout>,
    whir_plan: WhirPlan,
    batch_commit: WhirCommitment,
    batch_state: dsig_whir::ProverState,
    batch_rem_commit: Option<WhirCommitment>,
    batch_rem_state: Option<dsig_whir::ProverState>,
    public_digest: [u8; 32],
}

/// A two-phase hiding-mode proof after its second-phase challenge ([`ZkCommitted::draw_phase2`]).
pub struct ZkPhase2<'d> {
    committed: ZkCommitted<'d>,
    challenge: Ext5,
    /// The transcript before the external bytes, and the bytes, for the test that commits the
    /// second phase before the challenge.
    #[cfg(test)]
    rewind: Option<(Transcript, Vec<u8>)>,
}

impl<'d> ZkCommitted<'d> {
    /// The first-phase commitment (absorbed already).
    pub fn batch_commitment(&self) -> &WhirCommitment {
        &self.batch_commit
    }

    /// Absorb `external` (bytes the caller has bound elsewhere before this point, such as another
    /// proof's commitment) and draw the second-phase challenge. The second-phase columns are
    /// set on the witness after this, as functions of [`ZkPhase2::challenge`].
    pub fn draw_phase2(self, external: &[u8], t: &mut Transcript) -> ZkPhase2<'d> {
        #[cfg(test)]
        let rewind = fault_hooks::PHASE2_COMMIT_FIRST.get().then(|| (t.clone(), external.to_vec()));
        let challenge = draw_phase2_challenge(external, t);
        ZkPhase2 {
            committed: self,
            challenge,
            #[cfg(test)]
            rewind,
        }
    }
}

impl<'d> ZkPhase2<'d> {
    /// The second-phase challenge.
    pub fn challenge(&self) -> Ext5 {
        self.challenge
    }

    /// Finish the proof: `witness` must hold the same first-phase columns as at [`commit_zk`]
    /// ([`WitnessError::FirstPhaseChanged`] otherwise) and every second-phase column. Absorbs the
    /// second-phase public columns, commits the second-phase committed columns (blinded like the
    /// first phase's), absorbs that commitment, and runs the rest of the protocol over all columns.
    pub fn finish(
        self,
        witness: &Witness<'d>,
        rng: &mut XofRng,
        t: &mut Transcript,
    ) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
        #[cfg_attr(not(test), allow(unused_mut))]
        let mut c = self.committed;
        witness.check()?;
        let desc = c.desc;
        if witness.descriptor().pin() != desc.pin() {
            return Err(WitnessError::DescriptorChanged);
        }
        let raw_cols = witness.columns();
        #[cfg(test)]
        if fault_hooks::REPLACE_FIRST_PHASE.get() {
            // A prover that proves with first-phase columns other than those it committed.
            for (ti, blocks) in c.blocks.batch.iter().enumerate() {
                let rows = desc.tables()[ti].rows();
                for (ci, b) in blocks.iter().enumerate() {
                    if let Some(b) = *b {
                        c.layout.slice_mut(&mut c.batch, c.batch_rem.as_deref_mut(), b)[..rows]
                            .copy_from_slice(&raw_cols[ti][ci]);
                    }
                }
            }
        }
        for (ti, blocks) in c.blocks.batch.iter().enumerate() {
            let rows = desc.tables()[ti].rows();
            for (ci, b) in blocks.iter().enumerate() {
                if let Some(b) = *b {
                    if c.layout.slice(&c.batch, c.batch_rem.as_deref(), b)[..rows] != raw_cols[ti][ci][..] {
                        let (table, column) = (desc.tables()[ti].name(), desc.tables()[ti].columns()[ci].name());
                        return Err(WitnessError::FirstPhaseChanged { table: table.into(), column: column.into() });
                    }
                }
            }
        }
        if first_public_digest(desc, raw_cols) != c.public_digest {
            return Err(WitnessError::FirstPhaseChanged { table: String::new(), column: String::new() });
        }
        #[cfg(test)]
        if let Some((before, external)) = self.rewind {
            // The weakened order: the second-phase commitment is absorbed before the challenge.
            *t = before;
            let late = commit_late(desc, &c.blocks, &c.whir_plan, c.tier, raw_cols, rng, t)?;
            draw_phase2_challenge(&external, t);
            protocol::absorb_second_public(desc, raw_cols, t);
            return zk_finish(c, late, raw_cols, rng, t);
        }
        protocol::absorb_second_public(desc, raw_cols, t);
        let late = commit_late(desc, &c.blocks, &c.whir_plan, c.tier, raw_cols, rng, t)?;
        zk_finish(c, late, raw_cols, rng, t)
    }
}

/// A Keccak-256 digest of the first-phase public columns, so [`ZkPhase2::finish`] can refuse a
/// witness whose statement changed after it was bound.
fn first_public_digest(desc: &crate::ir::PiopDescriptor, cols: &[Vec<Vec<Fp>>]) -> [u8; 32] {
    let mut bytes = Vec::new();
    for (ti, table) in desc.tables().iter().enumerate() {
        for (ci, col) in table.columns().iter().enumerate() {
            if col.kind() == ColumnKind::Public && !col.second_phase() {
                bytes.extend_from_slice(&(ti as u64).to_le_bytes());
                bytes.extend_from_slice(&(ci as u64).to_le_bytes());
                for v in &cols[ti][ci] {
                    bytes.extend_from_slice(&v.value().to_le_bytes());
                }
            }
        }
    }
    dsig_field::keccak::keccak256(&bytes)
}

/// Absorb the external bytes and draw the second-phase challenge (prover and verifier).
fn draw_phase2_challenge(external: &[u8], t: &mut Transcript) -> Ext5 {
    #[cfg(test)]
    let skip = fault_hooks::SKIP_EXTERNAL.get();
    #[cfg(not(test))]
    let skip = false;
    if !skip {
        t.absorb(LABEL_PHASE2_EXTERNAL, external);
    }
    t.challenge_ext()
}

pub(crate) const LABEL_PHASE2_EXTERNAL: &[u8] = b"dsig-piop/zk/phase2-external";
pub(crate) const LABEL_PHASE2_COMMIT: &[u8] = b"dsig-piop/zk/phase2-commit";
const LABEL_PHASE2_ANCHOR: &[u8] = b"dsig-piop/zk/phase2-anchor-eval";
const LABEL_OPEN_PAIR_PHASE2: &[u8] = b"dsig-piop/zk/open-pair-phase2";
const LABEL_OPEN_PHASE2: &[u8] = b"dsig-piop/zk/open-phase2";

/// The second-phase commitment, made after the challenge.
struct Late {
    layout: BatchLayout,
    stack: Vec<Fp>,
    params: WhirParams,
    commit: WhirCommitment,
    state: dsig_whir::ProverState,
}

/// Commit the second-phase committed columns (each its own block, blinded like the batch: the raw
/// values on `z = 0`, fresh randomness elsewhere) and absorb the
/// commitment. `None` when the second phase has no committed column.
fn commit_late(
    desc: &crate::ir::PiopDescriptor,
    blocks: &Blocks,
    plan: &WhirPlan,
    tier: SecurityTier,
    raw_cols: &[Vec<Vec<Fp>>],
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<Option<Late>, WitnessError> {
    let layout_opt = if desc.supports_unified_linked() {
        Some(unified::linked_late_layout(desc))
    } else {
        late_layout(desc)
    };
    let Some(layout) = layout_opt else { return Ok(None) };
    let mut stack = vec![Fp::ZERO; 1 << layout.vars];
    for (ti, bs) in blocks.late.iter().enumerate() {
        let rows = desc.tables()[ti].rows();
        for (ci, b) in bs.iter().enumerate() {
            if let Some(b) = *b {
                let hat = &mut stack[layout.range(b)];
                hat[..rows].copy_from_slice(&raw_cols[ti][ci]);
                for slot in &mut hat[rows..] {
                    *slot = rng.fp();
                }
            }
        }
    }
    let params = if desc.supports_joint_phase2_opening() {
        plan.third().expect("joint phase-two commitment parameters")
    } else {
        WhirParams::for_tier(layout.vars, true, tier).map_err(|_| WitnessError::NoSchedule { vars: layout.vars })?
    };
    #[cfg(test)]
    let tampered = fault_hooks::TAMPER_LATE_BLOCK.get().map(|b| {
        let mut copy = stack.clone();
        copy[layout.range(b).start] += Fp::ONE;
        copy
    });
    #[cfg(test)]
    let committed: &[Fp] = tampered.as_deref().unwrap_or(&stack);
    #[cfg(not(test))]
    let committed: &[Fp] = &stack;
    let (commit, state) = dsig_whir::commit(&params, committed, rng);
    t.absorb(LABEL_PHASE2_COMMIT, &commit.to_bytes());
    Ok(Some(Late { layout, stack, params, commit, state }))
}

/// Steps 0-1 of the hiding prover: bind the statement, then commit the first-phase committed
/// columns and the Libra masks in one batch and absorb it.
fn zk_commit<'d>(
    witness: &Witness<'d>,
    k: usize,
    linked_target: LinkedTailTarget,
    tier: SecurityTier,
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<ZkCommitted<'d>, WitnessError> {
    let desc = witness.descriptor();
    let raw_cols = witness.columns();
    let plan = Schedule::new(desc);
    protocol::bind_statement(desc, raw_cols, &[], t);
    memstat::phase("zk/before-prove");

    // Count total sumcheck rounds across all phases to size `LibraPool`.
    let total_sc_rounds = if desc.supports_unified_linked() {
        unified::unified_rounds(desc)
    } else {
        total_sc_rounds(desc, &plan)
    };

    // 1. One batched table holds every first-phase committed column `C_hat` and the Libra masks,
    // one block each ([`BatchLayout`]). A committed column's block holds its raw
    // values on `z = 0` and fresh blinding elsewhere. A public or
    // preprocessed column is zero off `z = 0` and is read from `raw_cols` through
    // [`ColumnHats`]. The blinding is drawn table by table and column by column, then the Libra
    // masks, then the commitment's own. Second-phase committed columns are committed after the
    // second-phase challenge ([`commit_late`]).
    let (groups, psi_lay, layout, col_block, whir_plan) = if desc.supports_unified_linked() {
        let (g, pl, lay, cb, wp) =
            unified::linked_plan_bundle(desc, &plan, linked_target).map_err(|vars| WitnessError::NoSchedule { vars })?;
        (g, Some(pl), lay, cb, wp)
    } else {
        let g = PsiGroups::new(&plan, k);
        let pl = psi_layout(desc, &plan, &g);
        let (lay, cb, wp) = SplitBatchLayout::for_descriptor_with_plan(
            desc,
            total_sc_rounds,
            pl.as_ref().map(|l| l.vars),
            desc.supports_joint_phase2_opening(),
            tier,
        )
        .map_err(|vars| WitnessError::NoSchedule { vars })?;
        (g, pl, lay, cb, wp)
    };
    let mut batch = vec![Fp::ZERO; 1 << layout.hi.vars];
    let mut batch_rem = layout.rem.as_ref().map(|r| vec![Fp::ZERO; 1 << r.vars]);
    for (ti, blocks) in col_block.iter().enumerate() {
        let rows = desc.tables()[ti].rows();
        for (ci, b) in blocks.iter().enumerate() {
            if let Some(b) = *b {
                let hat = layout.slice_mut(&mut batch, batch_rem.as_deref_mut(), b);
                hat[..rows].copy_from_slice(&raw_cols[ti][ci]);
                for slot in &mut hat[rows..] {
                    *slot = rng.fp();
                }
            }
        }
    }
    memstat::phase("zk/blind-columns");

    let pool = LibraPool::new(total_sc_rounds, rng);
    let libra_block = layout.num_blocks() - 1;
    {
        let block = layout.slice_mut(&mut batch, batch_rem.as_deref_mut(), libra_block);
        let limb_len = pool.bank.limbs[0].len();
        assert_eq!(limb_len << column_vars(5), block.len(), "Libra block width");
        for (l, limb) in pool.bank.limbs.iter().enumerate() {
            block[l * limb_len..(l + 1) * limb_len].copy_from_slice(limb);
        }
    }
    let batch_params = whir_plan.batch();
    #[cfg(test)]
    let (tampered_hi, tampered_rem) = match fault_hooks::TAMPER_BLOCK.get() {
        Some(b) => match layout.place[b] {
            BatchPart::Hi(i) => {
                let mut copy = batch.clone();
                copy[layout.hi.range(i).start] += Fp::ONE;
                (Some(copy), None)
            }
            BatchPart::Rem(i) => {
                let mut copy = batch_rem.as_ref().expect("rem stack").clone();
                copy[layout.rem.as_ref().unwrap().range(i).start] += Fp::ONE;
                (None, Some(copy))
            }
        },
        None => (None, None),
    };
    #[cfg(test)]
    let committed: &[Fp] = tampered_hi.as_deref().unwrap_or(&batch);
    #[cfg(not(test))]
    let committed: &[Fp] = &batch;
    let (batch_commit, batch_state) = dsig_whir::commit(&batch_params, committed, rng);
    t.absorb(b"dsig-piop/zk/batch-commit", &batch_commit.to_bytes());
    let (batch_rem_commit, batch_rem_state) = if let Some(ref rem_vec) = batch_rem {
        let rem_params = whir_plan.third().expect("split batch has rem params");
        #[cfg(test)]
        let rem_committed: &[Fp] = tampered_rem.as_deref().unwrap_or(rem_vec);
        #[cfg(not(test))]
        let rem_committed: &[Fp] = rem_vec;
        let (rc, rs) = dsig_whir::commit(&rem_params, rem_committed, rng);
        t.absorb(b"dsig-piop/zk/batch-rem-commit", &rc.to_bytes());
        (Some(rc), Some(rs))
    } else {
        (None, None)
    };
    memstat::phase("zk/commit-batch");
    let blocks = Blocks { batch: col_block, late: late_blocks(desc) };
    let public_digest = first_public_digest(desc, raw_cols);
    Ok(ZkCommitted {
        desc,
        plan,
        tier,
        layout,
        blocks,
        batch,
        batch_rem,
        pool,
        groups,
        psi_lay,
        whir_plan,
        batch_commit,
        batch_state,
        batch_rem_commit,
        batch_rem_state,
        public_digest,
    })
}

/// Steps 2-5 of the hiding prover, over every column of `raw_cols`, with the second-phase
/// commitment `late` if there is one.
fn zk_finish(
    committed: ZkCommitted<'_>,
    late: Option<Late>,
    raw_cols: &[Vec<Vec<Fp>>],
    rng: &mut XofRng,
    t: &mut Transcript,
) -> Result<(ZkPiopProof, Vec<KeccakObligation>), WitnessError> {
    if committed.desc.supports_unified_linked() {
        return unified::zk_finish_linked(
            committed,
            late.expect("unified linked descriptor has second phase"),
            raw_cols,
            rng,
            t,
        );
    }
    let ZkCommitted {
        desc,
        plan,
        tier: _,
        layout,
        blocks,
        batch,
        batch_rem,
        mut pool,
        groups,
        psi_lay,
        whir_plan,
        batch_commit,
        batch_state,
        batch_rem_commit,
        batch_rem_state,
        public_digest: _,
    } = committed;
    let n_max = desc.tables().iter().map(|tb| tb.log_rows()).max().unwrap_or(0).max(MIN_BLINDED_ROW_VARS);
    let libra_block = layout.num_blocks() - 1;
    let libra_wvars = layout.block_width(libra_block);
    let batch_params = whir_plan.batch();
    let hats = ColumnHats {
        batch: &batch,
        batch_rem: batch_rem.as_deref(),
        layout: &layout,
        late: late.as_ref().map(|l| (l.stack.as_slice(), &l.layout)),
        blocks: &blocks,
        raw: raw_cols,
    };
    // 2. Draw channel challenges `(alpha, beta)` and commit Round-2 blinded `psi` inverses if buses exist.
    #[cfg_attr(not(test), allow(unused_mut))]
    let mut alpha = t.challenge_ext();
    let bpows = protocol::powers(t.challenge_ext(), protocol::max_arity(desc));
    #[cfg(test)]
    if let Some(row) = fault_hooks::ALPHA_HITS_ROW.get() {
        // A challenge on which the first bus term's denominator vanishes at `row`.
        let g = &plan.gkrs[0];
        let term = &desc.buses()[g.terms[0].0].terms()[g.terms[0].1];
        alpha -= protocol::leaf_base(term, alpha, &bpows, |c| raw_cols[g.table][c][row]).1;
    }

    // `psi`: for each `g` in `plan.gkrs` and each of its groups ([`PsiGroups`]), the inverse of
    // the product of the group's denominators on the `rows_g` rows and blinding on all other
    // cells: an `E` table committed as its 5 base-field limb columns. Every limb column
    // is one block of the `psi` commitment at its own table's size ([`psi_layout`]), packed
    // largest first like the batch. A zero denominator on a row has no inverse: refused.
    let mut psi_stack: Vec<Fp> = Vec::new();

    let psi_bundle = if let Some(lay) = &psi_lay {
        psi_stack = vec![Fp::ZERO; 1 << lay.vars];
        let mut col = 0usize;
        for (g, gs) in plan.gkrs.iter().zip(&groups.tables) {
            let rows = desc.tables()[g.table].rows();
            let tc = &raw_cols[g.table];
            for r in gs {
                let mut psi = vec![Ext5::ONE; 1 << blinded_column_vars(desc.tables()[g.table].log_rows())];
                for &(b, k) in &g.terms[r.clone()] {
                    let term = &desc.buses()[b].terms()[k];
                    for (x, d) in psi[..rows].iter_mut().enumerate() {
                        *d *= protocol::leaf_base(term, alpha, &bpows, |c| tc[c][x]).1;
                    }
                }
                if let Some(row) = psi[..rows].iter().position(|&d| d == Ext5::ZERO) {
                    return Err(WitnessError::BusDenominatorZero { table: desc.tables()[g.table].name().into(), row });
                }
                batch_inverse(&mut psi[..rows]);
                #[cfg(test)]
                psi_mutations(desc, g, r.clone(), tc, alpha, &bpows, &mut psi[..rows]);
                for slot in &mut psi[rows..] {
                    *slot = rng.ext5();
                }
                for limb in 0..5 {
                    let block = &mut psi_stack[lay.range(col + limb)];
                    for (cell, val) in block.iter_mut().zip(&psi) {
                        *cell = val.0[limb];
                    }
                }
                col += 5;
            }
        }
        let params = whir_plan.psi().expect("a psi layout has psi parameters");
        #[cfg(test)]
        let tampered = fault_hooks::TAMPER_PSI_BLOCK.get().map(|b| {
            let mut copy = psi_stack.clone();
            copy[lay.range(b).start] += Fp::ONE;
            copy
        });
        #[cfg(test)]
        let committed: &[Fp] = tampered.as_deref().unwrap_or(&psi_stack);
        #[cfg(not(test))]
        let committed: &[Fp] = &psi_stack;
        let (comm, state) = dsig_whir::commit(&params, committed, rng);
        t.absorb(b"dsig-piop/zk/psi-commit", &comm.to_bytes());
        Some((comm, params, state))
    } else {
        None
    };
    memstat::phase("zk/commit-psi");
    // Group `j`'s `psi`, read from its five limb blocks of the `psi` commitment.
    let psi_cells = |j: usize| {
        let lay = psi_lay.as_ref().expect("a bus term has a psi block");
        Cells::Limbs { stack: &psi_stack, starts: core::array::from_fn(|l| lay.range(5 * j + l).start), len: 1 << lay.blocks[5 * j].0 }
    };

    // All committed columns and inverse limbs of a table draw independent masks.
    // Checking the union of their points also covers every subset of openings.
    let mut table_points = vec![Vec::new(); desc.tables().len()];
    let mut claims = ColClaims::new(&layout, late.as_ref().map(|l| &l.layout));
    let mut libra_whir_claims: Vec<(Vec<Ext5>, Ext5)> = Vec::new();
    let mut psi_whir_claims: Vec<(usize, Vec<Ext5>, Ext5)> = Vec::new();


    // 3. Zerocheck sumchecks on `(x, z)`.
    let mut zerochecks = Vec::with_capacity(plan.zerochecks.len());
    for zc in &plan.zerochecks {
        let table = &desc.tables()[zc.table];
        let m = blinded_column_vars(table.log_rows());
        let gpows = protocol::powers(t.challenge_ext(), zc.gates.len());
        let tau = t.challenge_exts(m);
        let slot = protocol::slots(table, &zc.refs);
        let rows = table.rows();
        let ones = vec![Fp::ONE; rows];
        let mut tables = vec![SumTable::plain(Cells::Owned(poly::eq_table(&tau))), SumTable::plain(Cells::Base { vals: &ones, len: 1 << m })];
        tables.extend(zc.refs.iter().map(|&c| hats.table(zc.table, c)));
        let raw_deg = zc.degree + 1; // The row selector is multilinear.
        let (point, finals, sc) = prove_masked_sumcheck(
            tables,
            Some(rows),
            raw_deg,
            |lo, step, degree, out, work| protocol::gate_line(desc, zc, &gpows, &slot, lo, step, degree, out, work),
            &mut pool,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        );

        table_points[zc.table].push(point.clone());
        let mut committed_evals = Vec::new();
        for (&c, &val) in zc.refs.iter().zip(&finals[2..]) {
            if table.columns()[c].kind() == ColumnKind::Committed {
                committed_evals.push(val);
                claims.push(blocks.of(zc.table, c).expect("committed"), point.to_vec(), val);
            }
        }
        t.absorb_ext(b"dsig-piop/zk/zc-evals", &committed_evals);
        zerochecks.push(TableRoundProof { sumcheck: sc, committed_evals });
    }
    memstat::phase("zk/zerochecks");

    // 4. Round-2 denominator-inverse checks & global cross-table fractional sumcheck. Per table, a
    // masked zerocheck of `eq(tau, ·) row_selector(z) sum_j iota^j (D_j psi_j - 1)` over its
    // groups `j`, `D_j` the product of group `j`'s denominators.
    let mut inv_checks = Vec::with_capacity(plan.gkrs.len());
    for (gi, g) in plan.gkrs.iter().enumerate() {
        let table = &desc.tables()[g.table];
        let m = blinded_column_vars(table.log_rows());
        let rows = table.rows();
        let (gs, first) = (&groups.tables[gi], groups.first[gi]);
        let ipows = protocol::powers(t.challenge_ext(), gs.len());
        let tau = t.challenge_exts(m);
        let slot = protocol::slots(table, &g.refs);

        let ones = vec![Fp::ONE; rows];
        let mut tables = vec![SumTable::plain(Cells::Owned(poly::eq_table(&tau))), SumTable::plain(Cells::Base { vals: &ones, len: 1 << m })];
        tables.extend(g.refs.iter().map(|&c| hats.table(g.table, c)));
        let psi_start_in_tabs = tables.len();
        for j in 0..gs.len() {
            tables.push(SumTable::plain(psi_cells(first + j)));
        }

        let raw_deg = groups.inverse_degree(gi);
        let (point, finals, sc) = prove_masked_sumcheck(
            tables,
            Some(rows),
            raw_deg,
            |lo, step, degree, out, work| {
                eval_line(
                    lo,
                    step,
                    degree,
                    |v| {
                        let mut s = Ext5::ZERO;
                        for (j, r) in gs.iter().enumerate() {
                            let mut den = Ext5::ONE;
                            for &(b, k) in &g.terms[r.clone()] {
                                den *= protocol::leaf(&desc.buses()[b].terms()[k], alpha, &bpows, |c| v[2 + slot[c]]).1;
                            }
                            s += ipows[j] * (den * v[psi_start_in_tabs + j] - Ext5::ONE);
                        }
                        v[0] * v[1] * s
                    },
                    out,
                    work,
                )
            },
            &mut pool,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        );

        table_points[g.table].push(point.clone());
        let mut committed_evals = Vec::new();
        for (&c, &val) in g.refs.iter().zip(&finals[2..psi_start_in_tabs]) {
            if table.columns()[c].kind() == ColumnKind::Committed {
                committed_evals.push(val);
                claims.push(blocks.of(g.table, c).expect("committed"), point.to_vec(), val);
            }
        }
        t.absorb_ext(b"dsig-piop/zk/inv-col-evals", &committed_evals);

        // Record the 5 base-field limbs of each group's `psi` at `point`.
        let lay = psi_lay.as_ref().expect("a bus term has a psi block");
        let mut psi_limb_evals = Vec::with_capacity(5 * gs.len());
        for j in 0..gs.len() {
            for limb in 0..5 {
                let col_idx = 5 * (first + j) + limb;
                let lv = poly::mle_eval_base(&psi_stack[lay.range(col_idx)], &point);
                psi_limb_evals.push(lv);
                psi_whir_claims.push((col_idx, lay.point(col_idx, &point), lv));
            }
        }
        t.absorb_ext(b"dsig-piop/zk/inv-psi-evals", &psi_limb_evals);
        inv_checks.push(InverseRoundProof { sumcheck: sc, committed_evals, psi_evals: psi_limb_evals });
    }
    memstat::phase("zk/inverse-checks");

    // Global cross-table fractional sumcheck over `{0,1}^(n_max + 2)`:
    // The two highest coordinates are common to all tables. For short tables the
    // remaining blinding coordinates sit directly above the original row coordinates.
    // Replicate over the unused gap and divide each term by its replication count.
    // The row selector of each table removes every blinding cell before summation.
    let channel_check = if !plan.gkrs.is_empty() || !plan.evals.is_empty() {
        let lpows = if plan.gkrs.is_empty() { Vec::new() } else { protocol::powers(t.challenge_ext(), desc.buses().len()) };
        let eval_w = eval_channel_weights(desc, raw_cols, &plan, t);
        let max_rows = 1usize << n_max;
        let ones = vec![Fp::ONE; max_rows];

        // Each masked term uses its table's blinded cells, lifted by [`SumTable::lifted`]:
        // * a group of one term: `w num psi`, `num` precomputed (it is affine in the columns, so
        //   its extension is the same affine form of theirs);
        // * a larger group: `psi sum_i w_i n_i prod_{j != i} d_j` ([`group_fraction`]) over the
        //   table's referenced columns, read once per table;
        // * an eval group: `w value W`.
        // The precomputed numerators of the one-term groups, and the eval groups' values and `W`.
        let mut nums: Vec<Vec<Fp>> = Vec::new();
        for (g, gs) in plan.gkrs.iter().zip(&groups.tables) {
            for r in gs {
                if let [(b, k)] = g.terms[r.clone()] {
                    let term = &desc.buses()[b].terms()[k];
                    let cells = 1 << blinded_column_vars(desc.tables()[g.table].log_rows());
                    nums.push((0..cells).map(|i| term.numerator().eval(|c| hats.get(g.table, c, i))).collect());
                }
            }
        }
        let mut eval_vals: Vec<(Vec<Fp>, usize)> = Vec::new();
        let mut eval_ws: Vec<Vec<Ext5>> = Vec::new();
        for (et, ws) in plan.evals.iter().zip(eval_w) {
            let cells = 1 << blinded_column_vars(desc.tables()[et.table].log_rows());
            for (g, mut wg) in et.groups.iter().zip(ws) {
                let value = protocol::eval_value(desc, g[0]);
                eval_vals.push(((0..cells).map(|i| value.eval(|c| hats.get(et.table, c, i))).collect(), et.table));
                wg.resize(cells, Ext5::ZERO);
                eval_ws.push(wg);
            }
        }
        let lift = |ti: usize| {
            let n_t = desc.tables()[ti].log_rows().max(MIN_BLINDED_ROW_VARS);
            (1usize << n_t, 1usize << (n_max - n_t), Ext5::from_base(Fp::TWO.pow((n_max - n_t) as u64).inverse()))
        };

        let mut tables = vec![SumTable::plain(Cells::Base { vals: &ones, len: 4 * max_rows })];
        // Small tables use some low coordinates between their rows and the common top two
        // coordinates as additional blinding bits. Only their original rows contribute.
        let mut masks = [0; MIN_BLINDED_ROW_VARS + 1];
        for (n, mask) in masks[..MIN_BLINDED_ROW_VARS].iter_mut().enumerate() {
            if desc.tables().iter().any(|table| table.log_rows() == n) {
                *mask = tables.len();
                let padded_rows = 1 << MIN_BLINDED_ROW_VARS;
                let selector = Cells::Base { vals: &ones[..1 << n], len: 4 * padded_rows };
                tables.push(SumTable::lifted(selector, padded_rows, max_rows / padded_rows));
            }
        }
        let mut parts: [Vec<ChanPart>; MIN_BLINDED_ROW_VARS + 1] = core::array::from_fn(|_| Vec::new());
        let mut next_num = nums.iter();
        for (gi, g) in plan.gkrs.iter().enumerate() {
            let table = &desc.tables()[g.table];
            let (rows_t, rep, inv_rep) = lift(g.table);
            let gs = &groups.tables[gi];
            let group_parts = &mut parts[table.log_rows().min(MIN_BLINDED_ROW_VARS)];
            let refs_at = gs.iter().any(|r| r.len() > 1).then(|| {
                let at = tables.len();
                for &c in &g.refs {
                    let vals = hats.committed(g.table, c).unwrap_or(&raw_cols[g.table][c]);
                    tables.push(SumTable::lifted(Cells::Base { vals, len: 4 * rows_t }, rows_t, rep));
                }
                at
            });
            for (j, r) in gs.iter().enumerate() {
                let psi_at = tables.len();
                tables.push(SumTable::lifted(psi_cells(groups.first[gi] + j), rows_t, rep));
                if let [(b, _)] = g.terms[r.clone()] {
                    let num = next_num.next().expect("one numerator per one-term group");
                    group_parts.push(ChanPart::Pair { w: lpows[b] * inv_rep, a: tables.len(), b: psi_at });
                    tables.push(SumTable::lifted(Cells::Base { vals: num, len: num.len() }, rows_t, rep));
                } else {
                    let terms = g.terms[r.clone()].iter().map(|&(b, k)| (&desc.buses()[b].terms()[k], lpows[b] * inv_rep)).collect();
                    let slot = protocol::slots(table, &g.refs);
                    group_parts.push(ChanPart::Group { terms, slot, refs_at: refs_at.expect("a larger group reads its table's columns"), psi_at });
                }
            }
        }
        for ((vals, ti), wg) in eval_vals.iter().zip(eval_ws) {
            let (rows_t, rep, inv_rep) = lift(*ti);
            let group_parts = &mut parts[desc.tables()[*ti].log_rows().min(MIN_BLINDED_ROW_VARS)];
            group_parts.push(ChanPart::Pair { w: inv_rep, a: tables.len(), b: tables.len() + 1 });
            tables.push(SumTable::lifted(Cells::Base { vals, len: vals.len() }, rows_t, rep));
            tables.push(SumTable::lifted(Cells::Owned(wg), rows_t, rep));
        }

        let raw_deg = groups.channel_degree();
        let (pt_bus, _, sc) = prove_masked_sumcheck(
            tables,
            None,
            raw_deg,
            |lo, step, degree, out, work| {
                eval_line(
                    lo,
                    step,
                    degree,
                    |v| parts.iter().zip(masks).filter(|(ps, _)| !ps.is_empty()).map(|(ps, mask)| {
                        v[mask] * ps.iter().map(|p| p.eval(v, alpha, &bpows)).sum::<Ext5>()
                    }).sum(),
                    out,
                    work,
                )
            },
            &mut pool,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        );

        let mut table_evals = Vec::with_capacity(plan.gkrs.len() + plan.evals.len());
        for (gi, g) in plan.gkrs.iter().enumerate() {
            let lay = psi_lay.as_ref().expect("a bus term has a psi block");
            let table = &desc.tables()[g.table];
            let n_t = table.log_rows();
            let sub_pt = channel_point(n_t, &pt_bus);
            table_points[g.table].push(sub_pt.clone());

            let mut comm_evals = Vec::new();
            for &c in &g.refs {
                if table.columns()[c].kind() == ColumnKind::Committed {
                    let val = poly::mle_eval_base(hats.committed(g.table, c).expect("committed"), &sub_pt);
                    comm_evals.push(val);
                    claims.push(blocks.of(g.table, c).expect("committed"), sub_pt.to_vec(), val);
                }
            }
            let gs = &groups.tables[gi];
            let mut psi_evals = Vec::with_capacity(5 * gs.len());
            for j in 0..gs.len() {
                for limb in 0..5 {
                    let col_idx = 5 * (groups.first[gi] + j) + limb;
                    let lv = poly::mle_eval_base(&psi_stack[lay.range(col_idx)], &sub_pt);
                    psi_evals.push(lv);
                    psi_whir_claims.push((col_idx, lay.point(col_idx, &sub_pt), lv));
                }
            }
            t.absorb_ext(b"dsig-piop/zk/bus-col-evals", &comm_evals);
            t.absorb_ext(b"dsig-piop/zk/bus-psi-evals", &psi_evals);
            table_evals.push((comm_evals, psi_evals));
        }
        for et in &plan.evals {
            let table = &desc.tables()[et.table];
            let sub_pt = channel_point(table.log_rows(), &pt_bus);
            table_points[et.table].push(sub_pt.clone());
            let mut comm_evals = Vec::new();
            for &c in &et.refs {
                if table.columns()[c].kind() == ColumnKind::Committed {
                    let val = poly::mle_eval_base(hats.committed(et.table, c).expect("committed"), &sub_pt);
                    comm_evals.push(val);
                    claims.push(blocks.of(et.table, c).expect("committed"), sub_pt.to_vec(), val);
                }
            }
            t.absorb_ext(b"dsig-piop/zk/eval-col-evals", &comm_evals);
            table_evals.push((comm_evals, Vec::new()));
        }
        Some(GlobalChannelProof { sumcheck: sc, table_evals })
    } else {
        None
    };
    memstat::phase("zk/channel-check");

    // 5. Open the batched commitment(s) and the `psi` commitment.
    for (ti, points) in table_points.iter_mut().enumerate() {
        // The bus and eval checks use the same channel point on a shared table.
        points.dedup();
        if !opening_masks_span(points) {
            return Err(WitnessError::DegenerateOpening { table: desc.tables()[ti].name().into() });
        }
    }
    let (mut batch_claims, hi_anchor, mut rem_claims, rem_anchor) = batched_claims(&layout, claims.batch, libra_whir_claims);
    let anchor_eval = hi_anchor.map(|(z, cell)| {
        let v = Ext5::from_base(batch[cell]);
        t.absorb_ext(b"dsig-piop/zk/anchor-eval", &[v]);
        batch_claims.push((z, v));
        v
    });
    let batch_rem_anchor = rem_anchor.map(|(z, cell)| {
        let v = Ext5::from_base(batch_rem.as_ref().expect("rem stack")[cell]);
        t.absorb_ext(b"dsig-piop/zk/batch-rem-anchor-eval", &[v]);
        rem_claims.push((z, v));
        v
    });
    drop(hats);
    let mut late_open = late.map(|l| {
        let (mut lclaims, anchor) = late_claims(&l.layout, claims.late);
        let anchor_eval = anchor.map(|(z, cell)| {
            let v = Ext5::from_base(l.stack[cell]);
            t.absorb_ext(LABEL_PHASE2_ANCHOR, &[v]);
            lclaims.push((z, v));
            v
        });
        (l.commit, l.params, l.state, lclaims, anchor_eval)
    });
    drop(batch);
    drop(batch_rem);
    drop(psi_stack);
    let mut joint_phase2 = None;
    let (psi_commit, whir) = match (&whir_plan, psi_bundle) {
        (WhirPlan::Pair { params: pp, swapped }, Some((comm, _, state))) => {
            let mut branch = t.clone();
            let joint_claims;
            let rem_open = if desc.supports_joint_phase2_opening() {
                branch.absorb(LABEL_OPEN_PAIR_PHASE2, &[]);
                let (commit, _, state, claims, anchor_eval) = late_open.take().expect("joint phase two");
                joint_claims = claims;
                joint_phase2 = Some(Phase2Opening { commit, anchor_eval, proof: None });
                Some((state, joint_claims.as_slice()))
            } else {
                branch.absorb(b"dsig-piop/zk/open-pair", &[]);
                batch_rem_state.map(|rs| (rs, rem_claims.as_slice()))
            };
            let pclaims = psi_claims(psi_whir_claims);
            let proof = if !swapped {
                dsig_whir::pair::open_pair_with_rem(pp, batch_state, state, [&batch_claims, &pclaims], rem_open, &mut branch)
            } else {
                dsig_whir::pair::open_pair_with_rem(pp, state, batch_state, [&pclaims, &batch_claims], rem_open, &mut branch)
            }
            .expect("WHIR pair open");
            (Some(comm), WhirOpenings::Pair(proof))
        }
        (WhirPlan::Pair { .. }, None) => unreachable!("a pair plan has a psi layout"),
        (WhirPlan::Ring71Tail(_), _) => unreachable!("Ring71Tail opens via zk_finish_linked"),
        (WhirPlan::Separate { .. }, psi_bundle) => {
            let mut jobs = vec![(batch_params, Some(batch_state), batch_claims, None)];
            let psi_commit = match psi_bundle {
                Some((comm, params, state)) => {
                    jobs.push((params, Some(state), psi_claims(psi_whir_claims), None));
                    Some(comm)
                }
                None => None,
            };
            dsig_field::par::for_each_chunk_mut(&mut jobs, 1, |off, part| {
                for (j, (params, state, claims, out)) in part.iter_mut().enumerate() {
                    let mut branch = t.clone();
                    branch.absorb(b"dsig-piop/zk/open-batch", &((off + j) as u64).to_le_bytes());
                    *out = Some(dsig_whir::open(params, state.take().unwrap(), claims, &mut branch).expect("WHIR open"));
                }
            });
            let mut opened = jobs.into_iter().map(|(_, _, _, proof)| proof.unwrap());
            let batch = opened.next().expect("batched opening");
            (psi_commit, WhirOpenings::Separate { batch, psi: opened.next() })
        }
    };
    let phase2 = late_open.map(|(commit, params, state, claims, anchor_eval)| {
        let mut branch = t.clone();
        branch.absorb(LABEL_OPEN_PHASE2, &[]);
        let proof = dsig_whir::open(&params, state, &claims, &mut branch).expect("WHIR open");
        Phase2Opening { commit, anchor_eval, proof: Some(proof) }
    }).or(joint_phase2);
    memstat::phase("zk/whir-open");

    let proof = ZkPiopProof {
        batch_commit,
        batch_rem_commit,
        psi_commit,
        zerochecks,
        inv_checks,
        channel_check,
        anchor_eval,
        batch_rem_anchor,
        whir,
        phase2,
        unified: None,
    };
    if memstat::ENABLED {
        // The digest pins the proof bytes under a seeded `rng`, so a memory refactor that keeps
        // it is a no-op on the transcript and on every value the proof carries.
        let bytes = proof.to_bytes();
        let bytes_len = bytes.len();
        let digest: String = dsig_field::keccak::keccak256(&bytes).iter().map(|b| format!("{b:02x}")).collect();
        drop(bytes);
        memstat::phase("zk/serialize-for-digest");
        eprint!("{}memstat proof {} bytes keccak256 {digest}\n", memstat::report(), bytes_len);
    }
    Ok((proof, crate::oracle::Claims::new(desc).keccak))
}

/// Verify a hiding-mode proof (`Libra` + column blinding + hiding `dsig-whir`) against `public`,
/// returning any remaining `KeccakObligation`s. Crate-private: callers use [`verify_zk_closed`] or
/// [`verify_zk_open`], so the obligations cannot be dropped silently.
/// A claim the PIOP half of [`verify_zk`] leaves on committed column `column` of table `table`:
/// its blinded extension `C_hat` ([`blinded_column_vars`] variables) has `value` at `point`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkColumnClaim {
    pub table: usize,
    pub column: usize,
    pub point: Vec<Ext5>,
    pub value: Ext5,
}

/// A claim on the Libra mask bank: the mask of `slot`, read as a polynomial of degree
/// `2^ell - 1` ([`limb_mask_opening_point`]), has `value` at `r`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLibraClaim {
    pub slot: usize,
    pub ell: usize,
    pub r: Ext5,
    pub value: Ext5,
}

/// A claim on base-field limb `limb` of the blinded inverse `psi_hat` of group `group` of bus
/// terms (groups numbered in `Schedule::gkrs` order, [`PsiGroups`]): it has `value` at `point`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkPsiClaim {
    pub group: usize,
    pub limb: usize,
    pub point: Vec<Ext5>,
    pub value: Ext5,
}

/// The claims of the PIOP half of [`verify_zk`], in the order it makes them; the WHIR openings
/// of step 5 are these, mapped onto the batch and `psi` layouts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ZkClaims {
    /// The second-phase challenge, if the descriptor has a second phase.
    pub phase2_challenge: Option<Ext5>,
    pub columns: Vec<ZkColumnClaim>,
    pub libra: Vec<ZkLibraClaim>,
    pub psi: Vec<ZkPsiClaim>,
}

/// The PIOP half of [`verify_zk`] (steps 1-4: shape, transcript, the masked sumchecks and their
/// final checks) and the claims it leaves, **without the WHIR openings**: an `Ok` here does not
/// verify a proof. It exists for the differential KAT against the Lean model
/// (`Dsig.Piop.PiopZkVerifier`). Short tables have the wider blinding faces described above.
#[doc(hidden)]
pub fn verify_zk_unopened(public: &PublicInputs, proof: &ZkPiopProof, t: &mut Transcript) -> Result<ZkClaims, ZkVerifyError> {
    verify_zk_piop(public, proof, psi_group_size(public.descriptor()), LinkedTailTarget::Qrom128, SecurityTier::Standard128, None, t).map(|half| half.claims)
}

/// [`verify_zk_unopened`] with `k` bus terms per committed inverse ([`prove_zk_grouped`]).
#[doc(hidden)]
pub fn verify_zk_unopened_grouped(public: &PublicInputs, proof: &ZkPiopProof, k: usize, t: &mut Transcript) -> Result<ZkClaims, ZkVerifyError> {
    verify_zk_piop(public, proof, k, LinkedTailTarget::Qrom128, SecurityTier::Standard128, None, t).map(|half| half.claims)
}

/// [`verify_zk_unopened`] for a descriptor with a second phase ([`verify_zk2_closed`]).
#[doc(hidden)]
pub fn verify_zk2_unopened<'d>(
    public: &PublicInputs<'d>,
    proof: &ZkPiopProof,
    external: &[u8],
    phase2_public: Phase2Values<'_, 'd>,
    t: &mut Transcript,
) -> Result<ZkClaims, ZkVerifyError> {
    verify_zk_piop(public, proof, psi_group_size(public.descriptor()), LinkedTailTarget::Qrom128, SecurityTier::Standard128, Some((external, phase2_public)), t)
        .map(|half| half.claims)
}

/// What [`verify_zk_piop`] hands to the openings: the claims mapped onto each commitment.
struct PiopHalf {
    claims: ZkClaims,
    layout: SplitBatchLayout,
    whir_plan: WhirPlan,
    psi_params: Option<WhirParams>,
    col_claims: ColClaims,
    libra_whir_claims: Vec<(Vec<Ext5>, Ext5)>,
    extra_batch_claims: Vec<(Vec<Ext5>, Ext5)>,
    psi_whir_claims: Vec<(usize, Vec<Ext5>, Ext5)>,
    late_layout: Option<BatchLayout>,
}

fn verify_zk<'d>(
    public: &PublicInputs<'d>,
    proof: &ZkPiopProof,
    k: usize,
    target: LinkedTailTarget,
    tier: SecurityTier,
    phase2: Option<(&[u8], Phase2Values<'_, 'd>)>,
    t: &mut Transcript,
) -> Result<Vec<KeccakObligation>, ZkVerifyError> {
    let PiopHalf { claims: _, layout, whir_plan, psi_params, col_claims, libra_whir_claims, extra_batch_claims, psi_whir_claims, late_layout } =
        verify_zk_piop(public, proof, k, target, tier, phase2, t)?;
    let batch_params = whir_plan.batch();
    let ColClaims { batch: per_column_claims, late: late_per_block } = col_claims;

    // 5. Verify the batched opening(s), the `psi` opening and the second-phase opening.
    let (mut batch_claims, mut hi_anchor, mut rem_claims, rem_anchor) = batched_claims(&layout, per_column_claims, libra_whir_claims);
    if !extra_batch_claims.is_empty() {
        hi_anchor = None;
        batch_claims.extend(extra_batch_claims);
    }
    match (hi_anchor, proof.anchor_eval) {
        (None, None) => {}
        (Some((z, _)), Some(v)) => {
            t.absorb_ext(b"dsig-piop/zk/anchor-eval", &[v]);
            batch_claims.push((z, v));
        }
        _ => return Err(ZkVerifyError::Shape),
    }
    match (rem_anchor, proof.batch_rem_anchor) {
        (None, None) => {}
        (Some((z, _)), Some(v)) => {
            t.absorb_ext(b"dsig-piop/zk/batch-rem-anchor-eval", &[v]);
            rem_claims.push((z, v));
        }
        _ => return Err(ZkVerifyError::Shape),
    }
    let late = match (&late_layout, &proof.phase2) {
        (None, None) => None,
        (Some(lay), Some(p2)) => {
            let (mut claims, anchor) = late_claims(lay, late_per_block);
            match (anchor, p2.anchor_eval) {
                (None, None) => {}
                (Some((z, _)), Some(v)) => {
                    t.absorb_ext(LABEL_PHASE2_ANCHOR, &[v]);
                    claims.push((z, v));
                }
                _ => return Err(ZkVerifyError::Shape),
            }
            Some((lay.vars, p2, claims))
        }
        _ => return Err(ZkVerifyError::Shape),
    };
    match (&whir_plan, &proof.whir) {
        (WhirPlan::Pair { params: pp, swapped }, WhirOpenings::Pair(wp)) => {
            let comm = proof.psi_commit.as_ref().ok_or(ZkVerifyError::Shape)?;
            let pclaims = psi_claims(psi_whir_claims);
            let mut branch = t.clone();
            let rem_ver = if public.descriptor().supports_joint_phase2_opening() {
                let (_, p2, claims) = late.as_ref().ok_or(ZkVerifyError::Shape)?;
                branch.absorb(LABEL_OPEN_PAIR_PHASE2, &[]);
                Some((&p2.commit, claims.as_slice()))
            } else {
                branch.absorb(b"dsig-piop/zk/open-pair", &[]);
                proof.batch_rem_commit.as_ref().map(|rc| (rc, rem_claims.as_slice()))
            };
            if !swapped {
                dsig_whir::pair::verify_pair_with_rem(pp, [&proof.batch_commit, comm], [&batch_claims, &pclaims], rem_ver, wp, &mut branch)
            } else {
                dsig_whir::pair::verify_pair_with_rem(pp, [comm, &proof.batch_commit], [&pclaims, &batch_claims], rem_ver, wp, &mut branch)
            }
            .map_err(ZkVerifyError::Whir)?;
        }
        (WhirPlan::Ring71Tail(plan), WhirOpenings::Ring71Tail(tp)) => {
            let comm = proof.psi_commit.as_ref().ok_or(ZkVerifyError::Shape)?;
            let (_, p2, lclaims) = late.as_ref().ok_or(ZkVerifyError::Shape)?;
            let pclaims = psi_claims(psi_whir_claims);
            let mut branch = t.clone();
            branch.absorb(LABEL_OPEN_PAIR_PHASE2, &[]);
            ring71_tail::verify_ring71_tail(
                plan,
                [&proof.batch_commit, comm, &p2.commit],
                [&batch_claims, &pclaims, lclaims.as_slice()],
                tp,
                &mut branch,
            )
            .map_err(ZkVerifyError::Whir)?;
        }
        (WhirPlan::Separate { .. }, WhirOpenings::Separate { batch, psi }) => {
            if psi.is_some() != psi_params.is_some() {
                return Err(ZkVerifyError::Shape);
            }
            let mut jobs = vec![(batch_params, &proof.batch_commit, batch_claims, batch)];
            if let (Some(params), Some(comm), Some(wp)) = (&psi_params, &proof.psi_commit, psi) {
                jobs.push((params.clone(), comm, psi_claims(psi_whir_claims), wp));
            }
            let checks = dsig_field::par::map_range(jobs.len(), 1, |j| {
                let (params, comm, claims, wp) = &jobs[j];
                let mut branch = t.clone();
                branch.absorb(b"dsig-piop/zk/open-batch", &(j as u64).to_le_bytes());
                dsig_whir::verify(params, comm, claims, wp, &mut branch).map_err(ZkVerifyError::Whir)
            });
            for check in checks {
                check?;
            }
        }
        _ => return Err(ZkVerifyError::Shape),
    }
    if let Some((vars, p2, claims)) = late && !public.descriptor().supports_joint_phase2_opening() {
        let opening = p2.proof.as_ref().ok_or(ZkVerifyError::Shape)?;
        let params = WhirParams::for_tier(vars, true, tier).map_err(|_| ZkVerifyError::Shape)?;
        let mut branch = t.clone();
        branch.absorb(LABEL_OPEN_PHASE2, &[]);
        dsig_whir::verify(&params, &p2.commit, &claims, opening, &mut branch).map_err(ZkVerifyError::Whir)?;
    }

    Ok(crate::oracle::Claims::new(public.descriptor()).keccak)
}

/// The value of group `group`'s `psi` from its five sent limb values at `point`, recording the
/// limbs' claims on the `psi` commitment.
fn read_psi(
    limbs: [Ext5; 5],
    group: usize,
    point: &[Ext5],
    lay: &BatchLayout,
    psi_whir_claims: &mut Vec<(usize, Vec<Ext5>, Ext5)>,
    claims: &mut ZkClaims,
) -> Ext5 {
    for (limb, &v) in limbs.iter().enumerate() {
        let col = 5 * group + limb;
        psi_whir_claims.push((col, lay.point(col, point), v));
        claims.psi.push(ZkPsiClaim { group, limb, point: point.to_vec(), value: v });
    }
    combine_ext5_limbs(&limbs)
}

/// The Libra claims of one replayed masked sumcheck: slot `slot0 + i` at round `i`'s challenge.
fn record_libra(claims: &mut ZkClaims, slot0: usize, raw_deg: usize, point: &[Ext5], mask_evals: &[Ext5]) {
    let ell = zk_degree_params(raw_deg).0;
    for (i, (&r, &value)) in point.iter().zip(mask_evals).enumerate() {
        claims.libra.push(ZkLibraClaim { slot: slot0 + i, ell, r, value });
    }
}

fn verify_zk_piop<'d>(
    public: &PublicInputs<'d>,
    proof: &ZkPiopProof,
    k: usize,
    target: LinkedTailTarget,
    tier: SecurityTier,
    phase2: Option<(&[u8], Phase2Values<'_, 'd>)>,
    t: &mut Transcript,
) -> Result<PiopHalf, ZkVerifyError> {
    public.check_except(&[]).map_err(ZkVerifyError::PublicInputs)?;
    let desc = public.descriptor();
    if desc.second_phase().is_some() != phase2.is_some() {
        return Err(ZkVerifyError::SecondPhase);
    }
    if desc.supports_unified_linked() {
        return unified::verify_zk_piop_linked(public, proof, target, phase2.expect("checked"), t);
    }
    if proof.unified.is_some() {
        return Err(ZkVerifyError::Shape);
    }
    let plan = Schedule::new(desc);
    let joint_late = desc.supports_joint_phase2_opening();
    if proof.phase2.as_ref().is_some_and(|p| p.proof.is_none()) != joint_late {
        return Err(ZkVerifyError::Shape);
    }
    let groups = PsiGroups::new(&plan, k);
    protocol::bind_statement(desc, public.columns(), &[], t);
    let late_lay = late_layout(desc);
    let psi_lay = psi_layout(desc, &plan, &groups);

    if proof.zerochecks.len() != plan.zerochecks.len()
        || proof.inv_checks.len() != plan.gkrs.len()
        || proof.channel_check.is_some() != (!plan.gkrs.is_empty() || !plan.evals.is_empty())
        || proof.psi_commit.is_some() != psi_lay.is_some()
        || proof.phase2.is_some() != late_lay.is_some()
    {
        return Err(ZkVerifyError::Shape);
    }

    let n_max = desc.tables().iter().map(|tb| tb.log_rows()).max().unwrap_or(0).max(MIN_BLINDED_ROW_VARS);
    let total_sc_rounds = total_sc_rounds(desc, &plan);
    let slot_vars = total_sc_rounds.max(1).next_power_of_two().trailing_zeros() as usize;
    let (layout, col_block, whir_plan) =
        SplitBatchLayout::for_descriptor_with_plan(desc, total_sc_rounds, psi_lay.as_ref().map(|l| l.vars), joint_late, tier)
            .map_err(|_| ZkVerifyError::Shape)?;
    if proof.batch_rem_commit.is_some() != layout.rem.is_some() {
        return Err(ZkVerifyError::Shape);
    }
    let libra_block = layout.num_blocks() - 1;
    let libra_wvars = layout.block_width(libra_block);
    t.absorb(b"dsig-piop/zk/batch-commit", &proof.batch_commit.to_bytes());
    if let Some(rc) = &proof.batch_rem_commit {
        t.absorb(b"dsig-piop/zk/batch-rem-commit", &rc.to_bytes());
    }

    // The second phase: the external bytes, the challenge, the caller's public columns at it, and
    // the second-phase commitment.
    let mut phase2_challenge = None;
    let merged = match phase2 {
        None => None,
        Some((external, values)) => {
            #[cfg(test)]
            let first = fault_hooks::PHASE2_COMMIT_FIRST.get();
            #[cfg(not(test))]
            let first = false;
            let absorb_late = |t: &mut Transcript| {
                if let Some(p2) = &proof.phase2 {
                    t.absorb(LABEL_PHASE2_COMMIT, &p2.commit.to_bytes());
                }
            };
            if first {
                absorb_late(t);
            }
            let c = draw_phase2_challenge(external, t);
            let mut p2 = Phase2Public::new(desc);
            values(c, &mut p2).map_err(ZkVerifyError::PublicInputs)?;
            let cols = public.with_second(p2).map_err(ZkVerifyError::PublicInputs)?;
            protocol::absorb_second_public(desc, &cols, t);
            if !first {
                absorb_late(t);
            }
            phase2_challenge = Some(c);
            Some(cols)
        }
    };
    let pub_cols: &[Vec<Vec<Fp>>] = merged.as_deref().unwrap_or(public.columns());
    let blocks = Blocks { batch: col_block, late: late_blocks(desc) };

    let alpha = t.challenge_ext();
    let bpows = protocol::powers(t.challenge_ext(), protocol::max_arity(desc));

    let psi_info = match psi_lay {
        Some(lay) => {
            let params = whir_plan.psi().ok_or(ZkVerifyError::Shape)?;
            let comm = proof.psi_commit.as_ref().ok_or(ZkVerifyError::Shape)?;
            t.absorb(b"dsig-piop/zk/psi-commit", &comm.to_bytes());
            Some((params, lay))
        }
        None => None,
    };

    let mut per_column_claims = ColClaims::new(&layout, late_lay.as_ref());
    let mut libra_whir_claims: Vec<(Vec<Ext5>, Ext5)> = Vec::new();
    let mut psi_whir_claims: Vec<(usize, Vec<Ext5>, Ext5)> = Vec::new();
    let mut slot_cursor = 0usize;
    let mut claims = ZkClaims { phase2_challenge, ..ZkClaims::default() };

    let eval_col_ext = |ti: usize,
                        c: usize,
                        pt: &[Ext5],
                        sent_iter: &mut core::slice::Iter<'_, Ext5>,
                        per_column_claims: &mut ColClaims,
                        claims: &mut ZkClaims|
     -> Result<Ext5, ZkVerifyError> {
        let table = &desc.tables()[ti];
        let n_t = table.log_rows();
        let row_scale = row_selector(n_t, pt);
        Ok(match table.columns()[c].kind() {
            ColumnKind::Committed => {
                let val = *sent_iter.next().ok_or(ZkVerifyError::Shape)?;
                per_column_claims.push(blocks.of(ti, c).ok_or(ZkVerifyError::Shape)?, pt.to_vec(), val);
                claims.columns.push(ZkColumnClaim { table: ti, column: c, point: pt.to_vec(), value: val });
                val
            }
            ColumnKind::Public => row_scale * poly::mle_eval_base(&pub_cols[ti][c], &pt[..n_t]),
            ColumnKind::Preprocessed => row_scale * table.preprocessed_eval(c, &pt[..n_t]).unwrap(),
        })
    };

    // 3. Replay zerochecks.
    for (zc, zp) in plan.zerochecks.iter().zip(&proof.zerochecks) {
        let table = &desc.tables()[zc.table];
        let n_t = table.log_rows();
        let m = blinded_column_vars(n_t);
        let gpows = protocol::powers(t.challenge_ext(), zc.gates.len());
        let tau = t.challenge_exts(m);
        let raw_deg = zc.degree + 1;
        let slot0 = slot_cursor;
        let (point, reduced_f) = replay_masked_sumcheck(
            m,
            raw_deg,
            &zp.sumcheck,
            &mut slot_cursor,
            slot_vars,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        )?;

        record_libra(&mut claims, slot0, raw_deg, &point, &zp.sumcheck.mask_evals);
        let n_comm_refs = zc.refs.iter().filter(|&&c| table.columns()[c].kind() == ColumnKind::Committed).count();
        if zp.committed_evals.len() != n_comm_refs {
            return Err(ZkVerifyError::Shape);
        }
        let mut sent_iter = zp.committed_evals.iter();
        let mut vals = Vec::with_capacity(zc.refs.len());
        for &c in &zc.refs {
            vals.push(eval_col_ext(zc.table, c, &point, &mut sent_iter, &mut per_column_claims, &mut claims)?);
        }
        t.absorb_ext(b"dsig-piop/zk/zc-evals", &zp.committed_evals);

        let slot = protocol::slots(table, &zc.refs);
        let mask_val = row_selector(n_t, &point);
        let g = protocol::gate_combination(desc, &zc.gates, &gpows, |c| vals[slot[c]]);
        if reduced_f != poly::eq_eval(&tau, &point) * mask_val * g {
            return Err(ZkVerifyError::Zerocheck { table: table.name().into() });
        }
    }

    // 4. Replay inverse checks & global channel check.
    for (gi, (g, ic)) in plan.gkrs.iter().zip(&proof.inv_checks).enumerate() {
        let table = &desc.tables()[g.table];
        let n_t = table.log_rows();
        let m = blinded_column_vars(n_t);
        let (gs, first) = (&groups.tables[gi], groups.first[gi]);
        let ipows = protocol::powers(t.challenge_ext(), gs.len());
        let tau = t.challenge_exts(m);
        let raw_deg = groups.inverse_degree(gi);
        let slot0 = slot_cursor;
        let (point, reduced_f) = replay_masked_sumcheck(
            m,
            raw_deg,
            &ic.sumcheck,
            &mut slot_cursor,
            slot_vars,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        )?;

        record_libra(&mut claims, slot0, raw_deg, &point, &ic.sumcheck.mask_evals);
        let n_comm_refs = g.refs.iter().filter(|&&c| table.columns()[c].kind() == ColumnKind::Committed).count();
        if ic.committed_evals.len() != n_comm_refs || ic.psi_evals.len() != 5 * gs.len() {
            return Err(ZkVerifyError::Shape);
        }
        let mut sent_iter = ic.committed_evals.iter();
        let mut vals = Vec::with_capacity(g.refs.len());
        for &c in &g.refs {
            vals.push(eval_col_ext(g.table, c, &point, &mut sent_iter, &mut per_column_claims, &mut claims)?);
        }
        t.absorb_ext(b"dsig-piop/zk/inv-col-evals", &ic.committed_evals);
        t.absorb_ext(b"dsig-piop/zk/inv-psi-evals", &ic.psi_evals);

        let (_, lay) = psi_info.as_ref().ok_or(ZkVerifyError::Shape)?;
        let slot = protocol::slots(table, &g.refs);
        let mask_val = row_selector(n_t, &point);
        let mut sum_groups = Ext5::ZERO;
        for (j, r) in gs.iter().enumerate() {
            let psi_v = read_psi(ic.psi_evals[5 * j..5 * j + 5].try_into().expect("five limbs"), first + j, &point, lay, &mut psi_whir_claims, &mut claims);
            let mut den = Ext5::ONE;
            for &(b, k) in &g.terms[r.clone()] {
                den *= protocol::leaf(&desc.buses()[b].terms()[k], alpha, &bpows, |c| vals[slot[c]]).1;
            }
            sum_groups += ipows[j] * (den * psi_v - Ext5::ONE);
        }
        if reduced_f != poly::eq_eval(&tau, &point) * mask_val * sum_groups {
            return Err(ZkVerifyError::InverseCheck { table: table.name().into() });
        }
    }

    if let Some(cc) = &proof.channel_check {
        let lpows = if plan.gkrs.is_empty() { Vec::new() } else { protocol::powers(t.challenge_ext(), desc.buses().len()) };
        let eval_w = eval_channel_weights(desc, pub_cols, &plan, t);
        let m_bus = n_max + 2;
        let raw_deg = groups.channel_degree();
        if cc.table_evals.len() != plan.gkrs.len() + plan.evals.len() {
            return Err(ZkVerifyError::Shape);
        }
        let slot0 = slot_cursor;
        let (pt_bus, reduced_f) = replay_masked_sumcheck(
            m_bus,
            raw_deg,
            &cc.sumcheck,
            &mut slot_cursor,
            slot_vars,
            libra_wvars,
            &mut libra_whir_claims,
            t,
        )?;

        record_libra(&mut claims, slot0, raw_deg, &pt_bus, &cc.sumcheck.mask_evals);

        let mut expected_sum = Ext5::ZERO;
        for (gi, (g, (comm_evals, psi_evals))) in plan.gkrs.iter().zip(&cc.table_evals).enumerate() {
            let (_, lay) = psi_info.as_ref().ok_or(ZkVerifyError::Shape)?;
            let table = &desc.tables()[g.table];
            let n_t = table.log_rows();
            let inv_rep = Ext5::from_base(Fp::TWO.pow((n_max - n_t.max(MIN_BLINDED_ROW_VARS)) as u64).inverse());
            let sub_pt = channel_point(n_t, &pt_bus);
            let mask_val = row_selector(n_t, &sub_pt);
            let (gs, first) = (&groups.tables[gi], groups.first[gi]);

            let n_comm_refs = g.refs.iter().filter(|&&c| table.columns()[c].kind() == ColumnKind::Committed).count();
            if comm_evals.len() != n_comm_refs || psi_evals.len() != 5 * gs.len() {
                return Err(ZkVerifyError::Shape);
            }
            let mut sent_iter = comm_evals.iter();
            let mut vals = Vec::with_capacity(g.refs.len());
            for &c in &g.refs {
                vals.push(eval_col_ext(g.table, c, &sub_pt, &mut sent_iter, &mut per_column_claims, &mut claims)?);
            }
            t.absorb_ext(b"dsig-piop/zk/bus-col-evals", comm_evals);
            t.absorb_ext(b"dsig-piop/zk/bus-psi-evals", psi_evals);

            let slot = protocol::slots(table, &g.refs);
            for (j, r) in gs.iter().enumerate() {
                let psi_v = read_psi(psi_evals[5 * j..5 * j + 5].try_into().expect("five limbs"), first + j, &sub_pt, lay, &mut psi_whir_claims, &mut claims);
                let leaves = g.terms[r.clone()]
                    .iter()
                    .map(|&(b, k)| (lpows[b], protocol::leaf(&desc.buses()[b].terms()[k], alpha, &bpows, |c| vals[slot[c]])));
                expected_sum += mask_val * inv_rep * group_fraction(leaves).0 * psi_v;
            }
        }
        // Both the summand selector and the zero-extended eval weights vanish off the original rows.
        for ((et, (comm_evals, psi_evals)), ws) in plan.evals.iter().zip(&cc.table_evals[plan.gkrs.len()..]).zip(&eval_w) {
            let table = &desc.tables()[et.table];
            let n_t = table.log_rows();
            let inv_rep = Ext5::from_base(Fp::TWO.pow((n_max - n_t.max(MIN_BLINDED_ROW_VARS)) as u64).inverse());
            let sub_pt = channel_point(n_t, &pt_bus);
            let mask_val = row_selector(n_t, &sub_pt);
            let n_comm_refs = et.refs.iter().filter(|&&c| table.columns()[c].kind() == ColumnKind::Committed).count();
            if comm_evals.len() != n_comm_refs || !psi_evals.is_empty() {
                return Err(ZkVerifyError::Shape);
            }
            let mut sent_iter = comm_evals.iter();
            let mut vals = Vec::with_capacity(et.refs.len());
            for &c in &et.refs {
                vals.push(eval_col_ext(et.table, c, &sub_pt, &mut sent_iter, &mut per_column_claims, &mut claims)?);
            }
            t.absorb_ext(b"dsig-piop/zk/eval-col-evals", comm_evals);
            let slot = protocol::slots(table, &et.refs);
            for (g, wg) in et.groups.iter().zip(ws) {
                let w_v = poly::mle_eval(wg, &pt_bus[..n_t]) * mask_val;
                let value_v = protocol::eval_value(desc, g[0]).eval(|c| vals[slot[c]]);
                expected_sum += mask_val * inv_rep * value_v * w_v;
            }
        }
        if reduced_f != expected_sum {
            return Err(ZkVerifyError::ChannelBalance);
        }
    }

    let psi_params = psi_info.map(|(params, _)| params);
    Ok(PiopHalf {
        claims,
        layout,
        whir_plan,
        psi_params,
        col_claims: per_column_claims,
        libra_whir_claims,
        extra_batch_claims: Vec::new(),
        psi_whir_claims,
        late_layout: late_lay,
    })
}

/// The wrong `psi` rows the test hooks commit for one group, replacing its honest inverse.
#[cfg(test)]
fn psi_mutations(
    desc: &crate::ir::PiopDescriptor,
    g: &protocol::Gkr,
    r: core::ops::Range<usize>,
    tc: &[Vec<Fp>],
    alpha: Ext5,
    bpows: &[Ext5],
    psi: &mut [Ext5],
) {
    if fault_hooks::PSI_INVERTS_FIRST_TERM.get() && r.len() > 1 {
        let (b, k) = g.terms[r.start];
        let term = &desc.buses()[b].terms()[k];
        for (x, p) in psi.iter_mut().enumerate() {
            *p = protocol::leaf_base(term, alpha, bpows, |c| tc[c][x]).1.inverse();
        }
    }
    if fault_hooks::PSI_ROW_SHIFT.get() {
        psi.rotate_left(1);
    }
}

/// Hooks for the negative tests: commit a batch (or `psi` or second-phase stack) whose block
/// `TAMPER_BLOCK` (`TAMPER_PSI_BLOCK`, `TAMPER_LATE_BLOCK`) differs from the one the sumchecks
/// read in its first cell, and run a weakened protocol that leaves block `DROP_BLOCK`'s
/// (`DROP_PSI_BLOCK`'s, `DROP_LATE_BLOCK`'s) claims out of the opening, prover and verifier both.
/// The weakened two-phase orders: `SKIP_EXTERNAL` leaves the external bytes out of the transcript
/// and `PHASE2_COMMIT_FIRST` absorbs the second-phase commitment before the challenge (prover and
/// verifier both); `REPLACE_FIRST_PHASE` lets the prover finish with first-phase columns other
/// than those it committed, reading the new ones in every sumcheck.
#[cfg(test)]
mod fault_hooks {
    thread_local! {
        pub static TAMPER_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        pub static DROP_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        pub static TAMPER_PSI_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        pub static DROP_PSI_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        pub static TAMPER_LATE_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        pub static DROP_LATE_BLOCK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        pub static SKIP_EXTERNAL: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
        pub static PHASE2_COMMIT_FIRST: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
        pub static REPLACE_FIRST_PHASE: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
        /// The prover's `alpha` is moved so that the first bus term's denominator is zero on
        /// this row.
        pub static ALPHA_HITS_ROW: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
        /// The prover commits, for every group of several terms, the inverse of its first term's
        /// denominator alone.
        pub static PSI_INVERTS_FIRST_TERM: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
        /// The prover commits every group's inverse shifted by one row (`psi(x) = 1 / D(x + 1)`).
        pub static PSI_ROW_SHIFT: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    }

    /// Clears every hook when dropped, so a panicking test leaves none set on its thread.
    pub struct Reset;

    impl Drop for Reset {
        fn drop(&mut self) {
            for hook in [&TAMPER_BLOCK, &DROP_BLOCK, &TAMPER_PSI_BLOCK, &DROP_PSI_BLOCK, &TAMPER_LATE_BLOCK, &DROP_LATE_BLOCK, &ALPHA_HITS_ROW] {
                hook.set(None);
            }
            for hook in [&SKIP_EXTERNAL, &PHASE2_COMMIT_FIRST, &REPLACE_FIRST_PHASE, &PSI_INVERTS_FIRST_TERM, &PSI_ROW_SHIFT] {
                hook.set(false);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn opening_rank_guard_refuses_degenerate_challenges() {
        let points = vec![vec![Ext5::ZERO; 5]];
        assert!(!opening_masks_span(&points));
        let mut rng = XofRng::from_seed([74; 32]);
        for vars in [5, 8, 16] {
            let points: Vec<Vec<_>> = (0..3).map(|_| (0..vars).map(|_| rng.ext5()).collect()).collect();
            assert!(opening_masks_span(&points));
        }
    }

    /// Whenever `psi` is present, `whir_plan` always selects staggered single-tree `Pair` (equal
    /// size, unequal size in either direction, or three-commitment split batch), and uses `Separate`
    /// only when there is no `psi` commitment.
    #[test]
    fn whir_plan_staggers_equal_unequal_and_split_batch() {
        let Ok(WhirPlan::Pair { params, swapped }) = whir_plan(25, None, Some(25)) else { panic!("equal pair") };
        assert!(!swapped);
        assert_eq!(params, dsig_whir::pair::PairParams::shipped(25).unwrap());

        let Ok(WhirPlan::Pair { params: p_hi, swapped: s_hi }) = whir_plan(24, None, Some(22)) else { panic!("unequal hi") };
        assert!(!s_hi);
        assert_eq!(p_hi.single().schedule.config.num_vars, 24);
        assert_eq!(p_hi.b_single().schedule.config.num_vars, 22);

        let Ok(WhirPlan::Pair { params: p_sw, swapped: s_sw }) = whir_plan(18, None, Some(21)) else { panic!("unequal swapped") };
        assert!(s_sw);
        assert_eq!(p_sw.single().schedule.config.num_vars, 21);
        assert_eq!(p_sw.b_single().schedule.config.num_vars, 18);

        let Ok(WhirPlan::Pair { params: p_rem, swapped: s_rem }) = whir_plan(24, Some(21), Some(23)) else { panic!("split 3-comm") };
        assert!(!s_rem);
        assert_eq!(p_rem.rem_single().expect("rem").schedule.config.num_vars, 21);

        assert!(matches!(whir_plan(25, None, None), Ok(WhirPlan::Separate { psi: None, .. })));
        assert_eq!(whir_plan(25, Some(21), None).err(), Some(21), "split without psi is refused");
        assert_eq!(whir_plan(64, None, None).err(), Some(64), "a size without a shipped schedule is refused");
        assert_eq!(whir_plan(64, None, Some(64)).err(), Some(64));
        assert_eq!(whir_plan(25, None, Some(64)).err(), Some(64));
        assert!(WhirParams::new(8, true).is_ok());
        assert_eq!(whir_plan_with(8, None, Some(8), |_, _, _| Err::<PairParams, ()>(())).err(), Some(8));
    }

    #[test]
    fn split_batch_layout_packs_aligned_and_saves_padding() {
        // Mimic an ML-DSA-like batch: 16.78M + 1.05M + 0.26M = 18.09M cells (unsplit = 2^25 = 33.55M).
        let widths = [23, 23, 20, 18, 12];
        let split = SplitBatchLayout::new(&widths, true);
        assert_eq!(split.hi.vars, 24);
        let rem = split.rem.as_ref().expect("splits when total in (2^24, 2^24 + 2^23]");
        assert_eq!(rem.vars, 21);
        for &(w, off) in &split.hi.blocks {
            assert_eq!(off % (1 << w), 0);
        }
        for &(w, off) in &rem.blocks {
            assert_eq!(off % (1 << w), 0);
        }
        assert_eq!((1usize << split.hi.vars) + (1usize << rem.vars), (1 << 24) + (1 << 21));
        // Small batches (< 2^20) or near-full batches (> 3/4 of full_pow2) stay unsplit.
        assert!(SplitBatchLayout::new(&[10, 12, 4, 10], true).rem.is_none());
        assert!(SplitBatchLayout::new(&[23, 23, 22, 22, 20], true).rem.is_none());
    }

    use super::*;
    use crate::test_common as common;
    use dsig_whir::stack_columns;

    /// The batch layout packs largest first and pins the offsets `Dsig.Piop.Batch` computes for
    /// widths `[12, 10, 10, 4]` (`packFrom [12, 10, 10, 4] 0 = [0, 4096, 5120, 6144]`), here given
    /// out of order; the point of a block claim is the claim followed by its block bits.
    #[test]
    fn batch_layout_packs_largest_first() {
        let layout = BatchLayout::new(&[10, 12, 4, 10]);
        assert_eq!(layout.blocks, vec![(10, 4096), (12, 0), (4, 6144), (10, 5120)]);
        assert_eq!(layout.vars, 13);
        for &(w, off) in &layout.blocks {
            assert_eq!(off % (1 << w), 0, "aligned");
        }
        let mut rng = XofRng::from_seed([2; 32]);
        let batch: Vec<Fp> = (0..1 << layout.vars).map(|_| rng.fp()).collect();
        for b in 0..4 {
            let z: Vec<Ext5> = (0..layout.blocks[b].0).map(|_| rng.ext5()).collect();
            assert_eq!(poly::mle_eval_base(&batch, &layout.point(b, &z)), poly::mle_eval_base(&batch[layout.range(b)], &z), "block {b}");
        }
    }

    /// Falsifier: the same for the `psi` commitment, on `detvpa_json` (32- and 64-row tables on
    /// LogUp buses, so its `psi` blocks have two sizes): a `psi` limb column committed with one
    /// cell off is rejected by the `psi` opening, for a block of each size, and accepted when that
    /// block's claims are left out.
    #[test]
    fn regression_a_tampered_psi_block_is_caught_by_its_claims() {
        let desc = common::load(common::DETVPA_CBOR, common::DETVPA_PIN);
        let w = common::detvpa_witness(&desc, r#"{"a":"secret"}"#, 6..12);
        let plan = Schedule::new(&desc);
        let lay = psi_layout(&desc, &plan, &PsiGroups::new(&plan, psi_group_size(&desc))).expect("detvpa_json has bus terms");
        let widths: Vec<usize> = lay.blocks.iter().map(|b| b.0).collect();
        let small = (0..widths.len()).find(|&b| widths[b] < *widths.iter().max().unwrap()).expect("two psi block sizes");
        let large = (0..widths.len()).find(|&b| widths[b] == *widths.iter().max().unwrap()).unwrap();
        let run = |tamper: Option<usize>, drop: Option<usize>| {
            let _reset = fault_hooks::Reset;
            fault_hooks::TAMPER_PSI_BLOCK.set(tamper);
            fault_hooks::DROP_PSI_BLOCK.set(drop);
            let (proof, _) = prove_zk(&w, &mut XofRng::from_seed([4; 32]), &mut Transcript::new(common::PROTOCOL)).unwrap();
            verify_zk(&w.public_inputs(), &proof, psi_group_size(w.descriptor()), LinkedTailTarget::Qrom128, SecurityTier::Standard128, None, &mut Transcript::new(common::PROTOCOL))
        };
        run(None, None).expect("honest proof verifies");
        for b in [small, large] {
            assert!(matches!(run(Some(b), None), Err(ZkVerifyError::Whir(_))), "tampered psi block {b} is rejected");
            run(Some(b), Some(b)).unwrap_or_else(|e| panic!("without psi block {b}'s claims the tampering passes: {e:?}"));
        }
    }

    /// Falsifier: the prover commits a batch in which one block's first cell differs from the column
    /// its sumchecks read. The batched opening rejects it, for every block (each committed column
    /// and the Libra masks), and a weakened protocol that leaves that block's claims out of the
    /// batch accepts the same tampering.
    #[test]
    fn regression_a_tampered_block_is_caught_by_its_batched_claims() {
        let desc = common::load(common::KRIPKE_BOX_CBOR, common::KRIPKE_BOX_PIN);
        let w = common::box_witness(&desc, &common::BOX_EDGES, &[0, 4, 9]);
        // The block count does not depend on the Libra slots (one block either way).
        let blocks = BatchLayout::for_descriptor(&desc, 1).0.blocks.len();
        assert!(blocks >= 3, "several committed columns and the Libra block");
        let run = |tamper: Option<usize>, drop: Option<usize>| {
            let _reset = fault_hooks::Reset;
            fault_hooks::TAMPER_BLOCK.set(tamper);
            fault_hooks::DROP_BLOCK.set(drop);
            let (proof, _) = prove_zk(&w, &mut XofRng::from_seed([3; 32]), &mut Transcript::new(common::PROTOCOL)).unwrap();
            verify_zk(&w.public_inputs(), &proof, psi_group_size(w.descriptor()), LinkedTailTarget::Qrom128, SecurityTier::Standard128, None, &mut Transcript::new(common::PROTOCOL))
        };
        run(None, None).expect("honest proof verifies");
        for b in 0..blocks {
            assert!(matches!(run(Some(b), None), Err(ZkVerifyError::Whir(_))), "tampered block {b} is rejected by the batched opening");
            run(Some(b), Some(b)).unwrap_or_else(|e| panic!("without block {b}'s claims the tampered block {b} passes: {e:?}"));
        }
    }
    use dsig_field::ext5::limb_kronecker_point;

    /// The second-phase fixture (`Dsig.Ir.phase2ParityDescriptor`): per row of `link`,
    /// `a0 x0 + a1 x1 + b = 2 q + m`, with `x0, x1` committed first, `a0, a1, b, m` public and
    /// `q` (and the multiplicity `mult` of its range pull) committed after the challenge.
    pub(crate) mod phase2 {
        use super::*;
        use crate::ir::PiopDescriptor;

        pub const CBOR: &[u8] = include_bytes!("../descriptors/phase2_parity.dsig.cbor");
        pub const PIN: &str = "c19202713963161dfa82c17664288829301057ff4d3cb51535a20353aacac03f";

        /// `a0, a1, b` at challenge `c`: row `j` is bit `j` of limb 0, 1, 2 of `c`.
        pub fn coeffs(c: Ext5) -> [Vec<u64>; 3] {
            core::array::from_fn(|l| (0..4).map(|j| (c.0[l].value() >> j) & 1).collect())
        }

        /// The honest second-phase columns for `x0, x1` and coefficients `k`: `(q, m, mult)`.
        pub fn late(x0: &[u64], x1: &[u64], k: &[Vec<u64>; 3]) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
            let s: Vec<u64> = (0..4).map(|j| k[0][j] * x0[j] + k[1][j] * x1[j] + k[2][j]).collect();
            let q: Vec<u64> = s.iter().map(|v| v / 2).collect();
            let mult = (0..2).map(|v| q.iter().filter(|&&x| x == v).count() as u64).collect();
            (q, s.iter().map(|v| v % 2).collect(), mult)
        }

        pub const X0: [u64; 4] = [1, 0, 1, 1];
        pub const X1: [u64; 4] = [1, 1, 0, 1];

        /// A two-phase proof: commit `x0, x1`, draw the challenge after `external`, set the second
        /// phase from `values(c)` (the coefficients the prover uses), finish. `finish_x0` replaces
        /// `x0` after the challenge. Returns the proof, the parity bits `m` and the challenge.
        pub fn prove(
            desc: &PiopDescriptor,
            external: &[u8],
            seed: u8,
            values: impl Fn(Ext5) -> [Vec<u64>; 3],
            finish_x0: Option<[u64; 4]>,
        ) -> Result<(ZkPiopProof, Vec<u64>, Ext5), WitnessError> {
            let mut rng = XofRng::from_seed([seed; 32]);
            let mut t = Transcript::new(common::PROTOCOL);
            let mut w = Witness::new(desc);
            common::set(&mut w, "link", "x0", &X0);
            common::set(&mut w, "link", "x1", &X1);
            let p2 = commit_zk(&w, &mut rng, &mut t)?.draw_phase2(external, &mut t);
            let c = p2.challenge();
            let k = values(c);
            let x0 = finish_x0.unwrap_or(X0);
            let (q, m, mult) = late(&x0, &X1, &k);
            common::set(&mut w, "link", "x0", &x0);
            for (col, v) in [("a0", &k[0]), ("a1", &k[1]), ("b", &k[2]), ("q", &q), ("m", &m)] {
                common::set(&mut w, "link", col, v);
            }
            common::set(&mut w, "bits", "mult", &mult);
            let (proof, _) = p2.finish(&w, &mut rng, &mut t)?;
            Ok((proof, m, c))
        }

        /// The verifier, its caller computing `a0, a1, b` from the challenge with `values` and
        /// taking the parity bits `m` from elsewhere (in the passkey, the binary half's proof).
        pub fn verify(
            desc: &PiopDescriptor,
            proof: &ZkPiopProof,
            external: &[u8],
            m: &[u64],
            values: impl Fn(Ext5) -> [Vec<u64>; 3],
        ) -> Result<(), ZkVerifyError> {
            let public = PublicInputs::new(desc);
            let mut set = |c: Ext5, p: &mut Phase2Public<'_>| {
                let k = values(c);
                for (col, v) in [("a0", &k[0]), ("a1", &k[1]), ("b", &k[2]), ("m", &m.to_vec())] {
                    p.set("link", col, common::fps(v))?;
                }
                Ok(())
            };
            verify_zk(&public, proof, psi_group_size(public.descriptor()), LinkedTailTarget::Qrom128, SecurityTier::Standard128, Some((external, &mut set)), &mut Transcript::new(common::PROTOCOL)).map(|_| ())
        }

        /// A rejection by a check of the protocol, not by the proof's shape.
        pub fn rejected_by_a_check(r: &Result<(), ZkVerifyError>) -> bool {
            matches!(
                r,
                Err(ZkVerifyError::Zerocheck { .. } | ZkVerifyError::InverseCheck { .. } | ZkVerifyError::ChannelBalance | ZkVerifyError::Whir(_))
            )
        }
    }

    const EXT: &[u8] = b"binary-half commitment";

    #[test]
    fn phase2_honest_proof_verifies_and_layouts_split_by_phase() {
        let desc = common::load(phase2::CBOR, phase2::PIN);
        let (proof, m, _) = phase2::prove(&desc, EXT, 1, phase2::coeffs, None).unwrap();
        phase2::verify(&desc, &proof, EXT, &m, phase2::coeffs).expect("honest two-phase proof verifies");
        // `x0, x1` are in the batch; `q` and `mult` in the second-phase commitment.
        let (batch, col_block) = BatchLayout::for_descriptor(&desc, 1);
        assert_eq!(batch.blocks.len(), 3, "x0, x1 and the Libra block");
        assert_eq!(col_block[0].iter().flatten().count(), 2);
        assert_eq!(late_layout(&desc).expect("q and mult").blocks.len(), 2);
        assert!(proof.phase2.is_some());
        let bytes = proof.to_bytes();
        assert_eq!(ZkPiopProof::from_bytes(&bytes).unwrap().to_bytes(), bytes, "the second phase round-trips");
    }

    /// The second-phase commitment holds a stack whose block (`q`, then `mult`) differs in one
    /// cell from the column the proof's sumchecks read, as a prover changing it after the challenge
    /// would: the second-phase opening rejects it, and a weakened protocol that leaves that block's
    /// claims out of the opening accepts the same proof.
    #[test]
    fn phase2_commitment_changed_after_challenge_is_rejected() {
        let desc = common::load(phase2::CBOR, phase2::PIN);
        let run = |tamper: Option<usize>, drop: Option<usize>| {
            let _reset = fault_hooks::Reset;
            fault_hooks::TAMPER_LATE_BLOCK.set(tamper);
            fault_hooks::DROP_LATE_BLOCK.set(drop);
            let (proof, m, _) = phase2::prove(&desc, EXT, 2, phase2::coeffs, None).unwrap();
            phase2::verify(&desc, &proof, EXT, &m, phase2::coeffs)
        };
        run(None, None).expect("honest proof verifies");
        for b in 0..2 {
            assert!(matches!(run(Some(b), None), Err(ZkVerifyError::Whir(_))), "changed block {b} is rejected");
            run(Some(b), Some(b)).unwrap_or_else(|e| panic!("without block {b}'s claims the change passes: {e:?}"));
        }
    }

    /// The prover commits `x0` and, after seeing the challenge, proves with another `x0` (and the
    /// second phase computed from it). The batch opening rejects it; a weakened protocol that leaves
    /// `x0`'s batch block out of the opening accepts it. Without the test hook, `finish` refuses
    /// the changed witness itself.
    #[test]
    fn first_phase_column_changed_after_challenge_is_rejected() {
        let desc = common::load(phase2::CBOR, phase2::PIN);
        let other = [0, 1, 1, 0];
        let refused = phase2::prove(&desc, EXT, 3, phase2::coeffs, Some(other)).err();
        assert!(matches!(refused, Some(WitnessError::FirstPhaseChanged { .. })), "{refused:?}");
        let x0_block = BatchLayout::for_descriptor(&desc, 1).1[0][0].expect("x0 is in the batch");
        let run = |drop: Option<usize>| {
            let _reset = fault_hooks::Reset;
            fault_hooks::REPLACE_FIRST_PHASE.set(true);
            fault_hooks::DROP_BLOCK.set(drop);
            let (proof, m, _) = phase2::prove(&desc, EXT, 3, phase2::coeffs, Some(other)).unwrap();
            phase2::verify(&desc, &proof, EXT, &m, phase2::coeffs)
        };
        assert!(matches!(run(None), Err(ZkVerifyError::Whir(_))), "the batch opening rejects the changed x0");
        run(Some(x0_block)).expect("without x0's claims the changed x0 passes");
    }

    /// The prover uses the second-phase public columns of another challenge. The verifier computes
    /// them from its own challenge and rejects; a weakened verifier that takes the prover's values
    /// accepts the same proof.
    #[test]
    fn phase2_public_values_of_another_challenge_are_rejected() {
        let desc = common::load(phase2::CBOR, phase2::PIN);
        let other = |c: Ext5| phase2::coeffs(c + Ext5::ONE);
        let (proof, m, c) = phase2::prove(&desc, EXT, 4, other, None).unwrap();
        assert_ne!(other(c), phase2::coeffs(c), "the two challenges' coefficients differ");
        assert!(phase2::rejected_by_a_check(&phase2::verify(&desc, &proof, EXT, &m, phase2::coeffs)));
        phase2::verify(&desc, &proof, EXT, &m, other).expect("a verifier taking the prover's values accepts");
    }

    /// The verifier is given other external bytes than the prover: it draws another challenge and
    /// rejects. A weakened protocol that leaves the external bytes out of the transcript (prover and
    /// verifier) accepts the same mismatch.
    #[test]
    fn changed_external_bytes_are_rejected() {
        let desc = common::load(phase2::CBOR, phase2::PIN);
        let run = |skip: bool| {
            let _reset = fault_hooks::Reset;
            fault_hooks::SKIP_EXTERNAL.set(skip);
            let (proof, m, _) = phase2::prove(&desc, EXT, 5, phase2::coeffs, None).unwrap();
            (phase2::verify(&desc, &proof, EXT, &m, phase2::coeffs), phase2::verify(&desc, &proof, b"another commitment", &m, phase2::coeffs))
        };
        let (same, changed) = run(false);
        same.expect("the same external bytes verify");
        assert!(phase2::rejected_by_a_check(&changed), "{changed:?}");
        let (_, changed) = run(true);
        changed.expect("without the external bytes in the transcript the change passes");
    }

    /// The prover absorbs its second-phase commitment before drawing the challenge. The verifier,
    /// which absorbs it after, rejects; a weakened verifier with the same order accepts. The
    /// second-phase public columns here do not depend on the challenge, so the prover can commit
    /// its second phase first at all.
    #[test]
    fn phase2_commitment_absorbed_before_challenge_is_rejected() {
        let desc = common::load(phase2::CBOR, phase2::PIN);
        let fixed = |_: Ext5| [vec![1, 0, 1, 1], vec![0, 1, 1, 0], vec![1, 1, 0, 0]];
        let proof = {
            let _reset = fault_hooks::Reset;
            fault_hooks::PHASE2_COMMIT_FIRST.set(true);
            phase2::prove(&desc, EXT, 6, fixed, None).unwrap()
        };
        let (proof, m, _) = proof;
        assert!(phase2::rejected_by_a_check(&phase2::verify(&desc, &proof, EXT, &m, fixed)));
        let _reset = fault_hooks::Reset;
        fault_hooks::PHASE2_COMMIT_FIRST.set(true);
        phase2::verify(&desc, &proof, EXT, &m, fixed).expect("a verifier with the same order accepts");
    }

    /// The entry points refuse a descriptor of the other kind, and the column setters refuse the
    /// columns of the other phase.
    #[test]
    fn entry_points_and_setters_refuse_the_other_phase() {
        let desc = common::load(phase2::CBOR, phase2::PIN);
        let mut w = Witness::new(&desc);
        common::set(&mut w, "link", "x0", &phase2::X0);
        common::set(&mut w, "link", "x1", &phase2::X1);
        assert!(matches!(w.check(), Err(WitnessError::Missing { .. })), "the second phase is not set yet");
        let k = [vec![0; 4], vec![0; 4], vec![0; 4]];
        let (q, m, mult) = phase2::late(&phase2::X0, &phase2::X1, &k);
        for (col, v) in [("a0", &k[0]), ("a1", &k[1]), ("b", &k[2]), ("q", &q), ("m", &m)] {
            common::set(&mut w, "link", col, v);
        }
        common::set(&mut w, "bits", "mult", &mult);
        let mut rng = XofRng::from_seed([7; 32]);
        assert_eq!(prove_zk(&w, &mut rng, &mut Transcript::new(common::PROTOCOL)).err(), Some(WitnessError::SecondPhase));
        let mut oracle = crate::IdealOracle::default();
        assert_eq!(crate::prove(&w, &mut oracle, &mut Transcript::new(common::PROTOCOL)).err(), Some(WitnessError::SecondPhase));
        let (proof, m, _) = phase2::prove(&desc, EXT, 7, phase2::coeffs, None).unwrap();
        let public = PublicInputs::new(&desc);
        assert_eq!(verify_zk_closed(&public, &proof, &mut Transcript::new(common::PROTOCOL)), Err(ZkVerifyError::SecondPhase));
        let mut public = PublicInputs::new(&desc);
        assert!(matches!(public.set("link", "m", common::fps(&m)), Err(WitnessError::NotAssignable { .. })));
        let mut p2 = Phase2Public::new(&desc);
        assert!(matches!(p2.set("link", "x0", common::fps(&phase2::X0)), Err(WitnessError::NotAssignable { .. })));
        // A descriptor without a second phase: `commit_zk` and the two-phase verifier refuse it.
        let boxd = common::load(common::KRIPKE_BOX_CBOR, common::KRIPKE_BOX_PIN);
        let bw = common::box_witness(&boxd, &common::BOX_EDGES, &[0, 4, 9]);
        assert!(matches!(commit_zk(&bw, &mut rng, &mut Transcript::new(common::PROTOCOL)), Err(WitnessError::SecondPhase)));
        let (bproof, _) = prove_zk(&bw, &mut rng, &mut Transcript::new(common::PROTOCOL)).unwrap();
        let r = verify_zk2_closed(&bw.public_inputs(), &bproof, EXT, |_, _| Ok(()), &mut Transcript::new(common::PROTOCOL));
        assert_eq!(r, Err(ZkVerifyError::SecondPhase));
    }

    /// Prove with `k` terms per `psi` under the test hooks `set`, and verify with `k_verify`.
    fn grouped_run(w: &Witness, k: usize, k_verify: usize, set: impl FnOnce()) -> Result<Result<(), ZkVerifyError>, WitnessError> {
        let _reset = fault_hooks::Reset;
        set();
        let (proof, _) = prove_zk_grouped(w, k, &mut XofRng::from_seed([21; 32]), &mut Transcript::new(common::PROTOCOL))?;
        let _reset = fault_hooks::Reset;
        Ok(verify_zk(&w.public_inputs(), &proof, k_verify, LinkedTailTarget::Qrom128, SecurityTier::Standard128, None, &mut Transcript::new(common::PROTOCOL)).map(|_| ()))
    }

    /// The largest group of `k` on `desc`: the negative tests below need a group of several terms.
    fn largest_group(desc: &crate::ir::PiopDescriptor, k: usize) -> usize {
        PsiGroups::new(&Schedule::new(desc), k).tables.iter().flatten().map(|r| r.len()).max().unwrap_or(0)
    }

    /// Every group size verifies on the box descriptor (one table size) and on `detvpa_json` (32-
    /// and 64-row tables, so groups of a smaller table are lifted in the channel), and the `psi`
    /// commitment has five limb blocks per group, `ceil(terms / k)` groups per table.
    #[test]
    fn grouped_proofs_verify_for_every_group_size() {
        let boxd = common::load(common::KRIPKE_BOX_CBOR, common::KRIPKE_BOX_PIN);
        let vpa = common::load(common::DETVPA_CBOR, common::DETVPA_PIN);
        let ws = [common::box_witness(&boxd, &common::BOX_EDGES, &[0, 4, 9]), common::detvpa_witness(&vpa, r#"{"a":"secret"}"#, 6..12)];
        for w in &ws {
            let plan = Schedule::new(w.descriptor());
            for k in [1, 2, 3, 4, 5, 8, PSI_GROUP_MAX] {
                let groups = PsiGroups::new(&plan, k);
                let expect: usize = plan.gkrs.iter().map(|g| g.terms.len().div_ceil(k)).sum();
                assert_eq!(groups.tables.iter().map(Vec::len).sum::<usize>(), expect);
                assert_eq!(psi_layout(w.descriptor(), &plan, &groups).map_or(0, |l| l.blocks.len()), 5 * expect);
                grouped_run(w, k, k, || {}).unwrap().unwrap_or_else(|e| panic!("k = {k}: {e:?}"));
            }
        }
    }

    /// What the channel reads of a group is what it reads of its terms one by one: `N / D` is the sum of the `w_i n_i / d_i`, each with an inverse of its own.
    #[test]
    fn a_group_is_the_sum_of_its_terms() {
        let mut rng = XofRng::from_seed([23; 32]);
        for k in 1..=PSI_GROUP_MAX {
            let leaves: Vec<_> = (0..k).map(|_| (rng.ext5(), (rng.ext5(), rng.ext5()))).collect();
            let one_by_one = leaves.iter().fold(Ext5::ZERO, |s, &(w, (n, d))| s + w * n * d.inverse());
            let (num, den) = group_fraction(leaves.iter().copied());
            assert_eq!(num * den.inverse(), one_by_one, "{k} terms");
        }
    }

    /// A proof made with one group size does not verify with another.
    #[test]
    fn rejects_proof_made_with_another_group_size() {
        let desc = common::load(common::KRIPKE_BOX_CBOR, common::KRIPKE_BOX_PIN);
        let w = common::box_witness(&desc, &common::BOX_EDGES, &[0, 4, 9]);
        assert!(largest_group(&desc, 4) > 2, "groups of four differ from groups of two and one here");
        for k_verify in [1, 2] {
            assert_eq!(grouped_run(&w, 4, k_verify, || {}).unwrap(), Err(ZkVerifyError::Shape), "verified with k = {k_verify}");
        }
    }

    /// A challenge on which a bus denominator vanishes on a row: the prover refuses the witness
    /// (there is no inverse to commit), for one term per `psi` and for groups.
    #[test]
    fn refuses_witness_with_zero_group_denominator() {
        let desc = common::load(common::KRIPKE_BOX_CBOR, common::KRIPKE_BOX_PIN);
        let w = common::box_witness(&desc, &common::BOX_EDGES, &[0, 4, 9]);
        let first_table = desc.tables()[Schedule::new(&desc).gkrs[0].table].name().to_string();
        grouped_run(&w, 4, 4, || {}).unwrap().expect("without the hook the proof verifies");
        for k in [1, 4] {
            match grouped_run(&w, k, k, || fault_hooks::ALPHA_HITS_ROW.set(Some(3))) {
                Err(WitnessError::BusDenominatorZero { table, row }) => {
                    assert_eq!(table, first_table);
                    assert!(row <= 3, "the first vanishing row is at most the forced one");
                }
                other => panic!("k = {k}: a vanishing denominator is refused, got {other:?}"),
            }
        }
    }

    /// The prover commits, for each group of several terms, the inverse of its first term's
    /// denominator instead of the product's: the inverse check rejects it.
    #[test]
    fn rejects_group_inverse_of_its_first_term_only() {
        let desc = common::load(common::KRIPKE_BOX_CBOR, common::KRIPKE_BOX_PIN);
        let w = common::box_witness(&desc, &common::BOX_EDGES, &[0, 4, 9]);
        assert!(largest_group(&desc, 4) > 1);
        let r = grouped_run(&w, 4, 4, || fault_hooks::PSI_INVERTS_FIRST_TERM.set(true)).unwrap();
        assert!(matches!(r, Err(ZkVerifyError::InverseCheck { .. })), "{r:?}");
    }

    /// The prover commits every group's inverse one row off (`psi(x) = 1 / D(x + 1)`): the
    /// inverse check rejects it.
    #[test]
    fn rejects_grouped_inverse_off_by_one_row() {
        let desc = common::load(common::KRIPKE_BOX_CBOR, common::KRIPKE_BOX_PIN);
        let w = common::box_witness(&desc, &common::BOX_EDGES, &[0, 4, 9]);
        assert!(largest_group(&desc, 4) > 1);
        let r = grouped_run(&w, 4, 4, || fault_hooks::PSI_ROW_SHIFT.set(true)).unwrap();
        assert!(matches!(r, Err(ZkVerifyError::InverseCheck { .. })), "{r:?}");
    }

    /// A witness whose every gate holds and whose bus does not balance (the edge `3 -> 5` left
    /// out, `box` claimed at world 3) is rejected by the channel check with groups as with one
    /// term per `psi`.
    #[test]
    fn rejects_unbalanced_bus_under_grouping() {
        let desc = common::load(common::KRIPKE_BOX_CBOR, common::KRIPKE_BOX_PIN);
        let omitted: Vec<(u64, u64)> = common::BOX_EDGES.iter().copied().filter(|e| *e != (3, 5)).collect();
        let bad = common::box_witness(&desc, &omitted, &[3]);
        assert!(largest_group(&desc, 4) > 1);
        for k in [1, 4] {
            assert_eq!(grouped_run(&bad, k, k, || {}).unwrap(), Err(ZkVerifyError::ChannelBalance), "k = {k}");
        }
    }

    #[test]
    fn public_selector_prefix_matches_full_sumcheck() {
        let m = 7;
        // Use the channel's value/selector pair for both the dense and prefix runs.
        let pair = ChanPart::Pair { w: Ext5::ONE, a: 0, b: 1 };
        let mut rng = XofRng::from_seed([19; 32]);
        let mut values: Vec<_> = (0..1 << m).map(|_| rng.ext5()).collect();
        for rows in [1, 2, 8, 32, 128] {
            values[0] = -values[1..rows].iter().copied().sum::<Ext5>();
            let ones = vec![Fp::ONE; rows];
            let run = |prefix| {
                let mut pool = LibraPool::new(m, &mut XofRng::from_seed([7; 32]));
                let mut claims = Vec::new();
                let (point, finals, sc) = prove_masked_sumcheck(
                    vec![
                        SumTable::plain(Cells::Owned(values.clone())),
                        SumTable::plain(Cells::Base { vals: &ones, len: 1 << m }),
                    ],
                    prefix,
                    2,
                    |lo, step, degree, out, work| {
                        eval_line(lo, step, degree, |v| pair.eval(v, Ext5::ZERO, &[]), out, work)
                    },
                    &mut pool,
                    MIN_WHIR_VARS,
                    &mut claims,
                    &mut Transcript::new(b"selector-unit"),
                );
                (point, finals, sc.rounds, sc.mask_evals, claims)
            };
            assert_eq!(run(Some(rows)), run(None));
        }
    }

    /// A lifted table runs the same sumcheck as its explicit replication: the same round
    /// messages, point, final values and Libra claims, for base cells, zero-extended base cells (a
    /// public column: raw rows only), `E` cells, and every replication factor down to one row.
    #[test]
    fn lifted_tables_sumcheck_as_their_replication() {
        let mut rng = XofRng::from_seed([11; 32]);
        let n_max = 4;
        let max_rows = 1usize << n_max;
        for n_t in [n_max, n_max - 1, n_max - 3, 0] {
            let (rows, rep) = (1usize << n_t, 1usize << (n_max - n_t));
            let base: Vec<Fp> = (0..4 * rows).map(|_| rng.fp()).collect();
            let public: Vec<Fp> = (0..rows).map(|_| rng.fp()).collect();
            let ext: Vec<Ext5> = (0..4 * rows).map(|_| rng.ext5()).collect();
            let replicate = |cell: &dyn Fn(usize) -> Ext5| -> Vec<Ext5> {
                (0..4 * max_rows).map(|l| cell((l / max_rows) * rows + l % rows)).collect()
            };
            let explicit = [
                replicate(&|i| Ext5::from_base(base[i])),
                replicate(&|i| Ext5::from_base(public.get(i).copied().unwrap_or(Fp::ZERO))),
                replicate(&|i| ext[i]),
            ];
            let weight = rng.ext5();
            let run = |tables: Vec<SumTable<'_>>| {
                let mut pool = LibraPool::new(n_max + 2, &mut XofRng::from_seed([5; 32]));
                let mut claims = Vec::new();
                let (point, finals, sc) = prove_masked_sumcheck(
                    tables,
                    None,
                    3,
                    |lo, step, degree, out, work| {
                        eval_line(lo, step, degree, |v| v.iter().fold(weight, |acc, x| acc * *x) + v.iter().copied().sum::<Ext5>(), out, work)
                    },
                    &mut pool,
                    MIN_WHIR_VARS,
                    &mut claims,
                    &mut Transcript::new(b"lifted-unit"),
                );
                (point, finals, sc.rounds, claims)
            };
            let got = run(vec![
                SumTable::lifted(Cells::Base { vals: &base, len: base.len() }, rows, rep),
                SumTable::lifted(Cells::Base { vals: &public, len: 4 * rows }, rows, rep),
                SumTable::lifted(Cells::Owned(ext.clone()), rows, rep),
            ]);
            let want = run(explicit.iter().map(|v| SumTable::plain(Cells::Owned(v.clone()))).collect());
            // The same `E` cells read from five limb columns of a stack, as `psi` is.
            let limbs: Vec<Fp> = (0..5).flat_map(|l| ext.iter().map(move |e| e.0[l])).collect();
            let starts = core::array::from_fn(|l| l * ext.len());
            let from_limbs = run(vec![
                SumTable::lifted(Cells::Base { vals: &base, len: base.len() }, rows, rep),
                SumTable::lifted(Cells::Base { vals: &public, len: 4 * rows }, rows, rep),
                SumTable::lifted(Cells::Limbs { stack: &limbs, starts, len: ext.len() }, rows, rep),
            ]);
            assert_eq!(from_limbs, want, "limbs, n_t = {n_t}");
            assert_eq!(got, want, "n_t = {n_t}");
            if rep == 1 || rows == 1 {
                continue;
            }
            // Falsifier: the same cells lifted with the wrong split between `x` and the replicated
            // variables give other round messages, so the equality above pins the layout.
            let wrong = run(vec![
                SumTable::lifted(Cells::Base { vals: &base, len: base.len() }, rows / 2, rep),
                SumTable::lifted(Cells::Base { vals: &public, len: 4 * rows }, rows, rep),
                SumTable::lifted(Cells::Owned(ext.clone()), rows, rep),
            ]);
            assert_ne!(wrong.2, want.2, "n_t = {n_t}");
        }
    }

    /// The only Libra data a masked sumcheck sends is `g_i(r_i)` per round, and the WHIR claim
    /// derived from it is `(public point, c * g_i(r_i))`, which the committed stack satisfies.
    #[test]
    fn libra_opening_is_exactly_g_i_at_r_i() {
        let mut rng = XofRng::from_seed([7; 32]);
        let (_, c) = limb_kronecker_point();
        for raw_deg in [1, 3, 4, 15] {
            let (ell, _) = zk_degree_params(raw_deg);
            let m = 3;
            let mut pool = LibraPool::new(2 * m, &mut rng);
            pool.cursor = m;
            let slices: Vec<&[Fp]> = pool.bank.limbs.iter().map(|v| v.as_slice()).collect();
            let stack = stack_columns(&slices);
            let wvars = padded_whir_vars(stack.len().trailing_zeros() as usize);
            let mut stack = stack;
            stack.resize(1 << wvars, Fp::ZERO);

            let mut table: Vec<Ext5> = (0..1 << m).map(|_| rng.ext5()).collect();
            let rest: Ext5 = table[1..].iter().copied().sum();
            table[0] = -rest;

            let mut p_claims = Vec::new();
            let (point, finals, sc) = prove_masked_sumcheck(
                vec![SumTable::plain(Cells::Owned(table))],
                None,
                raw_deg,
                |lo, step, degree, out, work| eval_line(lo, step, degree, |v| v[0], out, work),
                &mut pool,
                wvars,
                &mut p_claims,
                &mut Transcript::new(b"libra-unit"),
            );
            assert_eq!(sc.mask_evals.len(), m);
            assert_eq!(p_claims.len(), m);
            for i in 0..m {
                let g_ri = pool.bank.eval(m + i, point[i], ell);
                assert_eq!(sc.mask_evals[i], g_ri);
                assert_eq!(p_claims[i].1, g_ri * *c);
                assert_eq!(poly::mle_eval_base(&stack, &p_claims[i].0), p_claims[i].1);
            }

            let mut v_claims = Vec::new();
            let mut slot = m;
            let (v_point, reduced) = replay_masked_sumcheck(
                m,
                raw_deg,
                &sc,
                &mut slot,
                pool.bank.slot_vars,
                wvars,
                &mut v_claims,
                &mut Transcript::new(b"libra-unit"),
            )
            .unwrap();
            assert_eq!(v_point, point);
            assert_eq!(reduced, finals[0]);
            assert_eq!(v_claims, p_claims);
            assert_eq!(slot, 2 * m);
        }
    }

    #[test]
    fn everyday80_and_standard128_zk_piop_cross_tier_rejection() {
        let desc = common::load(common::DETVPA_CBOR, common::DETVPA_PIN);
        let w = common::detvpa_witness(&desc, r#"{"a":"secret"}"#, 6..12);
        let pub_in = w.public_inputs();
        let mut rng80 = XofRng::from_seed([0x80; 32]);
        let (proof80, _) = prove_zk_with_tier(&w, SecurityTier::Everyday80, &mut rng80, &mut Transcript::new(common::PROTOCOL))
            .expect("Everyday80 prove");
        let mut rng128 = XofRng::from_seed([0x28; 32]);
        let (proof128, _) = prove_zk_with_tier(&w, SecurityTier::Standard128, &mut rng128, &mut Transcript::new(common::PROTOCOL))
            .expect("Standard128 prove");

        verify_zk_closed_with_tier(&pub_in, &proof80, SecurityTier::Everyday80, &mut Transcript::new(common::PROTOCOL))
            .expect("Everyday80 verify");
        verify_zk_closed_with_tier(&pub_in, &proof128, SecurityTier::Standard128, &mut Transcript::new(common::PROTOCOL))
            .expect("Standard128 verify");

        // Everyday80 cuts proof size strictly vs Standard128.
        let bytes80 = proof80.to_bytes().len();
        let bytes128 = proof128.to_bytes().len();
        assert!(bytes80 < bytes128, "Everyday80 ({bytes80} B) must be smaller than Standard128 ({bytes128} B)");

        // Cross-tier proofs must be rejected by transcript-bound WHIR schedule descriptors.
        assert!(
            verify_zk_closed_with_tier(&pub_in, &proof80, SecurityTier::Standard128, &mut Transcript::new(common::PROTOCOL)).is_err(),
            "Everyday80 proof must fail Standard128 verifier"
        );
        assert!(
            verify_zk_closed_with_tier(&pub_in, &proof128, SecurityTier::Everyday80, &mut Transcript::new(common::PROTOCOL)).is_err(),
            "Standard128 proof must fail Everyday80 verifier"
        );
    }
}

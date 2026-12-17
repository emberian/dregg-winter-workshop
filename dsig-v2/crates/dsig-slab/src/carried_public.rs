//! Carried public-matrix evaluation claims and holographic folding (`structure.md` Item 5,
//! `recursion.md` Route C, ZoltraaK / `ePrint 2026/538`).
//!
//! Inside a recursive `sem_vm` step, re-evaluating fixed public matrices eagerly dominates verifier
//! `GF(2^320)` multiplications:
//!
//! * `ClaimBatch` tiling-weight transfer matrix `T_layout~(z, r)`,
//! * Keccak-GKR's universal 24-round `theta + rho + pi` + `chi`-shift wiring matrix
//!   `M_keccak~(r_u, r_j, r_m)` and round-constant matrix `M_iota~(r_j, r_rc, r_m)`,
//! * `RaggedSimdWordAndCo` / `WordSystem` public constraint wiring matrix
//!   `W_reg~(rho_j, rho_w, r_j, r_i, r_side)` and constant vector `C_reg~(r_j, r_i, r_side)`.
//!
//! In **deferred/carried mode**, a verifier accepts prover-supplied evaluations for these fixed
//! matrices and records typed [`PublicMatrixClaim`] obligations in a
//! [`CarriedMatrixAccumulator`] (`DeferredPublicEval`) instead of evaluating the matrices eagerly.
//!
//! **Folding ([`fold_public_matrix_claims`]).** Given `k` deferred claims targeting the same
//! fixed `matrix_id` (`M~(r_0) = v_0, ..., M~(r_{k-1}) = v_{k-1}`), the protocol absorbs every
//! claim point and claimed value into the transcript before drawing a random challenge `alpha`,
//! then runs one `n`-round degree-2 sum-check over `{0,1}^n`:
//!
//! ```text
//! sum_{x in {0,1}^n} M(x) * (sum_{i=0}^{k-1} alpha^i * eq(r_i, x)) = sum_{i=0}^{k-1} alpha^i * v_i
//! ```
//!
//! ending at a fresh point `r*` with claimed value `v* = M~(r*)`. The verifier checks the last
//! round against `v* * sum_i alpha^i * eq(r_i, r*)` in `O(k * n)` multiplications (independent of
//! matrix sparsity / nonzeros) and emits **one single** [`PublicMatrixClaim`] `(r*, v*)` to be
//! carried upward across recursion heights and decided once at the root via
//! [`decide_public_matrix_claim`].
//!
//! **Soundness** (Lean: `Dsig.Spine.CarriedMatrixClaim.fold_public_matrix_claims_sound`): if any
//! input claim `M~(r_i) != v_i` is false, then except with probability at most
//! `(k - 1 + 2 * n) / 2^320`, either the folding verifier rejects or the single folded root claim
//! `M~(r*) = v*` is false.

use std::collections::BTreeMap;

use dsig_binfield::ext::{dot, fold_slice, mul_add_slice, pair_products_c02};
use dsig_binfield::poly::{eq_eval, eq_table};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::robp::{ExactIntervalTilingOracle, WeightedIntervalSegment};
use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinDigest, BinExt, BinTranscript};
use dsig_field::keccak::{RC, Sponge, turboshake256};
use dsig_keccak_gkr::{KeccakDeferredObligations, ROW_VARS as KECCAK_ROW_VARS, STATE_BITS as KECCAK_STATE_BITS, forward_linear_chi, wiring_vector_sides};

use crate::layout::{Layout, PureTilingPiece};
use crate::word_ops::{WordSystem, accumulate_step_weights_sides, const_rows_table, forward_step_rows_at_col};
use crate::word_rows_lean::WordRowsEval;

mod keccak_eval;

const LABEL_FOLD_HEAD: &[u8] = b"dsig-slab/carried-matrix/fold/v1";
const LABEL_FOLD_POINT: &[u8] = b"dsig-slab/carried-matrix/fold/point";
const LABEL_FOLD_VALUE: &[u8] = b"dsig-slab/carried-matrix/fold/value";
const LABEL_FOLD_ROUND: &[u8] = b"dsig-slab/carried-matrix/fold/round";
const LABEL_FOLD_FINAL: &[u8] = b"dsig-slab/carried-matrix/fold/final";

const BIT_VARS: usize = 6;
const KECCAK_LINEAR_VARS: usize = KECCAK_ROW_VARS + KECCAK_ROW_VARS + 2; // 24
const KECCAK_IOTA_RC_VARS: usize = 5;
const KECCAK_IOTA_VARS: usize = KECCAK_ROW_VARS + KECCAK_IOTA_RC_VARS + 2; // 18

/// Identifies the fixed public multilinear matrix targeted by a [`PublicMatrixClaim`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PublicMatrixKind {
    /// `ClaimBatch` tiling transfer matrix `T_layout~(z, r)` over `claim_vars + committed_vars`
    /// variables (`z` first, then `r`).
    ClaimBatchTiling {
        claim_vars: usize,
        committed_vars: usize,
    },
    /// Universal FIPS 202 Keccak-GKR `theta + rho + pi` + `chi`-shift wiring matrix
    /// `M_keccak~(r_u, r_j, r_m)` over `11 + 11 + 2 = 24` variables.
    KeccakThetaRhoPi,
    /// Universal FIPS 202 Keccak-GKR `iota` round-constant image matrix
    /// `M_iota~(r_j, r_rc, r_m)` over `11 + 5 + 2 = 18` variables.
    KeccakIota,
    /// `RaggedSimdWordAndCo` / `WordSystem` public constraint wiring matrix
    /// `W_reg~(rho_j, rho_w, r_j, r_i, r_side)` over `6 + word_vars + 6 + row_vars + 2` variables.
    WordSystemWiring {
        row_vars: usize,
        word_vars: usize,
    },
    /// `WordSystem` public constant vector `C_reg~(r_j, r_i, r_side)` over `6 + row_vars + 2` variables.
    WordSystemConst {
        row_vars: usize,
    },
    /// Arbitrary fixed multilinear matrix `M : {0,1}^{num_vars} -> BinExt`.
    Custom {
        num_vars: usize,
    },
}

impl PublicMatrixKind {
    /// Number of multilinear variables of the matrix.
    pub fn num_vars(&self) -> usize {
        match *self {
            Self::ClaimBatchTiling { claim_vars, committed_vars } => claim_vars + committed_vars,
            Self::KeccakThetaRhoPi => KECCAK_LINEAR_VARS,
            Self::KeccakIota => KECCAK_IOTA_VARS,
            Self::WordSystemWiring { row_vars, word_vars } => BIT_VARS + word_vars + BIT_VARS + row_vars + 2,
            Self::WordSystemConst { row_vars } => BIT_VARS + row_vars + 2,
            Self::Custom { num_vars } => num_vars,
        }
    }

    /// Canonical tag words for transcript absorption.
    fn tag_words(&self) -> Vec<u64> {
        match *self {
            Self::ClaimBatchTiling { claim_vars, committed_vars } => vec![1, claim_vars as u64, committed_vars as u64],
            Self::KeccakThetaRhoPi => vec![2],
            Self::KeccakIota => vec![3],
            Self::WordSystemWiring { row_vars, word_vars } => vec![4, row_vars as u64, word_vars as u64],
            Self::WordSystemConst { row_vars } => vec![5, row_vars as u64],
            Self::Custom { num_vars } => vec![6, num_vars as u64],
        }
    }
}

/// A deferred/carried evaluation obligation `M_id~(point) = claimed_val` on a fixed public
/// multilinear matrix identified by `matrix_id`.
#[must_use = "PublicMatrixClaim obligations must be folded or decided via decide_public_matrix_claim"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicMatrixClaim {
    pub matrix_id: BinDigest,
    pub kind: PublicMatrixKind,
    pub point: Vec<BinExt>,
    pub claimed_val: BinExt,
}

/// Errors from folding or deciding [`PublicMatrixClaim`] obligations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CarriedMatrixError {
    /// No input claims were supplied.
    Empty,
    /// Point length, round count, or matrix kind shape mismatch.
    Shape,
    /// Input claims (or oracle) do not share the same `matrix_id` and `kind`.
    MatrixMismatch,
    /// Folding sum-check final check `running == folded_val * sum_i alpha^i eq(r_i, r*)` failed.
    FinalCheck,
    /// Root decider found `oracle.eval(&claim.point) != claim.claimed_val`.
    DecideMismatch,
}

/// Sink receiving deferred public-matrix evaluation obligations during verification.
pub trait DeferredPublicEval {
    /// Record a deferred public-matrix evaluation claim `M_id~(point) = claimed_val`.
    fn defer(&mut self, claim: PublicMatrixClaim);
}

/// Linear accumulator collecting deferred [`PublicMatrixClaim`] obligations across coprocessors
/// and recursive verification steps, grouped by `matrix_id` for folding and root discharge.
///
/// Handing the obligations out ([`Self::into_claims`], [`Self::into_grouped_by_matrix`]) does
/// **not** discharge them: both return a linear [`PendingMatrixClaims`] guard that stays armed
/// until every obligation has gone through [`fold_public_matrix_claims`] /
/// [`decide_public_matrix_claim`] or has been carried into an enclosing accumulator. Dropping a
/// non-empty accumulator (or guard) panics when not already unwinding; the only other exit is
/// the explicit [`Self::discard_on_error`] on a verification that has already failed.
#[must_use = "CarriedMatrixAccumulator holds undischarged PublicMatrixClaim obligations and panics on drop if non-empty"]
#[derive(Debug, Default, PartialEq, Eq)]
pub struct CarriedMatrixAccumulator {
    claims: Vec<PublicMatrixClaim>,
}

impl Drop for CarriedMatrixAccumulator {
    fn drop(&mut self) {
        if !self.claims.is_empty() && !std::thread::panicking() {
            panic!(
                "CarriedMatrixAccumulator dropped with {} undischarged PublicMatrixClaim obligations; \
                 hand them to into_claims / into_grouped_by_matrix and fold + decide them, \
                 or explicitly discard_on_error",
                self.claims.len()
            );
        }
    }
}

/// Linear guard over the obligations handed out by a [`CarriedMatrixAccumulator`], grouped by
/// `matrix_id` (per-matrix order preserved).
///
/// A group leaves the guard only by being decided ([`Self::decide`], which runs
/// [`decide_public_matrix_claim`] on every claim of the group). [`Self::fold`] runs
/// [`fold_public_matrix_claims`] and replaces a group by its single folded claim, which is
/// itself still an obligation. [`Self::carry_into`] moves whatever is left into an enclosing
/// accumulator, where it stays linear. Dropping the guard with any group left panics (when not
/// already unwinding).
#[must_use = "PendingMatrixClaims holds undischarged PublicMatrixClaim obligations and panics on drop unless every group is decided or carried"]
#[derive(Debug, PartialEq, Eq)]
pub struct PendingMatrixClaims {
    groups: BTreeMap<BinDigest, Vec<PublicMatrixClaim>>,
}

impl Drop for PendingMatrixClaims {
    fn drop(&mut self) {
        if !self.groups.is_empty() && !std::thread::panicking() {
            panic!(
                "PendingMatrixClaims dropped with {} undischarged PublicMatrixClaim obligations across {} matrices; \
                 fold and decide every group, carry_into an enclosing accumulator, or explicitly discard_on_error",
                self.len(),
                self.groups.len()
            );
        }
    }
}

impl PendingMatrixClaims {
    /// Number of obligations still pending.
    pub fn len(&self) -> usize {
        self.groups.values().map(Vec::len).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    /// Matrices that still have pending obligations, in canonical order.
    pub fn matrix_ids(&self) -> impl Iterator<Item = &BinDigest> {
        self.groups.keys()
    }

    /// Read-only view of the pending obligations grouped by `matrix_id`.
    pub fn grouped_by_matrix(&self) -> &BTreeMap<BinDigest, Vec<PublicMatrixClaim>> {
        &self.groups
    }

    /// Pending obligations on `matrix_id` (empty when none), e.g. as fold-prover input.
    pub fn claims_for(&self, matrix_id: &BinDigest) -> &[PublicMatrixClaim] {
        self.groups.get(matrix_id).map_or(&[], Vec::as_slice)
    }

    /// Run [`fold_public_matrix_claims`] over the pending group on `matrix_id`. On success the
    /// group is replaced by the single folded claim, which stays pending (read it back through
    /// [`Self::claims_for`]). On failure the group is left untouched.
    pub fn fold(
        &mut self,
        matrix_id: &BinDigest,
        proof: &PublicMatrixFoldProof,
        t: &mut BinTranscript,
    ) -> Result<(), CarriedMatrixError> {
        let group = self.groups.get_mut(matrix_id).ok_or(CarriedMatrixError::Empty)?;
        let folded = fold_public_matrix_claims(group, proof, t)?;
        *group = vec![folded];
        Ok(())
    }

    /// Run [`decide_public_matrix_claim`] against `oracle` on every pending claim of its matrix
    /// and, when all of them hold, discharge the group. On failure the group is left untouched.
    pub fn decide(&mut self, oracle: &dyn PublicMatrixOracle) -> Result<(), CarriedMatrixError> {
        let matrix_id = oracle.matrix_id();
        let group = self.groups.get(&matrix_id).ok_or(CarriedMatrixError::Empty)?;
        for claim in group {
            decide_public_matrix_claim(oracle, claim)?;
        }
        self.groups.remove(&matrix_id);
        Ok(())
    }

    /// Move every pending obligation into an enclosing sink (the parent recursion level's
    /// accumulator), which takes over the duty to discharge them.
    pub fn carry_into(mut self, sink: &mut dyn DeferredPublicEval) {
        for (_, claims) in core::mem::take(&mut self.groups) {
            for c in claims {
                sink.defer(c);
            }
        }
    }

    /// Explicitly discard obligations when an enclosing verification has already failed with `Err`.
    pub fn discard_on_error(mut self) {
        self.groups.clear();
    }
}

impl CarriedMatrixAccumulator {
    /// Run a deferred check. A rejected invocation invalidates every
    /// obligation it emitted. Successful invocations retain the drop guard.
    pub fn collect_checked<T, E>(
        verify: impl FnOnce(&mut Self) -> Result<T, E>,
    ) -> Result<(T, Self), E> {
        let mut acc = Self::new();
        match verify(&mut acc) {
            Ok(value) => Ok((value, acc)),
            Err(err) => {
                acc.discard_on_error();
                Err(err)
            }
        }
    }

    pub fn new() -> Self {
        Self { claims: Vec::new() }
    }

    pub fn claims(&self) -> &[PublicMatrixClaim] {
        &self.claims
    }

    /// Consume the accumulator and hand every collected obligation to a [`PendingMatrixClaims`]
    /// guard. Nothing is discharged by this call.
    pub fn into_claims(self) -> PendingMatrixClaims {
        self.into_grouped_by_matrix()
    }

    /// Consume the accumulator and hand its obligations, grouped deterministically by
    /// `matrix_id` (preserving per-matrix order), to a [`PendingMatrixClaims`] guard. Nothing is
    /// discharged by this call.
    pub fn into_grouped_by_matrix(mut self) -> PendingMatrixClaims {
        let mut groups: BTreeMap<BinDigest, Vec<PublicMatrixClaim>> = BTreeMap::new();
        for c in core::mem::take(&mut self.claims) {
            groups.entry(c.matrix_id).or_default().push(c);
        }
        PendingMatrixClaims { groups }
    }

    /// Explicitly discard obligations when an enclosing verification has already failed with `Err`.
    pub fn discard_on_error(mut self) {
        self.claims.clear();
    }

    pub fn len(&self) -> usize {
        self.claims.len()
    }

    pub fn is_empty(&self) -> bool {
        self.claims.is_empty()
    }

    pub fn extend(&mut self, iter: impl IntoIterator<Item = PublicMatrixClaim>) {
        self.claims.extend(iter);
    }

    /// Non-consuming read-only view grouped by `matrix_id` (the obligations stay with the accumulator).
    pub fn grouped_by_matrix(&self) -> BTreeMap<BinDigest, Vec<PublicMatrixClaim>> {
        let mut map: BTreeMap<BinDigest, Vec<PublicMatrixClaim>> = BTreeMap::new();
        for c in &self.claims {
            map.entry(c.matrix_id).or_default().push(c.clone());
        }
        map
    }

    /// Absorb all carried claims canonically into `t`.
    pub fn absorb_into(&self, t: &mut BinTranscript) {
        t.absorb_count(LABEL_FOLD_HEAD, self.claims.len());
        for c in &self.claims {
            t.absorb_digest(LABEL_FOLD_HEAD, &c.matrix_id);
            t.absorb_words(LABEL_FOLD_HEAD, &c.kind.tag_words());
            t.absorb_ext(LABEL_FOLD_POINT, &c.point);
            t.absorb_ext(LABEL_FOLD_VALUE, &[c.claimed_val]);
        }
    }
}

impl DeferredPublicEval for CarriedMatrixAccumulator {
    fn defer(&mut self, claim: PublicMatrixClaim) {
        self.claims.push(claim);
    }
}

// ------------------------------------------------------------------------------------------------
// Canonical `matrix_id` helpers (48-byte `BinDigest`, domain-separated TurboSHAKE256)
// ------------------------------------------------------------------------------------------------

fn hash_matrix_id(domain: &[u8], payload: &[u8]) -> BinDigest {
    let mut buf = Vec::with_capacity(8 + domain.len() + payload.len());
    buf.extend_from_slice(&(domain.len() as u64).to_le_bytes());
    buf.extend_from_slice(domain);
    buf.extend_from_slice(payload);
    let mut out = [0u8; BIN_DIGEST_BYTES];
    turboshake256(&buf, 0x2F, &mut out);
    out
}

/// Canonical `matrix_id` for a `Layout`'s `ClaimBatch` tiling transfer matrix `T_layout`.
pub fn claim_batch_tiling_matrix_id(layout: &Layout) -> BinDigest {
    let words = layout.descriptor_words();
    let mut bytes = Vec::with_capacity(words.len() * 8);
    for w in words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    hash_matrix_id(b"dsig-slab/matrix/claim-batch-tiling/v1", &bytes)
}

/// Universal `matrix_id` for FIPS 202 Keccak-GKR `theta + rho + pi` + `chi`-shift matrix `M_keccak`.
pub fn keccak_theta_rho_pi_matrix_id() -> BinDigest {
    hash_matrix_id(b"dsig-slab/matrix/keccak-theta-rho-pi/v1", b"FIPS-202-Keccak-1600")
}

/// Universal `matrix_id` for FIPS 202 Keccak-GKR `iota` round-constant image matrix `M_iota`.
pub fn keccak_iota_matrix_id() -> BinDigest {
    hash_matrix_id(b"dsig-slab/matrix/keccak-iota/v1", b"FIPS-202-RC-24")
}

/// Canonical `matrix_id` for a `WordSystem`'s public constraint wiring matrix `W_reg`, using
/// `WPRB`-aware 48-byte `WordSystem::digest48` so systems with [`UniformWordBlock`]s never panic.
pub fn word_system_wiring_matrix_id(sys: &WordSystem) -> BinDigest {
    hash_matrix_id(b"dsig-slab/matrix/word-system-wiring/v2", &sys.digest48())
}

/// Canonical `matrix_id` for a `WordSystem`'s public constant vector `C_reg`, using `WPRB`-aware
/// 48-byte `WordSystem::digest48` so systems with [`UniformWordBlock`]s never panic.
pub fn word_system_const_matrix_id(sys: &WordSystem) -> BinDigest {
    hash_matrix_id(b"dsig-slab/matrix/word-system-const/v2", &sys.digest48())
}

/// Canonical `matrix_id` for a custom fixed public matrix tagged by `tag` with multilinear
/// table `values`, cryptographically binding both the caller tag and every entry of `values` so two
/// distinct dense matrices sharing a tag can never collide or fold together.
pub fn custom_matrix_id(tag: &[u8], values: &[BinExt]) -> BinDigest {
    // Absorb the original v2 framing without copying a potentially large
    // public table twice (first into the payload, then into the hash input).
    let domain = b"dsig-slab/matrix/custom/v2";
    let mut sponge = Sponge::new(12);
    sponge.absorb_u64(domain.len() as u64).absorb(domain);
    sponge.absorb_u64(tag.len() as u64).absorb(tag);
    sponge.absorb_u64(values.len() as u64);
    for value in values {
        sponge.absorb(&value.to_bytes());
    }
    let mut out = [0u8; BIN_DIGEST_BYTES];
    sponge.finalize_into(0x2F, &mut out);
    out
}

/// Push all linear and iota obligations emitted by [`dsig_keccak_gkr::verify_deferred`] into `acc`.
pub fn defer_keccak_obligations(obligations: &KeccakDeferredObligations, acc: &mut dyn DeferredPublicEval) {
    let lin_id = keccak_theta_rho_pi_matrix_id();
    for &(r_u, r_j, m, claimed_val) in &obligations.linear_claims {
        let mut point = Vec::with_capacity(KECCAK_LINEAR_VARS);
        point.extend_from_slice(&r_u);
        point.extend_from_slice(&r_j);
        point.push(BinExt::from_bit((m & 1) == 1));
        point.push(BinExt::from_bit(((m >> 1) & 1) == 1));
        acc.defer(PublicMatrixClaim {
            matrix_id: lin_id,
            kind: PublicMatrixKind::KeccakThetaRhoPi,
            point,
            claimed_val,
        });
    }
    let iota_id = keccak_iota_matrix_id();
    for &(r_j, rc_idx, m, claimed_val) in &obligations.iota_claims {
        let mut point = Vec::with_capacity(KECCAK_IOTA_VARS);
        point.extend_from_slice(&r_j);
        for bit in 0..KECCAK_IOTA_RC_VARS {
            point.push(BinExt::from_bit(((rc_idx >> bit) & 1) == 1));
        }
        point.push(BinExt::from_bit((m & 1) == 1));
        point.push(BinExt::from_bit(((m >> 1) & 1) == 1));
        acc.defer(PublicMatrixClaim {
            matrix_id: iota_id,
            kind: PublicMatrixKind::KeccakIota,
            point,
            claimed_val,
        });
    }
}

// ------------------------------------------------------------------------------------------------
// Folding proof & protocol (`prove_fold_public_matrix_claims`, `fold_public_matrix_claims`,
// `decide_public_matrix_claim`)
// ------------------------------------------------------------------------------------------------

/// Degree-2 RLC sum-check proof folding `k` [`PublicMatrixClaim`]s targeting one `matrix_id`
/// into a single [`PublicMatrixClaim`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicMatrixFoldProof {
    /// `[c0, c2]` of each degree-2 round polynomial (`g(X) = c0 + c1 X + c2 X^2`, with
    /// `c1 = claim ^ c2` in characteristic 2), variable `0` first. Empty when `k == 1`.
    pub rounds: Vec<[BinExt; 2]>,
    /// Claimed single folded evaluation `v* = M~(r*)`.
    pub folded_val: BinExt,
}

impl PublicMatrixFoldProof {
    pub fn byte_len(&self) -> usize {
        (2 * self.rounds.len() + 1) * BIN_EXT_BYTES
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(8 + self.byte_len());
        w.count(self.rounds.len());
        for r in &self.rounds {
            w.exts(r);
        }
        w.ext(self.folded_val);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let n = r.count()?;
        let flat = r.exts(n.checked_mul(2)?)?;
        let rounds = flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        let folded_val = r.ext()?;
        r.finish()?;
        Some(Self { rounds, folded_val })
    }
}

/// A fixed public multilinear matrix `M : {0,1}^n -> BinExt` supporting both root evaluation
/// ([`Self::eval`]) and folding-sumcheck proving ([`Self::prove_fold_sumcheck`]).
pub trait PublicMatrixOracle {
    fn matrix_id(&self) -> BinDigest;
    fn kind(&self) -> PublicMatrixKind;
    fn num_vars(&self) -> usize {
        self.kind().num_vars()
    }
    /// Exact multilinear evaluation `M~(point)` for the root decider.
    fn eval(&self, point: &[BinExt]) -> BinExt;
    /// Run the `num_vars`-round degree-2 sumcheck for
    /// `sum_{x in {0,1}^n} M(x) * (sum_i alphas[i] * eq(points[i], x))`,
    /// absorbing each round `[c0, c2]` under `LABEL_FOLD_ROUND` and drawing challenges from `t`.
    /// Returns `(rounds, r_star, v_star)` where `v_star = M~(r_star)`.
    fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt);
}

#[inline]
fn round_eval(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

#[inline]
fn send_fold_round(t: &mut BinTranscript, msg: [BinExt; 2]) -> BinExt {
    t.absorb_ext(LABEL_FOLD_ROUND, &msg);
    t.challenge_ext()
}

fn validate_claims(claims: &[PublicMatrixClaim]) -> Result<(&BinDigest, &PublicMatrixKind, usize), CarriedMatrixError> {
    let first = claims.first().ok_or(CarriedMatrixError::Empty)?;
    let n = first.kind.num_vars();
    if first.point.len() != n {
        return Err(CarriedMatrixError::Shape);
    }
    for c in &claims[1..] {
        if c.matrix_id != first.matrix_id || c.kind != first.kind {
            return Err(CarriedMatrixError::MatrixMismatch);
        }
        if c.point.len() != n {
            return Err(CarriedMatrixError::Shape);
        }
    }
    Ok((&first.matrix_id, &first.kind, n))
}

fn bind_fold_claims(t: &mut BinTranscript, claims: &[PublicMatrixClaim], n: usize) -> Vec<BinExt> {
    let first = &claims[0];
    t.absorb_digest(LABEL_FOLD_HEAD, &first.matrix_id);
    t.absorb_words(LABEL_FOLD_HEAD, &first.kind.tag_words());
    t.absorb_words(LABEL_FOLD_HEAD, &[n as u64, claims.len() as u64]);
    for c in claims {
        t.absorb_ext(LABEL_FOLD_POINT, &c.point);
        t.absorb_ext(LABEL_FOLD_VALUE, &[c.claimed_val]);
    }
    let alpha = t.challenge_ext();
    core::iter::successors(Some(BinExt::ONE), |p| Some(*p * alpha)).take(claims.len()).collect()
}

/// Prover half of [`fold_public_matrix_claims`]: folds `k >= 1` deferred claims targeting the
/// fixed public matrix `oracle` into a single [`PublicMatrixClaim`] `M~(r*) = v*`.
pub fn prove_fold_public_matrix_claims(
    oracle: &dyn PublicMatrixOracle,
    claims: &[PublicMatrixClaim],
    t: &mut BinTranscript,
) -> Result<(PublicMatrixFoldProof, PublicMatrixClaim), CarriedMatrixError> {
    let (&matrix_id, kind, n) = validate_claims(claims)?;
    if matrix_id != oracle.matrix_id() || *kind != oracle.kind() {
        return Err(CarriedMatrixError::MatrixMismatch);
    }
    let alphas = bind_fold_claims(t, claims, n);
    if claims.len() == 1 {
        let folded_val = claims[0].claimed_val;
        t.absorb_ext(LABEL_FOLD_FINAL, &[folded_val]);
        return Ok((PublicMatrixFoldProof { rounds: Vec::new(), folded_val }, claims[0].clone()));
    }
    let pts: Vec<&[BinExt]> = claims.iter().map(|c| c.point.as_slice()).collect();
    let (rounds, r_star, folded_val) = oracle.prove_fold_sumcheck(&pts, &alphas, t);
    debug_assert_eq!(rounds.len(), n);
    debug_assert_eq!(r_star.len(), n);
    t.absorb_ext(LABEL_FOLD_FINAL, &[folded_val]);
    let folded_claim = PublicMatrixClaim {
        matrix_id,
        kind: kind.clone(),
        point: r_star,
        claimed_val: folded_val,
    };
    Ok((PublicMatrixFoldProof { rounds, folded_val }, folded_claim))
}

/// Verifier half of public-matrix claim folding (`ePrint 2026/538` / ZoltraaK / Lean
/// `Dsig.Spine.CarriedMatrixClaim.fold_public_matrix_claims_sound`):
/// folds `k` deferred claims `M~(r_i) = v_i` sharing `matrix_id` via one degree-2 RLC sum-check
/// into **one single** [`PublicMatrixClaim`] `M~(r*) = v*` in `O(k * n)` field multiplications
/// (independent of the matrix size or sparsity).
pub fn fold_public_matrix_claims(
    claims: &[PublicMatrixClaim],
    proof: &PublicMatrixFoldProof,
    t: &mut BinTranscript,
) -> Result<PublicMatrixClaim, CarriedMatrixError> {
    let (&matrix_id, kind, n) = validate_claims(claims)?;
    let alphas = bind_fold_claims(t, claims, n);
    if claims.len() == 1 {
        if !proof.rounds.is_empty() {
            return Err(CarriedMatrixError::Shape);
        }
        t.absorb_ext(LABEL_FOLD_FINAL, &[proof.folded_val]);
        if proof.folded_val != claims[0].claimed_val {
            return Err(CarriedMatrixError::FinalCheck);
        }
        return Ok(claims[0].clone());
    }
    if proof.rounds.len() != n {
        return Err(CarriedMatrixError::Shape);
    }
    let mut running = claims.iter().zip(&alphas).fold(BinExt::ZERO, |acc, (c, &a)| acc ^ (a * c.claimed_val));
    let mut r_star = Vec::with_capacity(n);
    for &msg in &proof.rounds {
        let r = send_fold_round(t, msg);
        running = round_eval(running, msg, r);
        r_star.push(r);
    }
    t.absorb_ext(LABEL_FOLD_FINAL, &[proof.folded_val]);
    let w_at = fold_weight_eval_char2(claims, &alphas, &r_star);
    if running != proof.folded_val * w_at {
        return Err(CarriedMatrixError::FinalCheck);
    }
    Ok(PublicMatrixClaim {
        matrix_id,
        kind: kind.clone(),
        point: r_star,
        claimed_val: proof.folded_val,
    })
}

/// Root decider: evaluates the fixed public matrix `oracle` once at the final carried point
/// `claim.point` and checks equality with `claim.claimed_val`.
pub fn decide_public_matrix_claim(
    oracle: &dyn PublicMatrixOracle,
    claim: &PublicMatrixClaim,
) -> Result<(), CarriedMatrixError> {
    if claim.matrix_id != oracle.matrix_id() || claim.kind != oracle.kind() {
        return Err(CarriedMatrixError::MatrixMismatch);
    }
    if claim.point.len() != oracle.num_vars() {
        return Err(CarriedMatrixError::Shape);
    }
    if oracle.eval(&claim.point) != claim.claimed_val {
        return Err(CarriedMatrixError::DecideMismatch);
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------------
// Dense degree-2 sumcheck helper (used for small tables and Phase 2 of two-phase oracles)
// ------------------------------------------------------------------------------------------------

fn run_dense_quad_sumcheck(
    mut m_tab: Vec<BinExt>,
    mut w_tab: Vec<BinExt>,
    vars: usize,
    t: &mut BinTranscript,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let mut len = m_tab.len();
    debug_assert_eq!(len, 1usize << vars);
    debug_assert_eq!(w_tab.len(), len);
    let mut rounds = Vec::with_capacity(vars);
    let mut r_star = Vec::with_capacity(vars);
    let mut m_next = vec![BinExt::ZERO; len / 2];
    let mut w_next = vec![BinExt::ZERO; len / 2];
    for _ in 0..vars {
        let msg = pair_products_c02(&m_tab[..len], &w_tab[..len]);
        let r = send_fold_round(t, msg);
        rounds.push(msg);
        r_star.push(r);
        let half = len / 2;
        fold_slice(&m_tab[..len], r, &mut m_next[..half]);
        fold_slice(&w_tab[..len], r, &mut w_next[..half]);
        core::mem::swap(&mut m_tab, &mut m_next);
        core::mem::swap(&mut w_tab, &mut w_next);
        len = half;
    }
    (rounds, r_star, m_tab[0])
}

// ------------------------------------------------------------------------------------------------
// Oracle 1: `ClaimBatchTilingOracle` (`Layout` tiling transfer matrix `T_layout~(z, r)`)
// ------------------------------------------------------------------------------------------------

/// Public-matrix oracle for a [`Layout`]'s `ClaimBatch` tiling transfer matrix
/// `T_layout~(z, r)`, the tiling weight of the logical point `z` at `r` (`ClaimBatchSpec.Shape.weight`), over
/// `claim_vars + committed_vars` variables.
///
/// Decomposes `T_layout` into pure product pieces (`PureTilingPiece`), so `prove_fold_sumcheck`
/// runs in `O(k * pieces * (claim_vars + committed_vars))` time without ever allocating a
/// `2^{claim_vars}` or `2^{committed_vars}` table.
pub struct ClaimBatchTilingOracle<'a> {
    layout: &'a Layout,
    matrix_id: BinDigest,
    pieces: Vec<PureTilingPiece>,
}

impl<'a> ClaimBatchTilingOracle<'a> {
    pub fn new(layout: &'a Layout) -> Self {
        let matrix_id = claim_batch_tiling_matrix_id(layout);
        let pieces = layout.pure_tiling_pieces();
        Self { layout, matrix_id, pieces }
    }
}

#[derive(Clone, Copy)]
enum VarSlot {
    Fixed(BinExt),
    Free,
    PairLo { pid: usize, hi: usize },
    PairHi { pid: usize, lo: usize },
}

struct CompiledPiece {
    vars: Vec<VarSlot>,
    pairs: Vec<(usize, usize)>,
}

impl CompiledPiece {
    fn compile(piece: &PureTilingPiece, n: usize) -> Self {
        let mut vars = vec![VarSlot::Free; n];
        for &(v, bit) in &piece.fixed_bits {
            vars[v] = VarSlot::Fixed(BinExt::from_bit(bit));
        }
        let mut pairs = Vec::with_capacity(piece.paired_bits.len());
        for &(lo, hi) in &piece.paired_bits {
            debug_assert!(lo < hi);
            let pid = pairs.len();
            pairs.push((lo, hi));
            vars[lo] = VarSlot::PairLo { pid, hi };
            vars[hi] = VarSlot::PairHi { pid, lo };
        }
        Self { vars, pairs }
    }
}

struct PieceClaimState {
    pref_unpaired: BinExt,
    suf_unpaired: Vec<BinExt>,
    pair_cap: usize,
    pair_tree: Vec<BinExt>,
}

impl PieceClaimState {
    fn new(cp: &CompiledPiece, q: &[BinExt], alpha: BinExt) -> Self {
        let n = cp.vars.len();
        let mut suf_unpaired = vec![BinExt::ONE; n + 1];
        for v in (0..n).rev() {
            let u = match cp.vars[v] {
                VarSlot::Fixed(b) => eq1(q[v], b),
                _ => BinExt::ONE,
            };
            suf_unpaired[v] = u * suf_unpaired[v + 1];
        }
        let p = cp.pairs.len();
        if p == 0 {
            return Self {
                pref_unpaired: alpha,
                suf_unpaired,
                pair_cap: 0,
                pair_tree: Vec::new(),
            };
        }
        let pair_cap = p.next_power_of_two();
        let mut pair_tree = vec![BinExt::ONE; 2 * pair_cap];
        for (pid, &(lo, hi)) in cp.pairs.iter().enumerate() {
            pair_tree[pair_cap + pid] = eq1(q[lo], q[hi]);
        }
        for idx in (1..pair_cap).rev() {
            pair_tree[idx] = pair_tree[2 * idx] * pair_tree[2 * idx + 1];
        }
        Self {
            pref_unpaired: alpha,
            suf_unpaired,
            pair_cap,
            pair_tree,
        }
    }

    #[inline]
    fn pair_prod_excluding(&self, pid: usize) -> BinExt {
        let mut idx = self.pair_cap + pid;
        let mut acc = BinExt::ONE;
        while idx > 1 {
            acc *= self.pair_tree[idx ^ 1];
            idx >>= 1;
        }
        acc
    }

    #[inline]
    fn update_pair(&mut self, pid: usize, new_val: BinExt) {
        let mut idx = self.pair_cap + pid;
        self.pair_tree[idx] = new_val;
        idx >>= 1;
        while idx >= 1 {
            self.pair_tree[idx] = self.pair_tree[2 * idx] * self.pair_tree[2 * idx + 1];
            idx >>= 1;
        }
    }
}

#[inline]
fn eq1(a: BinExt, b: BinExt) -> BinExt {
    BinExt::ONE ^ a ^ b
}

/// Exact characteristic-2 `eq(a, b) = prod_i (1 ^ a_i ^ b_i)` (`n - 1` multiplications instead of
/// `3 * n`).
#[inline]
fn eq_eval_char2(a: &[BinExt], b: &[BinExt]) -> BinExt {
    debug_assert_eq!(a.len(), b.len());
    let mut it = a.iter().zip(b);
    let Some((&x0, &y0)) = it.next() else {
        return BinExt::ONE;
    };
    it.fold(BinExt::ONE ^ x0 ^ y0, |acc, (&x, &y)| acc * (BinExt::ONE ^ x ^ y))
}

/// Evaluate `sum_i alphas[i] * eq(claims[i].point, r_star)` in characteristic 2, reusing any
/// shared common suffix across all claims (e.g. `ClaimBatchTiling`'s shared `r`) and any shared
/// prefix between consecutive claims (e.g. the 3 side/shift claims per Keccak layer or region).
fn fold_weight_eval_char2(claims: &[PublicMatrixClaim], alphas: &[BinExt], r_star: &[BinExt]) -> BinExt {
    let n = r_star.len();
    if claims.is_empty() {
        return BinExt::ZERO;
    }
    // 1. Factor out any suffix common to all claims (exact for `ClaimBatchTiling`, where every
    //    claim in one batch shares the `committed_vars`-coordinate `r`!).
    let mut common_suf = 0usize;
    while common_suf < n {
        let idx = n - 1 - common_suf;
        let v0 = claims[0].point[idx];
        if claims[1..].iter().all(|c| c.point[idx] == v0) {
            common_suf += 1;
        } else {
            break;
        }
    }
    let prefix_len = n - common_suf;
    let suf_eq = eq_eval_char2(&claims[0].point[prefix_len..], &r_star[prefix_len..]);
    if suf_eq == BinExt::ZERO {
        return BinExt::ZERO;
    }
    // 2. Evaluate the remaining `prefix_len` coordinates, reusing prefix products across
    //    consecutive claims (e.g. the 3 `m = 0, 1, 2` claims per Keccak layer or WordSystem side).
    let mut prev_pt: Option<&[BinExt]> = None;
    let mut pref_prods: Vec<BinExt> = vec![BinExt::ONE; prefix_len + 1];
    let mut acc = BinExt::ZERO;
    for (c, &a) in claims.iter().zip(alphas) {
        let pt = &c.point[..prefix_len];
        let shared = match prev_pt {
            Some(prev) => prev.iter().zip(pt).take_while(|(x, y)| x == y).count(),
            None => 0,
        };
        let mut p = pref_prods[shared];
        for i in shared..prefix_len {
            p = if i == 0 {
                BinExt::ONE ^ pt[0] ^ r_star[0]
            } else {
                p * (BinExt::ONE ^ pt[i] ^ r_star[i])
            };
            pref_prods[i + 1] = p;
        }
        prev_pt = Some(pt);
        acc ^= if a == BinExt::ONE { p } else { a * p };
    }
    if common_suf == 0 { acc } else { acc * suf_eq }
}

impl PublicMatrixOracle for ClaimBatchTilingOracle<'_> {
    fn matrix_id(&self) -> BinDigest {
        self.matrix_id
    }

    fn kind(&self) -> PublicMatrixKind {
        PublicMatrixKind::ClaimBatchTiling {
            claim_vars: self.layout.bit_vars(),
            committed_vars: self.layout.committed_vars(),
        }
    }

    fn eval(&self, point: &[BinExt]) -> BinExt {
        let (z, r) = point.split_at(self.layout.bit_vars());
        crate::claim_batch_lean::TilingWeight::new(crate::claim_batch::ClaimView::shape_words(self.layout))
            .and_then(|mut w| w.each(r, &[z]))
            .expect("a built layout's words are accepted and the point splits into its claim and committed variables")[0]
    }

    fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        let n = self.num_vars();
        let compiled: Vec<CompiledPiece> = self.pieces.iter().map(|p| CompiledPiece::compile(p, n)).collect();
        let k = points.len();
        // Per `(piece, claim)` O(n) prefix/suffix state (plus O(log p) sibling-product tree if paired).
        let mut state: Vec<Vec<PieceClaimState>> = compiled
            .iter()
            .map(|cp| {
                points
                    .iter()
                    .zip(alphas)
                    .map(|(&q, &alpha)| PieceClaimState::new(cp, q, alpha))
                    .collect()
            })
            .collect();

        let mut rounds = Vec::with_capacity(n);
        let mut rho = Vec::with_capacity(n);
        for var in 0..n {
            let mut c0_total = BinExt::ZERO;
            let mut c2_total = BinExt::ZERO;
            for (pi, cp) in compiled.iter().enumerate() {
                let slot = cp.vars[var];
                for ci in 0..k {
                    let q = points[ci];
                    let st = &state[pi][ci];
                    let unpaired_rest = st.pref_unpaired * st.suf_unpaired[var + 1];
                    if unpaired_rest == BinExt::ZERO {
                        continue;
                    }
                    match slot {
                        VarSlot::Fixed(b) => {
                            let rest = if st.pair_cap == 0 {
                                unpaired_rest
                            } else {
                                unpaired_rest * st.pair_tree[1]
                            };
                            if rest == BinExt::ZERO {
                                continue;
                            }
                            let local_c0 = (BinExt::ONE ^ b) * (BinExt::ONE ^ q[var]);
                            c0_total ^= rest * local_c0;
                            c2_total ^= rest;
                        }
                        VarSlot::Free => {
                            let rest = if st.pair_cap == 0 {
                                unpaired_rest
                            } else {
                                unpaired_rest * st.pair_tree[1]
                            };
                            if rest == BinExt::ZERO {
                                continue;
                            }
                            c0_total ^= rest * (BinExt::ONE ^ q[var]);
                        }
                        VarSlot::PairLo { pid, hi } => {
                            let rest = unpaired_rest * st.pair_prod_excluding(pid);
                            if rest == BinExt::ZERO {
                                continue;
                            }
                            // `var == lo`, `hi` still summed over `{0, 1}`: `eq1(q[lo], X) * eq1(q[hi], X)`.
                            let local_c0 = (BinExt::ONE ^ q[var]) * (BinExt::ONE ^ q[hi]);
                            c0_total ^= rest * local_c0;
                            c2_total ^= rest;
                        }
                        VarSlot::PairHi { pid, lo } => {
                            let rest = unpaired_rest * st.pair_prod_excluding(pid);
                            if rest == BinExt::ZERO {
                                continue;
                            }
                            // `var == hi`, `lo` bound to `rho[lo]`: `eq1(q[lo], rho[lo]) * eq1(rho[lo], X) * eq1(q[hi], X)`.
                            let lo_scale = rest * eq1(q[lo], rho[lo]);
                            let local_c0 = (BinExt::ONE ^ rho[lo]) * (BinExt::ONE ^ q[var]);
                            c0_total ^= lo_scale * local_c0;
                            c2_total ^= lo_scale;
                        }
                    }
                }
            }
            let msg = [c0_total, c2_total];
            let r = send_fold_round(t, msg);
            rounds.push(msg);
            rho.push(r);
            // Advance prefix product (unpaired) or O(log p) pair tree for variable `var` bound to `r`.
            for (pi, cp) in compiled.iter().enumerate() {
                let slot = cp.vars[var];
                for ci in 0..k {
                    let q = points[ci];
                    let st = &mut state[pi][ci];
                    match slot {
                        VarSlot::Fixed(b) => {
                            st.pref_unpaired *= eq1(b, r) * eq1(q[var], r);
                        }
                        VarSlot::Free => {
                            st.pref_unpaired *= eq1(q[var], r);
                        }
                        VarSlot::PairLo { pid, hi } => {
                            st.update_pair(pid, eq1(q[var], r) * eq1(q[hi], r));
                        }
                        VarSlot::PairHi { pid, lo } => {
                            st.update_pair(pid, eq1(rho[lo], r) * eq1(q[lo], rho[lo]) * eq1(q[var], r));
                        }
                    }
                }
            }
        }
        let folded_val = self.eval(&rho);
        (rounds, rho, folded_val)
    }
}

// ------------------------------------------------------------------------------------------------
// Oracle 2: `KeccakThetaRhoPiOracle` (`M_keccak~(r_u, r_j, r_m)`, 24 variables)
// ------------------------------------------------------------------------------------------------

/// Public-matrix oracle for the universal FIPS 202 Keccak-GKR `theta + rho + pi` + `chi`-shift
/// linear wiring matrix `M_keccak~(r_u: 11, r_j: 11, r_m: 2)` (`24` variables).
pub struct KeccakThetaRhoPiOracle;

impl KeccakThetaRhoPiOracle {
    pub fn new() -> Self {
        Self
    }
}

impl Default for KeccakThetaRhoPiOracle {
    fn default() -> Self {
        Self::new()
    }
}

impl PublicMatrixOracle for KeccakThetaRhoPiOracle {
    fn matrix_id(&self) -> BinDigest {
        keccak_theta_rho_pi_matrix_id()
    }

    fn kind(&self) -> PublicMatrixKind {
        PublicMatrixKind::KeccakThetaRhoPi
    }

    fn eval(&self, point: &[BinExt]) -> BinExt {
        debug_assert_eq!(point.len(), KECCAK_LINEAR_VARS);
        keccak_eval::linear(point)
    }

    fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        // Group claims with identical `r_u` (e.g. the 3 `chi`-shift claims of each GKR layer
        // share both `r_u` and `r_j`!) so Phase 1 folds 3x fewer tables.
        let mut groups: Vec<(Vec<BinExt>, Vec<BinExt>)> = Vec::new();
        let mut u_keys: Vec<&[BinExt]> = Vec::new();
        for (&pt, &alpha) in points.iter().zip(alphas) {
            let r_u = &pt[..KECCAK_ROW_VARS];
            let r_j = &pt[KECCAK_ROW_VARS..2 * KECCAK_ROW_VARS];
            let r_m = &pt[2 * KECCAK_ROW_VARS..];
            let eq_m = eq_table(r_m);
            let eq_j = eq_table(r_j);
            let sides = [alpha * eq_m[0], alpha * eq_m[1], alpha * eq_m[2]];
            let h_vec = wiring_vector_sides(&eq_j, sides);
            if let Some(pos) = u_keys.iter().position(|&u| u == r_u) {
                for (dst, &src) in groups[pos].0.iter_mut().zip(&h_vec) {
                    *dst ^= src;
                }
            } else {
                u_keys.push(r_u);
                groups.push((h_vec, eq_table(r_u)));
            }
        }

        // Phase 1: bind `u` (11 rounds).
        let mut rounds = Vec::with_capacity(KECCAK_LINEAR_VARS);
        let mut r_u_star = Vec::with_capacity(KECCAK_ROW_VARS);
        let mut h_next = vec![BinExt::ZERO; 1 << (KECCAK_ROW_VARS - 1)];
        let mut e_next = vec![BinExt::ZERO; 1 << (KECCAK_ROW_VARS - 1)];
        let mut cur_len = 1usize << KECCAK_ROW_VARS;
        for _ in 0..KECCAK_ROW_VARS {
            let msg = groups.iter().fold([BinExt::ZERO; 2], |[a0, a2], (h, e)| {
                let [p0, p2] = pair_products_c02(&h[..cur_len], &e[..cur_len]);
                [a0 ^ p0, a2 ^ p2]
            });
            let r = send_fold_round(t, msg);
            rounds.push(msg);
            r_u_star.push(r);
            let half = cur_len / 2;
            for (h, e) in &mut groups {
                fold_slice(&h[..cur_len], r, &mut h_next[..half]);
                fold_slice(&e[..cur_len], r, &mut e_next[..half]);
                core::mem::swap(h, &mut h_next);
                core::mem::swap(e, &mut e_next);
            }
            cur_len = half;
        }

        // Phase 2: bind `(j: 11, m: 2)` (13 rounds, size 8192).
        let eu = eq_table(&r_u_star);
        let [w0, w1, w2] = forward_linear_chi(&eu);
        let mut m_tab = vec![BinExt::ZERO; 1 << (KECCAK_ROW_VARS + 2)];
        m_tab[..1 << KECCAK_ROW_VARS].copy_from_slice(&w0);
        m_tab[1 << KECCAK_ROW_VARS..2 << KECCAK_ROW_VARS].copy_from_slice(&w1);
        m_tab[2 << KECCAK_ROW_VARS..3 << KECCAK_ROW_VARS].copy_from_slice(&w2);

        let mut w_tab = vec![BinExt::ZERO; 1 << (KECCAK_ROW_VARS + 2)];
        for (&pt, &alpha) in points.iter().zip(alphas) {
            let u_scale = alpha * eq_eval(&pt[..KECCAK_ROW_VARS], &r_u_star);
            if u_scale == BinExt::ZERO {
                continue;
            }
            let eq_jm = eq_table(&pt[KECCAK_ROW_VARS..]);
            mul_add_slice(u_scale, &eq_jm, &mut w_tab);
        }
        let (r2, r_jm_star, folded_val) = run_dense_quad_sumcheck(m_tab, w_tab, KECCAK_ROW_VARS + 2, t);
        rounds.extend(r2);
        let mut r_star = r_u_star;
        r_star.extend(r_jm_star);
        (rounds, r_star, folded_val)
    }
}

// ------------------------------------------------------------------------------------------------
// Oracle 3: `KeccakIotaOracle` (`M_iota~(r_j: 11, r_rc: 5, r_m: 2)`, 18 variables)
// ------------------------------------------------------------------------------------------------

/// Public-matrix oracle for the universal FIPS 202 Keccak-GKR `iota` round-constant image matrix
/// `M_iota~(r_j: 11, r_rc: 5, r_m: 2)` (`18` variables).
pub struct KeccakIotaOracle;

impl KeccakIotaOracle {
    pub fn new() -> Self {
        Self
    }

    // Only the fold prover needs the dense images. Keep the verifier independent
    // of their construction and share them between proofs of the same matrix.
    fn rc_images() -> &'static [[[u64; 25]; 3]] {
        static IMAGES: std::sync::OnceLock<Vec<[[u64; 25]; 3]>> = std::sync::OnceLock::new();
        IMAGES.get_or_init(Self::build_images)
    }

    fn build_images() -> Vec<[[u64; 25]; 3]> {
        let mut rc_images = Vec::with_capacity(RC.len());
        for &rc in &RC {
            let mut rc_vec = [BinExt::ZERO; KECCAK_STATE_BITS];
            let mut v = rc;
            while v != 0 {
                let z = v.trailing_zeros() as usize;
                rc_vec[z] = BinExt::ONE;
                v &= v - 1;
            }
            let [w0, w1, w2] = forward_linear_chi(&rc_vec);
            let pack = |w: &[BinExt]| -> [u64; 25] {
                let mut out = [0u64; 25];
                for j in 0..KECCAK_STATE_BITS {
                    if w[j] != BinExt::ZERO {
                        out[j / 64] |= 1u64 << (j % 64);
                    }
                }
                out
            };
            rc_images.push([pack(&w0), pack(&w1), pack(&w2)]);
        }
        rc_images
    }

    fn dot_bits(bits: &[u64; 25], ej: &[BinExt]) -> BinExt {
        let mut acc = BinExt::ZERO;
        for (word_idx, &word) in bits.iter().enumerate() {
            let mut v = word;
            let base = word_idx * 64;
            while v != 0 {
                let b = v.trailing_zeros() as usize;
                acc ^= ej[base + b];
                v &= v - 1;
            }
        }
        acc
    }

    fn add_bits(bits: &[u64; 25], scale: BinExt, dst: &mut [BinExt]) {
        if scale == BinExt::ZERO {
            return;
        }
        for (word_idx, &word) in bits.iter().enumerate() {
            let mut v = word;
            let base = word_idx * 64;
            while v != 0 {
                let b = v.trailing_zeros() as usize;
                dst[base + b] ^= scale;
                v &= v - 1;
            }
        }
    }
}

impl Default for KeccakIotaOracle {
    fn default() -> Self {
        Self::new()
    }
}

impl PublicMatrixOracle for KeccakIotaOracle {
    fn matrix_id(&self) -> BinDigest {
        keccak_iota_matrix_id()
    }

    fn kind(&self) -> PublicMatrixKind {
        PublicMatrixKind::KeccakIota
    }

    fn eval(&self, point: &[BinExt]) -> BinExt {
        debug_assert_eq!(point.len(), KECCAK_IOTA_VARS);
        keccak_eval::iota(point)
    }

    fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        // Group claims sharing `r_j` (the 3 `m` claims per layer share `r_j`).
        let mut groups: Vec<(Vec<BinExt>, Vec<BinExt>)> = Vec::new();
        let mut j_keys: Vec<&[BinExt]> = Vec::new();
        for (&pt, &alpha) in points.iter().zip(alphas) {
            let r_j = &pt[..KECCAK_ROW_VARS];
            let r_rc = &pt[KECCAK_ROW_VARS..KECCAK_ROW_VARS + KECCAK_IOTA_RC_VARS];
            let r_m = &pt[KECCAK_ROW_VARS + KECCAK_IOTA_RC_VARS..];
            let eq_rc = eq_table(r_rc);
            let eq_m = eq_table(r_m);
            let pos = if let Some(p) = j_keys.iter().position(|&k| k == r_j) {
                p
            } else {
                j_keys.push(r_j);
                groups.push((vec![BinExt::ZERO; 1 << KECCAK_ROW_VARS], eq_table(r_j)));
                groups.len() - 1
            };
            let h = &mut groups[pos].0;
            for (rc_idx, imgs) in Self::rc_images().iter().enumerate() {
                let w_rc = alpha * eq_rc[rc_idx];
                if w_rc == BinExt::ZERO {
                    continue;
                }
                for m in 0..3 {
                    Self::add_bits(&imgs[m], w_rc * eq_m[m], h);
                }
            }
        }

        // Phase 1: bind `j` (11 rounds).
        let mut rounds = Vec::with_capacity(KECCAK_IOTA_VARS);
        let mut r_j_star = Vec::with_capacity(KECCAK_ROW_VARS);
        let mut h_next = vec![BinExt::ZERO; 1 << (KECCAK_ROW_VARS - 1)];
        let mut e_next = vec![BinExt::ZERO; 1 << (KECCAK_ROW_VARS - 1)];
        let mut cur_len = 1usize << KECCAK_ROW_VARS;
        for _ in 0..KECCAK_ROW_VARS {
            let msg = groups.iter().fold([BinExt::ZERO; 2], |[a0, a2], (h, e)| {
                let [p0, p2] = pair_products_c02(&h[..cur_len], &e[..cur_len]);
                [a0 ^ p0, a2 ^ p2]
            });
            let r = send_fold_round(t, msg);
            rounds.push(msg);
            r_j_star.push(r);
            let half = cur_len / 2;
            for (h, e) in &mut groups {
                fold_slice(&h[..cur_len], r, &mut h_next[..half]);
                fold_slice(&e[..cur_len], r, &mut e_next[..half]);
                core::mem::swap(h, &mut h_next);
                core::mem::swap(e, &mut e_next);
            }
            cur_len = half;
        }

        // Phase 2: bind `(rc: 5, m: 2)` (7 rounds, size 128).
        let ej = eq_table(&r_j_star);
        let tail_vars = KECCAK_IOTA_RC_VARS + 2;
        let mut m_tab = vec![BinExt::ZERO; 1 << tail_vars];
        for (rc_idx, imgs) in Self::rc_images().iter().enumerate() {
            for m in 0..3 {
                m_tab[(m << KECCAK_IOTA_RC_VARS) | rc_idx] = Self::dot_bits(&imgs[m], &ej);
            }
        }
        let mut w_tab = vec![BinExt::ZERO; 1 << tail_vars];
        for (&pt, &alpha) in points.iter().zip(alphas) {
            let scale = alpha * eq_eval(&pt[..KECCAK_ROW_VARS], &r_j_star);
            if scale == BinExt::ZERO {
                continue;
            }
            let eq_tail = eq_table(&pt[KECCAK_ROW_VARS..]);
            mul_add_slice(scale, &eq_tail, &mut w_tab);
        }
        let (r2, r_tail_star, folded_val) = run_dense_quad_sumcheck(m_tab, w_tab, tail_vars, t);
        rounds.extend(r2);
        let mut r_star = r_j_star;
        r_star.extend(r_tail_star);
        (rounds, r_star, folded_val)
    }
}

// ------------------------------------------------------------------------------------------------
// Oracle 4 & 5: `WordSystemWiringOracle` & `WordSystemConstOracle`
// ------------------------------------------------------------------------------------------------

/// Public-matrix oracle for a `WordSystem`'s linear constraint wiring matrix
/// `W_reg~(rho_j: 6, rho_w: wv, r_j: 6, r_i: rv, r_side: 2)`, evaluated by the compiled step
/// weight (built once per oracle).
pub struct WordSystemWiringOracle<'a> {
    system: &'a WordSystem,
    matrix_id: BinDigest,
    row_vars: usize,
    word_vars: usize,
    ev: std::sync::Mutex<WordRowsEval>,
}

impl<'a> WordSystemWiringOracle<'a> {
    pub fn new(system: &'a WordSystem) -> Self {
        let ev = WordRowsEval::new(system).expect("a validated word system's rows are placed");
        Self {
            system,
            matrix_id: word_system_wiring_matrix_id(system),
            row_vars: ev.row_vars(),
            word_vars: ev.word_vars(),
            ev: std::sync::Mutex::new(ev),
        }
    }
}

impl PublicMatrixOracle for WordSystemWiringOracle<'_> {
    fn matrix_id(&self) -> BinDigest {
        self.matrix_id
    }

    fn kind(&self) -> PublicMatrixKind {
        PublicMatrixKind::WordSystemWiring { row_vars: self.row_vars, word_vars: self.word_vars }
    }

    fn eval(&self, point: &[BinExt]) -> BinExt {
        let col_vars = BIT_VARS + self.word_vars;
        let row_vars = BIT_VARS + self.row_vars;
        debug_assert_eq!(point.len(), col_vars + row_vars + 2);
        let rho_j = &point[..BIT_VARS];
        let rho_w = &point[BIT_VARS..col_vars];
        let r_j = &point[col_vars..col_vars + BIT_VARS];
        let r_i = &point[col_vars + BIT_VARS..col_vars + row_vars];
        let r_side = &point[col_vars + row_vars..];
        let eq_s = eq_table(r_side);
        self.ev
            .lock()
            .expect("no evaluation panicked")
            .step_weight(r_j, r_i, rho_j, rho_w, [eq_s[0], eq_s[1], eq_s[2]])
            .expect("the root decider checks the point's length against num_vars")
    }

    fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        let col_vars = BIT_VARS + self.word_vars;
        let row_vars = BIT_VARS + self.row_vars;
        // Group claims sharing `col = (rho_j, rho_w)` (all 3 sides of one region share `col`).
        let mut groups: Vec<(Vec<BinExt>, Vec<BinExt>)> = Vec::new();
        let mut col_keys: Vec<&[BinExt]> = Vec::new();
        for (&pt, &alpha) in points.iter().zip(alphas) {
            let col = &pt[..col_vars];
            let r_j = &pt[col_vars..col_vars + BIT_VARS];
            let r_i = &pt[col_vars + BIT_VARS..col_vars + row_vars];
            let r_side = &pt[col_vars + row_vars..];
            let eq_s = eq_table(r_side);
            let sides = [alpha * eq_s[0], alpha * eq_s[1], alpha * eq_s[2]];
            let pos = if let Some(p) = col_keys.iter().position(|&k| k == col) {
                p
            } else {
                col_keys.push(col);
                groups.push((vec![BinExt::ZERO; 1 << col_vars], eq_table(col)));
                groups.len() - 1
            };
            accumulate_step_weights_sides(self.system, &eq_table(r_j), r_i, sides, &mut groups[pos].0);
        }

        // Phase 1: bind `col = (rho_j, rho_w)` (`col_vars` rounds).
        let mut rounds = Vec::with_capacity(self.num_vars());
        let mut rho_star = Vec::with_capacity(col_vars);
        let mut h_next = vec![BinExt::ZERO; 1 << (col_vars - 1)];
        let mut e_next = vec![BinExt::ZERO; 1 << (col_vars - 1)];
        let mut cur_len = 1usize << col_vars;
        for _ in 0..col_vars {
            let msg = groups.iter().fold([BinExt::ZERO; 2], |[a0, a2], (h, e)| {
                let [p0, p2] = pair_products_c02(&h[..cur_len], &e[..cur_len]);
                [a0 ^ p0, a2 ^ p2]
            });
            let r = send_fold_round(t, msg);
            rounds.push(msg);
            rho_star.push(r);
            let half = cur_len / 2;
            for (h, e) in &mut groups {
                fold_slice(&h[..cur_len], r, &mut h_next[..half]);
                fold_slice(&e[..cur_len], r, &mut e_next[..half]);
                core::mem::swap(h, &mut h_next);
                core::mem::swap(e, &mut e_next);
            }
            cur_len = half;
        }

        // Phase 2: bind `(r_j, r_i, r_side)` (`row_vars + 2` rounds).
        let eq_rho_j = eq_table(&rho_star[..BIT_VARS]);
        let [f0, f1, f2] = forward_step_rows_at_col(self.system, &eq_rho_j, &rho_star[BIT_VARS..]);
        let stride = 1usize << row_vars;
        let mut m_tab = vec![BinExt::ZERO; stride << 2];
        m_tab[..stride].copy_from_slice(&f0);
        m_tab[stride..2 * stride].copy_from_slice(&f1);
        m_tab[2 * stride..3 * stride].copy_from_slice(&f2);

        let mut w_tab = vec![BinExt::ZERO; stride << 2];
        for (&pt, &alpha) in points.iter().zip(alphas) {
            let scale = alpha * eq_eval(&pt[..col_vars], &rho_star);
            if scale == BinExt::ZERO {
                continue;
            }
            let eq_tail = eq_table(&pt[col_vars..]);
            mul_add_slice(scale, &eq_tail, &mut w_tab);
        }
        let (r2, r_tail_star, folded_val) = run_dense_quad_sumcheck(m_tab, w_tab, row_vars + 2, t);
        rounds.extend(r2);
        let mut r_star = rho_star;
        r_star.extend(r_tail_star);
        (rounds, r_star, folded_val)
    }
}

/// Public-matrix oracle for a `WordSystem`'s public constant vector
/// `C_reg~(r_j: 6, r_i: rv, r_side: 2)`, evaluated by the compiled constant offset.
pub struct WordSystemConstOracle<'a> {
    system: &'a WordSystem,
    matrix_id: BinDigest,
    row_vars: usize,
    ev: std::sync::Mutex<WordRowsEval>,
}

impl<'a> WordSystemConstOracle<'a> {
    pub fn new(system: &'a WordSystem) -> Self {
        let ev = WordRowsEval::new(system).expect("a validated word system's rows are placed");
        Self {
            system,
            matrix_id: word_system_const_matrix_id(system),
            row_vars: ev.row_vars(),
            ev: std::sync::Mutex::new(ev),
        }
    }
}

impl PublicMatrixOracle for WordSystemConstOracle<'_> {
    fn matrix_id(&self) -> BinDigest {
        self.matrix_id
    }

    fn kind(&self) -> PublicMatrixKind {
        PublicMatrixKind::WordSystemConst { row_vars: self.row_vars }
    }

    fn eval(&self, point: &[BinExt]) -> BinExt {
        let row_vars = BIT_VARS + self.row_vars;
        debug_assert_eq!(point.len(), row_vars + 2);
        let r_j = &point[..BIT_VARS];
        let r_i = &point[BIT_VARS..row_vars];
        let eq_s = eq_table(&point[row_vars..]);
        self.ev
            .lock()
            .expect("no evaluation panicked")
            .const_sum(r_j, r_i, [eq_s[0], eq_s[1], eq_s[2]])
            .expect("the root decider checks the point's length against num_vars")
    }

    fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        let row_vars = BIT_VARS + self.row_vars;
        let stride = 1usize << row_vars;
        let [c0, c1, c2] = const_rows_table(self.system);
        let mut m_tab = vec![BinExt::ZERO; stride << 2];
        m_tab[..stride].copy_from_slice(&c0);
        m_tab[stride..2 * stride].copy_from_slice(&c1);
        m_tab[2 * stride..3 * stride].copy_from_slice(&c2);
        let mut w_tab = vec![BinExt::ZERO; stride << 2];
        for (&pt, &alpha) in points.iter().zip(alphas) {
            if alpha == BinExt::ZERO {
                continue;
            }
            let eq_pt = eq_table(pt);
            mul_add_slice(alpha, &eq_pt, &mut w_tab);
        }
        run_dense_quad_sumcheck(m_tab, w_tab, row_vars + 2, t)
    }
}

// ------------------------------------------------------------------------------------------------
// Oracle 6: `DenseMatrixOracle` (generic fixed multilinear table `M : {0,1}^n -> BinExt`)
// ------------------------------------------------------------------------------------------------

/// Generic fixed public multilinear matrix `M : {0,1}^n -> BinExt`.
pub struct DenseMatrixOracle {
    matrix_id: BinDigest,
    num_vars: usize,
    values: Vec<BinExt>,
}

impl DenseMatrixOracle {
    pub fn new(tag: &[u8], values: Vec<BinExt>) -> Self {
        assert!(values.len().is_power_of_two(), "table length must be a power of two");
        let num_vars = values.len().trailing_zeros() as usize;
        let matrix_id = custom_matrix_id(tag, &values);
        Self { matrix_id, num_vars, values }
    }
}

impl PublicMatrixOracle for DenseMatrixOracle {
    fn matrix_id(&self) -> BinDigest {
        self.matrix_id
    }

    fn kind(&self) -> PublicMatrixKind {
        PublicMatrixKind::Custom { num_vars: self.num_vars }
    }

    fn eval(&self, point: &[BinExt]) -> BinExt {
        debug_assert_eq!(point.len(), self.num_vars);
        let eq = eq_table(point);
        dot(&self.values, &eq)
    }

    fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        let mut w_tab = vec![BinExt::ZERO; 1 << self.num_vars];
        for (&pt, &alpha) in points.iter().zip(alphas) {
            let eq = eq_table(pt);
            mul_add_slice(alpha, &eq, &mut w_tab);
        }
        run_dense_quad_sumcheck(self.values.clone(), w_tab, self.num_vars, t)
    }
}

// ------------------------------------------------------------------------------------------------
// Oracle 7: `ExactIntervalRobpOracle` (width-2 ROBP exact-extent tiling, `2025/917` Lemma 4.6)
// ------------------------------------------------------------------------------------------------

/// Public-matrix oracle backed by [`ExactIntervalTilingOracle`] (`[HR18]` / `2025/917` Lemmas 4.2
/// & 4.6 width-2 ROBP exact-extent intervals `1[a <= x < b]` over `m_w` word-index bits).
///
/// Replaces binary-digit `Cover::Block` expansion (`437` pieces on `vp_c22`) with `1` exact
/// width-2 ROBP claim per non-power-of-two segment (`35` segments, `0` `CUT_DIGITS` waste) while
/// folding `k` carried claims in `O(k * segments * m_w)` field operations via Lemma 4.6.
pub struct ExactIntervalRobpOracle {
    matrix_id: BinDigest,
    inner: ExactIntervalTilingOracle,
}

impl ExactIntervalRobpOracle {
    pub fn new(tag: &[u8], num_vars: usize, segments: Vec<WeightedIntervalSegment>) -> Self {
        let inner = ExactIntervalTilingOracle::new(num_vars, segments);
        let mut buf = Vec::with_capacity(tag.len() + 16 + inner.segments().len() * 72);
        buf.extend_from_slice(b"dsig-slab/carried-matrix/robp-w2/v1");
        buf.extend_from_slice(&(tag.len() as u64).to_le_bytes());
        buf.extend_from_slice(tag);
        buf.extend_from_slice(&(num_vars as u64).to_le_bytes());
        buf.extend_from_slice(&(inner.segments().len() as u64).to_le_bytes());
        for seg in inner.segments() {
            buf.extend_from_slice(&seg.interval.lo().to_le_bytes());
            buf.extend_from_slice(&seg.interval.hi().to_le_bytes());
            for limb in &seg.weight.0 {
                buf.extend_from_slice(&limb.0.to_le_bytes());
            }
        }
        let mut matrix_id = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&buf, 0x1F, &mut matrix_id);
        Self { matrix_id, inner }
    }

    pub fn inner(&self) -> &ExactIntervalTilingOracle {
        &self.inner
    }
}

impl PublicMatrixOracle for ExactIntervalRobpOracle {
    fn matrix_id(&self) -> BinDigest {
        self.matrix_id
    }

    fn kind(&self) -> PublicMatrixKind {
        PublicMatrixKind::Custom { num_vars: self.inner.num_vars() }
    }

    fn eval(&self, point: &[BinExt]) -> BinExt {
        self.inner.eval(point)
    }

    fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        self.inner.prove_fold_sumcheck_with(points, alphas, |msg| send_fold_round(t, msg))
    }
}

// ------------------------------------------------------------------------------------------------
// Tests & opcount benchmarks
// ------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::claim_batch::{
        ClaimView, collect_tiling_advice, prove_claim_batch_in, verify_claim_batch_deferred, verify_claim_batch_in,
    };
    use crate::layout::{Axis, Layout, SegId};
    use crate::slab::{Bits, CoProver, CoVerifier};
    use crate::word_ops::{RaggedRegionSpec, RaggedSimdWordAndCo, ShiftOp, WordLin, WordSystem};
    use dsig_binfield::GF2_64;
    use dsig_field::rng::XofRng;
    use dsig_keccak_gkr::{Variant, collect_deferred_advice, prove as prove_gkr, verify as verify_gkr, verify_deferred as verify_gkr_deferred};

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    fn rand_point(rng: &mut XofRng, n: usize) -> Vec<BinExt> {
        (0..n).map(|_| rand_ext(rng)).collect()
    }

    /// 2-level binary recursion tree folding 4 children -> 2 parents -> 1 root claim decided ONCE,
    /// plus negative false-claim teeth (false input claim, wrong matrix_id, forged fold proof).
    #[test]
    fn fold_public_matrix_claims_recursion_tree_and_false_claim_teeth() {
        let mut rng = XofRng::from_seed([42; 32]);
        let n = 6usize;
        let values: Vec<BinExt> = (0..1 << n).map(|_| rand_ext(&mut rng)).collect();
        let oracle = DenseMatrixOracle::new(b"tree-matrix", values);
        let mk_claim = |rng: &mut XofRng| {
            let pt = rand_point(rng, n);
            let v = oracle.eval(&pt);
            PublicMatrixClaim { matrix_id: oracle.matrix_id(), kind: oracle.kind(), point: pt, claimed_val: v }
        };

        // Four leaf claims across two recursive subtrees.
        let leaves: Vec<PublicMatrixClaim> = (0..4).map(|_| mk_claim(&mut rng)).collect();
        // Left subtree folds leaves[0..2] -> left_root.
        let (pf_l, left_p) = prove_fold_public_matrix_claims(&oracle, &leaves[0..2], &mut BinTranscript::new(b"L")).unwrap();
        let pf_l = PublicMatrixFoldProof::from_bytes(&pf_l.to_bytes()).expect("round-trip");
        let left_v = fold_public_matrix_claims(&leaves[0..2], &pf_l, &mut BinTranscript::new(b"L")).unwrap();
        assert_eq!(left_p, left_v);
        // Right subtree folds leaves[2..4] -> right_root.
        let (pf_r, right_p) = prove_fold_public_matrix_claims(&oracle, &leaves[2..4], &mut BinTranscript::new(b"R")).unwrap();
        let right_v = fold_public_matrix_claims(&leaves[2..4], &pf_r, &mut BinTranscript::new(b"R")).unwrap();
        assert_eq!(right_p, right_v);
        // Top node folds [left_v, right_v] -> single root claim decided ONCE!
        let (pf_top, root_p) = prove_fold_public_matrix_claims(&oracle, &[left_v.clone(), right_v.clone()], &mut BinTranscript::new(b"TOP")).unwrap();
        let root_v = fold_public_matrix_claims(&[left_v, right_v], &pf_top, &mut BinTranscript::new(b"TOP")).unwrap();
        assert_eq!(root_p, root_v);
        decide_public_matrix_claim(&oracle, &root_v).expect("root decider accepts honest folded claim");

        // Negative tooth 1: corrupt ONE leaf claim; folding succeeds only by carrying a false root
        // claim (or fails FinalCheck), which the root decider MUST reject!
        let mut forged = leaves.clone();
        forged[2].claimed_val ^= BinExt::ONE;
        let (pf_bad, bad_claim) = prove_fold_public_matrix_claims(&oracle, &forged, &mut BinTranscript::new(b"BAD")).unwrap();
        let ver_res = fold_public_matrix_claims(&forged, &pf_bad, &mut BinTranscript::new(b"BAD"));
        assert!(
            matches!(ver_res, Err(CarriedMatrixError::FinalCheck))
                || matches!(ver_res.and_then(|c| decide_public_matrix_claim(&oracle, &c)), Err(CarriedMatrixError::DecideMismatch)),
            "false leaf claim must fail either fold FinalCheck or root DecideMismatch (got {bad_claim:?})"
        );

        // Negative tooth 2: mismatched `matrix_id` refused.
        let mut wrong_id = leaves.clone();
        wrong_id[1].matrix_id[0] ^= 1;
        assert_eq!(
            fold_public_matrix_claims(&wrong_id, &pf_l, &mut BinTranscript::new(b"L")),
            Err(CarriedMatrixError::MatrixMismatch)
        );

        // Negative tooth 3: single-claim fold with tampered value fails FinalCheck.
        let mut bad_single = PublicMatrixFoldProof { rounds: Vec::new(), folded_val: leaves[0].claimed_val ^ BinExt::ONE };
        assert_eq!(
            fold_public_matrix_claims(&leaves[..1], &bad_single, &mut BinTranscript::new(b"S")),
            Err(CarriedMatrixError::FinalCheck)
        );
        bad_single.folded_val = leaves[0].claimed_val;
        let s_out = fold_public_matrix_claims(&leaves[..1], &bad_single, &mut BinTranscript::new(b"S")).unwrap();
        decide_public_matrix_claim(&oracle, &s_out).unwrap();
    }

    /// Deferred `ClaimBatch` tiling verification + folding + root decider across a multi-part
    /// tiled layout (exercising `Pad::Zero`, `Pad::Repeat`, and `Pad::Only`).
    #[test]
    fn deferred_claim_batch_tiling_folds_and_decides() {
        let mut rng = XofRng::from_seed([77; 32]);
        let p0a = [Axis::zero(3, 5), Axis::repeat(3, 6)];
        let p0b = [Axis::only(3, 7), Axis::repeat(3, 6)];
        let p1 = [Axis::zero(4, 11), Axis::repeat(2, 3)];
        let layout = Layout::tiled_parts(&[("r0", &[&p0a[..], &p0b[..]]), ("r1", &[&p1[..]])]).unwrap();
        let committed_words: Vec<u64> = (0..layout.committed_words()).map(|_| rng.next_u64()).collect();
        let k = 12usize;
        let claims: Vec<(Vec<BinExt>, BinExt)> = (0..k)
            .map(|_| {
                let z = rand_point(&mut rng, layout.claim_vars());
                let val = layout.terms(&z).iter().fold(BinExt::ZERO, |acc, term| acc ^ term.eval(&committed_words));
                (z, val)
            })
            .collect();
        let (proof, r_point) = prove_claim_batch_in(&layout, &committed_words, &claims, &mut BinTranscript::new(b"cb")).unwrap();
        let eager_claim = verify_claim_batch_in(&layout, &claims, &proof, &mut BinTranscript::new(b"cb")).unwrap();
        assert_eq!(eager_claim.0, r_point);

        // Deferred verification: ZERO `layout.terms` calls during verification!
        let tiling_vals = collect_tiling_advice(&layout, &claims, &r_point).unwrap();
        let oracle = ClaimBatchTilingOracle::new(&layout);
        let mut acc = CarriedMatrixAccumulator::new();
        let deferred_claim = verify_claim_batch_deferred(
            oracle.matrix_id(),
            layout.claim_vars(),
            layout.committed_vars(),
            &claims,
            &proof,
            &tiling_vals,
            &mut acc,
            &mut BinTranscript::new(b"cb"),
        )
        .unwrap();
        assert_eq!(deferred_claim, eager_claim);
        assert_eq!(acc.len(), k);

        // Fold all `k` tiling claims into ONE single claim and decide it ONCE at the root!
        let mut pending = acc.into_claims();
        let tiling_id = oracle.matrix_id();
        let (fold_pf, folded_p) =
            prove_fold_public_matrix_claims(&oracle, pending.claims_for(&tiling_id), &mut BinTranscript::new(b"fold-cb")).unwrap();
        pending.fold(&tiling_id, &fold_pf, &mut BinTranscript::new(b"fold-cb")).unwrap();
        assert_eq!(pending.claims_for(&tiling_id), &[folded_p]);
        pending.decide(&oracle).expect("root tiling decider accepts");
        assert!(pending.is_empty());

        // Negative tooth: forging one `tiling_vals[i]` fails either deferred FinalCheck or root decider.
        let mut bad_tv = tiling_vals.clone();
        bad_tv[3] ^= BinExt::ONE;
        let mut bad_acc = CarriedMatrixAccumulator::new();
        let res = verify_claim_batch_deferred(
            oracle.matrix_id(),
            layout.claim_vars(),
            layout.committed_vars(),
            &claims,
            &proof,
            &bad_tv,
            &mut bad_acc,
            &mut BinTranscript::new(b"cb"),
        );
        bad_acc.discard_on_error();
        assert_eq!(res, Err(crate::claim_batch::ClaimBatchError::FinalCheck));
    }

    /// Deferred Keccak-24 GKR verification + folding all 72 linear claims and 69 iota claims into
    /// TWO single root claims (1 for `M_keccak`, 1 for `M_iota`) decided ONCE at the root!
    #[test]
    fn deferred_keccak24_gkr_folds_all_layers_into_one_claim_and_collapses_ops() {
        let mut rng = XofRng::from_seed([99; 32]);
        let num_instances = 16usize;
        let inputs: Vec<dsig_keccak_gkr::State> = (0..num_instances)
            .map(|_| core::array::from_fn(|_| rng.next_u64()))
            .collect();
        let (_, gkr_proof) = prove_gkr(Variant::Keccak24, b"deferred-k24", &inputs, &mut BinTranscript::new(b"k24"));

        // Eager verification (with opcount snapshot).
        let b_eager = dsig_field::opcount::snapshot();
        let eager_bounds = verify_gkr(Variant::Keccak24, num_instances, b"deferred-k24", &gkr_proof, &mut BinTranscript::new(b"k24")).unwrap();
        let a_eager = dsig_field::opcount::snapshot();

        // Collect prover-side advice.
        let (adv_bounds, advice) =
            collect_deferred_advice(Variant::Keccak24, num_instances, b"deferred-k24", &gkr_proof, &mut BinTranscript::new(b"k24")).unwrap();
        assert_eq!(adv_bounds, eager_bounds);

        // Deferred verification (with opcount snapshot).
        let b_def = dsig_field::opcount::snapshot();
        let (def_bounds, obligations) = verify_gkr_deferred(
            Variant::Keccak24,
            num_instances,
            b"deferred-k24",
            &gkr_proof,
            &advice,
            &mut BinTranscript::new(b"k24"),
        )
        .unwrap();
        let a_def = dsig_field::opcount::snapshot();
        assert_eq!(def_bounds, eager_bounds);

        let mut acc = CarriedMatrixAccumulator::new();
        defer_keccak_obligations(&obligations, &mut acc);
        let mut pending = acc.into_grouped_by_matrix();
        let lin_oracle = KeccakThetaRhoPiOracle::new();
        let iota_oracle = KeccakIotaOracle::new();
        let lin_claims = pending.claims_for(&lin_oracle.matrix_id());
        let iota_claims = pending.claims_for(&iota_oracle.matrix_id());
        assert_eq!(lin_claims.len(), 24 * 3);
        assert_eq!(iota_claims.len(), 23 * 3);

        // Fold all 72 linear claims -> 1 root claim, and all 69 iota claims -> 1 root claim.
        let (pf_lin, _) = prove_fold_public_matrix_claims(&lin_oracle, lin_claims, &mut BinTranscript::new(b"flin")).unwrap();
        let (pf_iota, _) = prove_fold_public_matrix_claims(&iota_oracle, iota_claims, &mut BinTranscript::new(b"fiota")).unwrap();

        let b_fold = dsig_field::opcount::snapshot();
        pending.fold(&lin_oracle.matrix_id(), &pf_lin, &mut BinTranscript::new(b"flin")).unwrap();
        pending.fold(&iota_oracle.matrix_id(), &pf_iota, &mut BinTranscript::new(b"fiota")).unwrap();
        let a_fold = dsig_field::opcount::snapshot();

        let b_decide = dsig_field::opcount::snapshot();
        pending.decide(&lin_oracle).expect("root Keccak linear decider accepts");
        pending.decide(&iota_oracle).expect("root Keccak iota decider accepts");
        let decide_muls = dsig_field::opcount::snapshot()[0] - b_decide[0];
        assert!(pending.is_empty());

        // Negative tooth: tampering with ONE advice entry causes deferred verifier rejection.
        let mut bad_adv = advice.clone();
        bad_adv.layer_linear[5][1] ^= BinExt::ONE;
        assert!(
            verify_gkr_deferred(
                Variant::Keccak24,
                num_instances,
                b"deferred-k24",
                &gkr_proof,
                &bad_adv,
                &mut BinTranscript::new(b"k24"),
            )
            .is_err()
        );

        let eager_muls = a_eager[0] - b_eager[0];
        let def_muls = a_def[0] - b_def[0];
        let fold_muls = a_fold[0] - b_fold[0];
        eprintln!(
            "Keccak-24 GKR verifier BinExt muls: eager={eager_muls} deferred={def_muls} fold_verify={fold_muls} decide={decide_muls} total={}",
            def_muls + fold_muls + decide_muls
        );
    }

    /// Deferred `RaggedSimdWordAndCo` verification + folding across 2 regions -> 1 root claim per
    /// region decided ONCE at the root, plus negative advice-forgery tooth.
    #[test]
    fn deferred_ragged_word_ops_folds_and_decides() {
        let mut rng = XofRng::from_seed([123; 32]);
        // Build two small realistic `WordSystem`s (flat rows with shifts + constants).
        let make_sys = |seed: u64| -> (WordSystem, Vec<u64>) {
            let mut sys = WordSystem::new(16);
            let mut words = vec![0u64; 16 << 2]; // 4 lanes of 16 words
            for u in 0..4usize {
                for w in 0..8usize {
                    words[u * 16 + w] = seed.wrapping_mul(31) ^ ((u * 17 + w) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
                }
            }
            for r in 0..8usize {
                let a0 = r;
                let b0 = (r + 1) % 8;
                let dst = 8 + r;
                let ca = (seed >> (r % 16)) & 0xFFFF_FFFF;
                let cb = 0x5555_5555_u64.wrapping_mul(r as u64 + 1);
                let cc = 0x1234_5678_9ABC_DEF0u64 ^ (r as u64);
                let op_a = if r % 2 == 0 { ShiftOp::Rotr64((r * 7) as u8) } else { ShiftOp::Sll(3) };
                let op_b = if r % 3 == 0 { ShiftOp::Srl(5) } else { ShiftOp::Id };
                for u in 0..4usize {
                    let av = op_a.apply(words[u * 16 + a0]) ^ ca;
                    let bv = op_b.apply(words[u * 16 + b0]) ^ cb;
                    words[u * 16 + dst] = (av & bv) ^ cc;
                }
                sys.push_lin(
                    &WordLin { terms: vec![(a0, op_a)], constant: ca },
                    &WordLin { terms: vec![(b0, op_b)], constant: cb },
                    &WordLin { terms: vec![(dst, ShiftOp::Id)], constant: cc },
                );
            }
            (sys, words)
        };
        let (sys0, w0) = make_sys(11);
        let (sys1, w1) = make_sys(29);
        let layout = Layout::new(&[("r0", 2 + 6 + sys0.transparent_word_vars()), ("r1", 2 + 6 + sys1.transparent_word_vars())]).unwrap();
        let mut table = vec![0u64; layout.words()];
        table[layout.word_range(SegId(0))].copy_from_slice(&w0);
        table[layout.word_range(SegId(1))].copy_from_slice(&w1);
        let co = RaggedSimdWordAndCo::new(
            &layout,
            &[
                RaggedRegionSpec { system: &sys0, seg: SegId(0), lane_vars: 2 },
                RaggedRegionSpec { system: &sys1, seg: SegId(1), lane_vars: 2 },
            ],
        )
        .unwrap();
        let bits = Bits { layout: &layout, words: &table };
        let (proof, _) = co.prove(&bits, &mut rng, &mut BinTranscript::new(b"rag")).unwrap();
        let mut eager = BinTranscript::new(b"rag");
        let eager_claims = co.verify(&layout, &proof, &mut eager).unwrap();
        let (adv_claims, advice) = co.collect_deferred_advice(&layout, &proof, &mut BinTranscript::new(b"rag")).unwrap();
        assert_eq!(adv_claims, eager_claims);

        let ids = co.matrix_ids();
        let mut swapped = ids.clone();
        swapped.swap(0, 1);
        assert!(CarriedMatrixAccumulator::collect_checked(|acc| {
            co.verify_deferred(&layout, &proof, &swapped, &advice, acc, &mut BinTranscript::new(b"rag"))
        }).is_err());

        let mut deferred = BinTranscript::new(b"rag");
        let (def_claims, acc) = CarriedMatrixAccumulator::collect_checked(|acc| {
            co.verify_deferred(&layout, &proof, &ids, &advice, acc, &mut deferred)
        }).unwrap();
        assert_eq!(eager.challenge_ext(), deferred.challenge_ext());
        assert_eq!(def_claims, eager_claims);
        assert_eq!(acc.len(), 2 * 6); // 3 wiring + 3 const per region

        let mut pending = acc.into_grouped_by_matrix();
        for sys in [&sys0, &sys1] {
            let wo = WordSystemWiringOracle::new(sys);
            let co_const = WordSystemConstOracle::new(sys);
            let (wid, cid) = (wo.matrix_id(), co_const.matrix_id());
            let (wpf, _) = prove_fold_public_matrix_claims(&wo, pending.claims_for(&wid), &mut BinTranscript::new(b"fw")).unwrap();
            pending.fold(&wid, &wpf, &mut BinTranscript::new(b"fw")).unwrap();
            pending.decide(&wo).expect("word wiring root decider accepts");
            let (cpf, _) = prove_fold_public_matrix_claims(&co_const, pending.claims_for(&cid), &mut BinTranscript::new(b"fc")).unwrap();
            pending.fold(&cid, &cpf, &mut BinTranscript::new(b"fc")).unwrap();
            pending.decide(&co_const).expect("word const root decider accepts");
        }
        assert!(pending.is_empty());

        // Negative tooth: tampering with one region's `w_sides` fails InnerFinal!
        let mut bad_adv = advice.clone();
        bad_adv.regions[1].0[2] ^= BinExt::ONE;
        assert!(CarriedMatrixAccumulator::collect_checked(|acc| {
            co.verify_deferred(&layout, &proof, &ids, &bad_adv, acc, &mut BinTranscript::new(b"rag"))
        }).is_err());
    }

    #[test]
    fn streamed_custom_id_matches_v2_bytes() {
        let mut rng = XofRng::from_seed([87; 32]);
        for len in [0, 1, 3, 4, 17, 70] {
            let values: Vec<_> = (0..len).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
            for tag in [b"".as_slice(), b"abc", &[5; 135]] {
                let mut body = (tag.len() as u64).to_le_bytes().to_vec();
                body.extend_from_slice(tag);
                body.extend_from_slice(&(len as u64).to_le_bytes());
                for v in &values {
                    body.extend_from_slice(&v.to_bytes());
                }
                let expected = hash_matrix_id(b"dsig-slab/matrix/custom/v2", &body);
                assert_eq!(custom_matrix_id(tag, &values), expected);
            }
        }
    }

    #[test]
    fn exact_interval_robp_oracle_folds_and_decides_35_segments() {
        let mut rng = XofRng::from_seed([0x52; 32]);
        let m_w = 21usize;
        let lengths: [u128; 35] = [
            127_311, 93_417, 81_913, 74_209, 69_103, 63_779, 58_911,
            54_323, 49_871, 47_129, 44_617, 41_903, 39_821, 37_509,
            35_117, 33_409, 31_883, 29_719, 28_111, 26_407, 25_013,
            23_773, 22_307, 21_191, 19_889, 18_713, 17_449, 16_381,
            15_227, 14_107, 12_983, 11_777, 10_613, 9_511, 8_235,
        ];
        let mut cursor = 0u128;
        let mut segs = Vec::with_capacity(35);
        for &len in &lengths {
            segs.push(WeightedIntervalSegment::new(m_w, cursor, cursor + len, rand_ext(&mut rng)));
            cursor += len;
        }
        let oracle = ExactIntervalRobpOracle::new(b"vp_c22_exact_35", m_w, segs);
        assert!(oracle.inner().binary_block_piece_count() >= 350);

        let mut acc = CarriedMatrixAccumulator::new();
        for _ in 0..16 {
            let pt: Vec<BinExt> = (0..m_w).map(|_| rand_ext(&mut rng)).collect();
            let val = oracle.eval(&pt);
            acc.defer(PublicMatrixClaim {
                matrix_id: oracle.matrix_id(),
                kind: oracle.kind(),
                point: pt,
                claimed_val: val,
            });
        }
        let mut pending = acc.into_grouped_by_matrix();
        let mid = oracle.matrix_id();
        let (proof, p_root) =
            prove_fold_public_matrix_claims(&oracle, pending.claims_for(&mid), &mut BinTranscript::new(b"robp-carried")).unwrap();
        pending.fold(&mid, &proof, &mut BinTranscript::new(b"robp-carried")).unwrap();
        assert_eq!(pending.claims_for(&mid), &[p_root]);
        pending.decide(&oracle).expect("ROBP carried root decider accepts");
    }

    #[test]
    fn word_system_with_uniform_block_hashes_without_panic_and_folds() {
        use crate::word_ops::{UniformWordBlock, WordBlockRef};

        let mut sys = WordSystem::new(16);
        let mut blk = UniformWordBlock::new(
            4,
            0,
            vec![
                WordBlockRef::Affine { off: 0, stride: 2 },
                WordBlockRef::Affine { off: 1, stride: 2 },
                WordBlockRef::Affine { off: 8, stride: 1 },
            ],
        );
        blk.push_lin(&WordLin::word(0), &WordLin::word(1), &WordLin::word(2));
        sys.push_block(blk);
        assert!(!sys.blocks.is_empty());

        // H-04: Must NOT panic on `UniformWordBlock` (previously panicked in `sys.to_bytes()`).
        let wo = WordSystemWiringOracle::new(&sys);
        let co = WordSystemConstOracle::new(&sys);
        assert_ne!(wo.matrix_id(), co.matrix_id());

        let mut rng = XofRng::from_seed([0xA4; 32]);
        let pt_w = rand_point(&mut rng, wo.num_vars());
        let val_w = wo.eval(&pt_w);
        let c1 = PublicMatrixClaim { matrix_id: wo.matrix_id(), kind: wo.kind(), point: pt_w, claimed_val: val_w };
        let pt_w2 = rand_point(&mut rng, wo.num_vars());
        let val_w2 = wo.eval(&pt_w2);
        let c2 = PublicMatrixClaim { matrix_id: wo.matrix_id(), kind: wo.kind(), point: pt_w2, claimed_val: val_w2 };
        let (pf, _) = prove_fold_public_matrix_claims(&wo, &[c1.clone(), c2.clone()], &mut BinTranscript::new(b"wprb")).unwrap();
        let root = fold_public_matrix_claims(&[c1, c2], &pf, &mut BinTranscript::new(b"wprb")).unwrap();
        decide_public_matrix_claim(&wo, &root).expect("WPRB wiring oracle folds and decides cleanly");
    }

    #[test]
    #[should_panic(expected = "undischarged PublicMatrixClaim obligations")]
    fn dropping_non_empty_carried_matrix_accumulator_panics() {
        let mut acc = CarriedMatrixAccumulator::new();
        acc.defer(PublicMatrixClaim {
            matrix_id: [0x11; BIN_DIGEST_BYTES],
            kind: PublicMatrixKind::Custom { num_vars: 2 },
            point: vec![BinExt::ZERO, BinExt::ONE],
            claimed_val: BinExt::ZERO,
        });
        drop(acc);
    }

    fn custom_claim(oracle: &DenseMatrixOracle, rng: &mut XofRng) -> PublicMatrixClaim {
        let point = rand_point(rng, oracle.num_vars());
        let claimed_val = oracle.eval(&point);
        PublicMatrixClaim { matrix_id: oracle.matrix_id(), kind: oracle.kind(), point, claimed_val }
    }

    fn dense_oracle(tag: &[u8], rng: &mut XofRng) -> DenseMatrixOracle {
        DenseMatrixOracle::new(tag, (0..1 << 4).map(|_| rand_ext(rng)).collect())
    }

    /// Handing claims out of the accumulator discharges nothing: dropping the guard panics.
    #[test]
    #[should_panic(expected = "PendingMatrixClaims dropped with 2 undischarged")]
    fn dropping_handed_out_claims_without_fold_or_decide_panics() {
        let mut rng = XofRng::from_seed([0x04; 32]);
        let oracle = dense_oracle(b"pending-drop", &mut rng);
        let mut acc = CarriedMatrixAccumulator::new();
        acc.defer(custom_claim(&oracle, &mut rng));
        acc.defer(custom_claim(&oracle, &mut rng));
        let pending = acc.into_claims();
        drop(pending);
    }

    /// A folded claim is still an obligation: fold without decide panics on drop.
    #[test]
    #[should_panic(expected = "PendingMatrixClaims dropped with 1 undischarged")]
    fn folded_but_undecided_claim_panics_on_drop() {
        let mut rng = XofRng::from_seed([0x05; 32]);
        let oracle = dense_oracle(b"pending-fold-only", &mut rng);
        let mut acc = CarriedMatrixAccumulator::new();
        acc.defer(custom_claim(&oracle, &mut rng));
        acc.defer(custom_claim(&oracle, &mut rng));
        let mut pending = acc.into_grouped_by_matrix();
        let mid = oracle.matrix_id();
        let (pf, _) = prove_fold_public_matrix_claims(&oracle, pending.claims_for(&mid), &mut BinTranscript::new(b"f")).unwrap();
        pending.fold(&mid, &pf, &mut BinTranscript::new(b"f")).unwrap();
    }

    /// Deciding one matrix leaves the other pending; a false claim is not discharged by a failed
    /// decide; carrying moves the obligations to the parent accumulator, which is itself linear.
    #[test]
    fn pending_claims_discharge_only_through_fold_decide_or_carry() {
        let mut rng = XofRng::from_seed([0x06; 32]);
        let a = dense_oracle(b"pending-a", &mut rng);
        let b = dense_oracle(b"pending-b", &mut rng);
        let mut acc = CarriedMatrixAccumulator::new();
        acc.defer(custom_claim(&a, &mut rng));
        acc.defer(custom_claim(&b, &mut rng));
        acc.defer(custom_claim(&a, &mut rng));
        let mut false_b = custom_claim(&b, &mut rng);
        false_b.claimed_val ^= BinExt::ONE;
        acc.defer(false_b);

        let mut pending = acc.into_grouped_by_matrix();
        assert_eq!(pending.len(), 4);
        assert_eq!(pending.matrix_ids().count(), 2);

        // Direct decide of an unfolded group checks every claim in it.
        pending.decide(&a).expect("both claims on a hold");
        assert_eq!(pending.len(), 2);
        assert_eq!(pending.decide(&a), Err(CarriedMatrixError::Empty));

        // The false claim on b survives a failed decide, folded or not.
        assert_eq!(pending.decide(&b), Err(CarriedMatrixError::DecideMismatch));
        assert_eq!(pending.len(), 2);
        let bid = b.matrix_id();
        let (pf, _) = prove_fold_public_matrix_claims(&b, pending.claims_for(&bid), &mut BinTranscript::new(b"fb")).unwrap();
        match pending.fold(&bid, &pf, &mut BinTranscript::new(b"fb")) {
            Ok(()) => {
                assert_eq!(pending.len(), 1);
                assert_eq!(pending.decide(&b), Err(CarriedMatrixError::DecideMismatch));
            }
            Err(e) => {
                assert_eq!(e, CarriedMatrixError::FinalCheck);
                assert_eq!(pending.len(), 2);
            }
        }
        assert!(!pending.is_empty());

        // Carry what is left upward: the parent now owns it and must be discharged in turn.
        let left = pending.len();
        let mut parent = CarriedMatrixAccumulator::new();
        pending.carry_into(&mut parent);
        assert_eq!(parent.len(), left);
        parent.discard_on_error();
    }

    #[test]
    fn dense_matrix_same_tag_different_values_cannot_fold_together() {
        let mut rng = XofRng::from_seed([0xD5; 32]);
        let vals_a: Vec<BinExt> = (0..1 << 4).map(|_| rand_ext(&mut rng)).collect();
        let mut vals_b = vals_a.clone();
        vals_b[7] ^= BinExt::ONE;

        let oracle_a = DenseMatrixOracle::new(b"shared-caller-tag", vals_a);
        let oracle_b = DenseMatrixOracle::new(b"shared-caller-tag", vals_b);
        assert_ne!(
            oracle_a.matrix_id(),
            oracle_b.matrix_id(),
            "distinct dense matrix tables sharing a caller tag must produce distinct matrix_id commitments"
        );

        let claim_a = custom_claim(&oracle_a, &mut rng);
        let claim_b = custom_claim(&oracle_b, &mut rng);

        // Both prover and verifier refuse to fold claims targeting different dense matrices sharing a tag.
        assert_eq!(
            prove_fold_public_matrix_claims(&oracle_a, &[claim_a.clone(), claim_b.clone()], &mut BinTranscript::new(b"tag-collide")),
            Err(CarriedMatrixError::MatrixMismatch)
        );
        let dummy_pf = PublicMatrixFoldProof { rounds: vec![[BinExt::ZERO; 2]; 4], folded_val: BinExt::ZERO };
        assert_eq!(
            fold_public_matrix_claims(&[claim_a.clone(), claim_b.clone()], &dummy_pf, &mut BinTranscript::new(b"tag-collide")),
            Err(CarriedMatrixError::MatrixMismatch)
        );

        // Accumulator grouping isolates them into 2 separate matrix groups.
        let mut acc = CarriedMatrixAccumulator::new();
        acc.defer(claim_a);
        acc.defer(claim_b);
        let mut pending = acc.into_grouped_by_matrix();
        assert_eq!(pending.matrix_ids().count(), 2);
        pending.decide(&oracle_a).unwrap();
        pending.decide(&oracle_b).unwrap();
        assert!(pending.is_empty());
    }
}

//! Zero-knowledge hiding mode of the binary slab spine (`ZKU1`).
//!
//! Every coprocessor has ONE implementation ([`crate::hidden::Coprocessor`], run via
//! [`ZkSlabProver::run_hidden`] / [`ZkSlabVerifier::run_hidden`]):
//!
//! * **Single coset `BinPcs` commitment with uniform rows (`UniformPlan`, `J = 16`).** The
//!   logical table's pieces (tiled by public counts around the plan's reserved pad blocks) and
//!   all coprocessor + claim-batch one-time-pad mask slots (each an element of the challenge field
//!   `E`, its [`ChallengeField::WORDS`] words in order: five at `GF(2^320)`, three at
//!   `GF(2^192)`) are laid out into one
//!   committed table alongside `J = 16` uniform rows and per-row pad blocks, then committed under
//!   a single coset `BinPcs` Merkle root at the tier's digest width.
//! * **Security profiles.** [`BinZkProfile::Everyday80`] takes `BinTarget::Everyday80`'s own
//!   hiding rows (32-byte digests) and [`BinZkProfile::Standard128`] enforces `BinTarget::Qrom128`
//!   (48-byte digests). Verifiers always enforce their configured profile and reject any downgrade.
//! * **Plan by destination.** Both sides choose the opening's plan from the layout and one
//!   [`PlanChoice`]: the first row of the destination's hiding table that holds the layout, or a
//!   schedule the application pins. No destination is assumed: each protocol names its own.
//! * **Padded claim batch + folded bank `WordClaim`.** All hidden claims (`m~(z_i) = c_i + pad_i`)
//!   are reduced by [`prove_claim_batch_hidden`] / [`verify_claim_batch_hidden`] to a single
//!   random evaluation point `rho` (where `m~(rho)` is uniform from the `J = 16` uniform rows),
//!   and every linear bank query is folded into a single [`WordClaim`] discharged in ONE coset
//!   `BinPcs` opening under [`UniformPlan::open_bound`] / [`UniformPlan::verify_bound`].

#[path = "zk_direct.rs"]
pub mod direct;

use dsig_binfield::pcs::uniform::{UniformError, UniformPlan};
use dsig_binfield::pcs_plan::Destination;
#[cfg(feature = "bilinear-probe")]
#[path = "bilinear_probe.rs"]
mod bilinear_probe;
use dsig_binfield::pcs::{
    self, BinCommitment, BinPcsError, BinPcsProof, BinProverState, BoundStatement, WORD_CLAIM_INDEX_BITS, WordClaim,
};
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::zk_masks::{MaskBank, MaskLayout, SparseQuery};
use dsig_binfield::zk_sumcheck::Char2Mask;
use dsig_binfield::gf64::{as_words, as_words_mut};
use dsig_binfield::{BinExt, BinTarget, BinTranscript, BinZkProfile, ChallengeField, GF2_64};
use dsig_field::{arena, par, tile};
use dsig_field::rng::XofRng;

use crate::claim_batch::{ClaimBatchProof, prove_claim_batch_hidden, verify_claim_batch_hidden};
use crate::hidden::{
    ApprovedHidingPayload, Coprocessor, Hid, HiddenProof, run_coprocessor_prover, run_coprocessor_verifier,
};
use crate::intmul::MulField;
use crate::layout::{Layout, PaddingError, ReservedLayout};

const LABEL_STATEMENT: &[u8] = b"dsig-spine/zk/statement";
pub const LABEL_PCS_MODE_UNIFORM: &[u8] = b"dsig-spine/zk/pcs/uniform/v1";
const LABEL_ROOTS: &[u8] = b"dsig-spine/zk/roots";
pub(crate) const LABEL_RUN: &[u8] = b"dsig-spine/zk/coprocessor";
/// The label under which [`ZkSlabProver::commit_uniform`] rekeys the prover's generator.
const LABEL_PROVER_RNG: &[u8] = b"dsig-spine/zk/prover-rng/v1";


/// The [`BinTarget`] enforced by the uniform opening (`ZKU1`) for a [`BinZkProfile`]
/// ([`BinZkProfile::bin_target`]): `Everyday80` and `Common128` take their own tiers (32-byte
/// digests), `Standard128` maps to 128-bit QROM (`Qrom128`, 48-byte digests), and `Qrom148` maps to
/// 148-bit QROM (`Qrom148`, `+20`-bit headroom for `<= 2^20`-node recursive `DagPcd` cones).
#[inline]
pub const fn uniform_target(profile: BinZkProfile) -> BinTarget {
    profile.bin_target()
}

#[cfg(any(test, feature = "test-tamper"))]
thread_local! {
    static FORCE_GP_FAILS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// Test-only hook: force the next `count` calls to the uniform opening (`ZKU1`) opening to return
/// [`ZkSlabError::GeneralPosition`] so callers' header-restart loops can be tested deterministically.
#[cfg(any(test, feature = "test-tamper"))]
#[doc(hidden)]
pub fn set_force_general_position_fails_for_test(count: usize) {
    FORCE_GP_FAILS.set(count);
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkSlabError<E> {
    TableSize,
    ClaimShape,
    /// The opening's commitment is not the one bound before the first challenge.
    Commitment,
    /// The opening's security profile does not match the verifier's required profile.
    ProfileMismatch,
    /// The coprocessor did not have its declared shape, or a check on public values failed; for
    /// the prover also: the witness fails one of the coprocessor's checks, or the replayed
    /// verifier's claims are not the prover's.
    Masks,
    Batch,
    /// The logical table failed padding conformance when tiled under the uniform opening (`ZKU1`).
    Padding(PaddingError),
    /// The [`UniformPlan`] general-position coin check failed; the prover must redraw fresh
    /// uniform words and restart cleanly from the header's commitment root.
    GeneralPosition,
    Pcs(BinPcsError),
    Coprocessor(E),
}

/// Single-opening coset `BinPcs` uniform-rows slab opening (`ZKU1`): 48-byte commitment root,
/// padded claim-batch sum-check proof (with clear final `m~(r)`), and one `BinPcsProof` with a
/// folded bank [`WordClaim`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkUniformOpening<E: ChallengeField = BinExt, P = BinPcsProof<E>> {
    pub profile: BinZkProfile,
    pub commitment: BinCommitment,
    pub batch: ClaimBatchProof<E>,
    pub pcs: P,
}

/// The wire tag of a [`ZkUniformOpening`].
const UNIFORM_WIRE_TAG: &[u8; 4] = b"ZKU1";

impl<E: ChallengeField> ZkUniformOpening<E> {
    #[inline]
    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }

    #[inline]
    pub fn target(&self) -> BinTarget {
        uniform_target(self.profile)
    }

    #[inline]
    pub fn commitment_root(&self) -> &[u8] {
        &self.commitment.root
    }

    pub fn byte_len(&self) -> usize {
        COUNT_BYTES
            + COUNT_BYTES
            + self.pcs.digest_width.bytes()
            + COUNT_BYTES
            + self.batch.byte_len()
            + self.pcs.to_bytes().len()
    }

    /// Canonical bounded little-endian word encoding of a `Uniform` hiding slab opening (`ZKU1`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let pcs_bytes = self.pcs.to_bytes();
        let mut w = Writer::with_capacity(
            COUNT_BYTES + COUNT_BYTES + self.pcs.digest_width.bytes() + COUNT_BYTES + self.batch.byte_len() + pcs_bytes.len(),
        );
        w.tag(UNIFORM_WIRE_TAG);
        w.flag(self.profile.id());
        w.digest_at(self.pcs.digest_width, &self.commitment.root);
        w.count(self.batch.rounds.len());
        self.batch.write_to(&mut w);
        w.part(&pcs_bytes);
        w.finish()
    }

    /// Decode one `Uniform` hiding slab opening (`ZKU1`) over the challenge field `E`, checking
    /// every length prefix against remaining wire bytes before allocating.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(UNIFORM_WIRE_TAG)?;
        let profile = BinZkProfile::from_id(r.flag()?)?;
        let width = uniform_target(profile).digest_width();
        let commitment = BinCommitment { root: r.digest_at(width)? };
        let rounds = r.count()?;
        if !(1..=40).contains(&rounds) {
            return None;
        }
        let batch = ClaimBatchProof::decode_from(&mut r, rounds)?;
        let pcs = BinPcsProof::from_bytes(r.rest(), width)?;
        Some(Self { profile, commitment, batch, pcs })
    }
}

impl ZkUniformOpening {
    /// [`ZkUniformOpening::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

/// Zero-knowledge slab opening (`ZKU1`) over the challenge field `E`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkSlabOpening<E: ChallengeField = BinExt> {
    Uniform(ZkUniformOpening<E>),
}

impl<E: ChallengeField> ZkSlabOpening<E> {
    #[inline]
    pub fn profile(&self) -> BinZkProfile {
        match self {
            Self::Uniform(o) => o.profile(),
        }
    }

    #[inline]
    pub fn commitment_root(&self) -> &[u8] {
        match self {
            Self::Uniform(o) => o.commitment_root(),
        }
    }

    /// Byte length of the claim-batching sum-check proof inside this opening.
    #[inline]
    pub fn batch_byte_len(&self) -> usize {
        match self {
            Self::Uniform(o) => o.batch.byte_len(),
        }
    }

    pub fn byte_len(&self) -> usize {
        match self {
            Self::Uniform(o) => o.byte_len(),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::Uniform(o) => o.to_bytes(),
        }
    }

    /// Decode a hiding slab opening over the challenge field `E`.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        if r.optional_tag(UNIFORM_WIRE_TAG) {
            ZkUniformOpening::decode(bytes).map(Self::Uniform)
        } else {
            None
        }
    }
}

impl ZkSlabOpening {
    /// [`ZkSlabOpening::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }
}

/// Total number of mask slots (field elements) required by all coprocessors (excluding the batch
/// mask).
pub(crate) fn cop_mask_slots(shapes: &[Vec<Vec<usize>>]) -> usize {
    shapes.iter().flatten().flatten().map(|d| d + 1).sum()
}

/// How both sides of a hiding opening choose its plan. Local policy of the protocol on each side,
/// never read from the proof (the plan's descriptor is bound in the transcript, so two sides that
/// choose differently do not agree).
#[derive(Clone, Debug, PartialEq)]
pub enum PlanChoice {
    /// The first row of the destination's hiding table (`pcs_plan::hiding_plans`, Lean
    /// `uniformPlanCandidates dest`) that holds the layout, the smallest size first.
    Table(Destination),
    /// A schedule the application fixes on both sides: its canonical query count and profile are
    /// checked and its pad block rebuilt before anything is placed.
    Pinned(pcs::BinPcsParams),
}

impl PlanChoice {
    /// `Pinned(p)` for an application schedule, otherwise the table at `dest`.
    pub fn pinned_or(params: Option<pcs::BinPcsParams>, dest: Destination) -> Self {
        params.map_or(Self::Table(dest), Self::Pinned)
    }
}

/// Resolve the smallest 128-bit hiding [`UniformPlan`] (`J = 16`) and [`ReservedLayout`] that fit
/// `layout`'s pieces plus `5 * (cop_slots + 2 * bit_vars)` mask-bank words outside the plan's
/// reserved blocks, with the bank's index bits within [`WORD_CLAIM_INDEX_BITS`], as `choice`
/// picks it: the plan [`ZkSlabProver::commit_uniform`] takes under the same `choice`.
pub fn resolve_uniform_plan(
    layout: &Layout,
    cop_slots: usize,
    target: BinTarget,
    choice: &PlanChoice,
) -> Result<(UniformPlan, ReservedLayout), ZkSlabError<core::convert::Infallible>> {
    resolve_uniform_plan_at::<BinExt>(layout, cop_slots, target, choice)
}

/// [`resolve_uniform_plan`] for masks over the challenge field `E`: the bank holds
/// `E::WORDS * (cop_slots + 2 * bit_vars)` words, the plan [`ZkSlabProver::commit_uniform_at`]
/// takes.
pub fn resolve_uniform_plan_at<E: ChallengeField>(
    layout: &Layout,
    cop_slots: usize,
    target: BinTarget,
    choice: &PlanChoice,
) -> Result<(UniformPlan, ReservedLayout), ZkSlabError<core::convert::Infallible>> {
    select_uniform_plan(layout, cop_slots, E::WORDS, target, choice)
}

/// The plan of [`resolve_uniform_plan_at`], each mask slot `slot_words` table words.
fn select_uniform_plan(
    layout: &Layout,
    cop_slots: usize,
    slot_words: usize,
    target: BinTarget,
    choice: &PlanChoice,
) -> Result<(UniformPlan, ReservedLayout), ZkSlabError<core::convert::Infallible>> {
    let min_bits = layout.committed_vars().max(16);
    let place = |plan: UniformPlan| {
        if (1u64 << plan.pad_bits).saturating_sub(plan.params.queries as u64) < slot_words as u64 {
            return None;
        }
        let bv = plan.params.bit_vars;
        let bank_words = cop_slots.checked_add(2 * bv)?.checked_mul(slot_words)?;
        // The pieces start on a fresh row after the bank: a claim batch's pads then meet claim
        // weight only in the rounds of the row variables, where the rows' uniform words meet it
        // too. Pieces in the bank's last row would put pads and claim weight in one block below
        // the row, whose rounds no uniform word reaches (the two-witness view test at 21 vars).
        let reserved = layout.place_with_reserved(bv, &plan.reserved_blocks(), bank_words, 1usize << plan.row_bits()).ok()?;
        (reserved.bank_index_mask().count_ones() <= WORD_CLAIM_INDEX_BITS).then_some((plan, reserved))
    };
    let dest = match choice {
        PlanChoice::Table(dest) => *dest,
        PlanChoice::Pinned(params) => {
            let params = params.clone();
            if params.target != target {
                return Err(ZkSlabError::ProfileMismatch);
            }
            if !(min_bits..=40).contains(&params.bit_vars) {
                return Err(ZkSlabError::TableSize);
            }
            let plan = UniformPlan::from_params(params, dsig_binfield::pcs::uniform::MIN_UNIFORM_ROWS_128)
                .map_err(|_| ZkSlabError::TableSize)?;
            return place(plan).ok_or(ZkSlabError::TableSize);
        }
    };
    // Each size's hiding rows (Lean `Dsig.ConcreteSecurity.HidingRows`, checked there by
    // `hidingRows_check`, `hidingRows_opening`, `hidingRows_layout`), in the table's order: each a
    // first fold of its own, so the reserved rows and pads leave the table's data room. A target
    // the hiding table holds no rows for (Qrom148) takes the transparent plan row of the size; a
    // destination tier takes only its own hiding rows (`for_slab_128` refuses it).
    (min_bits..=40)
        .find_map(|bv| {
            let mut rows = dsig_binfield::pcs_plan::hiding_plans(bv, target, dest).peekable();
            if rows.peek().is_none() {
                return UniformPlan::for_slab_128(bv, target).ok().and_then(place);
            }
            rows.filter_map(|row| pcs::BinPcsParams::from_row(row).ok())
                .filter_map(|params| UniformPlan::from_params(params, dsig_binfield::pcs::uniform::MIN_UNIFORM_ROWS_128).ok())
                .find_map(place)
        })
        .ok_or(ZkSlabError::TableSize)
}

/// Fold every bank linear query (`SparseQuery`) by powers of one transcript challenge `lambda` into
/// a single [`WordClaim`] over table-word indices: bank slot `j`, limb `l < E::WORDS` enters at
/// weight `coeff_j * Y^l`.
/// Combine the hidden verifier's sparse bank equations, rejecting a
/// nonzero residual even when all folded coefficients cancel.
pub fn fold_bank_queries<E: ChallengeField>(
    reserved: &ReservedLayout,
    num_slots: usize,
    queries: &[SparseQuery<E>],
    t: &mut BinTranscript,
) -> Result<Option<WordClaim<E>>, ZkSlabError<core::convert::Infallible>> {
    if queries.is_empty() {
        return Ok(None);
    }
    let lambda: E = t.challenge_field();
    let mut slot_coeffs = vec![E::ZERO; num_slots];
    let mut value = E::ZERO;
    let mut pow = E::ONE;
    for q in queries {
        for &(slot, c) in &q.terms {
            if slot >= num_slots {
                return Err(ZkSlabError::Masks);
            }
            slot_coeffs[slot] ^= pow * c;
        }
        value ^= pow * q.value;
        pow *= lambda;
    }
    let mut terms = Vec::with_capacity(num_slots * E::WORDS);
    for (slot, &coeff) in slot_coeffs.iter().enumerate() {
        if coeff == E::ZERO {
            continue;
        }
        let mut w = coeff;
        for limb in 0..E::WORDS {
            terms.push((reserved.bank_word_index(E::WORDS * slot + limb), w));
            w = w.mul_y();
        }
    }
    if terms.is_empty() {
        return if value == E::ZERO { Ok(None) } else { Err(ZkSlabError::Masks) };
    }
    Ok(Some(WordClaim { terms, value }))
}

/// A uniform element of `E`: its [`ChallengeField::WORDS`] words drawn from `rng`, lowest first.
fn ext<E: ChallengeField>(rng: &mut XofRng) -> E {
    let mut words = [GF2_64(0); 8];
    assert!(E::WORDS <= words.len(), "a field of at most eight words");
    for w in &mut words[..E::WORDS] {
        *w = GF2_64(rng.next_u64());
    }
    E::from_words(&words[..E::WORDS])
}

#[inline(never)]
fn wipe_words_ct(buf: &mut [u64]) {
    par::for_each_chunk_mut(buf, 1 << 16, |_, part| {
        for w in part {
            // SAFETY: `w` is a valid mutable reference.
            unsafe { core::ptr::write_volatile(w, 0) };
        }
    });
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[inline(never)]
fn wipe_exts_ct<E: ChallengeField>(buf: &mut [E]) {
    for e in buf {
        for limb in e.words_mut() {
            // SAFETY: `limb.0` is a valid mutable reference.
            unsafe { core::ptr::write_volatile(&mut limb.0, 0) };
        }
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Canonical prefix-free `u64` word encoding of every coprocessor mask-shape partition in order:
/// `[n_cops, (n_masks_i, (n_degs_{i,j}, deg_{i,j,0..}).. )..]`.
pub(crate) fn encode_shapes_words(shapes: &[Vec<Vec<usize>>]) -> Vec<u64> {
    let mut out = Vec::new();
    out.push(shapes.len() as u64);
    for cop in shapes {
        out.push(cop.len() as u64);
        for degrees in cop {
            out.push(degrees.len() as u64);
            for &d in degrees {
                out.push(d as u64);
            }
        }
    }
    out
}

/// The statement both sides bind for the uniform opening (`ZKU1`): mode tag, opening descriptor words,
/// uniform layout words `(uniform_rows, pad_bits, num_masks)`, full ordered coprocessor `shapes`,
/// logical layout words, application statement, profile, and **last** the 48-byte commitment root,
/// returning the [`BoundStatement`] handed to [`UniformPlan::open_bound`] /
/// [`UniformPlan::verify_bound`]. The words absorbed are [`uniform_statement_words`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn bind_uniform_statement(
    t: &mut BinTranscript,
    plan: &UniformPlan,
    shapes: &[Vec<Vec<usize>>],
    num_masks: usize,
    statement: &[u8],
    layout: &Layout,
    profile: BinZkProfile,
    commitment: &BinCommitment,
) -> BoundStatement {
    BoundStatement::bind_with(
        &plan.params,
        commitment,
        t,
        LABEL_STATEMENT,
        LABEL_ROOTS,
        |t| t.absorb_header(LABEL_STATEMENT, LABEL_PCS_MODE_UNIFORM),
        |t| t.absorb_words(LABEL_STATEMENT, &uniform_inner_words(plan, shapes, num_masks, statement, layout, profile)),
    )
}

/// The words [`bind_uniform_statement`] absorbs, in order: the mode tag as a byte string, the
/// opening's descriptor words, `(uniform_rows, pad_bits, num_masks)`, the coprocessors' `shapes`,
/// the layout's descriptor words, the statement as a byte string, the profile byte, the root's
/// words at the opening's digest width (`BoundStatement::bind_with`'s order). The hiding flat
/// verifier (`crate::flat_lean`) absorbs them as its binding words.
#[allow(clippy::too_many_arguments)]
pub(crate) fn uniform_statement_words(
    plan: &UniformPlan,
    shapes: &[Vec<Vec<usize>>],
    num_masks: usize,
    statement: &[u8],
    layout: &Layout,
    profile: BinZkProfile,
    commitment: &BinCommitment,
) -> Vec<u64> {
    let mut words = Vec::new();
    let mut h = crate::hidden::PublicHeader::recording(&mut words);
    h.absorb_header(LABEL_STATEMENT, LABEL_PCS_MODE_UNIFORM);
    h.absorb_words(LABEL_STATEMENT, &plan.params.descriptor_words());
    h.absorb_words(LABEL_STATEMENT, &uniform_inner_words(plan, shapes, num_masks, statement, layout, profile));
    let root: Vec<u64> = commitment
        .root
        .chunks(8)
        .take(plan.params.digest_width().words())
        .map(|c| u64::from_le_bytes(c.try_into().expect("whole words")))
        .collect();
    h.absorb_words(LABEL_ROOTS, &root);
    words
}

/// The statement's words between the opening's descriptor words and the root
/// ([`uniform_statement_words`]).
fn uniform_inner_words(
    plan: &UniformPlan,
    shapes: &[Vec<Vec<usize>>],
    num_masks: usize,
    statement: &[u8],
    layout: &Layout,
    profile: BinZkProfile,
) -> Vec<u64> {
    let mut words = Vec::new();
    let mut h = crate::hidden::PublicHeader::recording(&mut words);
    h.absorb_words(LABEL_STATEMENT, &[plan.uniform_rows as u64, plan.pad_bits as u64, num_masks as u64]);
    h.absorb_words(LABEL_STATEMENT, &encode_shapes_words(shapes));
    h.absorb_words(LABEL_STATEMENT, &layout.descriptor_words());
    h.absorb_header(LABEL_STATEMENT, statement);
    h.absorb_small(LABEL_STATEMENT, &[profile.id()]);
    words
}

/// The opening's word claim of the one bank query `q` the compiled bank fold states
/// (`Dsig.Verifier.SealC.fold`, [`crate::seal_lean::fold`]): bank slot `j`, limb `l` at table word
/// `reserved.bank_word_index(W j + l)` with weight `coeff_j · Y^l`, slots ascending, `W` the
/// field's [`ChallengeField::WORDS`] (five at `GF(2^320)`, three at `GF(2^192)`).
pub(crate) fn bank_word_claim<E: ChallengeField>(reserved: &ReservedLayout, q: SparseQuery<E>) -> WordClaim<E> {
    let mut terms = Vec::with_capacity(q.terms.len() * E::WORDS);
    for (slot, coeff) in q.terms {
        let mut w = coeff;
        for limb in 0..E::WORDS {
            terms.push((reserved.bank_word_index(E::WORDS * slot + limb), w));
            w = w.mul_y();
        }
    }
    WordClaim { terms, value: q.value }
}

// Selected by the enclosing protocol on both sides, never by proof bytes.
#[derive(Clone, Copy)]
enum UniformBackend {
    Coset,
    Direct,
    #[cfg(feature = "row-lab")]
    RowLab,
}

impl UniformBackend {
    /// The plan and the reserved layout, each mask slot `slot_words` table words.
    fn prepare(
        self,
        layout: &Layout,
        cop_slots: usize,
        slot_words: usize,
        profile: BinZkProfile,
        choice: &PlanChoice,
        _t: &mut BinTranscript,
    ) -> Result<(UniformPlan, ReservedLayout), ZkSlabError<core::convert::Infallible>> {
        #[cfg(feature = "row-lab")]
        if let Self::RowLab = self {
            // Require an explicit Quarter schedule. select_uniform_plan also
            // checks the whole canonical descriptor and coset via UniformPlan.
            if !matches!(choice, PlanChoice::Pinned(p) if pcs::row_lab::is_quarter(p)) {
                return Err(ZkSlabError::TableSize);
            }
        }
        let (plan, reserved) = select_uniform_plan(layout, cop_slots, slot_words, uniform_target(profile), choice)?;
        #[cfg(feature = "row-lab")]
        if let Self::RowLab = self {
            if plan.uniform_rows != 16 || plan.pad_bits != 6 {
                return Err(ZkSlabError::TableSize);
            }
            // The transcript ignores labels. Absorb the backend as header
            // bytes before the shared descriptor, statement and root.
            let domain = match profile {
                BinZkProfile::Standard128 => b"dsig-spine/zk/pcs/quarter-row-lab/novel-456/q56",
                BinZkProfile::Everyday80 => b"dsig-spine/zk/pcs/quarter-row-lab/novel-456/q42",
                BinZkProfile::Qrom148 | BinZkProfile::Common128 => return Err(ZkSlabError::ProfileMismatch),
            };
            _t.absorb_header(LABEL_STATEMENT, domain);
        }
        if matches!(self, Self::Direct) {
            let prefix = direct::prefix(&plan, &reserved)?;
            _t.absorb_header(LABEL_STATEMENT, b"dsig-spine/zk/pcs/direct/v2");
            _t.absorb_words(LABEL_STATEMENT, &prefix.descriptor_words());
        }
        Ok((plan, reserved))
    }

    /// The committed table: the logical table's pieces, the bank and the uniform words drawn from
    /// `coins`.
    #[cfg(any(test, feature = "vulkan", feature = "row-lab"))]
    fn table<E: ChallengeField>(
        self,
        plan: &UniformPlan,
        reserved: &ReservedLayout,
        data: &[u64],
        bank: &[E],
        coins: &mut XofRng,
    ) -> Result<Vec<u64>, PaddingError> {
        let mut table = par::fill_vec(reserved.committed_words(), 0u64, 1 << 16, |_, _| {});
        reserved.fill_committed_table(data, bank, &mut table)?;
        for (start, len) in plan.reserved_blocks() {
            coins.fill_words(&mut table[start..start + len]);
        }
        #[cfg(feature = "row-lab")]
        if let Self::RowLab = self {
            pcs::row_lab::shorten(&mut table);
        }
        Ok(table)
    }

    /// Commit the table [`Self::table`] makes. A state whose code is not kept gives its table back
    /// until the opening; there `refill`, if the caller has one, makes the logical table again after the
    /// commitment, which does without it.
    fn commit<E: ChallengeField>(
        self,
        plan: &UniformPlan,
        reserved: &ReservedLayout,
        data: &mut SecretWords,
        refill: Option<&dyn Fn() -> Vec<u64>>,
        bank: &[E],
        coins: &mut XofRng,
    ) -> Result<(CommittedPcs, Option<Vec<u64>>), ZkSlabError<core::convert::Infallible>> {
        match self {
            Self::Direct => direct::commit(plan, reserved, data, bank, coins),
            Self::Coset => {
                reserved.check_padding(data).map_err(ZkSlabError::Padding)?;
                let words = code_order(plan, reserved, data, bank, coins);
                let refill = refill.filter(|_| !pcs::keeps_code(&plan.params));
                if refill.is_some() {
                    data.clear();
                }
                let mut state = pcs::commit_owned(&plan.params, words).1;
                state.set_aside();
                if let Some(refill) = refill {
                    data.0 = refill();
                    assert_eq!(data.len(), reserved.logical().words(), "the logical table again");
                }
                Ok((CommittedPcs::Coset(state), None))
            }
            #[cfg(feature = "row-lab")]
            Self::RowLab => {
                let table = SecretWords(self.table(plan, reserved, data, bank, coins).map_err(ZkSlabError::Padding)?);
                Ok((CommittedPcs::RowLab(pcs::row_lab::RowState::commit(&table)), None))
            }
        }
    }
}

#[cfg(test)]
impl UniformBackend {
    /// Commit a table given in its own order, any words in it.
    fn commit_table(self, plan: &UniformPlan, table: &[u64]) -> CommittedPcs {
        match self {
            Self::Direct => unreachable!("direct commitments retain the table"),
            Self::Coset => {
                let code_order = arena::map(table.len(), 1 << 14, |c| GF2_64(table[plan.table_index(c)]));
                CommittedPcs::Coset(pcs::commit_owned(&plan.params, code_order).1)
            }
            #[cfg(feature = "row-lab")]
            Self::RowLab => CommittedPcs::RowLab(pcs::row_lab::RowState::commit(table)),
        }
    }
}

/// The committed table in the order the code reads it ([`UniformPlan::code_index`]: a word's row in
/// its low bits), eight rows at a time, so that the table in its own order is never held beside it.
fn code_order<E: ChallengeField>(plan: &UniformPlan, reserved: &ReservedLayout, data: &[u64], bank: &[E], coins: &mut XofRng) -> arena::Buf<GF2_64> {
    const ROWS: usize = 8;
    let (rows, row_words) = (plan.rows(), 1usize << plan.row_bits());
    assert!(rows.is_multiple_of(ROWS), "a hiding plan has 32 rows at least");
    // SAFETY: the groups of rows below are every row, and each writes its words of every column.
    let mut out: arena::Buf<GF2_64> = unsafe { arena::uninit(rows * row_words) };
    let columns = tile::Out::new(&mut out);
    let mut group = SecretWords(vec![0u64; ROWS * row_words]);
    for first in (0..rows).step_by(ROWS) {
        let start = first * row_words;
        group.0.fill(0);
        reserved.fill_committed_range(data, bank, start, &mut group.0);
        for (at, len) in plan.reserved_blocks() {
            // The blocks come in the table's order, and so do the generator's words.
            let (from, to) = (at.max(start), (at + len).min(start + group.0.len()));
            if from < to {
                coins.fill_words(&mut group.0[from - start..to - start]);
            }
        }
        let group = &group.0;
        par::fold_range(row_words.div_ceil(1 << 12), 1, || (), |(), run| {
            for y in run << 12..((run + 1) << 12).min(row_words) {
                // SAFETY: column `y` belongs to this run and these rows of it to this group.
                let words = unsafe { columns.range(y * rows + first, ROWS) };
                for (u, w) in words.iter_mut().enumerate() {
                    *w = GF2_64(group[u * row_words + y]);
                }
            }
        }, |(), ()| ());
    }
    dsig_field::traffic::stream(8 * rows * row_words, 8 * rows * row_words);
    out
}

/// Put a committed table into the order the code reads it, in place: the transpose of the
/// `rows x row_words` matrix, first as a matrix of runs of `2^12` columns, along the cycles of that
/// permutation, then each `rows x 2^12` tile by itself.
fn into_code_order(plan: &UniformPlan, table: &mut [GF2_64]) {
    let (rows, row_words) = (plan.rows(), 1usize << plan.row_bits());
    assert_eq!(table.len(), rows * row_words, "a committed table");
    let run = row_words.min(1 << 12);
    let tiles = row_words / run;
    // The run at `u * tiles + j` (row `u`, tile `j`) goes to `j * rows + u`.
    let to = |at: usize| (at % tiles) * rows + at / tiles;
    let mut seen = vec![false; rows * tiles];
    let mut heads = Vec::new();
    for at in 0..seen.len() {
        if !seen[at] {
            if to(at) != at {
                heads.push(at);
            }
            let mut next = at;
            while !seen[next] {
                seen[next] = true;
                next = to(next);
            }
        }
    }
    let out = tile::Out::new(table);
    par::fold_range(heads.len(), 1, || [vec![GF2_64::ZERO; run], vec![GF2_64::ZERO; run]], |mut held, h| {
        let head = heads[h];
        // SAFETY: the runs of one cycle, and no two cycles share a run.
        held[0].copy_from_slice(unsafe { out.range(head * run, run) });
        let mut at = to(head);
        loop {
            // SAFETY: as above.
            let place = unsafe { out.range(at * run, run) };
            held[1].copy_from_slice(place);
            place.copy_from_slice(&held[0]);
            held.swap(0, 1);
            if at == head {
                return held;
            }
            at = to(at);
        }
    }, |a, _| a);
    par::for_each_aligned_chunk_mut(table, rows * run, 1, |_, part| {
        let mut held = vec![GF2_64::ZERO; rows * run];
        for tile in part.chunks_exact_mut(rows * run) {
            held.copy_from_slice(tile);
            for (y, column) in tile.chunks_exact_mut(rows).enumerate() {
                for (u, w) in column.iter_mut().enumerate() {
                    *w = held[u * run + y];
                }
            }
        }
    });
    dsig_field::traffic::stream(2 * 8 * table.len(), 2 * 8 * table.len());
}

enum CommittedPcs {
    Coset(BinProverState),
    Direct(Box<pcs::prefix::PrefixProverState>, XofRng),
    #[cfg(feature = "row-lab")]
    RowLab(pcs::row_lab::RowState),
}

impl CommittedPcs {
    fn commitment(&self) -> &BinCommitment {
        match self {
            Self::Coset(state) => state.commitment(),
            Self::Direct(state, _) => state.commitment(),
            #[cfg(feature = "row-lab")]
            Self::RowLab(state) => state.commitment(),
        }
    }
}

struct UniformProverState {
    plan: UniformPlan,
    reserved: ReservedLayout,
    bound: BoundStatement,
    #[cfg(any(test, feature = "row-lab"))]
    backend: UniformBackend,
    /// Committed table in table-index order (data pieces + mask bank + uniform words), read by
    /// the hiding claim batch: held only while a device copy is registered at its address, else
    /// made again from the logical table, the bank and `coins`.
    committed_table: Option<Vec<u64>>,
    /// The generator as it stood before the committed table's uniform words.
    coins: XofRng,
    pcs_state: CommittedPcs,
}

impl Drop for UniformProverState {
    fn drop(&mut self) {
        if let Some(table) = &mut self.committed_table {
            wipe_words_ct(table);
        }
    }
}

/// A witness table, zeroed when it is dropped.
struct SecretWords(Vec<u64>);

impl SecretWords {
    fn copied(words: &[u64]) -> Self {
        Self(par::fill_vec(words.len(), 0u64, 1 << 16, |off, part| part.copy_from_slice(&words[off..off + part.len()])))
    }

    /// Zero the words and give their buffer back.
    fn clear(&mut self) {
        wipe_words_ct(&mut self.0);
        self.0 = Vec::new();
    }
}

impl core::ops::Deref for SecretWords {
    type Target = [u64];

    fn deref(&self) -> &[u64] {
        &self.0
    }
}

impl Drop for SecretWords {
    fn drop(&mut self) {
        wipe_words_ct(&mut self.0);
    }
}

/// Fill the logical table once on the live stream, then hand its allocation to the
/// first commitment. Large commitments and general-position retries can request
/// the same words again. Only the fill replays its coins, so the live stream still
/// draws fresh masks for every attempt. `fill` must be deterministic.
pub(crate) fn replay_table<Err: core::fmt::Debug, F: Fn(&mut XofRng) -> Result<Vec<u64>, Err>>(
    rng: &mut XofRng,
    fill: F,
) -> Result<impl Fn() -> Vec<u64> + use<Err, F>, Err> {
    let before = rng.again();
    let first = core::cell::Cell::new(Some(fill(rng)?));
    Ok(move || first.take().unwrap_or_else(|| fill(&mut before.again()).expect("the same table was filled once")))
}

/// The hiding slab prover over the challenge field `E`: the masks, the claims, the claim batch and
/// the opening are `E`'s.
pub struct ZkSlabProver<E: ChallengeField = BinExt> {
    profile: BinZkProfile,
    layout: Layout,
    data_words: SecretWords,
    uniform: Box<UniformProverState>,
    bank: MaskBank<E>,
    masks: Vec<Vec<(Char2Mask<E>, MaskLayout)>>,
    batch_mask: (Char2Mask<E>, MaskLayout),
    next: usize,
    claims: Vec<(Vec<E>, Hid<E>)>,
    sparse: Vec<SparseQuery<E>>,
    /// The committed and the logical table's device copies inside a GPU scope, freed with the prover.
    #[cfg(feature = "vulkan")]
    _resident: [Option<crate::gpu::ResidentGuard>; 2],
    #[cfg(feature = "vulkan")]
    _gpu_reservation: Option<crate::gpu::ProofReservation>,
}

impl<E: ChallengeField> Drop for ZkSlabProver<E> {
    fn drop(&mut self) {
        wipe_exts_ct(&mut self.bank.values);
        for cop in &mut self.masks {
            for (mask, _) in cop {
                for poly in &mut mask.polys {
                    wipe_exts_ct(poly);
                }
            }
        }
        for poly in &mut self.batch_mask.0.polys {
            wipe_exts_ct(poly);
        }
    }
}

impl ZkSlabProver {
    /// Commit under `profile` and the single-opening coset `BinPcs` uniform-rows backend (`ZKU1`),
    /// the plan chosen by `choice` (a destination's table or an application-pinned schedule); the
    /// verifier takes the same `choice`. The masks are `GF(2^320)`'s
    /// ([`ZkSlabProver::commit_uniform_at`] for another field).
    #[allow(clippy::too_many_arguments)]
    pub fn commit_uniform(
        layout: Layout,
        data: &[u64],
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::commit_with_backend(layout, SecretWords::copied(data), None, shapes, statement, profile, choice, rng, t, UniformBackend::Coset)
    }

    /// [`Self::commit_uniform`] of a table given over without a copy; the opening frees it. For a large
    /// table the commitment does without it too, and `refill` makes the same table again for the
    /// coprocessors: its time for the memory of a table. A caller that proves again after
    /// [`ZkSlabError::GeneralPosition`] makes its table again.
    #[allow(clippy::too_many_arguments)]
    pub fn commit_uniform_owned(
        layout: Layout,
        data: Vec<u64>,
        refill: &dyn Fn() -> Vec<u64>,
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::commit_uniform_owned_at(layout, data, refill, shapes, statement, profile, choice, rng, t)
    }

    /// Experimental Quarter row commitment. Requires the pinned schedule and
    /// `open_uniform_encoded(FiberWire::Reduced, ...)`. For research only.
    #[cfg(feature = "row-lab")]
    pub fn commit_row_lab(
        layout: Layout,
        data: &[u64],
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::commit_with_backend(layout, SecretWords::copied(data), None, shapes, statement, profile, choice, rng, t, UniformBackend::RowLab)
    }
}

impl<E: MulField> ZkSlabProver<E> {
    /// The 48-byte Merkle commitment root bound before the first challenge.
    #[inline]
    pub fn commitment_root(&self) -> Vec<u8> {
        self.uniform.pcs_state.commitment().root.to_vec()
    }

    /// [`ZkSlabProver::commit_uniform`] with masks over the challenge field `E` (each mask slot
    /// `E::WORDS` table words); the verifier is [`ZkSlabVerifier`] at `E`.
    #[allow(clippy::too_many_arguments)]
    pub fn commit_uniform_at(
        layout: Layout,
        data: &[u64],
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::commit_with_backend(layout, SecretWords::copied(data), None, shapes, statement, profile, choice, rng, t, UniformBackend::Coset)
    }

    /// [`ZkSlabProver::commit_uniform_owned`] with masks over the challenge field `E`.
    #[allow(clippy::too_many_arguments)]
    pub fn commit_uniform_owned_at(
        layout: Layout,
        data: Vec<u64>,
        refill: &dyn Fn() -> Vec<u64>,
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::commit_with_backend(layout, SecretWords(data), Some(refill), shapes, statement, profile, choice, rng, t, UniformBackend::Coset)
    }

    fn commit_with_backend(
        layout: Layout,
        mut data: SecretWords,
        refill: Option<&dyn Fn() -> Vec<u64>>,
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        rng: &mut XofRng,
        t: &mut BinTranscript,
        backend: UniformBackend,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        if data.len() != layout.words() {
            return Err(ZkSlabError::TableSize);
        }
        // Rekey the prover's generator on the caller's stream AND on what is proved (including the
        // full ordered `shapes` partition) so a seed reused with another witness or coprocessor
        // shape partition gives unrelated one-time pads and uniform words.
        let mut laps = crate::slab::PhaseTimer::start();
        let shape_words = encode_shapes_words(shapes);
        let shape_bytes: Vec<u8> = shape_words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let rng_label: &[u8] = match backend {
            UniformBackend::Coset => LABEL_PROVER_RNG,
            UniformBackend::Direct => b"dsig-spine/zk/prover-rng/direct/v2",
            #[cfg(feature = "row-lab")]
            UniformBackend::RowLab => b"dsig-spine/zk/prover-rng/quarter-row-lab/v1",
        };
        rng.rebind(
            rng_label,
            &[statement, &layout.descriptor(), &[profile.id(), 2u8], &shape_bytes],
            &[&data],
        );
        laps.lap("zk commit: rebind generator");
        let bit_vars = layout.bit_vars();
        let cop_slots = cop_mask_slots(shapes);
        let (plan, reserved) = backend.prepare(&layout, cop_slots, E::WORDS, profile, choice, t)?;
        let batch_slots = 2 * plan.params.bit_vars;

        laps.lap("zk commit: plan");
        let mut bank = MaskBank::<E>::new();
        let masks: Vec<Vec<(Char2Mask<E>, MaskLayout)>> = shapes
            .iter()
            .map(|cop| {
                cop.iter()
                    .map(|degrees| {
                        let m = Char2Mask::random(degrees, || ext(rng));
                        let l = bank.push_mask(&m);
                        (m, l)
                    })
                    .collect()
            })
            .collect();
        let bm = Char2Mask::random(&[batch_slots - 1], || ext(rng));
        let bl = bank.push_mask(&bm);
        debug_assert_eq!(bank.values.len(), cop_slots + batch_slots);

        laps.lap("zk commit: mask bank");
        let start = crate::slab::Span::now();
        // The committed table's uniform words are the generator's next, here and at the opening.
        let coins = rng.again();
        #[cfg(feature = "vulkan")]
        let gpu_reservation = crate::gpu::reserve_proof("zk slab proof");
        laps.lap("zk commit: device reservation");
        // Inside a GPU scope the table goes to the device once, as it is: put in code order and
        // committed there, and read there by the claim batch.
        #[cfg(feature = "vulkan")]
        let (on_device, resident) = match backend {
            UniformBackend::Coset if crate::gpu::table_goes_to_device(reserved.committed_words()) => {
                let table = backend.table(&plan, &reserved, &data, &bank.values, rng).map_err(ZkSlabError::Padding)?;
                let guard = crate::gpu::maybe_resident_table(&table, &[]).expect("a scope takes a table of this size");
                let state = crate::gpu::commit_resident(&guard, &plan.params, crate::gpu::TableOrder::Rows).1;
                (Some((CommittedPcs::Coset(state), Some(table))), Some(guard))
            }
            _ => (None, None),
        };
        #[cfg(not(feature = "vulkan"))]
        let on_device = None;
        let (pcs_state, committed_table) = match on_device {
            Some(committed) => committed,
            None => backend.commit(&plan, &reserved, &mut data, refill, &bank.values, rng)?,
        };
        laps.lap("zk commit: code order, encode, Merkle");
        if crate::slab::trace_enabled() {
            crate::slab::trace(
                "zk uniform commit",
                start,
                format_args!(
                    "logical 2^{} -> committed 2^{} bits, {} pieces, {} mask slots",
                    bit_vars,
                    plan.params.bit_vars,
                    reserved.pieces(),
                    bank.values.len()
                ),
            );
        }
        let bound = bind_uniform_statement(t, &plan, shapes, bank.values.len(), statement, &layout, profile, pcs_state.commitment());
        // The coprocessors read their segments of the logical table on the device too.
        #[cfg(feature = "vulkan")]
        let resident = [resident, crate::gpu::maybe_resident_table(&data, &[])];
        laps.lap("zk commit: logical table");
        Ok(Self {
            profile,
            layout,
            data_words: data,
            uniform: Box::new(UniformProverState {
                plan,
                reserved,
                bound,
                #[cfg(any(test, feature = "row-lab"))]
                backend,
                committed_table,
                coins,
                pcs_state,
            }),
            bank,
            masks,
            batch_mask: (bm, bl),
            next: 0,
            claims: Vec::new(),
            sparse: Vec::new(),
            #[cfg(feature = "vulkan")]
            _resident: resident,
            #[cfg(feature = "vulkan")]
            _gpu_reservation: gpu_reservation,
        })
    }

    /// Run the next coprocessor in the hiding mode of [`crate::hidden`]: its transparent prover
    /// with every field element it sends padded by a slot of the mask bank (the shape it was
    /// committed with is [`crate::hidden::HiddenShape::mask_shape`]), then its verifier replayed
    /// on the padded proof to collect the linear queries and send the products' messages.
    pub fn run_hidden<C: Coprocessor<E>>(
        &mut self,
        c: &C,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<HiddenProof<C::Proof, E>, ZkSlabError<C::Error>> {
        let shape = c.hidden_shape(&self.layout);
        let masks = self.masks.get(self.next).ok_or(ZkSlabError::Masks)?;
        let [(mask, at)] = masks.as_slice() else { return Err(ZkSlabError::Masks) };
        if mask.polys.len() != 1 || mask.polys[0].len() != shape.slots().max(1) {
            return Err(ZkSlabError::Masks);
        }
        let (pads, base) = (mask.polys[0].as_slice(), at.offsets[0]);
        t.absorb_word(LABEL_RUN, self.next as u64);
        let start = crate::slab::Span::now();
        let bits = crate::slab::Bits { layout: &self.layout, words: &self.data_words };
        let (proof, hidden, queries) = run_coprocessor_prover(c, &bits, base, pads, rng, t)?;
        let expected_vars = self.layout.bit_vars();
        if hidden.iter().any(|(z, _)| z.len() != expected_vars) {
            return Err(ZkSlabError::ClaimShape);
        }
        if crate::slab::trace_enabled() {
            crate::slab::trace(
                core::any::type_name::<C>(),
                start,
                format_args!("+{} hidden claims, {} slots, {} queries", hidden.len(), shape.slots(), queries.len()),
            );
        }
        self.sparse.extend(queries);
        self.claims.extend(hidden);
        self.next += 1;
        Ok(proof)
    }

    /// Batch every hidden claim through the padded claim batch, fold every bank query into one
    /// [`WordClaim`], and open the single coset `BinPcs` commitment under [`UniformPlan`].
    pub fn open_uniform(self, t: &mut BinTranscript) -> Result<ZkUniformOpening<E>, ZkSlabError<core::convert::Infallible>> {
        self.open_uniform_encoded(pcs::FiberWire::Full, t)
    }

    fn reduce_claims(
        &mut self, table: &[u64], start: crate::slab::Span, t: &mut BinTranscript,
    ) -> Result<(ClaimBatchProof<E>, Vec<E>, Option<WordClaim<E>>), ZkSlabError<core::convert::Infallible>> {
        let n_claims = self.claims.len();
        let batch_base = self.batch_mask.1.offsets[0];
        let batch_pads = self.batch_mask.0.polys[0].as_slice();
        let (batch, point, batch_q) = prove_claim_batch_hidden(
            &self.uniform.reserved,
            table,
            &self.claims,
            batch_base,
            batch_pads,
            t,
        )
        .map_err(|_| ZkSlabError::Batch)?;
        if let Some(q) = batch_q {
            self.sparse.push(q);
        }
        let word_claim = fold_bank_queries(&self.uniform.reserved, self.bank.values.len(), &self.sparse, t)?;
        if crate::slab::trace_enabled() {
            crate::slab::trace(
                "zk uniform batch",
                start,
                format_args!(
                    "{n_claims} claims, {} queries -> {} word terms",
                    self.sparse.len(),
                    word_claim.as_ref().map_or(0, |w| w.terms.len())
                ),
            );
        }
        Ok((batch, point, word_claim))
    }

    /// Apply the enclosing protocol's wire codec after generating the same opening.
    pub fn open_uniform_encoded(
        mut self,
        wire: pcs::FiberWire,
        t: &mut BinTranscript,
    ) -> Result<ZkUniformOpening<E>, ZkSlabError<core::convert::Infallible>> {
        if self.next != self.masks.len() || self.claims.is_empty() {
            return Err(ZkSlabError::Masks);
        }
        let start = crate::slab::Span::now();
        // The committed table holds every word of the logical one, which nothing reads after it is made.
        #[cfg(feature = "vulkan")]
        {
            self._resident[1] = None;
        }
        let u = &mut self.uniform;
        let held = match u.committed_table.take() {
            Some(table) => Some(SecretWords(table)),
            #[cfg(feature = "row-lab")]
            None if matches!(u.backend, UniformBackend::RowLab) => {
                let table = u.backend.table(&u.plan, &u.reserved, &self.data_words, &self.bank.values, &mut u.coins.again());
                Some(SecretWords(table.map_err(ZkSlabError::Padding)?))
            }
            None => None,
        };
        let mut made = match held {
            Some(_) => arena::Buf::empty(),
            None => {
                // SAFETY: zero is a word.
                let mut table: arena::Buf<GF2_64> = unsafe { arena::zeroed_in_place_of(u.reserved.committed_words(), 8 * self.data_words.len()) };
                let words = as_words_mut(&mut table);
                u.reserved.move_into_committed_table(&mut self.data_words.0, &self.bank.values, words).map_err(ZkSlabError::Padding)?;
                let mut coins = u.coins.again();
                for (start, len) in u.plan.reserved_blocks() {
                    coins.fill_words(&mut words[start..start + len]);
                }
                // Its segments are zeroed; the words past them were zero.
                self.data_words.0 = Vec::new();
                table
            }
        };
        self.data_words.clear();
        let table: &[u64] = held.as_deref().unwrap_or(as_words(&made));
        let (batch, point, word_claim) = self.reduce_claims(table, start, t)?;
        let start = crate::slab::Span::now();
        let eval_claim = [(point, batch.value)];
        // The probe reads `GF(2^320)` claims.
        #[cfg(feature = "bilinear-probe")]
        if let Some(bank) = &word_claim
            && crate::hidden::is_320::<E>()
        {
            let eval: (Vec<BinExt>, BinExt) = crate::hidden::from_320(eval_claim[0].clone());
            let bank: WordClaim = crate::hidden::from_320(bank.clone());
            bilinear_probe::check(&self.uniform, table, &eval, &bank);
        }
        #[cfg(any(test, feature = "test-tamper"))]
        if FORCE_GP_FAILS.get() > 0 {
            FORCE_GP_FAILS.set(FORCE_GP_FAILS.get() - 1);
            return Err(ZkSlabError::GeneralPosition);
        }
        let u = &mut *self.uniform;
        let pcs = match &mut u.pcs_state {
            CommittedPcs::Direct(..) => return Err(ZkSlabError::Pcs(BinPcsError::Shape)),
            CommittedPcs::Coset(state) => {
                // The opening reads the state's coefficients.
                if state.is_aside() {
                    into_code_order(&u.plan, &mut made);
                    state.restore(core::mem::take(&mut made));
                }
                wipe_words_ct(as_words_mut(&mut made));
                drop((held, made));
                u.plan.open_hidden_batch_encoded(&u.bound, state, &eval_claim[0], word_claim.as_ref(), wire, t).map_err(|e| match e {
                    UniformError::GeneralPosition => ZkSlabError::GeneralPosition,
                    UniformError::InfeasibleShape => ZkSlabError::Pcs(BinPcsError::Size),
                    UniformError::Pcs(p) => ZkSlabError::Pcs(p),
                })?
            }
            // The Quarter row commitment's opening is `GF(2^320)`'s.
            #[cfg(feature = "row-lab")]
            CommittedPcs::RowLab(state) => {
                if wire != pcs::FiberWire::Reduced || !crate::hidden::is_320::<E>() {
                    return Err(ZkSlabError::Pcs(BinPcsError::Shape));
                }
                let bank: WordClaim = crate::hidden::from_320(word_claim.clone().ok_or(ZkSlabError::Masks)?);
                let eval: (Vec<BinExt>, BinExt) = crate::hidden::from_320(eval_claim[0].clone());
                crate::hidden::from_320(state.open(&u.bound, table, &eval, &bank, t).map_err(ZkSlabError::Pcs)?)
            }
        };
        if crate::slab::trace_enabled() {
            crate::slab::trace("zk uniform open", start, format_args!("2^{} bits", self.uniform.plan.params.bit_vars));
        }
        Ok(ZkUniformOpening {
            profile: self.profile,
            commitment: self.uniform.pcs_state.commitment().clone(),
            batch,
            pcs,
        })
    }

    /// Batch every claim and open as a [`ZkSlabOpening`] ([`ZkSlabOpening::Uniform`]).
    pub fn open_slab(self, t: &mut BinTranscript) -> Result<ZkSlabOpening<E>, ZkSlabError<core::convert::Infallible>> {
        self.open_uniform(t).map(ZkSlabOpening::Uniform)
    }
}

struct UniformVerifierState {
    backend: UniformBackend,
    plan: UniformPlan,
    reserved: ReservedLayout,
    bound: BoundStatement,
}

/// The hiding slab verifier over the challenge field `E` (the prover's, [`ZkSlabProver`]).
pub struct ZkSlabVerifier<E: ChallengeField = BinExt> {
    profile: BinZkProfile,
    layout: Layout,
    commitment: BinCommitment,
    uniform: Box<UniformVerifierState>,
    shapes: Vec<Vec<Vec<usize>>>,
    num_masks: usize,
    bank_layouts: Vec<Vec<MaskLayout>>,
    batch_layout: MaskLayout,
    next: usize,
    claims: Vec<(Vec<E>, Hid<E>)>,
    sparse: Vec<SparseQuery<E>>,
}

impl<E: MulField> ZkSlabVerifier<E> {
    /// Create a verifier enforcing `profile` under the single-opening coset `BinPcs` uniform-rows
    /// backend (`ZKU1`), the plan chosen by `choice` (the prover's), independently of the opening.
    pub fn new_uniform(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkUniformOpening<E>,
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::new_with_backend(layout, shapes, opening, statement, profile, choice, t, UniformBackend::Coset)
    }

    /// Research verifier for the experimental Quarter row commitment.
    /// Requires `finish_uniform_encoded(..., FiberWire::Reduced, ...)`.
    #[cfg(feature = "row-lab")]
    pub fn new_row_lab(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkUniformOpening<E>,
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::new_with_backend(layout, shapes, opening, statement, profile, choice, t, UniformBackend::RowLab)
    }

    fn new_with_backend<P>(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkUniformOpening<E, P>,
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        t: &mut BinTranscript,
        backend: UniformBackend,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        if opening.profile != profile {
            return Err(ZkSlabError::ProfileMismatch);
        }
        let mut slot = 0usize;
        let bank_layouts: Vec<Vec<MaskLayout>> = shapes
            .iter()
            .map(|cop| {
                cop.iter()
                    .map(|degrees| {
                        let (l, nx) = MaskLayout::at(slot, degrees);
                        slot = nx;
                        l
                    })
                    .collect()
            })
            .collect();
        let (plan, reserved) = backend.prepare(&layout, slot, E::WORDS, profile, choice, t)?;
        let batch_slots = 2 * plan.params.bit_vars;
        let (batch_layout, num_masks) = MaskLayout::at(slot, &[batch_slots - 1]);
        let bound = bind_uniform_statement(t, &plan, shapes, num_masks, statement, &layout, profile, &opening.commitment);
        Ok(Self {
            profile,
            layout,
            commitment: opening.commitment.clone(),
            uniform: Box::new(UniformVerifierState { backend, plan, reserved, bound }),
            shapes: shapes.to_vec(),
            num_masks,
            bank_layouts,
            batch_layout,
            next: 0,
            claims: Vec::new(),
            sparse: Vec::new(),
        })
    }

    /// Create a verifier enforcing `profile` against a [`ZkSlabOpening`], the plan chosen by
    /// `choice`.
    pub fn new_for_opening(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkSlabOpening<E>,
        statement: &[u8],
        profile: BinZkProfile,
        choice: &PlanChoice,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        let ZkSlabOpening::Uniform(o) = opening;
        Self::new_uniform(layout, shapes, o, statement, profile, choice, t)
    }

    /// Verify the next coprocessor's hiding run ([`ZkSlabProver::run_hidden`]): its verifier on
    /// hidden values. Its checks are linear queries on the mask bank; none of them is established
    /// before `finish*` returns `Ok`.
    pub fn run_hidden<C: Coprocessor<E>>(
        &mut self,
        c: &C,
        proof: &HiddenProof<C::Proof, E>,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabError<C::Error>> {
        let shape = c.hidden_shape(&self.layout);
        let layouts = self.bank_layouts.get(self.next).ok_or(ZkSlabError::Masks)?;
        if self.shapes[self.next] != shape.mask_shape() {
            return Err(ZkSlabError::Masks);
        }
        let base = layouts[0].offsets[0];
        t.absorb_word(LABEL_RUN, self.next as u64);
        let (hidden, queries) = run_coprocessor_verifier(c, &self.layout, proof, base, t)?;
        let expected_vars = self.layout.bit_vars();
        if hidden.iter().any(|(z, _)| z.len() != expected_vars) {
            return Err(ZkSlabError::ClaimShape);
        }
        self.sparse.extend(queries);
        self.claims.extend(hidden);
        self.next += 1;
        Ok(())
    }

    /// Check the padded claim batch, folded bank [`WordClaim`], and single coset `BinPcs`
    /// [`UniformPlan`] opening. Nothing a coprocessor accepted is established before this returns `Ok`.
    pub fn finish_uniform(
        self,
        opening: &ZkUniformOpening<E>,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabError<core::convert::Infallible>> {
        self.finish_uniform_encoded(opening, pcs::FiberWire::Full, t)
    }

    /// The enclosing verifier pins the codec independently of the proof.
    pub fn finish_uniform_encoded(
        self,
        opening: &ZkUniformOpening<E>,
        wire: pcs::FiberWire,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabError<core::convert::Infallible>> {
        self.finish_with_rows(opening, wire, t, #[cfg(feature = "row-lab")] |_| {})
    }

    fn check_claims<P>(
        &mut self, opening: &ZkUniformOpening<E, P>, t: &mut BinTranscript,
    ) -> Result<((Vec<E>, E), Option<WordClaim<E>>), ZkSlabError<core::convert::Infallible>> {
        if opening.profile != self.profile {
            return Err(ZkSlabError::ProfileMismatch);
        }
        if opening.commitment != self.commitment {
            return Err(ZkSlabError::Commitment);
        }
        if self.next != self.shapes.len() || self.claims.is_empty() {
            return Err(ZkSlabError::Masks);
        }
        // `DSIG_SLAB_TRACE=1`: the claim batch's and the bank fold's wall times; the opening's
        // parts are `DSIG_PCS_TRACE=1`'s `verify:` lines.
        let mut laps = crate::slab::PhaseTimer::start();
        let u = &*self.uniform;
        let batch_base = self.batch_layout.offsets[0];
        let (reduced, batch_q) = verify_claim_batch_hidden(&u.reserved, &self.claims, batch_base, &opening.batch, t)
            .map_err(|_| ZkSlabError::Batch)?;
        if let Some(q) = batch_q {
            self.sparse.push(q);
        }
        laps.lap("verify: claim batch");
        let word_claim = match crate::native::flat::fold(t, &self.sparse) {
            Some(Some(q)) if q.terms.iter().all(|&(slot, _)| slot < self.num_masks) => Some(bank_word_claim(&u.reserved, q)),
            Some(None) => None,
            _ => return Err(ZkSlabError::Masks),
        };
        laps.lap("verify: bank fold");
        Ok((reduced, word_claim))
    }

    /// Deliver the reconstructed columns only after the complete native row check.
    pub fn finish_with_rows(
        mut self,
        opening: &ZkUniformOpening<E>,
        wire: pcs::FiberWire,
        t: &mut BinTranscript,
        #[cfg(feature = "row-lab")] emit: impl FnOnce(pcs::row_lab::RowOpening),
    ) -> Result<(), ZkSlabError<core::convert::Infallible>> {
        let (reduced, word_claim) = self.check_claims(opening, t)?;
        let u = *self.uniform;
        match u.backend {
            UniformBackend::Direct => Err(ZkSlabError::Pcs(BinPcsError::Shape)),
            UniformBackend::Coset => u.plan
                .verify_bound_encoded(&u.bound, &opening.commitment, &[reduced], word_claim.as_ref(), &opening.pcs, wire, t)
                .map_err(ZkSlabError::Pcs),
            // The Quarter row commitment's opening is `GF(2^320)`'s.
            #[cfg(feature = "row-lab")]
            UniformBackend::RowLab => {
                if wire != pcs::FiberWire::Reduced || !crate::hidden::is_320::<E>() {
                    return Err(ZkSlabError::Pcs(BinPcsError::Shape));
                }
                let bank: WordClaim = crate::hidden::from_320(word_claim.ok_or(ZkSlabError::Masks)?);
                let reduced: (Vec<BinExt>, BinExt) = crate::hidden::from_320(reduced);
                let pcs: BinPcsProof = crate::hidden::from_320(opening.pcs.clone());
                pcs::row_lab::verify_expanded(&u.bound, &self.commitment, &reduced, &bank, &pcs, t)
                    .map(emit).map_err(ZkSlabError::Pcs)
            }
        }
    }

    /// Finish verification against a [`ZkSlabOpening`] ([`ZkSlabOpening::Uniform`]).
    pub fn finish_slab(
        self,
        opening: &ZkSlabOpening<E>,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabError<core::convert::Infallible>> {
        let ZkSlabOpening::Uniform(o) = opening;
        self.finish_uniform(o, t)
    }
}

// ------------------------------------------------------------------------------------------------
// Hiding proofs
// ------------------------------------------------------------------------------------------------

#[doc(hidden)]
pub mod hiding_seal {
    /// Implemented only through [`crate::impl_hiding_proof!`].
    pub trait Sealed {}
}

/// A proof produced by a zero-knowledge prover: [`ZkSlabProver`] (`UniformPlan` coset `BinPcs`
/// hiding openings) or a protocol built on it. A transparent [`crate::SlabProver`] opening
/// (`SlabOpening`) is not one, nor is any type that may hold one.
///
/// Every envelope that carries a proof over private witness data (pool spends, veiled pages,
/// passkeys, zkTLS records, spine answers, agent continuations, membrane fills, object proofs
/// of a Sheetpan block) states [`assert_hiding`] of its proof type, so changing it to a
/// transparent proof does not compile. A type becomes `HidingProof` only through
/// [`crate::impl_hiding_proof!`], which is the reviewed, greppable claim that the type is
/// produced by a hiding prover and holds nothing transparent.
pub trait HidingProof: hiding_seal::Sealed {}

/// Claim that each listed proof type is produced by a hiding prover ([`HidingProof`]).
#[macro_export]
macro_rules! impl_hiding_proof {
    ($($t:ty),+ $(,)?) => {
        $(
            impl $crate::zk::hiding_seal::Sealed for $t {}
            impl $crate::zk::HidingProof for $t {}
        )+
    };
}

impl<P: ApprovedHidingPayload, E: ChallengeField> hiding_seal::Sealed for HiddenProof<P, E> {}
/// A coprocessor's proof from [`ZkSlabProver::run_hidden`], restricted to audited
/// [`ApprovedHidingPayload`] proof types whose entire payload is padded field elements matching
/// [`crate::hidden::HiddenShape`].
impl<P: ApprovedHidingPayload, E: ChallengeField> HidingProof for HiddenProof<P, E> {}

impl<E: ChallengeField> hiding_seal::Sealed for ZkUniformOpening<E> {}
impl<E: ChallengeField> HidingProof for ZkUniformOpening<E> {}
impl<E: ChallengeField> hiding_seal::Sealed for ZkSlabOpening<E> {}
impl<E: ChallengeField> HidingProof for ZkSlabOpening<E> {}

/// Compile-time assertion that `P` is a [`HidingProof`]: `const _: () = assert_hiding::<P>();`.
pub const fn assert_hiding<P: HidingProof + ?Sized>() {}

impl<E: MulField> hiding_seal::Sealed for crate::slab_circuit::SlabCircuitProof<E> {}
impl<E: MulField> HidingProof for crate::slab_circuit::SlabCircuitProof<E> {}

crate::impl_hiding_proof!(
    crate::micro_voleith::MicroVoleithProof,
    crate::slab_circuit::SlabBatchProof,
    crate::twist::UmemTwistSlabProof,
    crate::twist::UmemTurnProof,
    crate::twist::UmemChainProof,
);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hidden::{Recorder, Tx};

    #[test]
    fn owned_table_replays_only_the_fill_across_retries() {
        check_owned_table::<BinExt>();
        check_owned_table::<dsig_binfield::BinExt192>();
    }

    fn check_owned_table<E: MulField>() {
        let layout = Layout::new(&[("a", 10)]).unwrap();
        let shapes = [vec![vec![2usize; 4]]];
        let (profile, choice) = (BinZkProfile::Everyday80, PlanChoice::Table(Destination::Offchain));
        let mut rng = XofRng::from_seed([0x69; 32]);
        rng.next_u64();
        let mut reference = rng.again();
        let mut data = vec![0; layout.words()];
        reference.fill_words(&mut data[..16]);
        let filled = core::cell::Cell::new(core::ptr::null());
        let fills = core::cell::Cell::new(0);
        let table = replay_table(&mut rng, |r| {
            let mut words = vec![0; layout.words()];
            r.fill_words(&mut words[..16]);
            filled.set(words.as_ptr());
            fills.set(fills.get() + 1);
            Ok::<_, ()>(words)
        }).unwrap();
        let mut last = None;
        for attempt in 1..=3 {
            let mut a = BinTranscript::new(b"retry");
            let mut b = a.clone();
            let owned = ZkSlabProver::<E>::commit_uniform_owned_at(
                layout.clone(), table(), &table, &shapes, b"s", profile, &choice, &mut rng, &mut a,
            ).unwrap();
            let borrowed = ZkSlabProver::<E>::commit_uniform_at(
                layout.clone(), &data, &shapes, b"s", profile, &choice, &mut reference, &mut b,
            ).unwrap();
            assert_eq!(fills.get(), attempt, "one fill per small-table attempt");
            assert_eq!(owned.data_words.as_ptr(), filled.get());
            assert_eq!(&*owned.data_words, &data[..]);
            assert_eq!(owned.commitment_root(), borrowed.commitment_root());
            assert_eq!(owned.bank.values, borrowed.bank.values);
            assert_eq!(rng.position(), reference.position());
            assert_eq!(a.challenge_field::<E>(), b.challenge_field::<E>());
            assert_ne!(last.replace(owned.commitment_root()), Some(owned.commitment_root()));
        }
    }

    /// The committed words in code order are the same from the logical table, the bank and the generator
    /// (the commitment) as from the committed table reordered in place (the opening), and word `c` is the
    /// one [`UniformPlan::table_index`] names. The table the opening makes while it gives the logical
    /// table's segments back is the one made beside it.
    #[test]
    fn the_opening_makes_the_committed_words_again() {
        for (a, b, c) in [(14, 11, 9), (24, 20, 13)] {
            let layout = Layout::new(&[("a", a), ("b", b), ("c", c)]).unwrap();
            let used = layout.segments().iter().map(|s| 1usize << s.vars).sum::<usize>() / 64;
            let mut data: Vec<u64> = (1..=layout.words() as u64).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15)).collect();
            data[used..].fill(0);
            let mut t = BinTranscript::new(b"code-order");
            let choice = PlanChoice::Table(Destination::Offchain);
            let shapes = [vec![vec![2usize; 4]]];
            let sp = ZkSlabProver::commit_uniform(layout, &data, &shapes, b"s", BinZkProfile::Everyday80, &choice, &mut XofRng::from_seed([5; 32]), &mut t).unwrap();
            let u = &sp.uniform;
            let table = u.backend.table(&u.plan, &u.reserved, &data, &sp.bank.values, &mut u.coins.again()).unwrap();
            let committed = code_order(&u.plan, &u.reserved, &data, &sp.bank.values, &mut u.coins.again());

            let mut moved = vec![GF2_64::ZERO; table.len()];
            u.reserved.move_into_committed_table(&mut data, &sp.bank.values, as_words_mut(&mut moved)).unwrap();
            assert!(data.iter().all(|&w| w == 0), "the logical table is given up");
            let mut coins = u.coins.again();
            for (start, len) in u.plan.reserved_blocks() {
                coins.fill_words(&mut as_words_mut(&mut moved)[start..start + len]);
            }
            assert_eq!(as_words(&moved), &table[..]);
            into_code_order(&u.plan, &mut moved);
            assert_eq!(moved[..], committed[..]);
            assert!(moved.iter().enumerate().all(|(c, w)| w.0 == table[u.plan.table_index(c)]));
        }
    }

    /// One seed, two witnesses: the commit's coins (masks, uniform words, commitment root) and the
    /// generator handed on to the coprocessors are unrelated. One seed, one witness: all of them
    /// repeat, so the proof does too.
    #[test]
    fn a_reused_seed_with_another_witness_gives_unrelated_coins() {
        let layout = Layout::new(&[("a", 10), ("b", 9)]).unwrap();
        let used = layout.segments().iter().map(|s| 1usize << s.vars).sum::<usize>() / 64;
        let shapes = vec![vec![vec![2usize; 4], vec![3usize; 2]]];
        let mut data_a: Vec<u64> = (0..layout.words() as u64).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15)).collect();
        data_a[used..].fill(0);
        let mut data_b = data_a.clone();
        data_b[3] ^= 1;
        let commit_with_shapes = |data: &[u64], stmt: &[u8], sh: &[Vec<Vec<usize>>]| {
            let mut rng = XofRng::from_seed([0x33; 32]);
            let mut tr = BinTranscript::new(b"seed-reuse");
            let sp = ZkSlabProver::commit_uniform(
                layout.clone(),
                data,
                sh,
                stmt,
                BinZkProfile::Everyday80,
                &PlanChoice::Table(Destination::Offchain),
                &mut rng,
                &mut tr,
            )
            .unwrap();
            (sp.bank.values.clone(), sp.commitment_root(), rng.next_u64(), tr.challenge_ext())
        };
        let commit = |data: &[u64], stmt: &[u8]| commit_with_shapes(data, stmt, &shapes);
        let (ma, ra, na, ca) = commit(&data_a, b"stmt");
        let (ma2, ra2, na2, ca2) = commit(&data_a, b"stmt");
        assert_eq!((&ma, &ra, na, ca), (&ma2, &ra2, na2, ca2), "same seed, same witness & shapes");
        let (mb, rb, nb, _) = commit(&data_b, b"stmt");
        assert!(ma.iter().zip(&mb).all(|(x, y)| x != y), "masks shared");
        assert_ne!(ra, rb);
        assert_ne!(na, nb, "the coprocessors' generator is shared");
        let (mc, rc, _, _) = commit(&data_a, b"stmT");
        assert_ne!(ma, mc, "same witness, other statement");
        assert_ne!(ra, rc, "same witness, other statement root");

        // Distinct shape partitions with the EXACT SAME total mask-slot count (`20` cop slots)
        // must produce completely unrelated OTP mask banks, roots, RNG streams, and FS challenges!
        let shapes_same_total_a = vec![vec![vec![9usize]], vec![vec![9usize]]]; // 10 + 10 = 20 slots
        let shapes_same_total_b = vec![vec![vec![14usize]], vec![vec![4usize]]]; // 15 + 5 = 20 slots
        assert_eq!(cop_mask_slots(&shapes_same_total_a), cop_mask_slots(&shapes_same_total_b));
        let (ms_a, rs_a, ns_a, cs_a) = commit_with_shapes(&data_a, b"stmt", &shapes_same_total_a);
        let (ms_b, rs_b, ns_b, cs_b) = commit_with_shapes(&data_a, b"stmt", &shapes_same_total_b);
        assert!(
            ms_a.iter().zip(&ms_b).all(|(x, y)| x != y),
            "different shape partitions with equal total num_masks must never share OTP masks"
        );
        assert_ne!(rs_a, rs_b);
        assert_ne!(ns_a, ns_b);
        assert_ne!(cs_a, cs_b);
    }

    /// Build a small 5-word `WordSystem` (`w2 = w0 & w1`, `w3 = w0 | w1`, `w4 = w0 ^ w1`) inside an
    /// 8-word segment (`Axis::zero(3, 5)` -> tiled!) + `Wiring` pinning `w3`.
    fn toy_word_and_wiring() -> (crate::word_ops::WordSystem, [u64; 5], [u64; 5]) {
        use crate::word_ops::{ShiftOp, WordLin, WordSystem};
        let mut sys = WordSystem::new(5);
        let lin = |terms: Vec<(usize, ShiftOp)>| WordLin { terms, constant: 0 };
        sys.push_lin(&lin(vec![(0, ShiftOp::Id)]), &lin(vec![(1, ShiftOp::Id)]), &lin(vec![(2, ShiftOp::Id)]));
        sys.push_lin(
            &lin(vec![(0, ShiftOp::Id)]),
            &lin(vec![(0, ShiftOp::Id)]),
            &lin(vec![(1, ShiftOp::Id), (2, ShiftOp::Id), (3, ShiftOp::Id)]),
        );
        sys.push_lin(
            &lin(vec![(0, ShiftOp::Id)]),
            &lin(vec![(0, ShiftOp::Id)]),
            &lin(vec![(1, ShiftOp::Id), (4, ShiftOp::Id)]),
        );
        let (a0, a1) = (0xF0F0_1234_5678_9ABCu64, 0x0FF0_CAFE_BABE_1111u64);
        let wa = [a0, a1, a0 & a1, a0 | a1, a0 ^ a1];
        let b0 = a0 | a1;
        let b1 = 0x0F00_4200_1200_1111u64 & b0;
        let wb = [b0, b1, b0 & b1, b0 | b1, b0 ^ b1];
        assert_eq!(wa[3], wb[3]);
        assert_ne!(wa, wb);
        assert!(sys.eval_check(&wa));
        assert!(sys.eval_check(&wb));
        (sys, wa, wb)
    }

    #[test]
    fn zk_uniform_roundtrip_tiled_refusals_wire_and_gp_restart() {
        use crate::layout::Axis;
        use crate::wiring::Wiring;
        use crate::word_ops::WordAndCo;

        let (sys, wa, _) = toy_word_and_wiring();
        let layout = Layout::tiled(&[("w", &[Axis::zero(3, 5)]), ("pad", &[Axis::whole(1)])]).unwrap();
        assert!(layout.is_tiled());
        let wseg = layout.id("w").unwrap();
        let co = WordAndCo::bound(&layout, "w", &sys).unwrap();
        let mut wiring = Wiring::default();
        wiring.fixed_words.push((layout.word_range(wseg).start + 3, wa[3]));

        let mut data = vec![0u64; layout.words()];
        data[layout.word_range(wseg)][..5].copy_from_slice(&wa);

        let shapes = vec![co.hidden_shape(&layout).mask_shape(), wiring.hidden_shape(&layout).mask_shape()];

        // Round-trip under `Everyday80` and `Common128` (their own rows, 32-byte digests) and
        // `Standard128` (Qrom128).
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128, BinZkProfile::Common128] {
            let mut rng = XofRng::from_seed([0x21 ^ profile.id(); 32]);
            let mut tp = BinTranscript::new(b"uniform-rt");
            let mut sp = ZkSlabProver::commit_uniform(layout.clone(), &data, &shapes, b"stmt", profile, &PlanChoice::Table(Destination::Offchain), &mut rng, &mut tp).unwrap();
            let wp = sp.run_hidden(&co, &mut rng, &mut tp).unwrap();
            let wrp = sp.run_hidden(&wiring, &mut rng, &mut tp).unwrap();
            let opening = sp.open_uniform(&mut tp).unwrap();

            // Canonical `ZKU1` and `ZkSlabOpening` wire roundtrip + truncation / trailing / OOM rejection.
            let wire = opening.to_bytes();
            assert_eq!(wire.len(), opening.byte_len());
            assert_eq!(ZkUniformOpening::from_bytes(&wire).as_ref(), Some(&opening));
            let unified = ZkSlabOpening::Uniform(opening.clone());
            assert_eq!(ZkSlabOpening::from_bytes(&unified.to_bytes()).as_ref(), Some(&unified));
            assert_eq!(ZkUniformOpening::from_bytes(&wire[..wire.len() - 1]), None);
            let mut trail = wire.clone();
            trail.push(0);
            assert_eq!(ZkUniformOpening::from_bytes(&trail), None);

            // Honest verification succeeds.
            let mut tv = BinTranscript::new(b"uniform-rt");
            let mut sv = ZkSlabVerifier::new_for_opening(layout.clone(), &shapes, &unified, b"stmt", profile, &PlanChoice::Table(Destination::Offchain), &mut tv).unwrap();
            sv.run_hidden(&co, &wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
            sv.finish_slab(&unified, &mut tv).unwrap();

            // Profile mismatch refused before opening.
            let other_profile = if profile == BinZkProfile::Everyday80 { BinZkProfile::Standard128 } else { BinZkProfile::Everyday80 };
            assert_eq!(
                ZkSlabVerifier::new_for_opening(layout.clone(), &shapes, &unified, b"stmt", other_profile, &PlanChoice::Table(Destination::Offchain), &mut BinTranscript::new(b"uniform-rt")).err(),
                Some(ZkSlabError::ProfileMismatch)
            );

            // Tampered proof components are refused.
            let mut bad_batch = opening.clone();
            bad_batch.batch.rounds[0][0] ^= BinExt::ONE;
            let mut tv = BinTranscript::new(b"uniform-rt");
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &bad_batch, b"stmt", profile, &PlanChoice::Table(Destination::Offchain), &mut tv).unwrap();
            sv.run_hidden(&co, &wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
            assert!(sv.finish_uniform(&bad_batch, &mut tv).is_err());

            let mut bad_val = opening.clone();
            bad_val.batch.value ^= BinExt::ONE;
            let mut tv = BinTranscript::new(b"uniform-rt");
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &bad_val, b"stmt", profile, &PlanChoice::Table(Destination::Offchain), &mut tv).unwrap();
            sv.run_hidden(&co, &wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
            assert!(sv.finish_uniform(&bad_val, &mut tv).is_err());

            let mut bad_wp = wp.clone();
            bad_wp.tamper_for_test(|inner, _, _, _| inner.finals[0] ^= BinExt::ONE);
            let mut tv = BinTranscript::new(b"uniform-rt");
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", profile, &PlanChoice::Table(Destination::Offchain), &mut tv).unwrap();
            sv.run_hidden(&co, &bad_wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
            assert!(sv.finish_uniform(&opening, &mut tv).is_err());

            let mut bad_wr = wrp.clone();
            bad_wr.tamper_for_test(|inner, _, _, _| inner.parts[0].sum ^= BinExt::ONE);
            let mut tv = BinTranscript::new(b"uniform-rt");
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", profile, &PlanChoice::Table(Destination::Offchain), &mut tv).unwrap();
            sv.run_hidden(&co, &wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &bad_wr, &mut tv).unwrap();
            assert!(sv.finish_uniform(&opening, &mut tv).is_err());
        }

        // Refusal teeth + check-off control on a false witness table under the uniform opening.
        let mut false_data = data.clone();
        false_data[layout.word_range(wseg).start + 2] ^= 1;
        let run_false = |p_drop: Option<usize>, v_drop: Option<usize>, keep_false: bool| -> Result<(), String> {
            let mut rng = XofRng::from_seed([0x44; 32]);
            let mut tp = BinTranscript::new(b"uniform-false");
            let mut sp = ZkSlabProver::commit_uniform(layout.clone(), &false_data, &shapes, b"stmt", BinZkProfile::Everyday80, &PlanChoice::Table(Destination::Offchain), &mut rng, &mut tp)
                .map_err(|e| format!("commit: {e:?}"))?;
            crate::hidden::DROP_CHECK.set(p_drop);
            crate::hidden::KEEP_FALSE.set(keep_false);
            let wp = sp.run_hidden(&co, &mut rng, &mut tp);
            crate::hidden::DROP_CHECK.set(None);
            crate::hidden::KEEP_FALSE.set(false);
            let wp = wp.map_err(|e| format!("prove_co: {e:?}"))?;
            let wrp = sp.run_hidden(&wiring, &mut rng, &mut tp).map_err(|e| format!("prove_wiring: {e:?}"))?;
            let opening = sp.open_uniform(&mut tp).map_err(|e| format!("open: {e:?}"))?;
            let mut tv = BinTranscript::new(b"uniform-false");
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", BinZkProfile::Everyday80, &PlanChoice::Table(Destination::Offchain), &mut tv)
                .map_err(|e| format!("vnew: {e:?}"))?;
            crate::hidden::DROP_CHECK.set(v_drop);
            let r = sv.run_hidden(&co, &wp, &mut tv);
            crate::hidden::DROP_CHECK.set(None);
            r.map_err(|e| format!("vco: {e:?}"))?;
            sv.run_hidden(&wiring, &wrp, &mut tv).map_err(|e| format!("vwiring: {e:?}"))?;
            sv.finish_uniform(&opening, &mut tv).map_err(|e| format!("finish: {e:?}"))
        };
        assert_eq!(run_false(None, None, false), Err("prove_co: Masks".into()));
        // A check the prover dropped, or a false product it kept, is refused at the opening: the
        // verifier records the check as a bank query, the fold puts it into the word claim, and the
        // opening's sum-check with the word claim fails on it (`BinPcsC.sumcheckWC`'s last claim; the
        // Rust verifier it replaced returned `Sumcheck` here). The compiled opening's verdict names
        // no check: every refusal of it is `BinPcsError::Refused`.
        assert_eq!(run_false(Some(0), None, false), Err("finish: Pcs(Refused)".into()));
        assert_eq!(run_false(None, None, true), Err("finish: Pcs(Refused)".into()));
        assert_eq!(run_false(Some(0), Some(0), false), Ok(()), "check-off control accepts false table");

        // Clean `GeneralPosition` restart from header item #7 draws fresh uniform words -> new root -> verifies!
        set_force_general_position_fails_for_test(1);
        let mut rng = XofRng::from_seed([0x77; 32]);
        let mut roots = Vec::new();
        let (wp, wrp, opening) = loop {
            let mut tp = BinTranscript::new(b"uniform-gp-restart");
            let mut sp = ZkSlabProver::commit_uniform(layout.clone(), &data, &shapes, b"stmt", BinZkProfile::Everyday80, &PlanChoice::Table(Destination::Offchain), &mut rng, &mut tp).unwrap();
            roots.push(sp.commitment_root());
            let wp = sp.run_hidden(&co, &mut rng, &mut tp).unwrap();
            let wrp = sp.run_hidden(&wiring, &mut rng, &mut tp).unwrap();
            match sp.open_uniform(&mut tp) {
                Err(ZkSlabError::GeneralPosition) => continue,
                Ok(o) => break (wp, wrp, o),
                Err(e) => panic!("unexpected error: {e:?}"),
            }
        };
        assert_eq!(roots.len(), 2, "forced 1 GeneralPosition failure then clean restart");
        assert_ne!(roots[0], roots[1], "fresh uniform words give a new commitment root at header item #7");
        let mut tv = BinTranscript::new(b"uniform-gp-restart");
        let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", BinZkProfile::Everyday80, &PlanChoice::Table(Destination::Offchain), &mut tv).unwrap();
        sv.run_hidden(&co, &wp, &mut tv).unwrap();
        sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
        sv.finish_uniform(&opening, &mut tv).unwrap();

        // `PlanChoice::Pinned` with `pad_null < E::WORDS` must be refused before commit:
        // canonical `Common128` (`q = 29, pad_bits = 5, pad_null = 3`) fits `BinExt192` (`E::WORDS = 3`)
        // but is refused at `BinExt` (`E::WORDS = 5`).
        let cop_slots = cop_mask_slots(&shapes);
        let narrow_common = pcs::BinPcsParams::new_with_schedule(19, 8, vec![6, 1], 6, BinTarget::Common128, 20).unwrap();
        assert_eq!(
            resolve_uniform_plan_at::<BinExt>(&layout, cop_slots, BinTarget::Common128, &PlanChoice::Pinned(narrow_common.clone())),
            Err(ZkSlabError::TableSize)
        );
        assert!(
            resolve_uniform_plan_at::<dsig_binfield::BinExt192>(&layout, cop_slots, BinTarget::Common128, &PlanChoice::Pinned(narrow_common)).is_ok()
        );
        // Canonical `18/Classical128/pow=20` (`q = 60, pad_bits = 6, pad_null = 4 < 5`) is refused at `Classical128`.
        let short_c128 = pcs::BinPcsParams::new_with_schedule(18, 6, vec![5], 7, BinTarget::Classical128, 20).unwrap();
        assert_eq!(
            resolve_uniform_plan_at::<BinExt>(&layout, cop_slots, BinTarget::Classical128, &PlanChoice::Pinned(short_c128)),
            Err(ZkSlabError::TableSize)
        );
    }

    /// Fixed-coin algebraic opening HVZK bijection (matching Lean's fixed-coin `UniformWholeSystem`):
    /// at fixed post-root verifier coins, two distinct witnesses `wa != wb` satisfying the same
    /// public statement (`WordAndCo` + `Wiring` on a tiled layout) produce the exact same opening
    /// view under shifted bank slots and shifted `UniformPlan` uniform words.
    #[test]
    fn two_witnesses_one_whole_uniform_proof_view() {
        two_witnesses(UniformBackend::Coset, BinZkProfile::Everyday80, PlanChoice::Table(Destination::Offchain));
    }

    #[cfg(feature = "row-lab")]
    #[test]
    fn row_lab_pins_quarter_and_separates_the_first_challenge() {
        let layout = Layout::new(&[("a", 10)]).unwrap();
        let profile = BinZkProfile::Standard128;
        let params = pcs::BinPcsParams::new_with_schedule(20, 9, vec![6], 8, BinTarget::Qrom128, 18).unwrap();
        let first = |backend: UniformBackend, params, profile, byte| {
            let mut t = BinTranscript::new(b"same outer protocol");
            let (plan, _) = backend.prepare(&layout, 0, BinExt::WORDS, profile, &params, &mut t)?;
            let mut commitment = BinCommitment { root: [0; dsig_binfield::BIN_DIGEST_BYTES] };
            commitment.root[..plan.params.digest_width().bytes()].fill(byte);
            bind_uniform_statement(&mut t, &plan, &[], 40, b"stmt", &layout, profile, &commitment);
            Ok::<_, ZkSlabError<core::convert::Infallible>>(t.challenge_ext())
        };
        let row = UniformBackend::RowLab;
        let challenge = first(row, PlanChoice::Pinned(params.clone()), profile, 1).unwrap();
        assert_ne!(challenge, first(UniformBackend::Coset, PlanChoice::Pinned(params.clone()), profile, 1).unwrap());
        assert_ne!(challenge, first(row, PlanChoice::Pinned(params.clone()), profile, 2).unwrap());
        assert!(first(row, PlanChoice::Table(Destination::Chain), profile, 1).is_err());
        assert!(first(row, PlanChoice::Pinned(params.clone()), BinZkProfile::Everyday80, 1).is_err());
        // The old Quarter descriptor is still a row-lab shape, but no hiding
        // profile now selects Classical128. Everyday80 has its own target.
        let legacy = pcs::BinPcsParams::new_with_schedule(20, 9, vec![6], 8, BinTarget::Classical128, 18).unwrap();
        assert!(pcs::row_lab::is_quarter(&legacy));
        for wrong in [BinZkProfile::Everyday80, profile] {
            assert!(matches!(first(row, PlanChoice::Pinned(legacy.clone()), wrong, 1), Err(ZkSlabError::ProfileMismatch)));
        }
        let daily = first(UniformBackend::Coset, PlanChoice::Table(Destination::Offchain), BinZkProfile::Everyday80, 1).unwrap();
        assert_ne!(daily, challenge);
        assert!(first(row, PlanChoice::Pinned(params.with_encoding(pcs::OpeningEncoding::CanopyPaths)), profile, 1).is_err());
    }

    // Fixed coins only. This checks the joint algebraic view including
    // the earlier masked batch, excluding commitment and sibling hashes.
    #[cfg(feature = "row-lab")]
    #[test]
    fn two_witnesses_one_whole_row_lab_proof_view() {
        let params = pcs::BinPcsParams::new_with_schedule(20, 9, vec![6], 8, BinTarget::Qrom128, 18).unwrap();
        two_witnesses(UniformBackend::RowLab, BinZkProfile::Standard128, PlanChoice::Pinned(params));
    }

    /// Two distinct Keccak-f[1600] inputs sharing a public 16-bit prefix.
    /// Include all four six-round segments in the joint fixed-coin comparison.
    #[cfg(feature = "row-lab")]
    #[test]
    fn two_keccak_witnesses_one_whole_row_lab_proof_view() {
        use crate::keccak_in_place::{KeccakInPlaceCo, PermHost, PermPort, QuarterPort};
        use crate::layout::Axis;
        use crate::wiring::Wiring;
        use dsig_field::keccak::{RC, round};

        let layout = Layout::tiled(&[("keccak", &[Axis::zero(7, 125)])]).unwrap();
        let host = PermHost {
            seg: layout.id("keccak").unwrap(),
            lane_vars: 0,
            stride_vars: 13,
            ports: vec![QuarterPort {
                port: PermPort { in_words: (0..25).collect(), out_words: (100..125).collect() },
                checkpoints: (1..=3).map(|i| core::array::from_fn(|j| 25 * i + j)).collect(),
            }],
        };
        let co = KeccakInPlaceCo::quarter(&layout, vec![host]).unwrap();
        assert_eq!(co.hidden_shape(&layout).products, 6);
        let mut wiring = Wiring::default();
        wiring.fix_word(0, 0x1234, 16);
        let witnesses = [1u64, 2].map(|secret| {
            let mut data = vec![0; layout.words()];
            let mut state = [0u64; 25];
            state[0] = (secret << 16) | 0x1234;
            data[..25].copy_from_slice(&state);
            for (block, dest) in RC.chunks_exact(6).zip(data[25..125].chunks_exact_mut(25)) {
                for &rc in block {
                    round(&mut state, rc);
                }
                dest.copy_from_slice(&state);
            }
            data
        });
        assert_ne!(&witnesses[0][100..125], &witnesses[1][100..125]);
        let params = pcs::BinPcsParams::new_with_schedule(20, 9, vec![6], 8, BinTarget::Qrom128, 18).unwrap();
        compare_whole_views(UniformBackend::RowLab, BinZkProfile::Standard128, PlanChoice::Pinned(params), layout, co, wiring, witnesses);
    }

    fn two_witnesses(backend: UniformBackend, profile: BinZkProfile, choice: PlanChoice) {
        use crate::layout::Axis;
        use crate::wiring::Wiring;
        use crate::word_ops::WordAndCo;

        let (sys, wa, wb) = toy_word_and_wiring();
        let layout = Layout::tiled(&[("w", &[Axis::zero(3, 5)]), ("pad", &[Axis::whole(1)])]).unwrap();
        let wseg = layout.id("w").unwrap();
        let co = WordAndCo::bound(&layout, "w", &sys).unwrap();
        let mut wiring = Wiring::default();
        wiring.fixed_words.push((layout.word_range(wseg).start + 3, wa[3]));

        let mut data_a = vec![0u64; layout.words()];
        let mut data_b = vec![0u64; layout.words()];
        data_a[layout.word_range(wseg)][..5].copy_from_slice(&wa);
        data_b[layout.word_range(wseg)][..5].copy_from_slice(&wb);
        compare_whole_views(backend, profile, choice, layout, co, wiring, [data_a, data_b]);
    }

    fn compare_whole_views<C: Coprocessor>(
        backend: UniformBackend,
        profile: BinZkProfile,
        choice: PlanChoice,
        layout: Layout,
        co: C,
        wiring: crate::wiring::Wiring,
        [data_a, data_b]: [Vec<u64>; 2],
    ) where
        C::Proof: core::fmt::Debug + PartialEq,
        C::Error: core::fmt::Debug,
    {
        use crate::claim_batch::claim_batch_clear_rounds_at;
        use dsig_binfield::pcs::uniform::UniformShiftSolver;

        assert_ne!(data_a, data_b);

        let shape_co = co.hidden_shape(&layout);
        let shape_wr = wiring.hidden_shape(&layout);
        let shapes = vec![shape_co.mask_shape(), shape_wr.mask_shape()];
        let cop_slots = cop_mask_slots(&shapes);
        let mut t_a = BinTranscript::new(b"two-witness-whole");
        let (plan, reserved) = backend.prepare(&layout, cop_slots, BinExt::WORDS, profile, &choice, &mut t_a).unwrap();
        let nc = plan.params.bit_vars;
        let batch_slots = 2 * nc;
        let total_slots = cop_slots + batch_slots;
        let n_words = reserved.committed_words();

        let mut rng = XofRng::from_seed([0x99; 32]);
        let bank_a: Vec<BinExt> = (0..total_slots).map(|_| ext(&mut rng)).collect();
        let mut table_a = vec![0u64; n_words];
        reserved.fill_committed_table(&data_a, &bank_a, &mut table_a).unwrap();
        for (s, len) in plan.reserved_blocks() {
            for w in &mut table_a[s..s + len] {
                *w = rng.next_u64();
            }
        }
        #[cfg(feature = "row-lab")]
        if let UniformBackend::RowLab = backend {
            pcs::row_lab::shorten(&mut table_a);
        }
        let state_a = backend.commit_table(&plan, &table_a);
        let bound_a = bind_uniform_statement(&mut t_a, &plan, &shapes, total_slots, b"stmt", &layout, profile, state_a.commitment());
        let t_post_root = t_a.clone();

        let base_co = 0usize;
        let base_wr = shape_co.slots();
        let base_batch = cop_slots;
        let run_co_prover = |data: &[u64], bank: &[BinExt], t: &mut BinTranscript| {
            let bits = crate::slab::Bits { layout: &layout, words: data };
            let mut rng_c = XofRng::from_seed([0; 32]);
            t.absorb_word(LABEL_RUN, 0);
            let mut rep0 = t.clone();
            let pads0 = &bank[base_co..base_co + shape_co.slots()];
            let mut sent0 = Vec::with_capacity(shape_co.sends);
            let mut tx0 = Tx::recording(t, &pads0[..shape_co.sends], &mut sent0);
            let (inner0, _) = co.prove_in(&bits, &mut rng_c, &mut tx0).unwrap();
            assert!(tx0.used_exactly(shape_co.sends));
            let mut rec0 = Recorder::prover(base_co, shape_co, pads0);
            let hid0 = co.verify_in(&layout, &inner0, &mut rec0, &mut rep0).unwrap();
            let ((p0, c0, o0), q0) = rec0.seal_prover(t).unwrap();
            let hp0 = HiddenProof { inner: inner0, products: p0, cross: c0, opened: o0 };
            t.absorb_word(LABEL_RUN, 1);
            let mut rep1 = t.clone();
            let pads1 = &bank[base_wr..base_wr + shape_wr.slots()];
            let mut sent1 = Vec::with_capacity(shape_wr.sends);
            let mut tx1 = Tx::recording(t, &pads1[..shape_wr.sends], &mut sent1);
            let (inner1, _) = wiring.prove_in(&bits, &mut rng_c, &mut tx1).unwrap();
            assert!(tx1.used_exactly(shape_wr.sends));
            let mut rec1 = Recorder::prover(base_wr, shape_wr, pads1);
            let hid1 = wiring.verify_in(&layout, &inner1, &mut rec1, &mut rep1).unwrap();
            let ((p1, c1, o1), q1) = rec1.seal_prover(t).unwrap();
            let hp1 = HiddenProof { inner: inner1, products: p1, cross: c1, opened: o1 };
            let mut claims = hid0;
            claims.extend(hid1);
            let mut qs = q0;
            qs.extend(q1);
            (hp0, hp1, claims, qs, [sent0, sent1])
        };

        let (hp0_a, hp1_a, claims_a, mut queries_a, sent_a) = run_co_prover(&data_a, &bank_a, &mut t_a);
        let t_before_batch = t_a.clone();
        let (batch_a, r_batch, batch_q_a) =
            prove_claim_batch_hidden(&reserved, &table_a, &claims_a, base_batch, &bank_a[base_batch..], &mut t_a).unwrap();
        if let Some(q) = batch_q_a {
            queries_a.push(q);
        }
        let word_claim_a = fold_bank_queries(&reserved, total_slots, &queries_a, &mut t_a).unwrap();
        enum Solver {
            Coset(Box<UniformShiftSolver>),
            #[cfg(feature = "row-lab")]
            RowLab(Box<pcs::row_lab::RowShiftSolver>),
        }
        let eval = (r_batch.clone(), batch_a.value);
        let (pcs_a, solver) = match &state_a {
            CommittedPcs::Direct(..) => unreachable!("affine solver"),
            CommittedPcs::Coset(state) => {
                let claims = [eval];
                let (proof, coins) = plan
                    .open_bound_with_coins(&bound_a, state, &claims, word_claim_a.as_ref(), &mut t_a)
                    .expect("general position");
                let solver = UniformShiftSolver::new(&plan, &claims, word_claim_a.as_ref(), &coins).unwrap();
                (proof, Solver::Coset(Box::new(solver)))
            }
            #[cfg(feature = "row-lab")]
            CommittedPcs::RowLab(state) => {
                let (proof, solver) = state
                    .open_with_solver(&bound_a, &table_a, &eval, word_claim_a.as_ref().unwrap(), &mut t_a)
                    .unwrap();
                (proof, Solver::RowLab(Box::new(solver)))
            }
        };
        drop(state_a);

        let mut bank_b = vec![BinExt::ZERO; total_slots];
        {
            let bits_b = crate::slab::Bits { layout: &layout, words: &data_b };
            let mut rng_c = XofRng::from_seed([0; 32]);
            let mut tb = t_post_root.clone();
            tb.absorb_word(LABEL_RUN, 0);
            let rep0 = tb.clone();
            let mut tx0 = Tx::explaining(&mut tb, &sent_a[0]);
            let (inner0_b, _) = co.prove_in(&bits_b, &mut rng_c, &mut tx0).unwrap();
            assert_eq!(&inner0_b, hp0_a.inner());
            let mut pads0 = tx0.explained_pads();
            pads0.resize(shape_co.slots(), BinExt::ZERO);
            let factors = {
                let mut rec = Recorder::prover(base_co, shape_co, &pads0);
                co.verify_in(&layout, &inner0_b, &mut rec, &mut rep0.clone()).unwrap();
                rec.factor_values()
            };
            tb.absorb_ext(crate::hidden::LABEL_PRODUCTS, hp0_a.products());
            tb.absorb_ext(crate::hidden::LABEL_PRODUCTS, hp0_a.cross());
            let e = tb.challenge_ext();
            tb.absorb_ext(b"dsig-spine/hidden/opened", hp0_a.opened());
            pads0.truncate(shape_co.sends);
            for (j, &(fa, fb)) in factors.iter().enumerate() {
                let alpha = hp0_a.opened()[j] + e * fa;
                pads0.extend([hp0_a.products()[j] + fa * fb, alpha, hp0_a.cross()[j] + alpha * fb]);
            }
            bank_b[base_co..base_co + shape_co.slots()].copy_from_slice(&pads0);

            tb.absorb_word(LABEL_RUN, 1);
            let mut tx1 = Tx::explaining(&mut tb, &sent_a[1]);
            let (inner1_b, _) = wiring.prove_in(&bits_b, &mut rng_c, &mut tx1).unwrap();
            assert_eq!(&inner1_b, hp1_a.inner());
            let pads1 = tx1.explained_pads();
            bank_b[base_wr..base_wr + shape_wr.slots()].copy_from_slice(&pads1);
        }

        let gammas: Vec<BinExt> = {
            let mut tg = t_before_batch.clone();
            tg.absorb_count(b"dsig-slab/claim-batch/v1", claims_a.len());
            for (_, h) in &claims_a {
                tg.absorb_ext(b"dsig-slab/claim-batch/value", &[h.c]);
            }
            let gamma = tg.challenge_ext();
            core::iter::successors(Some(BinExt::ONE), |p| Some(*p * gamma)).take(claims_a.len()).collect()
        };
        let claim_pts: Vec<&[BinExt]> = claims_a.iter().map(|(z, _)| z.as_slice()).collect();

        let explain_shift = |delta: &[u64]| match &solver {
            Solver::Coset(s) => s.explain_shift(delta),
            #[cfg(feature = "row-lab")]
            Solver::RowLab(s) => s.explain_shift(delta),
        };
        let make_non_uniform_delta = |bank_delta_batch: &[BinExt]| -> Vec<u64> {
            let mut full_bank = bank_b.clone();
            for j in 0..batch_slots {
                full_bank[base_batch + j] = bank_a[base_batch + j] ^ bank_delta_batch[j];
            }
            let mut tb = vec![0u64; n_words];
            reserved.fill_committed_table(&data_b, &full_bank, &mut tb).unwrap();
            (0..n_words).map(|i| if plan.is_uniform(i) { 0 } else { table_a[i] ^ tb[i] }).collect()
        };
        let eval_q_batch = |delta: &[u64]| -> Vec<BinExt> {
            let (rounds, _) = claim_batch_clear_rounds_at(&reserved, delta, &claim_pts, &gammas, &r_batch);
            rounds.into_iter().flatten().collect()
        };

        let mut init_batch = vec![BinExt::ZERO; batch_slots];
        let batch_q = queries_a.last().expect("batch query");
        let cop_rhs = batch_q
            .terms
            .iter()
            .filter(|&&(s, _)| s < base_batch)
            .fold(BinExt::ZERO, |acc, &(s, c)| acc ^ (c * (bank_a[s] ^ bank_b[s])));
        let &(first_slot, first_c) = batch_q
            .terms
            .iter()
            .find(|&&(s, c)| s >= base_batch && c != BinExt::ZERO)
            .expect("batch slot term");
        init_batch[first_slot - base_batch] = cop_rhs * first_c.inverse();
        let delta_0 = make_non_uniform_delta(&init_batch);
        let u_0 = explain_shift(&delta_0).expect("u_0");
        let d0_full: Vec<u64> = delta_0.iter().zip(&u_0).map(|(&a, &b)| a ^ b).collect();
        let delta_b_batch = eval_q_batch(&d0_full);

        let delta_1 = make_non_uniform_delta(&delta_b_batch);
        let u_1 = explain_shift(&delta_1).expect("u_1");
        let d1_full: Vec<u64> = delta_1.iter().zip(&u_1).map(|(&a, &b)| a ^ b).collect();
        let q_1: Vec<BinExt> = eval_q_batch(&d1_full)
            .into_iter()
            .zip(&delta_b_batch)
            .map(|(a, &b)| a ^ b)
            .collect();

        assert!(
            q_1[..2 * (6 + plan.pad_bits)].iter().all(|&x| x == BinExt::ZERO),
            "sub-pad_bits claim-batch rounds have zero bank/uniform coupling"
        );
        #[cfg(feature = "row-lab")]
        if let UniformBackend::RowLab = backend {
            assert!(q_1.iter().any(|&x| x != BinExt::ZERO), "fixture must exercise joint batch correction");
        }
        assert_eq!(q_1[2 * (6 + plan.pad_bits)], BinExt::ZERO, "the first active c0 still uses disjoint blocks");
        let active_idx: Vec<usize> = (2 * (6 + plan.pad_bits)..batch_slots).collect();
        let n_bits = 320 * active_idx.len();
        let pack_bits = |v: &[BinExt]| -> Vec<u64> {
            let mut out = Vec::with_capacity(5 * active_idx.len());
            for &idx in &active_idx {
                for l in 0..5 {
                    out.push(v[idx].0[l].0);
                }
            }
            out
        };
        let kernels = match &solver {
            Solver::Coset(s) => s.pad_kernel_shifts(160),
            #[cfg(feature = "row-lab")]
            Solver::RowLab(s) => s.pad_kernel_shifts(384),
        }.expect("pad kernels");
        // Solve over GF(2). Each kernel has 64 scalar bits. Store their
        // combination densely alongside the reduced row, one word per
        // kernel, so eliminating a pivot is just one contiguous XOR.
        let mut basis: Vec<Option<Vec<u64>>> = vec![None; n_bits];
        let mut target = pack_bits(&q_1);
        let words = target.len();
        target.resize(words + kernels.len(), 0);
        let pivot = |row: &[u64]| {
            row[..words].iter().enumerate().find_map(|(i, &x)| {
                (x != 0).then(|| i * 64 + x.trailing_zeros() as usize)
            })
        };
        let reduce = |row: &mut [u64], basis: &[Option<Vec<u64>>]| {
            while let Some(p) = pivot(row) {
                let Some(src) = &basis[p] else { return Some(p) };
                row.iter_mut().zip(src).for_each(|(x, y)| *x ^= y);
            }
            None
        };
        let mut needed = pivot(&target);
        'outer: for (ki, kv) in kernels.iter().enumerate() {
            for bit in 0..64u32 {
                if needed.is_none() {
                    break 'outer;
                }
                let scale = GF2_64(1u64 << bit);
                let scaled: Vec<u64> = kv.iter().map(|&w| if w == 0 { 0 } else { (GF2_64(w) * scale).0 }).collect();
                let mut row = pack_bits(&eval_q_batch(&scaled));
                row.resize(target.len(), 0);
                row[words + ki] = scale.0;
                if let Some(p) = reduce(&mut row, &basis) {
                    basis[p] = Some(row);
                    if needed == Some(p) {
                        needed = reduce(&mut target, &basis);
                    }
                }
            }
        }
        assert!(needed.is_none(), "ker(V_open) explains the entire claim-batch residual");

        for j in 0..batch_slots {
            bank_b[base_batch + j] = bank_a[base_batch + j] ^ delta_b_batch[j];
        }
        let mut u_ker = vec![0u64; n_words];
        for (ki, &mask) in target[words..].iter().enumerate() {
            if mask == 0 {
                continue;
            }
            let scale = GF2_64(mask);
            for (dst, &w) in u_ker.iter_mut().zip(&kernels[ki]) {
                if w != 0 {
                    *dst ^= (GF2_64(w) * scale).0;
                }
            }
        }
        let mut table_b = vec![0u64; n_words];
        reserved.fill_committed_table(&data_b, &bank_b, &mut table_b).unwrap();
        for i in 0..n_words {
            if plan.is_uniform(i) {
                table_b[i] = table_a[i] ^ u_1[i] ^ u_ker[i];
            }
        }
        assert_ne!(table_a, table_b);
        assert_ne!(bank_a, bank_b);

        let state_b = backend.commit_table(&plan, &table_b);
        let comm_b = state_b.commitment();
        assert_ne!(bound_a.root(), &comm_b.root);
        let bound_b = BoundStatement::bind_with(
            &plan.params,
            comm_b,
            &mut BinTranscript::new(b"hvzk-test-b"),
            LABEL_STATEMENT,
            LABEL_ROOTS,
            |_| {},
            |_| {},
        );

        let mut t_b = t_post_root.clone();
        let (hp0_b, hp1_b, claims_b, mut queries_b, sent_b) = run_co_prover(&data_b, &bank_b, &mut t_b);
        assert_eq!(sent_a, sent_b, "all padded sends identical in transcript order");
        assert_eq!(hp0_a, hp0_b, "coprocessor hiding proof identical");
        assert_eq!(hp1_a, hp1_b, "Wiring hiding proof identical");
        assert_eq!(claims_a, claims_b, "hidden claims identical");

        let (batch_b, r_batch_b, batch_q_b) =
            prove_claim_batch_hidden(&reserved, &table_b, &claims_b, base_batch, &bank_b[base_batch..], &mut t_b).unwrap();
        assert_eq!(batch_a, batch_b, "padded claim-batch rounds and clear m~(r) identical");
        assert_eq!(r_batch, r_batch_b);
        if let Some(q) = batch_q_b {
            queries_b.push(q);
        }
        assert_eq!(queries_a, queries_b, "all bank queries identical");
        let word_claim_b = fold_bank_queries(&reserved, total_slots, &queries_b, &mut t_b).unwrap();
        assert_eq!(word_claim_a, word_claim_b, "folded WordClaim identical");

        let eval_b = (r_batch_b, batch_b.value);
        let pcs_b = match &state_b {
            CommittedPcs::Direct(..) => unreachable!("affine solver"),
            CommittedPcs::Coset(state) => plan
                .open_bound(&bound_b, state, &[eval_b], word_claim_b.as_ref(), &mut t_b)
                .expect("general position"),
            #[cfg(feature = "row-lab")]
            CommittedPcs::RowLab(state) => state.open(&bound_b, &table_b, &eval_b, word_claim_b.as_ref().unwrap(), &mut t_b).unwrap(),
        };
        assert_eq!(pcs_a.lane_evals, pcs_b.lane_evals, "PCS lane evaluations identical");
        assert_eq!(pcs_a.sumcheck, pcs_b.sumcheck, "PCS sumcheck rounds identical");
        assert_eq!(pcs_a.fold_terms, pcs_b.fold_terms, "PCS fold terms identical");
        assert_eq!(pcs_a.inner_roots, pcs_b.inner_roots, "PCS inner Merkle roots identical");
        assert_eq!(pcs_a.final_coeffs, pcs_b.final_coeffs, "PCS final polynomial identical");
        assert_eq!(pcs_a.pow_nonce, pcs_b.pow_nonce, "PCS grinding nonce identical");
        for (s, (oa, ob)) in pcs_a.openings.iter().zip(&pcs_b.openings).enumerate() {
            assert_eq!(oa.base_fibers, ob.base_fibers, "stage {s} opened base fibers identical");
            assert_eq!(oa.ext_fibers, ob.ext_fibers, "stage {s} opened ext fibers identical");
        }
        let mut tv_b = t_post_root;
        tv_b.absorb_word(LABEL_RUN, 0);
        let mut rec0 = Recorder::verifier(base_co, shape_co, hp0_b.products());
        let h0 = co.verify_in(&layout, hp0_b.inner(), &mut rec0, &mut tv_b).unwrap();
        let mut vq = rec0.seal_verifier(hp0_b.cross(), hp0_b.opened(), &mut tv_b).unwrap();
        tv_b.absorb_word(LABEL_RUN, 1);
        let mut rec1 = Recorder::verifier(base_wr, shape_wr, hp1_b.products());
        let h1 = wiring.verify_in(&layout, hp1_b.inner(), &mut rec1, &mut tv_b).unwrap();
        vq.extend(rec1.seal_verifier(hp1_b.cross(), hp1_b.opened(), &mut tv_b).unwrap());
        let mut vclaims = h0;
        vclaims.extend(h1);
        let (vred, vbq) = verify_claim_batch_hidden(&reserved, &vclaims, base_batch, &batch_b, &mut tv_b).unwrap();
        if let Some(q) = vbq {
            vq.push(q);
        }
        let vwc = fold_bank_queries(&reserved, total_slots, &vq, &mut tv_b).unwrap();
        match backend {
            UniformBackend::Direct => unreachable!("affine solver"),
            UniformBackend::Coset => plan.verify_bound(&bound_b, comm_b, &[vred], vwc.as_ref(), &pcs_b, &mut tv_b).unwrap(),
            #[cfg(feature = "row-lab")]
            UniformBackend::RowLab => pcs::row_lab::verify(&bound_b, comm_b, &vred, vwc.as_ref().unwrap(), &pcs_b, &mut tv_b).unwrap(),
        }
    }
}

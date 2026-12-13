//! Zero-knowledge mode of the spine.
//!
//! The plain spine ([`crate::slab`]) commits the table with `BinPcs` and lets every coprocessor
//! reveal its sumcheck messages and its claim values, all functions of the witness. Here:
//!
//! * **Unified single-tree commitment.** The data half (`layout.words()` packed `u64` words),
//!   a compact sparse `b = 1` blinding prefix ([`SPARSE_BLIND_WORDS`] = 32 uniform `u64` words =
//!   2,048 bits at the low end of the `b = 1` half, 0 elsewhere in `b = 1`), the Frigo–shelat
//!   (`ePrint 2026/2770`) trace masks, one-time pad `p_otp`, and every sumcheck mask of the whole
//!   proof ([`MaskBank`]) are committed together in ONE single 1-level `ZK-Ligero(GF2^64)` Octopus
//!   Merkle tree ([`dsig_binfield::zk_ligero`]).
//! * **Security profiles.** Defaults to [`BinZkProfile::Everyday80`] (80 bits QROM at `t = 2^40`:
//!   `32 B` `TurboSHAKE256` Merkle, 20-bit PoW, 191 Ligero queries at rate `1/8`), with
//!   [`BinZkProfile::Standard128`] (128 bits QROM at `t = 2^64`: `48 B` Merkle, 20-bit PoW, 307
//!   Ligero queries) available side-by-side via
//!   [`ZkSlabProver::commit_with_profile`] and [`ZkSlabVerifier::new_with_profile`]. Verifiers
//!   always enforce their configured profile and reject any downgrade attempt.
//! * **Coprocessors** ([`ZkCoProver`] / [`ZkCoVerifier`]) run masked sumchecks
//!   ([`dsig_binfield::zk_sumcheck`]) with the masks the spine hands them, return the mask
//!   values their verifiers read ([`MaskQueries`]), and return claims at points whose
//!   **blinding** coordinates hide the claim value: a [`ZkClaim`] names the coordinate that selects
//!   its blinding bits and the coordinates whose `eq` values must span `GF(2^320)` over `GF(2)`.
//!   Segment-blinded claims are hidden by their segment's own blinding rows; table-blinded claims
//!   by the sparse `b = 1` blinding prefix ([`sparse_table_blinding_holds`]).
//! * **One blinded opening.** All claims are batched by a masked sumcheck of `Σ_x m(x) W(x)`,
//!   `W = Σ_i η^i eq(z_i, ·)`, to one point `ρ`. Neither `m~(ρ)` nor `batch_mask` evaluations are
//!   revealed in the clear: the prover sends `mu_blind = m~(ρ) + p_otp` and proves BOTH
//!   `m~(ρ) + p_otp = mu_blind` (via Frigo–shelat trace bit-packing) AND
//!   `W_batch(ρ) * p_otp + ρ_batch * mask_batch(ρ) = sc_final + W_batch(ρ) * mu_blind` together
//!   with all coprocessor mask queries in ONE single `ZkTraceBitPcs` opening.
//! * **Coprocessors with one implementation** ([`crate::hidden::Coprocessor`], run with
//!   [`ZkSlabProver::run_hidden`]): the coprocessor's transparent prover and verifier, with every
//!   field element it sends under a one-time pad that is a slot of the same mask bank, its checks
//!   as linear queries on the bank, and its claims' values hidden ([`Blinding::Pad`]). Such a
//!   coprocessor has no blinding rows and reads only the data half.

use dsig_binfield::ext::dot2_shared_lhs;
use dsig_binfield::pcs::uniform::{UniformError, UniformPlan};
use dsig_binfield::pcs::{
    self, BinCommitment, BinPcsError, BinPcsProof, BinProverState, BoundStatement, WORD_CLAIM_INDEX_BITS, WordClaim,
};
use dsig_binfield::poly::{StreamingEq, eq_at_index, eq_eval, eq_table};
use dsig_binfield::zk_basefold::{
    self, ZkBaseFoldCommitment, ZkBaseFoldError, ZkBaseFoldProof, ZkBaseFoldTraceParams,
    ZkBaseFoldTraceState, ZkDigest,
};
use dsig_binfield::zk_bitpcs::{self, LANE_VARS};
use dsig_binfield::zk_ligero::{
    self, BinZkProfile, LigeroRoot, TraceLinearQuery, ZkLigeroCommitment, ZkLigeroError, ZkTraceCommitment,
    ZkTraceParams, ZkTraceProof, ZkTraceState,
};
use dsig_binfield::zk_masks::{MaskBank, MaskLayout, SparseQuery, sumcheck_queries};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle};
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinExt, BinTarget, BinTranscript, GF2_64};
use dsig_field::keccak::DIGEST32_BYTES;
use dsig_field::Field;
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::claim_batch::{ClaimBatchProof, prove_claim_batch_hidden, verify_claim_batch_hidden};
use crate::hidden::{ApprovedHidingPayload, Coprocessor, Hid, HiddenProof, Recorder, Tx};
use crate::layout::{Layout, PaddingError, ReservedLayout};

const LABEL_STATEMENT: &[u8] = b"dsig-spine/zk/statement";
const LABEL_PCS_MODE_COSET_BASEFOLD: &[u8] = b"dsig-spine/zk/pcs/coset-basefold/v1";
const LABEL_PCS_MODE_UNIFORM: &[u8] = b"dsig-spine/zk/pcs/uniform/v1";
const LABEL_ROOTS: &[u8] = b"dsig-spine/zk/roots";
const LABEL_RUN: &[u8] = b"dsig-spine/zk/coprocessor";
const LABEL_BATCH: &[u8] = b"dsig-spine/zk/batch";
const LABEL_MU: &[u8] = b"dsig-spine/zk/mu";
/// The label under which [`ZkSlabProver::commit_with_mode`] rekeys the prover's generator.
const LABEL_PROVER_RNG: &[u8] = b"dsig-spine/zk/prover-rng/v1";

/// Polynomial commitment scheme backend for [`ZkSlabProver`] / [`ZkSlabVerifier`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ZkPcsMode {
    /// 1-level `ZK-Ligero(GF2^64)` with Frigo–shelat trace bit-packing (`ZKO2`).
    #[default]
    Ligero,
    /// Disjoint-Coset Interleaved Zero-Knowledge BaseFold (`ZKB1`, polylogarithmic verifier).
    CosetBaseFold,
    /// Single coset `BinPcs` opening with `J = 16` uniform rows, per-row pad blocks, padded claim
    /// batch, and folded bank [`WordClaim`] (`ZKU1`, `hiding.md` §5.3–5.5, §8 item 5).
    Uniform,
}

/// The [`BinTarget`] enforced by [`ZkPcsMode::Uniform`] for a [`BinZkProfile`]:
/// `Everyday80` upgrades to 128-bit classical ROM (`Classical128`, 48-byte digests) and
/// `Standard128` maps to 128-bit QROM (`Qrom128`, 48-byte digests).
#[inline]
pub const fn uniform_target(profile: BinZkProfile) -> BinTarget {
    match profile {
        BinZkProfile::Everyday80 => BinTarget::Classical128,
        BinZkProfile::Standard128 => BinTarget::Qrom128,
    }
}

#[cfg(any(test, feature = "test-tamper"))]
thread_local! {
    static FORCE_GP_FAILS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// Test-only hook: force the next `count` calls to [`ZkPcsMode::Uniform`] opening to return
/// [`ZkSlabError::GeneralPosition`] so callers' header-restart loops can be tested deterministically.
#[cfg(any(test, feature = "test-tamper"))]
#[doc(hidden)]
pub fn set_force_general_position_fails_for_test(count: usize) {
    FORCE_GP_FAILS.set(count);
}

/// Number of uniform `u64` words (2,048 bits) placed at the start of the `b = 1` blinding half
/// (capped at `layout.words()` when `bit_vars < 11`).
pub const SPARSE_BLIND_WORDS: usize = 32;

/// How a claim's value is hidden.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Blinding {
    /// By blinding bits that only this claim reads: `point[coord]` selects them, and the `eq`
    /// values of `point[span]` must span `GF(2^320)`.
    Segment { coord: usize, span: core::ops::Range<usize> },
    /// By the table's sparse `b = 1` blinding prefix.
    Table,
    /// The value is never revealed: the claim is `m~(point) = value + sum_i coeff_i bank[slot_i]`,
    /// with `value` the public part and the bank's slots one-time pads ([`crate::hidden`]).
    Pad(Vec<(usize, BinExt)>),
}

/// `m~(point) = value` on the whole table (`point.len() = data vars + 1`), with how it is hidden
/// (for [`Blinding::Pad`], `value` is the public part of the claimed value).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkClaim {
    pub point: Vec<BinExt>,
    pub value: BinExt,
    pub blind: Blinding,
}

/// The prover's view of the table: the data layout, packed data words (`b = 0` half), and the
/// sparse uniform blinding prefix (`b = 1` half, low `blind_prefix.len() * 64` bits; all
/// remaining `b = 1` positions are identically `false`).
pub struct ZkBits<'a> {
    pub layout: &'a Layout,
    pub data_words: &'a [u64],
    pub blind_prefix: &'a [u64],
}

impl<'a> ZkBits<'a> {
    pub fn new(layout: &'a Layout, data_words: &'a [u64], blind_prefix: &'a [u64]) -> Self {
        Self { layout, data_words, blind_prefix }
    }

    #[inline]
    pub fn bit(&self, position: usize) -> bool {
        let half_bits = 1usize << self.layout.bit_vars();
        if position < half_bits {
            (self.data_words[position / 64] >> (position % 64)) & 1 == 1
        } else {
            let off = position - half_bits;
            let w = off / 64;
            w < self.blind_prefix.len() && ((self.blind_prefix[w] >> (off % 64)) & 1 == 1)
        }
    }

    /// Read a packed 64-bit word from the `b = 0` data half.
    #[inline]
    pub fn data_word(&self, word_idx: usize) -> u64 {
        self.data_words[word_idx]
    }

    /// Variables of the whole table (`layout.bit_vars() + 1`).
    pub fn table_vars(&self) -> usize {
        self.layout.bit_vars() + 1
    }
}

/// What a zero-knowledge coprocessor's prover returns: its proof, its claims, and one
/// [`MaskQueries`] per masked sumcheck.
pub type ZkProved<P> = (P, Vec<ZkClaim>, Vec<MaskQueries>);

/// The proving half of a zero-knowledge coprocessor.
pub trait ZkCoProver {
    type Proof;
    type Error;
    /// Degrees of every round of every masked sumcheck the coprocessor runs, in order.
    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>>;
    /// Prove with one mask per sumcheck (shapes from [`ZkCoProver::mask_degrees`]); return the
    /// proof, the claims, and one [`MaskQueries`] per sumcheck.
    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<Self::Proof>, Self::Error>;
}

/// The verifying half.
pub trait ZkCoVerifier {
    type Proof;
    type Error;
    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>>;
    #[must_use = "returned claims and mask queries must be discharged against the hiding commitments"]
    fn verify_zk(&self, layout: &Layout, proof: &Self::Proof, t: &mut BinTranscript)
    -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), Self::Error>;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkSlabError<E> {
    TableSize,
    ClaimShape,
    /// The opening's commitment is not the one bound before the first challenge.
    Commitment,
    /// The opening's security profile does not match the verifier's required profile.
    ProfileMismatch,
    /// The opening's PCS backend mode does not match the prover/verifier's configured [`ZkPcsMode`].
    PcsModeMismatch,
    /// Two segment-blinded claims read the same blinding region.
    BlindingReused,
    /// A claim's blinding condition fails at its point.
    Blinding,
    /// The coprocessor used a different number of masks or queries than it declared. For a
    /// hiding run ([`ZkSlabProver::run_hidden`]): it did not have its declared shape, or a check
    /// on public values failed; for its prover also: the witness fails one of the coprocessor's
    /// checks, or the replayed verifier's claims are not the prover's.
    Masks,
    Batch,
    /// The logical table failed padding conformance when tiled under [`ZkPcsMode::Uniform`].
    Padding(PaddingError),
    /// The [`UniformPlan`] general-position coin check failed; the prover must redraw fresh
    /// uniform words and restart cleanly from the header's commitment root (item #7).
    GeneralPosition,
    Bit(zk_bitpcs::ZkBitError),
    Pcs(dsig_binfield::BinPcsError),
    Ligero(ZkLigeroError),
    BaseFold(ZkBaseFoldError),
    Coprocessor(E),
}

fn gf2_insert_wide(basis: &mut Vec<(Vec<u64>, usize)>, v: &[BinExt], bits: usize) -> bool {
    let mut x: Vec<u64> = v.iter().flat_map(|e| e.0.iter().map(|g| g.0)).collect();
    for (b, p) in basis.iter() {
        if (x[p / 64] >> (p % 64)) & 1 == 1 {
            x.iter_mut().zip(b).for_each(|(a, c)| *a ^= c);
        }
    }
    if let Some(p) = (0..bits).find(|&p| (x[p / 64] >> (p % 64)) & 1 == 1) {
        for (b, _) in basis.iter_mut() {
            if (b[p / 64] >> (p % 64)) & 1 == 1 {
                b.iter_mut().zip(&x).for_each(|(a, c)| *a ^= c);
            }
        }
        basis.push((x, p));
    }
    basis.len() == bits
}

/// `GF(2)`-rank of a list of vectors of `width` field elements each, as `320 width`-bit vectors.
pub fn gf2_rank_wide(vectors: &[Vec<BinExt>], width: usize) -> usize {
    let bits = 320 * width;
    let mut basis: Vec<(Vec<u64>, usize)> = Vec::with_capacity(bits);
    for v in vectors {
        debug_assert_eq!(v.len(), width);
        if gf2_insert_wide(&mut basis, v, bits) {
            break;
        }
    }
    basis.len()
}

/// Prefix-first streaming joint `GF(2)`-rank check for stacked `{ (eq(z_0, y), ..., eq(z_{t-1}, y)) }_y`:
/// avoids allocating a `2^m` `eq_table` for large `m` while preserving exact rank equivalence.
fn eq_joint_spans_gf320(points: &[&[BinExt]]) -> bool {
    if points.is_empty() {
        return true;
    }
    let m = points[0].len();
    if points.iter().any(|p| p.len() != m) {
        return false;
    }
    let width = points.len();
    let target_bits = 320 * width;
    if m < 63 && (1usize << m) < target_bits {
        return false;
    }
    let prefix_vars = m.min((target_bits.next_power_of_two().trailing_zeros() as usize + 1).max(10));
    let lo_tables: Vec<Vec<BinExt>> = points.iter().map(|z| eq_table(&z[..prefix_vars])).collect();
    let hi_vars = m - prefix_vars;
    let max_slices: usize = if hi_vars >= 20 { 1 << 20 } else { 1usize << hi_vars };
    let mut basis: Vec<(Vec<u64>, usize)> = Vec::with_capacity(target_bits);
    let mut row = vec![BinExt::ZERO; width];
    for y_hi in 0..max_slices {
        let scales: Vec<BinExt> = points.iter().map(|z| eq_at_index(&z[prefix_vars..], y_hi)).collect();
        if scales.iter().all(|&s| s == BinExt::ZERO) {
            continue;
        }
        for y_lo in 0..(1usize << prefix_vars) {
            for (slot, (t, &sc)) in row.iter_mut().zip(lo_tables.iter().zip(&scales)) {
                *slot = t[y_lo] * sc;
            }
            if gf2_insert_wide(&mut basis, &row, target_bits) {
                return true;
            }
        }
    }
    false
}

/// A segment-blinded claim's condition.
pub fn segment_blinding_holds(point: &[BinExt], coord: usize, span: &core::ops::Range<usize>) -> bool {
    coord < point.len()
        && span.start <= span.end
        && span.end <= point.len()
        && !span.contains(&coord)
        && point[coord] != BinExt::ZERO
        && zk_bitpcs::eq_spans_gf320(&point[span.clone()])
}

/// Legacy joint condition for table-blinded claims with a full random `b = 1` half and lane openings.
///
/// This dense predicate needs the final batch point `rho`, so it was never part of `check_regions`.
/// The current sparse-prefix slab has no dense table mode: prover opening and verifier finish call
/// [`sparse_table_blinding_holds`] instead. Dense `zk_bitpcs` users with only the lane opening enforce
/// [`zk_bitpcs::blinding_spans`] directly; applying this joint predicate to a sparse table would assert
/// randomness outside the actual prefix and would not establish hiding.
pub fn table_blinding_holds(points: &[&[BinExt]], rho: &[BinExt]) -> bool {
    let n = rho.len();
    if !zk_bitpcs::blinding_spans(rho) {
        return false;
    }
    if points.is_empty() {
        return true;
    }
    for z in points {
        if z.len() != n || z[n - 1] == BinExt::ZERO || eq_table(&z[..LANE_VARS])[0] == BinExt::ZERO {
            return false;
        }
    }
    let mut spans: Vec<&[BinExt]> = Vec::with_capacity(points.len() + 1);
    spans.push(&rho[LANE_VARS..n - 1]);
    spans.extend(points.iter().map(|z| &z[LANE_VARS..n - 1]));
    eq_joint_spans_gf320(&spans)
}

/// Sparse `b = 1` blinding prefix rank condition for `Blinding::Table` claims:
/// when `points` is empty, no table-blinded claim reads `b = 1` (since `mu_blind = m~(rho) + p_otp`
/// is hidden by `p_otp`), so it holds unconditionally; otherwise every point must give nonzero
/// weight to the `b = 1` prefix (`0 .. 2^blind_vars`) and the stacked `eq(z[..blind_vars], ·)`
/// vectors must have full `GF(2)`-rank `320 * points.len()`.
pub fn sparse_table_blinding_holds(points: &[&[BinExt]], table_vars: usize, blind_words: usize) -> bool {
    if points.is_empty() {
        return true;
    }
    if !blind_words.is_power_of_two() || blind_words == 0 {
        return false;
    }
    let blind_vars = 6 + blind_words.trailing_zeros() as usize;
    if blind_vars >= table_vars {
        return false;
    }
    for z in points {
        if z.len() != table_vars
            || z[table_vars - 1] == BinExt::ZERO
            || eq_at_index(&z[blind_vars..table_vars - 1], 0) == BinExt::ZERO
        {
            return false;
        }
    }
    let spans: Vec<&[BinExt]> = points.iter().map(|z| &z[..blind_vars]).collect();
    eq_joint_spans_gf320(&spans)
}

/// The blinding region a segment-blinded claim reads, as a sub-cube: every coordinate outside
/// the span is fixed (the blinding coordinate to `1`, the others to the claim point's value there,
/// which must be a bit). `None` for a table-blinded claim; `Err` if the blinding coordinate or
/// span is out of bounds, empty/inverted, or overlapping, or if a fixed coordinate is not a bit.
#[allow(clippy::result_unit_err)]
pub fn region(c: &ZkClaim) -> Result<Option<Vec<(usize, bool)>>, ()> {
    match &c.blind {
        Blinding::Segment { coord, span } => {
            if !(*coord < c.point.len()
                && span.start < span.end
                && span.end <= c.point.len()
                && !span.contains(coord))
            {
                return Err(());
            }
            let mut fixed = vec![(*coord, true)];
            for (i, &x) in c.point.iter().enumerate() {
                if span.contains(&i) || i == *coord {
                    continue;
                }
                match x {
                    x if x == BinExt::ZERO => fixed.push((i, false)),
                    x if x == BinExt::ONE => fixed.push((i, true)),
                    _ => return Err(()),
                }
            }
            Ok(Some(fixed))
        }
        Blinding::Table | Blinding::Pad(_) => Ok(None),
    }
}

/// Two sub-cubes share a point iff no coordinate is fixed to different bits in them.
fn overlap(a: &[(usize, bool)], b: &[(usize, bool)]) -> bool {
    a.iter().all(|&(i, x)| b.iter().all(|&(j, y)| i != j || x == y))
}

/// Check that segment-blinded claims never overlap another claim's blinding region and that any
/// shared blinding region has full joint `GF(2)`-rank `320 * t`.
pub fn check_regions<E>(earlier: &[ZkClaim], claims: &[ZkClaim]) -> Result<(), ZkSlabError<E>> {
    // (region, support, the claims' points restricted to the span)
    type FixedCoords = Vec<(usize, bool)>;
    type RegionGroup = (FixedCoords, FixedCoords, Vec<Vec<BinExt>>);
    let mut groups: Vec<RegionGroup> = Vec::new();
    for c in earlier.iter().chain(claims) {
        let Some(r) = region(c).map_err(|_| ZkSlabError::Blinding)? else { continue };
        let Blinding::Segment { span, .. } = &c.blind else { continue };
        if c.point.is_empty() || !r.contains(&(c.point.len() - 1, false)) {
            return Err(ZkSlabError::Blinding);
        }
        let support = r[1..].to_vec();
        let local = c.point[span.clone()].to_vec();
        if let Some(g) = groups.iter_mut().find(|g| g.0 == r) {
            g.2.push(local);
            if !group_blinding_holds(&g.2) {
                return Err(ZkSlabError::BlindingReused);
            }
            continue;
        }
        if groups.iter().any(|(q, s, _)| overlap(&support, q) || overlap(s, &r)) {
            return Err(ZkSlabError::BlindingReused);
        }
        groups.push((r, support, vec![local]));
    }
    Ok(())
}

/// Claims on one region, given by their points on the region's span: the stacked `eq` vectors
/// have `GF(2)`-rank `320 t`.
pub fn group_blinding_holds(points: &[Vec<BinExt>]) -> bool {
    if points.is_empty() {
        return true;
    }
    let slices: Vec<&[BinExt]> = points.iter().map(Vec::as_slice).collect();
    eq_joint_spans_gf320(&slices)
}

/// Check that every claim has length `table_vars` and satisfies its segment blinding condition.
pub fn check_claims<E>(claims: &[ZkClaim], table_vars: usize) -> Result<(), ZkSlabError<E>> {
    for c in claims {
        if c.point.len() != table_vars {
            return Err(ZkSlabError::ClaimShape);
        }
        if let Blinding::Segment { coord, span } = &c.blind
            && !segment_blinding_holds(&c.point, *coord, span)
        {
            return Err(ZkSlabError::Blinding);
        }
    }
    Ok(())
}

/// The masked batching sumcheck's witness: `m · W` over the table (`data_words` in `b = 0`,
/// `blind_prefix` at the low end of `b = 1`, zero elsewhere in `b = 1`), with
/// `W = sum_i eta^i eq(z_i, ·)`.
///
/// The six bit-in-word rounds never build `m` or `W`. With `r` the challenges bound so far and
/// `coef_i = eta^i prod_{t < k} eq(z_i[t], r_t)`, round `k`'s message is
/// `g(c) = sum_i coef_i eq(z_i[k], c) S_i(c)`, where
/// `S_i(c) = sum_{word} eq(z_i[6..], word) sum_{u, y} eq(r, u) eq(z_i[k+1..6], y) m(u + c 2^k + y 2^(k+1))`
/// is linear in `m`, so `S_i(X) = (1 + X) S_i(0) + X S_i(1)`: two scalars per claim, read from each
/// nonzero word through byte lookup tables. After the sixth bind `m` and `W` are materialized at
/// one entry per word (`2^(n - 6)`) and the remaining rounds fold them.
struct BatchOracle<'a> {
    bits: crate::bit_stream::PackedBits<'a>,
    /// `(eta^i, z_i)` per claim.
    claims: Vec<(BinExt, &'a [BinExt])>,
    rho: Vec<BinExt>,
    /// `(W, m)` once six variables are bound.
    dense: Option<crate::bit_stream::DenseOracle>,
}

impl<'a> BatchOracle<'a> {
    fn new(data_words: &'a [u64], blind_prefix: &'a [u64], claims: &'a [ZkClaim], eta: BinExt) -> Self {
        let n = claims[0].point.len();
        assert!(n > LANE_VARS);
        let half_words = 1usize << (n - 1 - LANE_VARS);
        assert_eq!(data_words.len(), half_words);
        let bits = crate::bit_stream::PackedBits::with_tail(data_words, half_words, blind_prefix, 2 * half_words);
        let mut pow = BinExt::ONE;
        let claims = claims
            .iter()
            .map(|c| {
                let out = (pow, c.point.as_slice());
                pow *= eta;
                out
            })
            .collect();
        Self { bits, claims, rho: Vec::with_capacity(LANE_VARS), dense: None }
    }

    /// `coef_i` of the claims for the challenges bound so far.
    fn coefs(&self) -> Vec<BinExt> {
        self.claims
            .iter()
            .map(|&(pow, z)| self.rho.iter().zip(z).fold(pow, |acc, (&r, &zt)| acc * (BinExt::ONE ^ zt ^ r)))
            .collect()
    }

    fn streamed_round(&self) -> Vec<BinExt> {
        let k = self.rho.len();
        let half = 1usize << k;
        let eq_pref = eq_table(&self.rho);
        // Per claim: the lookup tables of `S_i(0)`, `S_i(1)` within a word, and `eq(z_i[6..], ·)`.
        let per_claim: Vec<([crate::bit_stream::ByteLut; 2], StreamingEq)> = self
            .claims
            .iter()
            .map(|&(_, z)| {
                let eq_y = eq_table(&z[k + 1..LANE_VARS]);
                let mut wt = [[BinExt::ZERO; 64]; 2];
                for (y, &ey) in eq_y.iter().enumerate() {
                    for (c, wc) in wt.iter_mut().enumerate() {
                        for u in 0..half {
                            wc[u + c * half + (y << (k + 1))] = eq_pref[u] * ey;
                        }
                    }
                }
                let luts = [crate::bit_stream::ByteLut::new(&wt[0]), crate::bit_stream::ByteLut::new(&wt[1])];
                (luts, StreamingEq::new(&z[LANE_VARS..]))
            })
            .collect();
        let lo_len = per_claim[0].1.lo_len();
        let nonzero = self.bits.nonzero_end();
        let n_blocks = nonzero.div_ceil(lo_len);
        let bits = self.bits;
        let s = par::fold_range(
            n_blocks,
            1,
            || vec![[BinExt::ZERO; 2]; per_claim.len()],
            |mut acc, blk| {
                const DOT_BATCH: usize = 64;
                let base = blk * lo_len;
                let end = (base + lo_len).min(nonzero);
                let mut nz_offs = [0u16; 1024];
                let mut nz_words = [0u64; 1024];
                let mut nz = 0usize;
                for w in base..end {
                    let v = bits.word(w);
                    if v != 0 {
                        nz_offs[nz] = (w - base) as u16;
                        nz_words[nz] = v;
                        nz += 1;
                    }
                }
                if nz == 0 {
                    return acc;
                }
                let mut c_buf = [BinExt::ZERO; DOT_BATCH];
                let mut v0_buf = [BinExt::ZERO; DOT_BATCH];
                let mut v1_buf = [BinExt::ZERO; DOT_BATCH];
                for ((luts, stream), out) in per_claim.iter().zip(acc.iter_mut()) {
                    let scale = stream.block_scale(blk);
                    if scale == BinExt::ZERO {
                        continue;
                    }
                    let lo = stream.lo_table();
                    let mut part = [BinExt::ZERO; 2];
                    let mut pos = 0usize;
                    while pos < nz {
                        let take = DOT_BATCH.min(nz - pos);
                        let mut k = 0usize;
                        while k + 8 <= take {
                            let w8: [u64; 8] = core::array::from_fn(|j| nz_words[pos + k + j]);
                            let (o0, o1) = crate::bit_stream::ByteLut::eval8_pair(&luts[0], &luts[1], &w8);
                            for j in 0..8 {
                                c_buf[k + j] = lo[nz_offs[pos + k + j] as usize];
                            }
                            v0_buf[k..k + 8].copy_from_slice(&o0);
                            v1_buf[k..k + 8].copy_from_slice(&o1);
                            k += 8;
                        }
                        if k < take {
                            let rem = take - k;
                            let mut w8 = [0u64; 8];
                            w8[..rem].copy_from_slice(&nz_words[pos + k..pos + take]);
                            let (o0, o1) = crate::bit_stream::ByteLut::eval8_pair(&luts[0], &luts[1], &w8);
                            for j in 0..rem {
                                c_buf[k + j] = lo[nz_offs[pos + k + j] as usize];
                            }
                            v0_buf[k..take].copy_from_slice(&o0[..rem]);
                            v1_buf[k..take].copy_from_slice(&o1[..rem]);
                        }
                        let [p0, p1] = dot2_shared_lhs(&c_buf[..take], &v0_buf[..take], &v1_buf[..take]);
                        part[0] ^= p0;
                        part[1] ^= p1;
                        pos += take;
                    }
                    out[0] ^= scale * part[0];
                    out[1] ^= scale * part[1];
                }
                acc
            },
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    x[0] ^= y[0];
                    x[1] ^= y[1];
                }
                a
            },
        );
        let (mut g0, mut g1, mut gx) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for ((&coef, &(_, z)), [s0, s1]) in self.coefs().iter().zip(&self.claims).zip(s) {
            let zk = z[k];
            let (e0, e1) = (BinExt::ONE ^ zk, zk);
            g0 ^= coef * e0 * s0;
            g1 ^= coef * e1 * s1;
            let ex = e0 ^ (e0 ^ e1).mul_node(2);
            let sx = s0 ^ (s0 ^ s1).mul_node(2);
            gx ^= coef * ex * sx;
        }
        vec![g0, g1, gx]
    }

    fn materialize(&mut self) {
        let eq6 = eq_table(&self.rho);
        let lut = crate::bit_stream::ByteLut::new(eq6.as_slice().try_into().expect("six bound variables"));
        let bits = self.bits;
        let words = bits.words();
        let nonzero = bits.nonzero_end();
        let mut m = vec![BinExt::ZERO; words];
        par::for_each_chunk_mut(&mut m[..nonzero], 1 << 12, |off, part| {
            let mut i = 0usize;
            while i + 8 <= part.len() {
                let w8: [u64; 8] = core::array::from_fn(|k| bits.word(off + i + k));
                if (w8[0] | w8[1] | w8[2] | w8[3] | w8[4] | w8[5] | w8[6] | w8[7]) != 0 {
                    part[i..i + 8].copy_from_slice(&lut.eval8(&w8));
                }
                i += 8;
            }
            while i < part.len() {
                let v = bits.word(off + i);
                if v != 0 {
                    part[i] = lut.eval(v);
                }
                i += 1;
            }
        });
        let mut w = vec![BinExt::ZERO; words];
        for (coef, &(_, z)) in self.coefs().into_iter().zip(&self.claims) {
            StreamingEq::new(&z[LANE_VARS..]).accumulate_scaled(&mut w, coef);
        }
        self.dense = Some(crate::bit_stream::DenseOracle::new(w, m));
    }

    /// `m~(rho)` once every variable is bound.
    fn final_m(&self) -> BinExt {
        self.dense
            .as_ref()
            .and_then(crate::bit_stream::DenseOracle::final_m)
            .expect("the batch sumcheck binds every variable")
    }
}

impl RoundOracle for BatchOracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        assert_eq!(degree, 2);
        match &mut self.dense {
            Some(d) => d.round_evals(),
            None => self.streamed_round(),
        }
    }

    fn bind(&mut self, r: BinExt) {
        if let Some(d) = &mut self.dense {
            d.bind(r);
            return;
        }
        self.rho.push(r);
        if self.rho.len() == LANE_VARS {
            self.materialize();
        }
    }
}

fn batch_value(claims: &[ZkClaim], eta: BinExt) -> BinExt {
    claims.iter().rev().fold(BinExt::ZERO, |acc, claim| acc * eta + claim.value)
}

/// The hidden part of the batched claim: `sum_i eta^i` times claim `i`'s pads ([`Blinding::Pad`]).
fn batch_pads(claims: &[ZkClaim], eta: BinExt) -> Vec<(usize, BinExt)> {
    let mut acc = Hid::from(BinExt::ZERO);
    let mut pow = BinExt::ONE;
    for c in claims {
        if let Blinding::Pad(terms) = &c.blind {
            acc = acc + Hid { c: BinExt::ZERO, terms: terms.clone() } * pow;
        }
        pow *= eta;
    }
    acc.terms
}

/// What a degree-2 sumcheck's reduced claim carries of its initial claim: each round's next claim
/// is `p(r) = L_1(r) (claim - p(0)) + ...`, so the initial claim enters with `prod_k L_1(r_k)`.
fn batch_carry(point: &[BinExt]) -> BinExt {
    let unit = [BinExt::ZERO, BinExt::ONE, BinExt::ZERO];
    point.iter().fold(BinExt::ONE, |acc, &r| acc * dsig_field::poly::interpolate_at(&unit, r))
}

/// Masked degree-2 batching sumcheck proof that keeps `mask_batch(rho)` hidden (never revealing
/// individual `mask_evals`): the verifier combines `W_batch(rho) * p_otp + rho_batch * mask_batch(rho)
/// == sc_final + W_batch(rho) * mu_blind` into one linear query on the unified commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchSumcheckProof {
    pub mask_sum: BinExt,
    pub rounds: Vec<[BinExt; 2]>,
}

impl BatchSumcheckProof {
    pub fn byte_len(&self) -> usize {
        BIN_EXT_BYTES + COUNT_BYTES + self.rounds.len() * (2 * BIN_EXT_BYTES)
    }

    fn write_to(&self, w: &mut Writer) {
        w.ext(self.mask_sum);
        w.count(self.rounds.len());
        for r in &self.rounds {
            w.exts(r);
        }
    }

    fn read_from(r: &mut Reader<'_>) -> Option<Self> {
        let mask_sum = r.ext()?;
        let n_rounds = r.count_within(64, 2 * BIN_EXT_BYTES)?;
        let flat = r.exts(2 * n_rounds)?;
        let rounds = flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        Some(Self { mask_sum, rounds })
    }
}

/// `claim` is the public part of the batched claim (absorbed); `hidden` its hidden part, which the
/// round polynomials' true sum includes.
fn prove_batch_sumcheck(
    claim: BinExt,
    hidden: BinExt,
    witness: &mut impl RoundOracle,
    mask: &Char2Mask,
    label: &[u8],
    t: &mut BinTranscript,
) -> (BatchSumcheckProof, Vec<BinExt>, BinExt, BinExt) {
    let n = mask.vars();
    let mask_sum = mask.hypercube_sum();
    t.absorb_ext(b"zk-sumcheck/claim", &[claim]);
    t.absorb_ext(b"zk-sumcheck/mask-sum", &[mask_sum]);
    let rho_batch = t.challenge_ext();
    let mut running = claim + hidden + rho_batch * mask_sum;
    let mut mp = zk_sumcheck::MaskedProver::new(mask, rho_batch);
    let mut rounds = Vec::with_capacity(n);
    let mut point = Vec::with_capacity(n);
    for _ in 0..n {
        let w = witness.round_evals(2);
        let m = mp.round_evals();
        let full = [w[0] + m[0], w[1] + m[1], w[2] + m[2]];
        debug_assert_eq!(full[0] + full[1], running);
        let msg = [full[0], full[2]];
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        running = dsig_field::poly::interpolate_at(&full, r);
        witness.bind(r);
        mp.bind(r);
        rounds.push(msg);
        point.push(r);
    }
    (BatchSumcheckProof { mask_sum, rounds }, point, rho_batch, running)
}

fn verify_batch_sumcheck(
    claim: BinExt,
    proof: &BatchSumcheckProof,
    n: usize,
    label: &[u8],
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, BinExt, BinExt)> {
    if n == 0 || proof.rounds.len() != n {
        return None;
    }
    t.absorb_ext(b"zk-sumcheck/claim", &[claim]);
    t.absorb_ext(b"zk-sumcheck/mask-sum", &[proof.mask_sum]);
    let rho_batch = t.challenge_ext();
    let mut running = claim + rho_batch * proof.mask_sum;
    let mut point = Vec::with_capacity(n);
    for &msg in &proof.rounds {
        let evals = dsig_field::sumcheck::decode_round_evals(running, &msg, 2)?;
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        running = dsig_field::poly::interpolate_at(&evals, r);
        point.push(r);
    }
    Some((point, rho_batch, running))
}

/// Build the single linear query `w_rho * p_otp + rho_batch * mask_batch(rho) = sc_final + w_rho * mu_blind`.
/// With hidden claims ([`Blinding::Pad`]), `sc_final` is the reduced claim of the public part and
/// the query gains `carry * pads`, the hidden part as the sumcheck carries it ([`batch_carry`]).
#[allow(clippy::too_many_arguments)]
fn batch_otp_mask_query(
    batch_layout: &MaskLayout,
    rho: &[BinExt],
    rho_batch: BinExt,
    w_rho: BinExt,
    sc_final: BinExt,
    mu_blind: BinExt,
    pads: &[(usize, BinExt)],
) -> TraceLinearQuery {
    let n = rho.len();
    debug_assert_eq!(batch_layout.offsets.len(), n);
    let mut suffix = vec![BinExt::ONE; n + 1];
    for k in (0..n).rev() {
        suffix[k] = suffix[k + 1] * rho[k];
    }
    let mut mask_terms = Vec::with_capacity(3 * n);
    let mut prefix = BinExt::ONE;
    for k in 0..n {
        let off = batch_layout.offsets[k];
        let d = batch_layout.degrees[k];
        let w = rho_batch * prefix * suffix[k + 1];
        let mut pow = BinExt::ONE;
        for c in 0..=d {
            mask_terms.push((off + c, w * pow));
            pow *= rho[k];
        }
        prefix *= rho[k];
    }
    if !pads.is_empty() {
        let carry = batch_carry(rho);
        mask_terms.extend(pads.iter().map(|&(slot, k)| (slot, carry * k)));
    }
    TraceLinearQuery {
        p_otp_coeff: w_rho,
        mask_terms,
        value: sc_final ^ (w_rho * mu_blind),
    }
}

/// The proof's unified zero-knowledge opening part.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkOpening {
    pub profile: BinZkProfile,
    pub commitment: ZkTraceCommitment,
    pub batch: BatchSumcheckProof,
    /// `mu_blind = m~(rho) + p_otp` (one-time-pad blinded evaluation at `rho`).
    pub mu_blind: BinExt,
    pub trace: ZkTraceProof,
}

impl ZkOpening {
    const WIRE_TAG: &'static [u8; 4] = b"ZKO2";

    #[inline]
    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }

    #[inline]
    pub fn commitment_root(&self) -> &[u8] {
        self.commitment.root_bytes()
    }

    pub fn byte_len(&self) -> usize {
        COUNT_BYTES
            + COUNT_BYTES
            + self.commitment.0.root.byte_len()
            + self.batch.byte_len()
            + BIN_EXT_BYTES
            + self.trace.byte_len()
    }

    /// Canonical bounded little-endian word encoding of a zero-knowledge spine opening (`ZKO2`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.byte_len());
        w.tag(Self::WIRE_TAG);
        w.flag(self.profile.id());
        match self.commitment.0.root {
            LigeroRoot::D32(d) => w.part(&d),
            LigeroRoot::D48(d) => w.digest(&d),
        }
        self.batch.write_to(&mut w);
        w.ext(self.mu_blind);
        w.part(&self.trace.to_bytes());
        let out = w.finish();
        debug_assert_eq!(out.len(), self.byte_len());
        out
    }

    /// Decode one complete zero-knowledge spine opening, checking every length prefix against
    /// remaining wire bytes before allocating.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(Self::WIRE_TAG)?;
        let profile = BinZkProfile::from_id(r.flag()?)?;
        let root = match profile {
            BinZkProfile::Everyday80 => LigeroRoot::D32(r.part(DIGEST32_BYTES)?.try_into().ok()?),
            BinZkProfile::Standard128 => LigeroRoot::D48(r.digest()?),
        };
        let commitment = ZkTraceCommitment(ZkLigeroCommitment { profile, root });
        let batch = BatchSumcheckProof::read_from(&mut r)?;
        let mu_blind = r.ext()?;
        let trace = ZkTraceProof::from_bytes(r.rest())?;
        if trace.ligero.digest_bytes as usize != profile.digest_bytes() {
            return None;
        }
        Some(Self { profile, commitment, batch, mu_blind, trace })
    }
}

/// The proof's unified zero-knowledge opening backed by Disjoint-Coset Interleaved ZK BaseFold (`ZKB1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkCosetBaseFoldOpening {
    pub profile: BinZkProfile,
    pub commitment: ZkBaseFoldCommitment,
    pub batch: BatchSumcheckProof,
    /// `mu_blind = m~(rho) ^ p_otp` (one-time-pad blinded evaluation at `rho`).
    pub mu_blind: BinExt,
    pub basefold: ZkBaseFoldProof,
}

impl ZkCosetBaseFoldOpening {
    const WIRE_TAG: &'static [u8; 4] = b"ZKB1";

    #[inline]
    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }

    #[inline]
    pub fn commitment_root(&self) -> &[u8] {
        self.commitment.root.as_bytes()
    }

    pub fn byte_len(&self) -> usize {
        COUNT_BYTES
            + COUNT_BYTES
            + self.commitment.root.as_bytes().len()
            + self.batch.byte_len()
            + BIN_EXT_BYTES
            + self.basefold.byte_len()
    }

    /// Canonical bounded little-endian word encoding of a `CosetZkBaseFold` slab opening (`ZKB1`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(self.byte_len());
        w.tag(Self::WIRE_TAG);
        w.flag(self.profile.id());
        match self.commitment.root {
            ZkDigest::D32(d) => w.part(&d),
            ZkDigest::D48(d) => w.digest(&d),
        }
        self.batch.write_to(&mut w);
        w.ext(self.mu_blind);
        w.part(&self.basefold.to_bytes());
        let out = w.finish();
        debug_assert_eq!(out.len(), self.byte_len());
        out
    }

    /// Decode one `CosetZkBaseFold` slab opening (`ZKB1`), checking every length prefix against
    /// remaining wire bytes before allocating.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(Self::WIRE_TAG)?;
        let profile = BinZkProfile::from_id(r.flag()?)?;
        let root = match profile {
            BinZkProfile::Everyday80 => ZkDigest::D32(r.part(DIGEST32_BYTES)?.try_into().ok()?),
            BinZkProfile::Standard128 => ZkDigest::D48(r.digest()?),
        };
        let commitment = ZkBaseFoldCommitment { profile, root };
        let batch = BatchSumcheckProof::read_from(&mut r)?;
        let mu_blind = r.ext()?;
        let basefold = ZkBaseFoldProof::from_bytes(r.rest())?;
        if basefold.profile != profile {
            return None;
        }
        Some(Self { profile, commitment, batch, mu_blind, basefold })
    }
}

/// The proof's single-opening hiding proof backed by [`UniformPlan`] (`ZKU1`): one coset `BinPcs`
/// commitment over the placed data pieces, mask bank, and uniform pads/rows, one padded
/// [`ClaimBatchProof`], and one [`BinPcsProof`] proving both the batched evaluation claim and the
/// folded bank [`WordClaim`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkUniformOpening {
    pub profile: BinZkProfile,
    pub commitment: BinCommitment,
    pub batch: ClaimBatchProof,
    pub pcs: BinPcsProof,
}

impl ZkUniformOpening {
    const WIRE_TAG: &'static [u8; 4] = b"ZKU1";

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
            + BIN_DIGEST_BYTES
            + COUNT_BYTES
            + self.batch.byte_len()
            + self.pcs.to_bytes().len()
    }

    /// Canonical bounded little-endian word encoding of a `Uniform` hiding slab opening (`ZKU1`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let pcs_bytes = self.pcs.to_bytes();
        let mut w = Writer::with_capacity(
            COUNT_BYTES + COUNT_BYTES + BIN_DIGEST_BYTES + COUNT_BYTES + self.batch.byte_len() + pcs_bytes.len(),
        );
        w.tag(Self::WIRE_TAG);
        w.flag(self.profile.id());
        w.digest(&self.commitment.root);
        w.count(self.batch.rounds.len());
        self.batch.write_to(&mut w);
        w.part(&pcs_bytes);
        w.finish()
    }

    /// Decode one `Uniform` hiding slab opening (`ZKU1`), checking every length prefix against
    /// remaining wire bytes before allocating.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(Self::WIRE_TAG)?;
        let profile = BinZkProfile::from_id(r.flag()?)?;
        let commitment = BinCommitment { root: r.digest()? };
        let rounds = r.count()?;
        if !(1..=40).contains(&rounds) {
            return None;
        }
        let batch = ClaimBatchProof::read_from(&mut r, rounds)?;
        let pcs = BinPcsProof::from_bytes(r.rest())?;
        Some(Self { profile, commitment, batch, pcs })
    }
}

/// Unified zero-knowledge slab opening across [`ZkPcsMode::Ligero`] (`ZKO2`),
/// [`ZkPcsMode::CosetBaseFold`] (`ZKB1`), and [`ZkPcsMode::Uniform`] (`ZKU1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkSlabOpening {
    Ligero(ZkOpening),
    CosetBaseFold(ZkCosetBaseFoldOpening),
    Uniform(ZkUniformOpening),
}

impl ZkSlabOpening {
    #[inline]
    pub const fn mode(&self) -> ZkPcsMode {
        match self {
            Self::Ligero(_) => ZkPcsMode::Ligero,
            Self::CosetBaseFold(_) => ZkPcsMode::CosetBaseFold,
            Self::Uniform(_) => ZkPcsMode::Uniform,
        }
    }

    #[inline]
    pub fn profile(&self) -> BinZkProfile {
        match self {
            Self::Ligero(o) => o.profile(),
            Self::CosetBaseFold(o) => o.profile(),
            Self::Uniform(o) => o.profile(),
        }
    }

    #[inline]
    pub fn commitment_root(&self) -> &[u8] {
        match self {
            Self::Ligero(o) => o.commitment_root(),
            Self::CosetBaseFold(o) => o.commitment_root(),
            Self::Uniform(o) => o.commitment_root(),
        }
    }

    /// Byte length of the claim-batching sum-check proof inside this opening.
    #[inline]
    pub fn batch_byte_len(&self) -> usize {
        match self {
            Self::Ligero(o) => o.batch.byte_len(),
            Self::CosetBaseFold(o) => o.batch.byte_len(),
            Self::Uniform(o) => o.batch.byte_len(),
        }
    }

    pub fn byte_len(&self) -> usize {
        match self {
            Self::Ligero(o) => o.byte_len(),
            Self::CosetBaseFold(o) => o.byte_len(),
            Self::Uniform(o) => o.byte_len(),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::Ligero(o) => o.to_bytes(),
            Self::CosetBaseFold(o) => o.to_bytes(),
            Self::Uniform(o) => o.to_bytes(),
        }
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        if r.optional_tag(ZkOpening::WIRE_TAG) {
            ZkOpening::from_bytes(bytes).map(Self::Ligero)
        } else if r.optional_tag(ZkCosetBaseFoldOpening::WIRE_TAG) {
            ZkCosetBaseFoldOpening::from_bytes(bytes).map(Self::CosetBaseFold)
        } else if r.optional_tag(ZkUniformOpening::WIRE_TAG) {
            ZkUniformOpening::from_bytes(bytes).map(Self::Uniform)
        } else {
            None
        }
    }
}

/// A hiding run's claims on the logical table: under `Ligero`/`CosetBaseFold` (`with_blind_half`),
/// appends the `b = 0` blinding coordinate; under `Uniform`, keeps the logical point as is.
fn pad_claims(hidden: Vec<(Vec<BinExt>, Hid)>, with_blind_half: bool) -> Vec<ZkClaim> {
    hidden
        .into_iter()
        .map(|(mut point, v)| {
            if with_blind_half {
                point.push(BinExt::ZERO);
            }
            ZkClaim { point, value: v.c, blind: Blinding::Pad(v.terms) }
        })
        .collect()
}

/// Total number of `BinExt` mask slots required by all coprocessors (excluding the batch mask).
fn cop_mask_slots(shapes: &[Vec<Vec<usize>>]) -> usize {
    shapes.iter().flatten().flatten().map(|d| d + 1).sum()
}

/// Total number of `BinExt` mask slots required by all coprocessors plus the batching sumcheck.
fn total_mask_slots(shapes: &[Vec<Vec<usize>>], table_vars: usize) -> usize {
    cop_mask_slots(shapes) + 3 * table_vars
}

/// Resolve the smallest 128-bit hiding [`UniformPlan`] (`J = 16`) and [`ReservedLayout`] that fit
/// `layout`'s pieces plus `5 * (cop_slots + 2 * bit_vars)` mask-bank words outside the plan's
/// reserved blocks, with the bank's index bits within [`WORD_CLAIM_INDEX_BITS`].
pub fn resolve_uniform_plan(
    layout: &Layout,
    cop_slots: usize,
    target: BinTarget,
) -> Result<(UniformPlan, ReservedLayout), ZkSlabError<core::convert::Infallible>> {
    let min_bits = layout.committed_vars().max(19);
    for bv in min_bits..=40 {
        let Ok(plan) = UniformPlan::for_slab_128(bv, target) else {
            continue;
        };
        let total_slots = cop_slots.checked_add(2 * bv).ok_or(ZkSlabError::TableSize)?;
        let bank_words = total_slots.checked_mul(5).ok_or(ZkSlabError::TableSize)?;
        let Ok(reserved) = layout.place_with_reserved(bv, &plan.reserved_blocks(), bank_words) else {
            continue;
        };
        if reserved.bank_index_mask().count_ones() <= WORD_CLAIM_INDEX_BITS {
            return Ok((plan, reserved));
        }
    }
    Err(ZkSlabError::TableSize)
}

/// Fold every bank linear query (`SparseQuery`) by powers of one transcript challenge `lambda` into
/// a single [`WordClaim`] over table-word indices: bank slot `j`, limb `l` enters at weight
/// `coeff_j * Y^l`.
fn fold_bank_queries(
    reserved: &ReservedLayout,
    num_slots: usize,
    queries: &[SparseQuery],
    t: &mut BinTranscript,
) -> Result<Option<WordClaim>, ZkSlabError<core::convert::Infallible>> {
    if queries.is_empty() {
        return Ok(None);
    }
    let lambda = t.challenge_ext();
    let mut slot_coeffs = vec![BinExt::ZERO; num_slots];
    let mut value = BinExt::ZERO;
    let mut pow = BinExt::ONE;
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
    let mut terms = Vec::with_capacity(num_slots * 5);
    for (slot, &coeff) in slot_coeffs.iter().enumerate() {
        if coeff == BinExt::ZERO {
            continue;
        }
        let mut w = coeff;
        for limb in 0..5 {
            terms.push((reserved.bank_word_index(5 * slot + limb), w));
            w = w.mul_y();
        }
    }
    if terms.is_empty() {
        return if value == BinExt::ZERO { Ok(None) } else { Err(ZkSlabError::Masks) };
    }
    Ok(Some(WordClaim { terms, value }))
}

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

struct UniformProverState {
    plan: UniformPlan,
    reserved: ReservedLayout,
    bound: BoundStatement,
    /// Committed table in table-index order (data pieces + mask bank + uniform words), read by
    /// the hiding claim batch.
    committed_table: Vec<u64>,
    pcs_state: BinProverState,
}

enum ZkSlabPcsState {
    Ligero(ZkTraceState),
    CosetBaseFold(ZkBaseFoldTraceState),
    Uniform(Box<UniformProverState>),
}

impl ZkSlabPcsState {
    #[inline]
    const fn mode(&self) -> ZkPcsMode {
        match self {
            Self::Ligero(_) => ZkPcsMode::Ligero,
            Self::CosetBaseFold(_) => ZkPcsMode::CosetBaseFold,
            Self::Uniform(_) => ZkPcsMode::Uniform,
        }
    }

    #[inline]
    fn commitment_root(&self) -> Vec<u8> {
        match self {
            Self::Ligero(s) => s.commitment().root_bytes().to_vec(),
            Self::CosetBaseFold(s) => s.commitment().root.as_bytes().to_vec(),
            Self::Uniform(s) => s.pcs_state.commitment().root.to_vec(),
        }
    }

    #[inline]
    fn p_otp(&self) -> BinExt {
        match self {
            Self::Ligero(s) => s.p_otp(),
            Self::CosetBaseFold(s) => s.p_otp(),
            Self::Uniform(_) => unreachable!("Uniform mode has no p_otp"),
        }
    }
}

pub struct ZkSlabProver {
    profile: BinZkProfile,
    layout: Layout,
    data_words: Vec<u64>,
    blind_prefix: Vec<u64>,
    pcs_state: ZkSlabPcsState,
    bank: MaskBank,
    masks: Vec<Vec<(Char2Mask, MaskLayout)>>,
    batch_mask: (Char2Mask, MaskLayout),
    next: usize,
    claims: Vec<ZkClaim>,
    queries: Vec<(MaskLayout, MaskQueries)>,
    /// The linear queries of the hiding runs ([`ZkSlabProver::run_hidden`]).
    sparse: Vec<SparseQuery>,
}

impl ZkSlabProver {
    /// Configured polynomial commitment scheme backend ([`ZkPcsMode::Ligero`] or
    /// [`ZkPcsMode::CosetBaseFold`]).
    #[inline]
    pub const fn pcs_mode(&self) -> ZkPcsMode {
        self.pcs_state.mode()
    }

    /// The Merkle commitment root bytes (`32 B` for `Everyday80`, `48 B` for `Standard128`),
    /// bound before the first challenge and suitable as an external commitment for cross-engine linking.
    #[inline]
    pub fn commitment_root(&self) -> Vec<u8> {
        self.pcs_state.commitment_root()
    }

    /// Commit with the default [`BinZkProfile::Everyday80`] profile under [`ZkPcsMode::Ligero`].
    pub fn commit(
        layout: Layout,
        data: &[u64],
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::commit_with_profile(layout, data, shapes, statement, BinZkProfile::Everyday80, rng, t)
    }

    /// Commit the data half `data` (`layout.words()` words), a compact sparse `b = 1` blinding
    /// prefix, and every mask of the coprocessors with mask shapes `shapes` (in run order) into
    /// ONE unified `ZK-Ligero(GF2^64)` commitment under `profile`, then bind the statement,
    /// profile, and root.
    pub fn commit_with_profile(
        layout: Layout,
        data: &[u64],
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::commit_with_mode(layout, data, shapes, statement, profile, ZkPcsMode::Ligero, rng, t)
    }

    /// Commit under the polylogarithmic Disjoint-Coset Interleaved ZK BaseFold PCS backend
    /// ([`ZkPcsMode::CosetBaseFold`]).
    pub fn commit_coset_basefold(
        layout: Layout,
        data: &[u64],
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::commit_with_mode(layout, data, shapes, statement, profile, ZkPcsMode::CosetBaseFold, rng, t)
    }

    /// Commit under the single-opening coset `BinPcs` uniform-rows backend
    /// ([`ZkPcsMode::Uniform`]).
    pub fn commit_uniform(
        layout: Layout,
        data: &[u64],
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::commit_with_mode(layout, data, shapes, statement, profile, ZkPcsMode::Uniform, rng, t)
    }

    /// Commit under an explicit `(profile, mode)` PCS backend ([`ZkPcsMode::Ligero`],
    /// [`ZkPcsMode::CosetBaseFold`], or [`ZkPcsMode::Uniform`]).
    #[allow(clippy::too_many_arguments)]
    pub fn commit_with_mode(
        layout: Layout,
        data: &[u64],
        shapes: &[Vec<Vec<usize>>],
        statement: &[u8],
        profile: BinZkProfile,
        mode: ZkPcsMode,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        if data.len() != layout.words() {
            return Err(ZkSlabError::TableSize);
        }
        // Every coin from here on (the blinding prefix, every mask, the opening's pads and salts,
        // and each coprocessor's coins drawn from `rng` in `run`) comes from a generator keyed on
        // the caller's stream AND on what is proved: the data half, the statement, the layout, the
        // profile and the opening. A seed reused with another witness therefore gives unrelated
        // coins; the same seed with the same witness still gives the same proof. Its cost is one
        // parallel hash pass over the data half.
        let mode_id = match mode {
            ZkPcsMode::Ligero => 0u8,
            ZkPcsMode::CosetBaseFold => 1u8,
            ZkPcsMode::Uniform => 2u8,
        };
        rng.rebind(LABEL_PROVER_RNG, &[statement, &layout.descriptor(), &[profile.id(), mode_id]], &[data]);
        let bit_vars = layout.bit_vars();

        if mode == ZkPcsMode::Uniform {
            let target = uniform_target(profile);
            let cop_slots = cop_mask_slots(shapes);
            let (plan, reserved) = resolve_uniform_plan(&layout, cop_slots, target)?;
            let batch_slots = 2 * plan.params.bit_vars;

            let mut bank = MaskBank::new();
            let masks: Vec<Vec<(Char2Mask, MaskLayout)>> = shapes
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

            let start = crate::slab::Span::now();
            let mut committed_table = vec![0u64; reserved.committed_words()];
            reserved
                .fill_committed_table(data, &bank.values, &mut committed_table)
                .map_err(ZkSlabError::Padding)?;
            for (r_start, r_len) in plan.reserved_blocks() {
                for w in &mut committed_table[r_start..r_start + r_len] {
                    *w = rng.next_u64();
                }
            }
            let code_order: Vec<u64> = par::map_range(committed_table.len(), 1 << 14, |c| committed_table[plan.table_index(c)]);
            let (commitment, pcs_state) = pcs::commit(&plan.params, &code_order);
            drop(code_order);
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
            let bound = bind_uniform_statement(t, &plan, bank.values.len(), statement, &layout, profile, &commitment);
            return Ok(Self {
                profile,
                layout,
                data_words: data.to_vec(),
                blind_prefix: Vec::new(),
                pcs_state: ZkSlabPcsState::Uniform(Box::new(UniformProverState {
                    plan,
                    reserved,
                    bound,
                    committed_table,
                    pcs_state,
                })),
                bank,
                masks,
                batch_mask: (bm, bl),
                next: 0,
                claims: Vec::new(),
                queries: Vec::new(),
                sparse: Vec::new(),
            });
        }

        let n = bit_vars + 1;
        let blind_words = SPARSE_BLIND_WORDS.min(layout.words());
        let blind_prefix: Vec<u64> = (0..blind_words).map(|_| rng.next_u64()).collect();

        let mut bank = MaskBank::new();
        let masks: Vec<Vec<(Char2Mask, MaskLayout)>> = shapes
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
        let bm = Char2Mask::random(&vec![2; n], || ext(rng));
        let bl = bank.push_mask(&bm);
        debug_assert_eq!(bank.values.len(), total_mask_slots(shapes, n));

        let start = crate::slab::Span::now();
        let (pcs_state, commitment) = match mode {
            ZkPcsMode::Ligero => {
                let params = ZkTraceParams::new(bit_vars, blind_words, bank.values.len(), profile)
                    .map_err(ZkSlabError::Ligero)?;
                #[cfg(feature = "vulkan")]
                let committed = crate::gpu::maybe_commit_trace_gpu(&params, data, &blind_prefix, &bank.values, rng);
                #[cfg(not(feature = "vulkan"))]
                let committed: Option<Result<(zk_ligero::ZkTraceCommitment, ZkTraceState), ZkLigeroError>> = None;
                let (commitment, trace_state) = match committed {
                    Some(res) => res.map_err(ZkSlabError::Ligero)?,
                    None => zk_ligero::commit_trace(&params, data, &blind_prefix, &bank.values, rng)
                        .map_err(ZkSlabError::Ligero)?,
                };
                (ZkSlabPcsState::Ligero(trace_state), ZkSlabCommitment::Ligero(commitment))
            }
            ZkPcsMode::CosetBaseFold => {
                let params = ZkBaseFoldTraceParams::new(bit_vars, blind_words, bank.values.len(), profile)
                    .map_err(ZkSlabError::BaseFold)?;
                let (commitment, bf_state) =
                    zk_basefold::commit_zk_basefold_trace(&params, data, &blind_prefix, &bank.values, rng)
                        .map_err(ZkSlabError::BaseFold)?;
                (ZkSlabPcsState::CosetBaseFold(bf_state), ZkSlabCommitment::CosetBaseFold(commitment))
            }
            ZkPcsMode::Uniform => unreachable!("handled above"),
        };

        if crate::slab::trace_enabled() {
            crate::slab::trace("zk commit", start, format_args!("2^{} bits, {} mask slots", bit_vars, bank.values.len()));
        }
        bind_statement(t, &commitment, statement, &layout, profile);

        Ok(Self {
            profile,
            layout,
            data_words: data.to_vec(),
            blind_prefix,
            pcs_state,
            bank,
            masks,
            batch_mask: (bm, bl),
            next: 0,
            claims: Vec::new(),
            queries: Vec::new(),
            sparse: Vec::new(),
        })
    }

    fn claim_vars(&self) -> usize {
        if self.pcs_mode() == ZkPcsMode::Uniform {
            self.layout.bit_vars()
        } else {
            self.layout.bit_vars() + 1
        }
    }

    /// Run the next coprocessor in the hiding mode of [`crate::hidden`]: its transparent prover
    /// with every field element it sends padded by a slot of the mask bank (the shape it was
    /// committed with is [`crate::hidden::HiddenShape::mask_shape`]), then its verifier replayed
    /// on the padded proof to collect the linear queries and to send the products' messages. The
    /// coprocessor reads the data half only and its claims' values stay hidden
    /// ([`Blinding::Pad`]). Tiled layouts are accepted under [`ZkPcsMode::Uniform`] and refused
    /// under `Ligero` / `CosetBaseFold`.
    pub fn run_hidden<C: Coprocessor>(
        &mut self,
        c: &C,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<HiddenProof<C::Proof>, ZkSlabError<C::Error>> {
        let shape = c.hidden_shape(&self.layout);
        let masks = self.masks.get(self.next).ok_or(ZkSlabError::Masks)?;
        let [(mask, at)] = masks.as_slice() else { return Err(ZkSlabError::Masks) };
        if mask.polys.len() != 1
            || mask.polys[0].len() != shape.slots().max(1)
            || (self.layout.is_tiled() && self.pcs_mode() != ZkPcsMode::Uniform)
        {
            return Err(ZkSlabError::Masks);
        }
        let (pads, base) = (mask.polys[0].as_slice(), at.offsets[0]);
        t.absorb_word(LABEL_RUN, self.next as u64);
        let start = crate::slab::Span::now();
        let mut replay = t.clone();
        let bits = crate::slab::Bits { layout: &self.layout, words: &self.data_words };
        let mut tx = Tx::padded(t, &pads[..shape.sends]);
        let (inner, true_claims) = c.prove_in(&bits, rng, &mut tx).map_err(ZkSlabError::Coprocessor)?;
        if !tx.used_exactly(shape.sends) || !inner.matches_hidden_shape(shape) {
            return Err(ZkSlabError::Masks);
        }
        let mut rec = Recorder::prover(base, shape, pads);
        let hidden = c.verify_in(&self.layout, &inner, &mut rec, &mut replay).map_err(ZkSlabError::Coprocessor)?;
        if t.clone().challenge_ext() != replay.clone().challenge_ext() {
            return Err(ZkSlabError::Masks);
        }
        let same = hidden.len() == true_claims.len()
            && hidden.iter().zip(&true_claims).all(|((z, v), (tz, tv))| z == tz && v.eval(|s| pads[s - base]) == *tv);
        if !same {
            return Err(ZkSlabError::Masks);
        }
        let ((products, cross, opened), queries) = rec.seal_prover(t).ok_or(ZkSlabError::Masks)?;
        // A check that fails of the committed pads is a check the witness fails: no proof.
        let fails = queries.iter().any(|q| self.bank.evaluate(q) != q.value);
        #[cfg(test)]
        let fails = fails && !crate::hidden::KEEP_FALSE.get();
        if fails {
            return Err(ZkSlabError::Masks);
        }
        if crate::slab::trace_enabled() {
            crate::slab::trace(
                core::any::type_name::<C>(),
                start,
                format_args!("+{} hidden claims, {} slots, {} queries", hidden.len(), shape.slots(), queries.len()),
            );
        }
        let claims = pad_claims(hidden, self.pcs_mode() != ZkPcsMode::Uniform);
        check_claims(&claims, self.claim_vars())?;
        self.sparse.extend(queries);
        self.claims.extend(claims);
        self.next += 1;
        Ok(HiddenProof { inner, products, cross, opened })
    }

    /// Run the next coprocessor (legacy `ZkCoProver` twins; not supported under [`ZkPcsMode::Uniform`]).
    pub fn run<C: ZkCoProver>(&mut self, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, ZkSlabError<C::Error>> {
        if self.pcs_mode() == ZkPcsMode::Uniform {
            return Err(ZkSlabError::PcsModeMismatch);
        }
        let masks = self.masks.get(self.next).ok_or(ZkSlabError::Masks)?;
        if c.mask_degrees(&self.layout).len() != masks.len() {
            return Err(ZkSlabError::Masks);
        }
        t.absorb_word(LABEL_RUN, self.next as u64);
        let plain: Vec<Char2Mask> = masks.iter().map(|(m, _)| m.clone()).collect();
        let bits = ZkBits::new(&self.layout, &self.data_words, &self.blind_prefix);
        let start = crate::slab::Span::now();
        let (proof, claims, queries) = c.prove_zk(&bits, &plain, rng, t).map_err(ZkSlabError::Coprocessor)?;
        if crate::slab::trace_enabled() {
            crate::slab::trace(core::any::type_name::<C>(), start, format_args!("+{} claims", claims.len()));
        }
        if queries.len() != masks.len() {
            return Err(ZkSlabError::Masks);
        }
        check_claims(&claims, self.layout.bit_vars() + 1)?;
        check_regions(&self.claims, &claims)?;
        self.queries.extend(masks.iter().map(|(_, l)| l.clone()).zip(queries));
        self.claims.extend(claims);
        self.next += 1;
        Ok(proof)
    }

    /// Batch every claim to one point and open the unified bit-table + mask-bank commitment in ONE
    /// opening matching this prover's [`ZkPcsMode`].
    pub fn open_slab(self, t: &mut BinTranscript) -> Result<ZkSlabOpening, ZkSlabError<core::convert::Infallible>> {
        if self.next != self.masks.len() || self.claims.is_empty() {
            return Err(ZkSlabError::Masks);
        }
        if let ZkSlabPcsState::Uniform(u) = self.pcs_state {
            return open_uniform_slab(
                self.profile,
                *u,
                self.bank.values.len(),
                self.batch_mask,
                self.claims,
                self.sparse,
                t,
            )
            .map(ZkSlabOpening::Uniform);
        }
        let start = crate::slab::Span::now();
        let n = self.layout.bit_vars() + 1;
        let eta = t.challenge_ext();
        let h = batch_value(&self.claims, eta);
        let pads = batch_pads(&self.claims, eta);
        let hidden = pads.iter().fold(BinExt::ZERO, |acc, &(slot, k)| acc + k * self.bank.values[slot]);
        let mut oracle = BatchOracle::new(&self.data_words, &self.blind_prefix, &self.claims, eta);
        let (batch, rho, rho_batch, sc_true) =
            prove_batch_sumcheck(h, hidden, &mut oracle, &self.batch_mask.0, LABEL_BATCH, t);
        // The verifier's reduced claim is that of the public part.
        let sc_final = if pads.is_empty() { sc_true } else { sc_true + batch_carry(&rho) * hidden };
        let mu = oracle.final_m();
        drop(oracle);
        let p_otp = self.pcs_state.p_otp();
        let mu_blind = mu ^ p_otp;
        t.absorb_ext(LABEL_MU, &[mu_blind]);

        let table_points: Vec<&[BinExt]> =
            self.claims.iter().filter(|c| c.blind == Blinding::Table).map(|c| c.point.as_slice()).collect();
        if !sparse_table_blinding_holds(&table_points, n, self.blind_prefix.len()) {
            return Err(ZkSlabError::Blinding);
        }

        let mut w_rho = BinExt::ZERO;
        let mut pow = BinExt::ONE;
        for c in &self.claims {
            w_rho += pow * eq_eval(&c.point, &rho);
            pow *= eta;
        }

        let mut extra: Vec<TraceLinearQuery> = Vec::new();
        for (layout, q) in &self.queries {
            for sq in sumcheck_queries(layout, q) {
                debug_assert_eq!(self.bank.evaluate(&sq), sq.value);
                extra.push(TraceLinearQuery::from(sq));
            }
        }
        extra.extend(self.sparse.iter().cloned().map(TraceLinearQuery::from));
        let batch_q = batch_otp_mask_query(&self.batch_mask.1, &rho, rho_batch, w_rho, sc_final, mu_blind, &pads);
        debug_assert_eq!(
            (batch_q.p_otp_coeff * p_otp)
                ^ batch_q
                    .mask_terms
                    .iter()
                    .fold(BinExt::ZERO, |a, &(slot, c)| a ^ (c * self.bank.values[slot])),
            batch_q.value
        );
        extra.push(batch_q);
        if crate::slab::trace_enabled() {
            crate::slab::trace("zk batch", start, format_args!("{} claims", self.claims.len()));
        }
        let start = crate::slab::Span::now();
        let n_claims = self.claims.len();

        let opened = match self.pcs_state {
            ZkSlabPcsState::Ligero(trace_state) => {
                let commitment = trace_state.commitment();
                let trace = zk_ligero::open_trace(trace_state, &rho, mu_blind, &extra, t)
                    .map_err(ZkSlabError::Ligero)?;
                Ok(ZkSlabOpening::Ligero(ZkOpening {
                    profile: self.profile,
                    commitment,
                    batch,
                    mu_blind,
                    trace,
                }))
            }
            ZkSlabPcsState::CosetBaseFold(bf_state) => {
                let commitment = bf_state.commitment();
                let basefold = zk_basefold::open_zk_basefold_trace(bf_state, &rho, mu_blind, &extra, t)
                    .map_err(ZkSlabError::BaseFold)?;
                Ok(ZkSlabOpening::CosetBaseFold(ZkCosetBaseFoldOpening {
                    profile: self.profile,
                    commitment,
                    batch,
                    mu_blind,
                    basefold,
                }))
            }
            ZkSlabPcsState::Uniform(_) => unreachable!("handled above"),
        };
        if crate::slab::trace_enabled() {
            crate::slab::trace("zk open", start, format_args!("{n_claims} claims"));
        }
        opened
    }

    /// Batch every claim to one point and open the unified bit-table + mask-bank commitment in ONE
    /// `ZkTraceBitPcs` (`ZK-Ligero`) opening.
    pub fn open(self, t: &mut BinTranscript) -> Result<ZkOpening, ZkSlabError<core::convert::Infallible>> {
        if self.pcs_mode() != ZkPcsMode::Ligero {
            return Err(ZkSlabError::PcsModeMismatch);
        }
        match self.open_slab(t)? {
            ZkSlabOpening::Ligero(o) => Ok(o),
            _ => unreachable!("checked Ligero mode above"),
        }
    }

    /// Batch every claim to one point and open the unified bit-table + mask-bank commitment in ONE
    /// polylogarithmic Disjoint-Coset Interleaved ZK BaseFold opening.
    pub fn open_coset_basefold(
        self,
        t: &mut BinTranscript,
    ) -> Result<ZkCosetBaseFoldOpening, ZkSlabError<core::convert::Infallible>> {
        if self.pcs_mode() != ZkPcsMode::CosetBaseFold {
            return Err(ZkSlabError::PcsModeMismatch);
        }
        match self.open_slab(t)? {
            ZkSlabOpening::CosetBaseFold(o) => Ok(o),
            _ => unreachable!("checked CosetBaseFold mode above"),
        }
    }

    /// Batch every hidden claim through the padded claim batch, fold every bank query into one
    /// [`WordClaim`], and open the single coset `BinPcs` commitment under [`UniformPlan`].
    pub fn open_uniform(self, t: &mut BinTranscript) -> Result<ZkUniformOpening, ZkSlabError<core::convert::Infallible>> {
        if self.pcs_mode() != ZkPcsMode::Uniform {
            return Err(ZkSlabError::PcsModeMismatch);
        }
        match self.open_slab(t)? {
            ZkSlabOpening::Uniform(o) => Ok(o),
            _ => unreachable!("checked Uniform mode above"),
        }
    }
}

fn open_uniform_slab(
    profile: BinZkProfile,
    u: UniformProverState,
    num_slots: usize,
    batch_mask: (Char2Mask, MaskLayout),
    claims: Vec<ZkClaim>,
    mut sparse: Vec<SparseQuery>,
    t: &mut BinTranscript,
) -> Result<ZkUniformOpening, ZkSlabError<core::convert::Infallible>> {
    let start = crate::slab::Span::now();
    let n_claims = claims.len();
    let mut hidden_claims = Vec::with_capacity(n_claims);
    for c in claims {
        let Blinding::Pad(terms) = c.blind else {
            return Err(ZkSlabError::Blinding);
        };
        hidden_claims.push((c.point, Hid { c: c.value, terms }));
    }
    let batch_base = batch_mask.1.offsets[0];
    let batch_pads = batch_mask.0.polys[0].as_slice();
    let (batch, point, batch_q) =
        prove_claim_batch_hidden(&u.reserved, &u.committed_table, &hidden_claims, batch_base, batch_pads, t)
            .map_err(|_| ZkSlabError::Batch)?;
    if let Some(q) = batch_q {
        sparse.push(q);
    }
    let word_claim = fold_bank_queries(&u.reserved, num_slots, &sparse, t)?;
    if crate::slab::trace_enabled() {
        crate::slab::trace(
            "zk uniform batch",
            start,
            format_args!(
                "{n_claims} claims, {} queries -> {} word terms",
                sparse.len(),
                word_claim.as_ref().map_or(0, |w| w.terms.len())
            ),
        );
    }
    let start = crate::slab::Span::now();
    let eval_claim = [(point, batch.value)];
    #[cfg(any(test, feature = "test-tamper"))]
    if FORCE_GP_FAILS.get() > 0 {
        FORCE_GP_FAILS.set(FORCE_GP_FAILS.get() - 1);
        return Err(ZkSlabError::GeneralPosition);
    }
    let pcs = u
        .plan
        .open_bound(&u.bound, &u.pcs_state, &eval_claim, word_claim.as_ref(), t)
        .map_err(|e| match e {
            UniformError::GeneralPosition => ZkSlabError::GeneralPosition,
            UniformError::InfeasibleShape => ZkSlabError::Pcs(BinPcsError::Size),
            UniformError::Pcs(p) => ZkSlabError::Pcs(p),
        })?;
    if crate::slab::trace_enabled() {
        crate::slab::trace("zk uniform open", start, format_args!("2^{} bits", u.plan.params.bit_vars));
    }
    Ok(ZkUniformOpening {
        profile,
        commitment: u.pcs_state.commitment().clone(),
        batch,
        pcs,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ZkSlabCommitment {
    Ligero(ZkTraceCommitment),
    CosetBaseFold(ZkBaseFoldCommitment),
    Uniform(BinCommitment),
}

impl ZkSlabCommitment {
    #[inline]
    const fn mode(&self) -> ZkPcsMode {
        match self {
            Self::Ligero(_) => ZkPcsMode::Ligero,
            Self::CosetBaseFold(_) => ZkPcsMode::CosetBaseFold,
            Self::Uniform(_) => ZkPcsMode::Uniform,
        }
    }

    /// Absorb the root as the digest it is ([`LigeroRoot::absorb_into`], [`ZkDigest::absorb_into`]).
    fn absorb_root(&self, t: &mut BinTranscript) {
        match self {
            Self::Ligero(c) => c.0.root.absorb_into(t, LABEL_ROOTS),
            Self::CosetBaseFold(c) => c.root.absorb_into(t, LABEL_ROOTS),
            Self::Uniform(c) => t.absorb_digest(LABEL_ROOTS, &c.root),
        }
    }
}

/// The statement both sides bind before the first coprocessor (for `Ligero` and `CosetBaseFold`):
/// the opening's mode, the application statement, the layout, the profile and the commitment's root.
fn bind_statement(t: &mut BinTranscript, commitment: &ZkSlabCommitment, statement: &[u8], layout: &Layout, profile: BinZkProfile) {
    if commitment.mode() == ZkPcsMode::CosetBaseFold {
        t.absorb_header(LABEL_STATEMENT, LABEL_PCS_MODE_COSET_BASEFOLD);
    }
    t.absorb_header(LABEL_STATEMENT, statement);
    t.absorb_words(LABEL_STATEMENT, &layout.descriptor_words());
    t.absorb_small(LABEL_STATEMENT, &[profile.id()]);
    commitment.absorb_root(t);
}

/// The statement both sides bind for [`ZkPcsMode::Uniform`]: mode tag, opening descriptor words,
/// uniform layout words `(uniform_rows, pad_bits, num_masks)`, logical layout words, application
/// statement, profile, and **last** (item #7, `wire.md` §2.3, `hiding.md` §8 item 5) the 48-byte
/// commitment root, returning the [`BoundStatement`] handed to [`UniformPlan::open_bound`] /
/// [`UniformPlan::verify_bound`].
fn bind_uniform_statement(
    t: &mut BinTranscript,
    plan: &UniformPlan,
    num_masks: usize,
    statement: &[u8],
    layout: &Layout,
    profile: BinZkProfile,
    commitment: &BinCommitment,
) -> BoundStatement {
    t.absorb_header(LABEL_STATEMENT, LABEL_PCS_MODE_UNIFORM);
    t.absorb_words(LABEL_STATEMENT, &plan.params.descriptor_words());
    t.absorb_words(LABEL_STATEMENT, &[plan.uniform_rows as u64, plan.pad_bits as u64, num_masks as u64]);
    t.absorb_words(LABEL_STATEMENT, &layout.descriptor_words());
    t.absorb_header(LABEL_STATEMENT, statement);
    t.absorb_small(LABEL_STATEMENT, &[profile.id()]);
    t.absorb_digest(LABEL_ROOTS, &commitment.root);
    BoundStatement::new(&plan.params, commitment)
}

struct UniformVerifierState {
    plan: UniformPlan,
    reserved: ReservedLayout,
    bound: BoundStatement,
}

pub struct ZkSlabVerifier {
    profile: BinZkProfile,
    layout: Layout,
    /// The unified commitment bound before the first challenge; `finish*` accepts only this.
    commitment: ZkSlabCommitment,
    uniform: Option<Box<UniformVerifierState>>,
    shapes: Vec<Vec<Vec<usize>>>,
    num_masks: usize,
    bank_layouts: Vec<Vec<MaskLayout>>,
    batch_layout: MaskLayout,
    next: usize,
    claims: Vec<ZkClaim>,
    queries: Vec<(MaskLayout, MaskQueries)>,
    /// The linear queries of the hiding runs ([`ZkSlabVerifier::run_hidden`]).
    sparse: Vec<SparseQuery>,
}

impl ZkSlabVerifier {
    /// Configured polynomial commitment scheme backend ([`ZkPcsMode::Ligero`] or
    /// [`ZkPcsMode::CosetBaseFold`]).
    #[inline]
    pub const fn pcs_mode(&self) -> ZkPcsMode {
        self.commitment.mode()
    }

    /// Create a verifier enforcing the default [`BinZkProfile::Everyday80`] profile under
    /// [`ZkPcsMode::Ligero`].
    pub fn new(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkOpening,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        Self::new_with_profile(layout, shapes, opening, statement, BinZkProfile::Everyday80, t)
    }

    fn init_with_bound_commitment(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        commitment: ZkSlabCommitment,
        statement: &[u8],
        profile: BinZkProfile,
        t: &mut BinTranscript,
    ) -> Self {
        let n = layout.bit_vars() + 1;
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
        let (batch_layout, num_masks) = MaskLayout::at(slot, &vec![2; n]);
        bind_statement(t, &commitment, statement, &layout, profile);
        Self {
            profile,
            layout,
            commitment,
            uniform: None,
            shapes: shapes.to_vec(),
            num_masks,
            bank_layouts,
            batch_layout,
            next: 0,
            claims: Vec::new(),
            queries: Vec::new(),
            sparse: Vec::new(),
        }
    }

    /// Create a verifier enforcing `profile` under the single-opening coset `BinPcs` uniform-rows
    /// backend ([`ZkPcsMode::Uniform`]).
    pub fn new_uniform(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkUniformOpening,
        statement: &[u8],
        profile: BinZkProfile,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        if opening.profile != profile {
            return Err(ZkSlabError::ProfileMismatch);
        }
        let target = uniform_target(profile);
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
        let (plan, reserved) = resolve_uniform_plan(&layout, slot, target)?;
        let batch_slots = 2 * plan.params.bit_vars;
        let (batch_layout, num_masks) = MaskLayout::at(slot, &[batch_slots - 1]);
        let bound = bind_uniform_statement(t, &plan, num_masks, statement, &layout, profile, &opening.commitment);
        Ok(Self {
            profile,
            layout,
            commitment: ZkSlabCommitment::Uniform(opening.commitment.clone()),
            uniform: Some(Box::new(UniformVerifierState { plan, reserved, bound })),
            shapes: shapes.to_vec(),
            num_masks,
            bank_layouts,
            batch_layout,
            next: 0,
            claims: Vec::new(),
            queries: Vec::new(),
            sparse: Vec::new(),
        })
    }

    /// Create a verifier enforcing `profile` under [`ZkPcsMode::Ligero`] (rejecting any opening
    /// with a mismatched or downgraded profile before absorbing the commitment).
    pub fn new_with_profile(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkOpening,
        statement: &[u8],
        profile: BinZkProfile,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        if opening.profile != profile
            || opening.commitment.profile() != profile
            || opening.commitment.0.root.profile() != profile
        {
            return Err(ZkSlabError::ProfileMismatch);
        }
        Ok(Self::init_with_bound_commitment(
            layout,
            shapes,
            ZkSlabCommitment::Ligero(opening.commitment),
            statement,
            profile,
            t,
        ))
    }

    /// Create a verifier enforcing `profile` under the polylogarithmic Disjoint-Coset Interleaved
    /// ZK BaseFold backend ([`ZkPcsMode::CosetBaseFold`]).
    pub fn new_coset_basefold(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkCosetBaseFoldOpening,
        statement: &[u8],
        profile: BinZkProfile,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        if opening.profile != profile
            || opening.commitment.profile != profile
            || opening.commitment.root.profile() != profile
            || opening.basefold.profile != profile
        {
            return Err(ZkSlabError::ProfileMismatch);
        }
        Ok(Self::init_with_bound_commitment(
            layout,
            shapes,
            ZkSlabCommitment::CosetBaseFold(opening.commitment),
            statement,
            profile,
            t,
        ))
    }

    /// Create a verifier enforcing both `profile` and `mode` against a unified [`ZkSlabOpening`].
    pub fn new_with_mode(
        layout: Layout,
        shapes: &[Vec<Vec<usize>>],
        opening: &ZkSlabOpening,
        statement: &[u8],
        profile: BinZkProfile,
        mode: ZkPcsMode,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabError<core::convert::Infallible>> {
        match (mode, opening) {
            (ZkPcsMode::Ligero, ZkSlabOpening::Ligero(o)) => {
                Self::new_with_profile(layout, shapes, o, statement, profile, t)
            }
            (ZkPcsMode::CosetBaseFold, ZkSlabOpening::CosetBaseFold(o)) => {
                Self::new_coset_basefold(layout, shapes, o, statement, profile, t)
            }
            (ZkPcsMode::Uniform, ZkSlabOpening::Uniform(o)) => {
                Self::new_uniform(layout, shapes, o, statement, profile, t)
            }
            _ => Err(ZkSlabError::PcsModeMismatch),
        }
    }

    fn claim_vars(&self) -> usize {
        if self.pcs_mode() == ZkPcsMode::Uniform {
            self.layout.bit_vars()
        } else {
            self.layout.bit_vars() + 1
        }
    }

    pub fn run<C: ZkCoVerifier>(&mut self, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), ZkSlabError<C::Error>> {
        if self.pcs_mode() == ZkPcsMode::Uniform {
            return Err(ZkSlabError::PcsModeMismatch);
        }
        let layouts = self.bank_layouts.get(self.next).ok_or(ZkSlabError::Masks)?.clone();
        if c.mask_degrees(&self.layout) != self.shapes[self.next] {
            return Err(ZkSlabError::Masks);
        }
        t.absorb_word(LABEL_RUN, self.next as u64);
        let (claims, queries) = c.verify_zk(&self.layout, proof, t).map_err(ZkSlabError::Coprocessor)?;
        if queries.len() != layouts.len() {
            return Err(ZkSlabError::Masks);
        }
        check_claims(&claims, self.layout.bit_vars() + 1)?;
        check_regions(&self.claims, &claims)?;
        self.queries.extend(layouts.into_iter().zip(queries));
        self.claims.extend(claims);
        self.next += 1;
        Ok(())
    }

    /// Verify the next coprocessor's hiding run ([`ZkSlabProver::run_hidden`]): its verifier on
    /// hidden values. Its checks are linear queries on the mask bank; none of them is established
    /// before `finish*` returns `Ok`.
    pub fn run_hidden<C: Coprocessor>(
        &mut self,
        c: &C,
        proof: &HiddenProof<C::Proof>,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabError<C::Error>> {
        let shape = c.hidden_shape(&self.layout);
        let layouts = self.bank_layouts.get(self.next).ok_or(ZkSlabError::Masks)?;
        if self.shapes[self.next] != shape.mask_shape()
            || (self.layout.is_tiled() && self.pcs_mode() != ZkPcsMode::Uniform)
            || !proof.inner.matches_hidden_shape(shape)
            || proof.products.len() != shape.products
            || proof.cross.len() != shape.products
            || proof.opened.len() != shape.products
        {
            return Err(ZkSlabError::Masks);
        }
        let base = layouts[0].offsets[0];
        t.absorb_word(LABEL_RUN, self.next as u64);
        let mut rec = Recorder::verifier(base, shape, &proof.products);
        let hidden = c.verify_in(&self.layout, &proof.inner, &mut rec, t).map_err(ZkSlabError::Coprocessor)?;
        let queries = rec.seal_verifier(&proof.cross, &proof.opened, t).ok_or(ZkSlabError::Masks)?;
        let claims = pad_claims(hidden, self.pcs_mode() != ZkPcsMode::Uniform);
        check_claims(&claims, self.claim_vars())?;
        self.sparse.extend(queries);
        self.claims.extend(claims);
        self.next += 1;
        Ok(())
    }

    fn prepare_finish(
        &self,
        batch: &BatchSumcheckProof,
        mu_blind: BinExt,
        t: &mut BinTranscript,
    ) -> Result<(usize, usize, Vec<BinExt>, Vec<TraceLinearQuery>), ZkSlabError<core::convert::Infallible>> {
        if self.next != self.shapes.len() || self.claims.is_empty() {
            return Err(ZkSlabError::Masks);
        }
        let bit_vars = self.layout.bit_vars();
        let n = bit_vars + 1;
        let blind_words = SPARSE_BLIND_WORDS.min(self.layout.words());

        let eta = t.challenge_ext();
        let h = batch_value(&self.claims, eta);
        let (rho, rho_batch, sc_final) =
            verify_batch_sumcheck(h, batch, n, LABEL_BATCH, t).ok_or(ZkSlabError::Batch)?;
        t.absorb_ext(LABEL_MU, &[mu_blind]);

        let table_points: Vec<&[BinExt]> =
            self.claims.iter().filter(|c| c.blind == Blinding::Table).map(|c| c.point.as_slice()).collect();
        if !sparse_table_blinding_holds(&table_points, n, blind_words) {
            return Err(ZkSlabError::Blinding);
        }

        let mut w_rho = BinExt::ZERO;
        let mut pow = BinExt::ONE;
        for c in &self.claims {
            w_rho += pow * eq_eval(&c.point, &rho);
            pow *= eta;
        }

        let mut extra: Vec<TraceLinearQuery> = Vec::new();
        for (layout, q) in &self.queries {
            for sq in sumcheck_queries(layout, q) {
                extra.push(TraceLinearQuery::from(sq));
            }
        }
        extra.extend(self.sparse.iter().cloned().map(TraceLinearQuery::from));
        extra.push(batch_otp_mask_query(
            &self.batch_layout,
            &rho,
            rho_batch,
            w_rho,
            sc_final,
            mu_blind,
            &batch_pads(&self.claims, eta),
        ));
        Ok((bit_vars, blind_words, rho, extra))
    }

    /// Check the batching sumcheck and the single unified `ZkTraceBitPcs` (`ZK-Ligero`) opening.
    /// Nothing a coprocessor accepted is established before this returns `Ok`.
    pub fn finish(self, opening: &ZkOpening, t: &mut BinTranscript) -> Result<(), ZkSlabError<core::convert::Infallible>> {
        let ZkSlabCommitment::Ligero(bound_commitment) = self.commitment else {
            return Err(ZkSlabError::PcsModeMismatch);
        };
        if opening.profile != self.profile || opening.commitment.profile() != self.profile {
            return Err(ZkSlabError::ProfileMismatch);
        }
        // The commitment must be the exact one bound before the first challenge.
        if opening.commitment != bound_commitment {
            return Err(ZkSlabError::Commitment);
        }
        let (bit_vars, blind_words, rho, extra) = self.prepare_finish(&opening.batch, opening.mu_blind, t)?;
        let params = ZkTraceParams::new(bit_vars, blind_words, self.num_masks, self.profile)
            .map_err(ZkSlabError::Ligero)?;
        zk_ligero::verify_trace(&params, &opening.commitment, &rho, opening.mu_blind, &extra, &opening.trace, t)
            .map_err(ZkSlabError::Ligero)
    }

    /// Check the batching sumcheck and the single unified polylogarithmic Disjoint-Coset
    /// Interleaved ZK BaseFold opening. Nothing a coprocessor accepted is established before this
    /// returns `Ok`.
    pub fn finish_coset_basefold(
        self,
        opening: &ZkCosetBaseFoldOpening,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabError<core::convert::Infallible>> {
        let ZkSlabCommitment::CosetBaseFold(bound_commitment) = self.commitment else {
            return Err(ZkSlabError::PcsModeMismatch);
        };
        if opening.profile != self.profile
            || opening.commitment.profile != self.profile
            || opening.basefold.profile != self.profile
        {
            return Err(ZkSlabError::ProfileMismatch);
        }
        if opening.commitment != bound_commitment {
            return Err(ZkSlabError::Commitment);
        }
        let (bit_vars, blind_words, rho, extra) = self.prepare_finish(&opening.batch, opening.mu_blind, t)?;
        let params = ZkBaseFoldTraceParams::new(bit_vars, blind_words, self.num_masks, self.profile)
            .map_err(ZkSlabError::BaseFold)?;
        zk_basefold::verify_zk_basefold_trace(
            &params,
            &opening.commitment,
            &rho,
            opening.mu_blind,
            &extra,
            &opening.basefold,
            t,
        )
        .map_err(ZkSlabError::BaseFold)
    }

    /// Check the padded claim batch, folded bank [`WordClaim`], and single coset `BinPcs`
    /// [`UniformPlan`] opening. Nothing a coprocessor accepted is established before this returns `Ok`.
    pub fn finish_uniform(
        mut self,
        opening: &ZkUniformOpening,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabError<core::convert::Infallible>> {
        let (ZkSlabCommitment::Uniform(bound_commitment), Some(u)) = (self.commitment, self.uniform) else {
            return Err(ZkSlabError::PcsModeMismatch);
        };
        if opening.profile != self.profile {
            return Err(ZkSlabError::ProfileMismatch);
        }
        if opening.commitment != bound_commitment {
            return Err(ZkSlabError::Commitment);
        }
        if self.next != self.shapes.len() || self.claims.is_empty() {
            return Err(ZkSlabError::Masks);
        }
        let mut hidden_claims = Vec::with_capacity(self.claims.len());
        for c in self.claims {
            let Blinding::Pad(terms) = c.blind else {
                return Err(ZkSlabError::Blinding);
            };
            hidden_claims.push((c.point, Hid { c: c.value, terms }));
        }
        let batch_base = self.batch_layout.offsets[0];
        let (reduced, batch_q) = verify_claim_batch_hidden(&u.reserved, &hidden_claims, batch_base, &opening.batch, t)
            .map_err(|_| ZkSlabError::Batch)?;
        if let Some(q) = batch_q {
            self.sparse.push(q);
        }
        let word_claim = fold_bank_queries(&u.reserved, self.num_masks, &self.sparse, t)?;
        u.plan
            .verify_bound(&u.bound, &opening.commitment, &[reduced], word_claim.as_ref(), &opening.pcs, t)
            .map_err(ZkSlabError::Pcs)
    }

    /// Finish verification against a unified [`ZkSlabOpening`], enforcing exact PCS mode parity.
    pub fn finish_slab(
        self,
        opening: &ZkSlabOpening,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabError<core::convert::Infallible>> {
        match (&self.commitment, opening) {
            (ZkSlabCommitment::Ligero(_), ZkSlabOpening::Ligero(o)) => self.finish(o, t),
            (ZkSlabCommitment::CosetBaseFold(_), ZkSlabOpening::CosetBaseFold(o)) => {
                self.finish_coset_basefold(o, t)
            }
            (ZkSlabCommitment::Uniform(_), ZkSlabOpening::Uniform(o)) => self.finish_uniform(o, t),
            _ => Err(ZkSlabError::PcsModeMismatch),
        }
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

/// A proof produced by a zero-knowledge prover: [`ZkSlabProver`] (blind half plus char-2
/// sumcheck masks, hiding PCS openings) or a protocol built on it. A transparent
/// [`crate::SlabProver`] opening (`SlabOpening`) is not one, nor is any type that may hold one.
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

impl<P: ApprovedHidingPayload> hiding_seal::Sealed for HiddenProof<P> {}
/// A coprocessor's proof from [`ZkSlabProver::run_hidden`], restricted to audited
/// [`ApprovedHidingPayload`] proof types whose entire payload is padded field elements matching
/// [`crate::hidden::HiddenShape`].
impl<P: ApprovedHidingPayload> HidingProof for HiddenProof<P> {}

/// Compile-time assertion that `P` is a [`HidingProof`]: `const _: () = assert_hiding::<P>();`.
pub const fn assert_hiding<P: HidingProof + ?Sized>() {}

crate::impl_hiding_proof!(
    ZkOpening,
    ZkCosetBaseFoldOpening,
    ZkUniformOpening,
    ZkSlabOpening,
    crate::slab_circuit::SlabCircuitProof,
    crate::slab_circuit::SlabBatchProof,
    crate::word_ops::WordAndZkProof,
    crate::intmul::IntMulZkProof,
    crate::wiring::WiringZkProof,
    crate::twist::UmemTwistSlabProof,
    crate::twist::UmemTurnProof,
    crate::twist::UmemChainProof,
);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batch_value_depends_only_on_the_claim_scalars() {
        let eta = BinExt::ONE.mul_gf64(GF2_64(7));
        let claims = [2, 5, 9].map(|x| ZkClaim {
            point: vec![BinExt::ONE; usize::BITS as usize],
            value: BinExt::ONE.mul_gf64(GF2_64(x)),
            blind: Blinding::Table,
        });
        assert_eq!(batch_value(&claims, eta), claims[0].value + eta * claims[1].value + eta * eta * claims[2].value);
    }

    fn claim(point: Vec<BinExt>, coord: usize, span: core::ops::Range<usize>) -> ZkClaim {
        ZkClaim { point, value: BinExt::ZERO, blind: Blinding::Segment { coord, span } }
    }

    /// Nine span coordinates, then `tail`, then the table's top coordinate `0`.
    fn pt(tail: &[BinExt]) -> Vec<BinExt> {
        let mut p = vec![BinExt::basis(3); 9];
        p.extend_from_slice(tail);
        p.push(BinExt::ZERO);
        p
    }

    /// Disjoint sub-cubes are accepted even when their keys would agree as plain value lists:
    /// `(x9, x10) = (1, 0)` and `(0, 1)`.
    #[test]
    fn disjoint_regions_are_accepted() {
        let a = claim(pt(&[BinExt::basis(5), BinExt::ZERO]), 9, 0..9);
        let b = claim(pt(&[BinExt::ZERO, BinExt::basis(5)]), 10, 0..9);
        assert!(check_regions::<()>(&[a], &[b]).is_ok());
    }

    /// The same sub-cube read twice is refused, and so is a region whose fixed coordinate is not
    /// a bit (it would weight two slices at once).
    #[test]
    fn shared_or_non_boolean_regions_are_refused() {
        let a = claim(pt(&[BinExt::basis(5), BinExt::ONE]), 9, 0..9);
        let b = claim(pt(&[BinExt::basis(7), BinExt::ONE]), 9, 0..9);
        assert_eq!(check_regions::<()>(core::slice::from_ref(&a), &[b]), Err(ZkSlabError::BlindingReused));
        let c = claim(pt(&[BinExt::basis(5), BinExt::basis(2)]), 9, 0..9);
        assert_eq!(check_regions::<()>(&[], &[c]), Err(ZkSlabError::Blinding));
    }

    /// A segment-blinded claim whose blinding coordinate is the table's top coordinate is refused.
    #[test]
    fn a_segment_claim_on_the_blinding_half_is_refused() {
        let mut rng = XofRng::from_seed([7; 32]);
        let mut point = vec![BinExt::ZERO; LANE_VARS];
        point.extend((LANE_VARS..16).map(|_| ext(&mut rng)));
        let c = claim(point.clone(), 15, LANE_VARS..15);
        assert!(segment_blinding_holds(&c.point, 15, &(LANE_VARS..15)));
        assert!(matches!(region(&c), Ok(Some(_))));
        assert_eq!(check_regions::<()>(&[], &[c]), Err(ZkSlabError::Blinding));
    }

    /// Two claims on one region are accepted only with full joint rank.
    #[test]
    fn two_claims_on_one_region_need_joint_rank() {
        let mut rng = XofRng::from_seed([8; 32]);
        let mut at = |span: usize| {
            let mut v: Vec<BinExt> = (0..span).map(|_| ext(&mut rng)).collect();
            v.push(BinExt::basis(4));
            v.push(BinExt::ZERO);
            v
        };
        let (p1, p2) = (at(10), at(10));
        assert_eq!(check_regions::<()>(&[claim(p1.clone(), 10, 0..10)], &[claim(p2, 10, 0..10)]), Ok(()));
        assert_eq!(
            check_regions::<()>(&[claim(p1.clone(), 10, 0..10)], &[claim(p1, 10, 0..10)]),
            Err(ZkSlabError::BlindingReused)
        );
        let (q1, q2) = (at(9), at(9));
        assert_eq!(check_regions::<()>(&[claim(q1, 9, 0..9)], &[claim(q2, 9, 0..9)]), Err(ZkSlabError::BlindingReused));
    }

    /// Two claims with disjoint regions where the second weighs the first's region are refused.
    #[test]
    fn a_claim_that_weighs_another_claims_region_is_refused() {
        let a = claim(pt(&[BinExt::basis(5), BinExt::ZERO]), 9, 0..9);
        let b = claim(pt(&[BinExt::ONE, BinExt::basis(5)]), 10, 0..9);
        let (ra, rb) = (region(&a).unwrap().unwrap(), region(&b).unwrap().unwrap());
        assert!(!overlap(&ra, &rb), "the regions are disjoint");
        assert_eq!(check_regions::<()>(&[a], &[b]), Err(ZkSlabError::BlindingReused));
    }

    /// Inverted, empty, out-of-bounds, and `coord`-overlapping spans return `false` / `Err`.
    #[test]
    fn malformed_or_overlapping_segment_spans_are_refused() {
        let mut rng = XofRng::from_seed([9; 32]);
        let mut p: Vec<BinExt> = (0..10).map(|_| ext(&mut rng)).collect();
        p.push(BinExt::basis(4));
        p.push(BinExt::ZERO);
        assert!(segment_blinding_holds(&p, 10, &(0..10)));
        let inverted_span = core::ops::Range { start: 6, end: 3 };
        assert!(!segment_blinding_holds(&p, 10, &inverted_span), "inverted span must return false");
        assert!(!segment_blinding_holds(&p, 10, &(4..4)), "empty span must return false");
        assert!(!segment_blinding_holds(&p, 5, &(0..10)), "coord inside span must return false");

        let inverted = claim(pt(&[BinExt::basis(5)]), 9, inverted_span);
        let empty = claim(pt(&[BinExt::basis(5)]), 9, 4..4);
        let oob_span = claim(pt(&[BinExt::basis(5)]), 9, 0..20);
        let oob_coord = claim(pt(&[BinExt::basis(5)]), 20, 0..9);
        let coord_in_span = claim(pt(&[BinExt::basis(5)]), 5, 0..6);
        for bad in [inverted, empty, oob_span, oob_coord, coord_in_span] {
            assert_eq!(region(&bad), Err(()));
            assert_eq!(check_regions::<()>(&[], &[bad]), Err(ZkSlabError::Blinding));
        }
    }

    /// `group_blinding_holds` enforces full `GF(2)`-rank `320 * t` even for a single claim (`t = 1`).
    #[test]
    fn single_claim_group_blinding_requires_full_rank() {
        assert!(group_blinding_holds(&[]));
        assert!(!group_blinding_holds(&[vec![BinExt::ZERO; 9]]), "all-zero point has rank 1");
        assert!(!group_blinding_holds(&[vec![BinExt::basis(3); 9]]), "repeated basis element has rank < 320");
        let mut rng = XofRng::from_seed([11; 32]);
        let full_rank: Vec<BinExt> = (0..9).map(|_| ext(&mut rng)).collect();
        assert!(group_blinding_holds(&[full_rank]));
    }

    #[test]
    fn zk_opening_wire_roundtrip_and_oom_rejection() {
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let root = match profile {
                BinZkProfile::Everyday80 => LigeroRoot::D32([1u8; DIGEST32_BYTES]),
                BinZkProfile::Standard128 => LigeroRoot::D48([2u8; BIN_DIGEST_BYTES]),
            };
            let opening = ZkOpening {
                profile,
                commitment: ZkTraceCommitment(ZkLigeroCommitment { profile, root }),
                batch: BatchSumcheckProof {
                    mask_sum: BinExt::ONE,
                    rounds: vec![[BinExt::basis(1), BinExt::basis(2)], [BinExt::basis(3), BinExt::basis(4)]],
                },
                mu_blind: BinExt::basis(5),
                trace: ZkTraceProof {
                    u_trace: [GF2_64::ZERO; 320],
                    a_trace: BinExt::basis(6),
                    ligero: zk_ligero::ZkLigeroProof {
                        mask_sum: BinExt::basis(7),
                        row_sumcheck: vec![[BinExt::basis(8), BinExt::basis(9)]],
                        s_omega: BinExt::basis(10),
                        z_blind: vec![BinExt::basis(11); 4],
                        pow_nonce: 42,
                        opened_cols: vec![GF2_64(99); 8],
                        opened_salts: vec![0x5A; profile.salt_bytes()],
                        digest_bytes: profile.digest_bytes() as u8,
                        siblings: vec![0xAB; 2 * profile.digest_bytes()],
                    },
                },
            };
            let bytes = opening.to_bytes();
            assert_eq!(bytes.len(), opening.byte_len());
            assert_eq!(opening.profile(), profile);
            assert_eq!(ZkOpening::from_bytes(&bytes), Some(opening));
            assert_eq!(ZkOpening::from_bytes(&bytes[..bytes.len() - 1]), None);
            let mut with_tail = bytes.clone();
            with_tail.push(0);
            assert_eq!(ZkOpening::from_bytes(&with_tail), None);
            let mut bad_tag = bytes;
            bad_tag[0] ^= 1;
            assert_eq!(ZkOpening::from_bytes(&bad_tag), None);
        }

        // OOM length header in batch rounds rejected before allocation.
        for huge in [u64::MAX, u32::MAX as u64, 1u64 << 28, 1_000_000, 65] {
            let mut w = Writer::new();
            w.tag(b"ZKO2");
            w.flag(BinZkProfile::Everyday80.id());
            w.part(&[0u8; DIGEST32_BYTES + BIN_EXT_BYTES]);
            w.word(huge);
            assert_eq!(ZkOpening::from_bytes(&w.finish()), None);
        }
    }

    /// One seed, two witnesses: the commit's coins (blinding prefix, masks, the opening's pads
    /// and salts, which the root reflects) and the generator handed on to the coprocessors are
    /// unrelated. One seed, one witness: all of them repeat, so the proof does too.
    #[test]
    fn a_reused_seed_with_another_witness_gives_unrelated_coins() {
        let layout = Layout::new(&[("a", 10), ("b", 9)]).unwrap();
        let used = layout.segments().iter().map(|s| 1usize << s.vars).sum::<usize>() / 64;
        let shapes = vec![vec![vec![2usize; 4], vec![3usize; 2]]];
        let mut data_a: Vec<u64> = (0..layout.words() as u64).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15)).collect();
        data_a[used..].fill(0);
        let mut data_b = data_a.clone();
        data_b[3] ^= 1;
        for mode in [ZkPcsMode::Ligero, ZkPcsMode::CosetBaseFold, ZkPcsMode::Uniform] {
            let commit = |data: &[u64], stmt: &[u8]| {
                let mut rng = XofRng::from_seed([0x33; 32]);
                let sp = ZkSlabProver::commit_with_mode(
                    layout.clone(),
                    data,
                    &shapes,
                    stmt,
                    BinZkProfile::Everyday80,
                    mode,
                    &mut rng,
                    &mut BinTranscript::new(b"seed-reuse"),
                )
                .unwrap();
                (sp.blind_prefix.clone(), sp.bank.values.clone(), sp.commitment_root(), rng.next_u64())
            };
            let (pa, ma, ra, na) = commit(&data_a, b"stmt");
            let (pa2, ma2, ra2, na2) = commit(&data_a, b"stmt");
            assert_eq!((&pa, &ma, &ra, na), (&pa2, &ma2, &ra2, na2), "{mode:?}: same seed, same witness");
            let (pb, mb, rb, nb) = commit(&data_b, b"stmt");
            assert!(pa.iter().zip(&pb).all(|(x, y)| x != y), "{mode:?}: blinding prefix shared");
            assert!(ma.iter().zip(&mb).all(|(x, y)| x != y), "{mode:?}: masks shared");
            assert_ne!(ra, rb, "{mode:?}");
            assert_ne!(na, nb, "{mode:?}: the coprocessors' generator is shared");
            let (_, mc, rc, _) = commit(&data_a, b"stmT");
            assert_ne!(ma, mc, "{mode:?}: same witness, other statement");
            assert_ne!(ra, rc, "{mode:?}: same witness, other statement root");
        }
    }

    /// Build a small 4-word `WordSystem` (`w2 = w0 & w1`, `w3 = w0 ^ w1 ^ w2`) + `Wiring` pinning `w3`.
    fn toy_word_and_wiring() -> (crate::word_ops::WordSystem, [u64; 4], [u64; 4]) {
        use crate::word_ops::{ShiftOp, WordRow, WordSystem};
        let rows = vec![
            WordRow {
                a: vec![(0, ShiftOp::Id)],
                b: vec![(1, ShiftOp::Id)],
                c: vec![(2, ShiftOp::Id)],
            },
            WordRow {
                a: vec![(0, ShiftOp::Id)],
                b: vec![(0, ShiftOp::Id)],
                c: vec![(1, ShiftOp::Id), (2, ShiftOp::Id), (3, ShiftOp::Id)],
            },
        ];
        // Note: in `WordRow`: `(A & B) ^ C == 0`.
        // Row 0: `(w0 & w1) ^ w2 == 0` => `w2 = w0 & w1`.
        // Row 1: `(w0 & w0) ^ w1 ^ w2 ^ w3 == 0` => `w3 = w0 ^ w1 ^ w2 = w0 | w1`!
        let sys = WordSystem::new(4, rows);
        let (a0, a1) = (0xF0F0_1234_5678_9ABCu64, 0x0FF0_CAFE_BABE_1111u64);
        let wa = [a0, a1, a0 & a1, a0 | a1];
        // Witness B has the EXACT SAME public `w3 = w0 | w1`, but completely different secret `(w0, w1, w2)`!
        let b0 = a0 | a1;
        let b1 = 0x0F00_4200_1200_1111u64 & b0;
        let wb = [b0, b1, b0 & b1, b0 | b1];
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
        // Tiled layout (word_count = 4 inside 8-word segment, cut by public count `Axis::zero(3, 4)`):
        // refused by `Ligero` / `CosetBaseFold`, accepted by `Uniform`!
        let layout = Layout::tiled(&[("w", &[Axis::zero(3, 4)]), ("pad", &[Axis::whole(1)])]).unwrap();
        assert!(layout.is_tiled());
        let wseg = layout.id("w").unwrap();
        let co = WordAndCo::bound(&layout, "w", &sys).unwrap();
        let mut wiring = Wiring::default();
        wiring.push_fixed_word(layout.word_range(wseg).start + 3, wa[3]);

        let mut data = vec![0u64; layout.words()];
        data[layout.word_range(wseg)][..4].copy_from_slice(&wa);

        let shapes = vec![co.hidden_shape(&layout).mask_shape(), wiring.hidden_shape(&layout).mask_shape()];

        // Tiled layout is still refused by `Ligero` under `run_hidden`.
        {
            let mut rng = XofRng::from_seed([0x11; 32]);
            let mut t = BinTranscript::new(b"uniform-tiled-refuse-ligero");
            let mut sp = ZkSlabProver::commit_with_mode(
                layout.clone(),
                &data,
                &shapes,
                b"stmt",
                BinZkProfile::Everyday80,
                ZkPcsMode::Ligero,
                &mut rng,
                &mut t,
            )
            .unwrap();
            assert_eq!(sp.run_hidden(&co, &mut rng, &mut t), Err(ZkSlabError::Masks));
        }

        // Round-trip under both `Everyday80` (Classical128, 2^19 rate-1/16) and `Standard128` (Qrom128, 2^20).
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let mut rng = XofRng::from_seed([0x21 ^ profile.id(); 32]);
            let mut tp = BinTranscript::new(b"uniform-rt");
            let mut sp = ZkSlabProver::commit_uniform(layout.clone(), &data, &shapes, b"stmt", profile, &mut rng, &mut tp).unwrap();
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
            let mut sv = ZkSlabVerifier::new_with_mode(layout.clone(), &shapes, &unified, b"stmt", profile, ZkPcsMode::Uniform, &mut tv).unwrap();
            sv.run_hidden(&co, &wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
            sv.finish_slab(&unified, &mut tv).unwrap();

            // Profile mismatch & mode mismatch refused before opening.
            let other_profile = if profile == BinZkProfile::Everyday80 { BinZkProfile::Standard128 } else { BinZkProfile::Everyday80 };
            assert_eq!(
                ZkSlabVerifier::new_with_mode(layout.clone(), &shapes, &unified, b"stmt", other_profile, ZkPcsMode::Uniform, &mut BinTranscript::new(b"uniform-rt")).err(),
                Some(ZkSlabError::ProfileMismatch)
            );
            assert_eq!(
                ZkSlabVerifier::new_with_mode(layout.clone(), &shapes, &unified, b"stmt", profile, ZkPcsMode::Ligero, &mut BinTranscript::new(b"uniform-rt")).err(),
                Some(ZkSlabError::PcsModeMismatch)
            );

            // Tampered proof components are refused.
            let mut bad_batch = opening.clone();
            bad_batch.batch.rounds[0][0] ^= BinExt::ONE;
            let mut tv = BinTranscript::new(b"uniform-rt");
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &bad_batch, b"stmt", profile, &mut tv).unwrap();
            sv.run_hidden(&co, &wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
            assert!(sv.finish_uniform(&bad_batch, &mut tv).is_err());

            let mut bad_val = opening.clone();
            bad_val.batch.value ^= BinExt::ONE;
            let mut tv = BinTranscript::new(b"uniform-rt");
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &bad_val, b"stmt", profile, &mut tv).unwrap();
            sv.run_hidden(&co, &wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
            assert!(sv.finish_uniform(&bad_val, &mut tv).is_err());

            let mut bad_wp = wp.clone();
            bad_wp.tamper_for_test(|inner, _, _, _| inner.finals[0] ^= BinExt::ONE);
            let mut tv = BinTranscript::new(b"uniform-rt");
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", profile, &mut tv).unwrap();
            sv.run_hidden(&co, &bad_wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
            assert!(sv.finish_uniform(&opening, &mut tv).is_err());

            let mut bad_wr = wrp.clone();
            bad_wr.tamper_for_test(|inner, _, _, _| inner.parts[0].sum ^= BinExt::ONE);
            let mut tv = BinTranscript::new(b"uniform-rt");
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", profile, &mut tv).unwrap();
            sv.run_hidden(&co, &wp, &mut tv).unwrap();
            sv.run_hidden(&wiring, &bad_wr, &mut tv).unwrap();
            assert!(sv.finish_uniform(&opening, &mut tv).is_err());
        }

        // Refusal teeth + check-off control on a false witness table under `ZkPcsMode::Uniform`.
        let mut false_data = data.clone();
        false_data[layout.word_range(wseg).start + 2] ^= 1; // breaks row 0 (`w2 = w0 & w1`)
        // Check 0 of `WordAndCo` is the outer final check carrying row satisfaction.
        let run_false = |p_drop: Option<usize>, v_drop: Option<usize>, keep_false: bool| -> Result<(), String> {
            let mut rng = XofRng::from_seed([0x44; 32]);
            let mut tp = BinTranscript::new(b"uniform-false");
            let mut sp = ZkSlabProver::commit_uniform(layout.clone(), &false_data, &shapes, b"stmt", BinZkProfile::Everyday80, &mut rng, &mut tp)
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
            let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", BinZkProfile::Everyday80, &mut tv)
                .map_err(|e| format!("vnew: {e:?}"))?;
            crate::hidden::DROP_CHECK.set(v_drop);
            let r = sv.run_hidden(&co, &wp, &mut tv);
            crate::hidden::DROP_CHECK.set(None);
            r.map_err(|e| format!("vco: {e:?}"))?;
            sv.run_hidden(&wiring, &wrp, &mut tv).map_err(|e| format!("vwiring: {e:?}"))?;
            sv.finish_uniform(&opening, &mut tv).map_err(|e| format!("finish: {e:?}"))
        };
        assert_eq!(run_false(None, None, false), Err("prove_co: Masks".into()));
        assert!(run_false(Some(0), None, false).unwrap_err().starts_with("finish: Pcs(Sumcheck)"));
        assert!(run_false(None, None, true).unwrap_err().starts_with("finish: Pcs(Sumcheck)"));
        assert_eq!(run_false(Some(0), Some(0), false), Ok(()), "check-off control accepts false table");

        // Clean `GeneralPosition` restart from header item #7 draws fresh uniform words -> new root -> verifies!
        set_force_general_position_fails_for_test(1);
        let mut rng = XofRng::from_seed([0x77; 32]);
        let mut roots = Vec::new();
        let (wp, wrp, opening) = loop {
            let mut tp = BinTranscript::new(b"uniform-gp-restart");
            let mut sp = ZkSlabProver::commit_uniform(layout.clone(), &data, &shapes, b"stmt", BinZkProfile::Everyday80, &mut rng, &mut tp).unwrap();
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
        let mut sv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"stmt", BinZkProfile::Everyday80, &mut tv).unwrap();
        sv.run_hidden(&co, &wp, &mut tv).unwrap();
        sv.run_hidden(&wiring, &wrp, &mut tv).unwrap();
        sv.finish_uniform(&opening, &mut tv).unwrap();
    }

    /// Whole-proof zero knowledge (`hiding.md` §8 item 5): two distinct witnesses `wa != wb`
    /// satisfying the same public statement (`WordAndCo` + `Wiring` on a tiled layout) produce
    /// the EXACT SAME complete proof view (coprocessor padded proofs, product messages, padded
    /// claim batch rounds, clear final evaluation `m~(r)`, `BinPcs` lane evaluations, sumcheck
    /// rounds, fold terms, inner roots, final polynomial, and all opened stage fibers) under
    /// shifted bank slots and shifted `UniformPlan` uniform words!
    #[test]
    fn two_witnesses_one_whole_uniform_proof_view() {
        use crate::claim_batch::{ClaimView, claim_batch_clear_rounds_at};
        use crate::layout::Axis;
        use crate::wiring::Wiring;
        use crate::word_ops::WordAndCo;
        use dsig_binfield::pcs::uniform::UniformShiftSolver;

        let (sys, wa, wb) = toy_word_and_wiring();
        let layout = Layout::tiled(&[("w", &[Axis::zero(3, 4)]), ("pad", &[Axis::whole(1)])]).unwrap();
        let wseg = layout.id("w").unwrap();
        let co = WordAndCo::bound(&layout, "w", &sys).unwrap();
        let mut wiring = Wiring::default();
        wiring.push_fixed_word(layout.word_range(wseg).start + 3, wa[3]);

        let mut data_a = vec![0u64; layout.words()];
        let mut data_b = vec![0u64; layout.words()];
        data_a[layout.word_range(wseg)][..4].copy_from_slice(&wa);
        data_b[layout.word_range(wseg)][..4].copy_from_slice(&wb);
        assert_ne!(data_a, data_b);

        let shape_co = co.hidden_shape(&layout);
        let shape_wr = wiring.hidden_shape(&layout);
        let shapes = vec![shape_co.mask_shape(), shape_wr.mask_shape()];
        let cop_slots = cop_mask_slots(&shapes);
        let profile = BinZkProfile::Everyday80;
        let (plan, reserved) = resolve_uniform_plan(&layout, cop_slots, uniform_target(profile)).unwrap();
        let nc = plan.params.bit_vars;
        let batch_slots = 2 * nc;
        let total_slots = cop_slots + batch_slots;
        let n_words = reserved.committed_words();

        // 1. Run Witness A honestly under random bank `bank_a` and uniform words `u_a`.
        let mut rng = XofRng::from_seed([0x99; 32]);
        let bank_a: Vec<BinExt> = (0..total_slots).map(|_| ext(&mut rng)).collect();
        let mut table_a = vec![0u64; n_words];
        reserved.fill_committed_table(&data_a, &bank_a, &mut table_a).unwrap();
        for (s, len) in plan.reserved_blocks() {
            for w in &mut table_a[s..s + len] {
                *w = rng.next_u64();
            }
        }
        let code_a: Vec<u64> = (0..n_words).map(|c| table_a[plan.table_index(c)]).collect();
        let (comm_a, state_a) = pcs::commit(&plan.params, &code_a);

        let mut t_a = BinTranscript::new(b"two-witness-whole");
        let bound_a = bind_uniform_statement(&mut t_a, &plan, total_slots, b"stmt", &layout, profile, &comm_a);
        let t_post_root = t_a.clone();

        // Run WordAndCo + Wiring on Witness A.
        let base_co = 0usize;
        let base_wr = shape_co.slots();
        let base_batch = cop_slots;
        let run_co_prover = |data: &[u64], bank: &[BinExt], t: &mut BinTranscript| {
            let bits = crate::slab::Bits { layout: &layout, words: data };
            let mut rng_c = XofRng::from_seed([0; 32]);
            // Run 0: WordAndCo
            t.absorb_word(LABEL_RUN, 0);
            let mut rep0 = t.clone();
            let pads0 = &bank[base_co..base_co + shape_co.slots()];
            let mut tx0 = Tx::padded(t, &pads0[..shape_co.sends]);
            let (inner0, _) = co.prove_in(&bits, &mut rng_c, &mut tx0).unwrap();
            let mut rec0 = Recorder::prover(base_co, shape_co, pads0);
            let hid0 = co.verify_in(&layout, &inner0, &mut rec0, &mut rep0).unwrap();
            let ((p0, c0, o0), q0) = rec0.seal_prover(t).unwrap();
            let hp0 = HiddenProof { inner: inner0, products: p0, cross: c0, opened: o0 };
            // Run 1: Wiring
            t.absorb_word(LABEL_RUN, 1);
            let mut rep1 = t.clone();
            let pads1 = &bank[base_wr..base_wr + shape_wr.slots()];
            let mut tx1 = Tx::padded(t, &pads1[..shape_wr.sends]);
            let (inner1, _) = wiring.prove_in(&bits, &mut rng_c, &mut tx1).unwrap();
            let mut rec1 = Recorder::prover(base_wr, shape_wr, pads1);
            let hid1 = wiring.verify_in(&layout, &inner1, &mut rec1, &mut rep1).unwrap();
            let ((p1, c1, o1), q1) = rec1.seal_prover(t).unwrap();
            let hp1 = HiddenProof { inner: inner1, products: p1, cross: c1, opened: o1 };
            let mut claims = hid0;
            claims.extend(hid1);
            let mut qs = q0;
            qs.extend(q1);
            (hp0, hp1, claims, qs)
        };

        let (hp0_a, hp1_a, claims_a, mut queries_a) = run_co_prover(&data_a, &bank_a, &mut t_a);
        let t_before_batch = t_a.clone();
        let (batch_a, r_batch, batch_q_a) =
            prove_claim_batch_hidden(&reserved, &table_a, &claims_a, base_batch, &bank_a[base_batch..], &mut t_a).unwrap();
        if let Some(q) = batch_q_a {
            queries_a.push(q);
        }
        let word_claim_a = fold_bank_queries(&reserved, total_slots, &queries_a, &mut t_a).unwrap();
        let (pcs_a, coins_a) = plan
            .open_bound_with_coins(&bound_a, &state_a, &[(r_batch.clone(), batch_a.value)], word_claim_a.as_ref(), &mut t_a)
            .expect("general position");

        // 2. Solve Witness B's coprocessor bank pads `bank_b[..cop_slots]` to reproduce `(hp0_a, hp1_a)` identically.
        let sent0_a: Vec<BinExt> = hp0_a
            .inner()
            .outer
            .iter()
            .flatten()
            .copied()
            .chain(hp0_a.inner().finals)
            .chain(hp0_a.inner().inner.iter().flatten().copied())
            .chain(core::iter::once(hp0_a.inner().seg_val))
            .collect();
        let sent1_a: Vec<BinExt> = hp1_a
            .inner()
            .parts
            .iter()
            .map(|p| p.sum)
            .chain(
                hp1_a
                    .inner()
                    .parts
                    .iter()
                    .flat_map(|p| p.rounds.iter().flatten().copied().chain(core::iter::once(p.value))),
            )
            .collect();

        let mut bank_b = vec![BinExt::ZERO; total_slots];
        {
            let bits_b = crate::slab::Bits { layout: &layout, words: &data_b };
            let mut rng_c = XofRng::from_seed([0; 32]);
            let mut tb = t_post_root.clone();
            // Run 0 (`WordAndCo`, 1 product)
            tb.absorb_word(LABEL_RUN, 0);
            let rep0 = tb.clone();
            let mut tx0 = Tx::explaining(&mut tb, &sent0_a);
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

            // Run 1 (`Wiring`, 0 products)
            tb.absorb_word(LABEL_RUN, 1);
            let mut tx1 = Tx::explaining(&mut tb, &sent1_a);
            let (inner1_b, _) = wiring.prove_in(&bits_b, &mut rng_c, &mut tx1).unwrap();
            assert_eq!(&inner1_b, hp1_a.inner());
            let pads1 = tx1.explained_pads();
            bank_b[base_wr..base_wr + shape_wr.slots()].copy_from_slice(&pads1);
        }

        // Recover `gamma` from `t_before_batch` (identical on both witnesses!).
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

        // 3. Solve `(delta_B_batch, delta_U)` using `UniformShiftSolver` + `pad_kernel_shifts`!
        let solver = UniformShiftSolver::new(&plan, &[(r_batch.clone(), batch_a.value)], word_claim_a.as_ref(), &coins_a).unwrap();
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

        // Step 3a: initial `delta_0` (with `delta_B_batch = 0`) -> `u_0` -> `delta_B_batch = Q_batch(delta_0 ^ u_0)`.
        let zero_batch = vec![BinExt::ZERO; batch_slots];
        let delta_0 = make_non_uniform_delta(&zero_batch);
        let u_0 = solver.explain_shift(&delta_0).expect("u_0");
        let d0_full: Vec<u64> = delta_0.iter().zip(&u_0).map(|(&a, &b)| a ^ b).collect();
        let delta_b_batch = eval_q_batch(&d0_full);

        // Step 3b: re-solve `u_1` with `delta_B_batch` placed in the bank, leaving residual `q_1` supported on upper rounds only.
        let delta_1 = make_non_uniform_delta(&delta_b_batch);
        let u_1 = solver.explain_shift(&delta_1).expect("u_1");
        let d1_full: Vec<u64> = delta_1.iter().zip(&u_1).map(|(&a, &b)| a ^ b).collect();
        let q_1: Vec<BinExt> = eval_q_batch(&d1_full)
            .into_iter()
            .zip(&delta_b_batch)
            .map(|(a, &b)| a ^ b)
            .collect();

        // Step 3c: express `q_1` as an `F_2`-linear combination of `GF(2^64)`-scaled `pad_kernel_shifts` in `ker(V_open)`!
        // Only nonzero upper coordinates of `Q_batch(ker)` need elimination (<= 12 BinExt = 3840 bits).
        let active_idx: Vec<usize> = (0..batch_slots).filter(|&i| q_1[i] != BinExt::ZERO || i >= 2 * (6 + plan.pad_bits)).collect();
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
        let kernels = solver.pad_kernel_shifts(80).expect("pad kernels");
        let mut basis: Vec<(Vec<u64>, usize, Vec<(usize, u64)>)> = Vec::with_capacity(n_bits);
        let mut target = pack_bits(&q_1);
        let mut solved_comb: Vec<(usize, u64)> = Vec::new();
        'outer: for (ki, kv) in kernels.iter().enumerate() {
            for bit in 0..64u32 {
                let scale = GF2_64(1u64 << bit);
                let scaled: Vec<u64> = kv.iter().map(|&w| if w == 0 { 0 } else { (GF2_64(w) * scale).0 }).collect();
                let mut vec_b = pack_bits(&eval_q_batch(&scaled));
                let mut comb: Vec<(usize, u64)> = vec![(ki, 1u64 << bit)];
                for (brow, p, bcomb) in &basis {
                    if (vec_b[p / 64] >> (p % 64)) & 1 == 1 {
                        vec_b.iter_mut().zip(brow).for_each(|(a, &c)| *a ^= c);
                        for &(bi, bm) in bcomb {
                            if let Some(s) = comb.iter_mut().find(|(i, _)| *i == bi) {
                                s.1 ^= bm;
                            } else {
                                comb.push((bi, bm));
                            }
                        }
                    }
                }
                if let Some(p) = (0..n_bits).find(|&p| (vec_b[p / 64] >> (p % 64)) & 1 == 1) {
                    comb.retain(|&(_, m)| m != 0);
                    if (target[p / 64] >> (p % 64)) & 1 == 1 {
                        target.iter_mut().zip(&vec_b).for_each(|(a, &c)| *a ^= c);
                        for &(bi, bm) in &comb {
                            if let Some(s) = solved_comb.iter_mut().find(|(i, _)| *i == bi) {
                                s.1 ^= bm;
                            } else {
                                solved_comb.push((bi, bm));
                            }
                        }
                        if target.iter().all(|&w| w == 0) {
                            break 'outer;
                        }
                    }
                    basis.push((vec_b, p, comb));
                }
            }
        }
        assert!(target.iter().all(|&w| w == 0), "ker(V_open) explains the entire claim-batch residual");

        // Assemble Witness B's full bank `bank_b` and full committed table `table_b`.
        for j in 0..batch_slots {
            bank_b[base_batch + j] = bank_a[base_batch + j] ^ delta_b_batch[j];
        }
        let mut u_ker = vec![0u64; n_words];
        for (ki, mask) in solved_comb {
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

        // 4. Run the UNMODIFIED REAL PROVER on Witness B from `t_post_root` (fixed verifier coins!)
        //    and assert BIT-FOR-BIT EQUALITY of the ENTIRE proof view!
        let code_b: Vec<u64> = (0..n_words).map(|c| table_b[plan.table_index(c)]).collect();
        let (comm_b, state_b) = pcs::commit(&plan.params, &code_b);
        let bound_b = BoundStatement::new(&plan.params, &comm_b);

        let mut t_b = t_post_root.clone();
        let (hp0_b, hp1_b, claims_b, mut queries_b) = run_co_prover(&data_b, &bank_b, &mut t_b);
        assert_eq!(hp0_a, hp0_b, "WordAndCo hiding proof identical");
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

        let pcs_b = plan
            .open_bound(&bound_b, &state_b, &[(r_batch_b.clone(), batch_b.value)], word_claim_b.as_ref(), &mut t_b)
            .expect("general position");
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
        // And Witness B's opening verifies against `comm_b` under the same post-root transcript!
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
        plan.verify_bound(&bound_b, &comm_b, &[vred], vwc.as_ref(), &pcs_b, &mut tv_b).unwrap();
    }
}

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
//!   [`BinZkProfile::Standard128`] (128 bits QROM at `t = 2^64`: `50 B` Merkle, 20-bit PoW, 307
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
use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::keccak::DIGEST32_BYTES;
use dsig_field::Field;
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::hidden::{Coprocessor, Hid, HiddenProof, Recorder, Tx};
use crate::layout::Layout;

const LABEL_STATEMENT: &[u8] = b"dsig-spine/zk/statement";
const LABEL_PCS_MODE_COSET_BASEFOLD: &[u8] = b"dsig-spine/zk/pcs/coset-basefold/v1";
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
        BIN_EXT_BYTES + 4 + self.rounds.len() * (2 * BIN_EXT_BYTES)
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
        Self::WIRE_TAG.len()
            + 1
            + self.commitment.0.root.byte_len()
            + self.batch.byte_len()
            + BIN_EXT_BYTES
            + self.trace.byte_len()
    }

    /// Canonical bounded little-endian encoding of a zero-knowledge spine opening.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        out.extend_from_slice(Self::WIRE_TAG);
        out.push(self.profile.id());
        out.extend_from_slice(self.commitment.root_bytes());
        out.extend_from_slice(&self.batch.mask_sum.to_bytes());
        out.extend_from_slice(&(self.batch.rounds.len() as u32).to_le_bytes());
        for &[c0, c2] in &self.batch.rounds {
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
        }
        out.extend_from_slice(&self.mu_blind.to_bytes());
        self.trace.write_into(&mut out);
        out
    }

    /// Decode one complete zero-knowledge spine opening, checking every length prefix against
    /// remaining wire bytes before allocating.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        fn take<'a>(inp: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = inp.split_at_checked(n)?;
            *inp = tail;
            Some(head)
        }
        fn take_ext(inp: &mut &[u8]) -> Option<BinExt> {
            Some(BinExt::from_bytes(take(inp, BIN_EXT_BYTES)?.try_into().ok()?))
        }

        let mut input = bytes.strip_prefix(Self::WIRE_TAG.as_slice())?;
        let profile = BinZkProfile::from_id(take(&mut input, 1)?[0])?;
        let root = match profile {
            BinZkProfile::Everyday80 => LigeroRoot::D32(take(&mut input, DIGEST32_BYTES)?.try_into().ok()?),
            BinZkProfile::Standard128 => LigeroRoot::D50(take(&mut input, BIN_DIGEST_BYTES)?.try_into().ok()?),
        };
        let commitment = ZkTraceCommitment(ZkLigeroCommitment { profile, root });
        let mask_sum = take_ext(&mut input)?;
        let n_rounds = u32::from_le_bytes(take(&mut input, 4)?.try_into().ok()?) as usize;
        if n_rounds > 64 || n_rounds > input.len() / (2 * BIN_EXT_BYTES) {
            return None;
        }
        let mut rounds = Vec::with_capacity(n_rounds);
        for _ in 0..n_rounds {
            rounds.push([take_ext(&mut input)?, take_ext(&mut input)?]);
        }
        let mu_blind = take_ext(&mut input)?;
        let trace = ZkTraceProof::read_from(&mut input)?;
        if trace.ligero.digest_bytes as usize != profile.digest_bytes() || !input.is_empty() {
            return None;
        }
        Some(Self { profile, commitment, batch: BatchSumcheckProof { mask_sum, rounds }, mu_blind, trace })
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
        Self::WIRE_TAG.len()
            + 1
            + self.commitment.root.as_bytes().len()
            + self.batch.byte_len()
            + BIN_EXT_BYTES
            + self.basefold.byte_len()
    }

    /// Canonical bounded little-endian encoding of a `CosetZkBaseFold` slab opening (`ZKB1`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        out.extend_from_slice(Self::WIRE_TAG);
        out.push(self.profile.id());
        out.extend_from_slice(self.commitment.root.as_bytes());
        out.extend_from_slice(&self.batch.mask_sum.to_bytes());
        out.extend_from_slice(&(self.batch.rounds.len() as u32).to_le_bytes());
        for &[c0, c2] in &self.batch.rounds {
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
        }
        out.extend_from_slice(&self.mu_blind.to_bytes());
        out.extend_from_slice(&self.basefold.to_bytes());
        debug_assert_eq!(out.len(), self.byte_len());
        out
    }

    /// Decode one `CosetZkBaseFold` slab opening (`ZKB1`), checking every length prefix against
    /// remaining wire bytes before allocating.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        fn take<'a>(inp: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = inp.split_at_checked(n)?;
            *inp = tail;
            Some(head)
        }
        fn take_ext(inp: &mut &[u8]) -> Option<BinExt> {
            Some(BinExt::from_bytes(take(inp, BIN_EXT_BYTES)?.try_into().ok()?))
        }

        let mut input = bytes.strip_prefix(Self::WIRE_TAG.as_slice())?;
        let profile = BinZkProfile::from_id(take(&mut input, 1)?[0])?;
        let root = match profile {
            BinZkProfile::Everyday80 => ZkDigest::D32(take(&mut input, DIGEST32_BYTES)?.try_into().ok()?),
            BinZkProfile::Standard128 => ZkDigest::D50(take(&mut input, BIN_DIGEST_BYTES)?.try_into().ok()?),
        };
        let commitment = ZkBaseFoldCommitment { profile, root };
        let mask_sum = take_ext(&mut input)?;
        let n_rounds = u32::from_le_bytes(take(&mut input, 4)?.try_into().ok()?) as usize;
        if n_rounds > 64 || n_rounds > input.len() / (2 * BIN_EXT_BYTES) {
            return None;
        }
        let mut rounds = Vec::with_capacity(n_rounds);
        for _ in 0..n_rounds {
            rounds.push([take_ext(&mut input)?, take_ext(&mut input)?]);
        }
        let mu_blind = take_ext(&mut input)?;
        let basefold = ZkBaseFoldProof::from_bytes(input)?;
        if basefold.profile != profile {
            return None;
        }
        Some(Self { profile, commitment, batch: BatchSumcheckProof { mask_sum, rounds }, mu_blind, basefold })
    }
}

/// Unified zero-knowledge slab opening across both [`ZkPcsMode::Ligero`] (`ZKO2`) and
/// [`ZkPcsMode::CosetBaseFold`] (`ZKB1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkSlabOpening {
    Ligero(ZkOpening),
    CosetBaseFold(ZkCosetBaseFoldOpening),
}

impl ZkSlabOpening {
    #[inline]
    pub const fn mode(&self) -> ZkPcsMode {
        match self {
            Self::Ligero(_) => ZkPcsMode::Ligero,
            Self::CosetBaseFold(_) => ZkPcsMode::CosetBaseFold,
        }
    }

    #[inline]
    pub fn profile(&self) -> BinZkProfile {
        match self {
            Self::Ligero(o) => o.profile(),
            Self::CosetBaseFold(o) => o.profile(),
        }
    }

    #[inline]
    pub fn commitment_root(&self) -> &[u8] {
        match self {
            Self::Ligero(o) => o.commitment_root(),
            Self::CosetBaseFold(o) => o.commitment_root(),
        }
    }

    pub fn byte_len(&self) -> usize {
        match self {
            Self::Ligero(o) => o.byte_len(),
            Self::CosetBaseFold(o) => o.byte_len(),
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::Ligero(o) => o.to_bytes(),
            Self::CosetBaseFold(o) => o.to_bytes(),
        }
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.starts_with(ZkOpening::WIRE_TAG.as_slice()) {
            ZkOpening::from_bytes(bytes).map(Self::Ligero)
        } else if bytes.starts_with(ZkCosetBaseFoldOpening::WIRE_TAG.as_slice()) {
            ZkCosetBaseFoldOpening::from_bytes(bytes).map(Self::CosetBaseFold)
        } else {
            None
        }
    }
}

/// A hiding run's claims on the data half as claims on the whole table: the blinding coordinate
/// is `0`, the public part of each value is the claim's `value` and its pads its blinding.
fn pad_claims(hidden: Vec<(Vec<BinExt>, Hid)>) -> Vec<ZkClaim> {
    hidden
        .into_iter()
        .map(|(mut point, v)| {
            point.push(BinExt::ZERO);
            ZkClaim { point, value: v.c, blind: Blinding::Pad(v.terms) }
        })
        .collect()
}

/// Total number of `BinExt` mask slots required by all coprocessors plus the batching sumcheck.
fn total_mask_slots(shapes: &[Vec<Vec<usize>>], table_vars: usize) -> usize {
    let cop_slots: usize = shapes.iter().flatten().flatten().map(|d| d + 1).sum();
    cop_slots + 3 * table_vars
}

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

enum ZkSlabPcsState {
    Ligero(ZkTraceState),
    CosetBaseFold(ZkBaseFoldTraceState),
}

impl ZkSlabPcsState {
    #[inline]
    const fn mode(&self) -> ZkPcsMode {
        match self {
            Self::Ligero(_) => ZkPcsMode::Ligero,
            Self::CosetBaseFold(_) => ZkPcsMode::CosetBaseFold,
        }
    }

    #[inline]
    fn commitment_root(&self) -> Vec<u8> {
        match self {
            Self::Ligero(s) => s.commitment().root_bytes().to_vec(),
            Self::CosetBaseFold(s) => s.commitment().root.as_bytes().to_vec(),
        }
    }

    #[inline]
    fn p_otp(&self) -> BinExt {
        match self {
            Self::Ligero(s) => s.p_otp(),
            Self::CosetBaseFold(s) => s.p_otp(),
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

    /// The Merkle commitment root bytes (`32 B` for `Everyday80`, `50 B` for `Standard128`),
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

    /// Commit under an explicit `(profile, mode)` PCS backend ([`ZkPcsMode::Ligero`] or
    /// [`ZkPcsMode::CosetBaseFold`]).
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
        };
        rng.rebind(LABEL_PROVER_RNG, &[statement, &layout.descriptor(), &[profile.id(), mode_id]], &[data]);
        let bit_vars = layout.bit_vars();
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

    /// Run the next coprocessor in the hiding mode of [`crate::hidden`]: its transparent prover
    /// with every field element it sends padded by a slot of the mask bank (the shape it was
    /// committed with is [`crate::hidden::HiddenShape::mask_shape`]), then its verifier replayed
    /// on the padded proof to collect the linear queries and to send the products' messages. The
    /// coprocessor reads the data half only and its claims' values stay hidden
    /// ([`Blinding::Pad`]). Tiled layouts are refused (a hiding table is committed whole).
    pub fn run_hidden<C: Coprocessor>(
        &mut self,
        c: &C,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<HiddenProof<C::Proof>, ZkSlabError<C::Error>> {
        let shape = c.hidden_shape(&self.layout);
        let masks = self.masks.get(self.next).ok_or(ZkSlabError::Masks)?;
        let [(mask, at)] = masks.as_slice() else { return Err(ZkSlabError::Masks) };
        if mask.polys.len() != 1 || mask.polys[0].len() != shape.slots().max(1) || self.layout.is_tiled() {
            return Err(ZkSlabError::Masks);
        }
        let (pads, base) = (mask.polys[0].as_slice(), at.offsets[0]);
        t.absorb_word(LABEL_RUN, self.next as u64);
        let start = crate::slab::Span::now();
        let mut replay = t.clone();
        let bits = crate::slab::Bits { layout: &self.layout, words: &self.data_words };
        let mut tx = Tx::padded(t, &pads[..shape.sends]);
        let (inner, true_claims) = c.prove_in(&bits, rng, &mut tx).map_err(ZkSlabError::Coprocessor)?;
        if !tx.used_exactly(shape.sends) {
            return Err(ZkSlabError::Masks);
        }
        let mut rec = Recorder::prover(base, shape, pads);
        let hidden = c.verify_in(&self.layout, &inner, &mut rec, &mut replay).map_err(ZkSlabError::Coprocessor)?;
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
        let claims = pad_claims(hidden);
        check_claims(&claims, self.layout.bit_vars() + 1)?;
        self.sparse.extend(queries);
        self.claims.extend(claims);
        self.next += 1;
        Ok(HiddenProof { inner, products, cross, opened })
    }

    /// Run the next coprocessor.
    pub fn run<C: ZkCoProver>(&mut self, c: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, ZkSlabError<C::Error>> {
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
            ZkSlabOpening::CosetBaseFold(_) => unreachable!("checked Ligero mode above"),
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
            ZkSlabOpening::Ligero(_) => unreachable!("checked CosetBaseFold mode above"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ZkSlabCommitment {
    Ligero(ZkTraceCommitment),
    CosetBaseFold(ZkBaseFoldCommitment),
}

impl ZkSlabCommitment {
    #[inline]
    const fn mode(&self) -> ZkPcsMode {
        match self {
            Self::Ligero(_) => ZkPcsMode::Ligero,
            Self::CosetBaseFold(_) => ZkPcsMode::CosetBaseFold,
        }
    }

    /// Absorb the root as the digest it is ([`LigeroRoot::absorb_into`], [`ZkDigest::absorb_into`]).
    fn absorb_root(&self, t: &mut BinTranscript) {
        match self {
            Self::Ligero(c) => c.0.root.absorb_into(t, LABEL_ROOTS),
            Self::CosetBaseFold(c) => c.root.absorb_into(t, LABEL_ROOTS),
        }
    }
}

/// The statement both sides bind before the first coprocessor: the opening's mode, the
/// application statement, the layout, the profile and the commitment's root.
fn bind_statement(t: &mut BinTranscript, commitment: &ZkSlabCommitment, statement: &[u8], layout: &Layout, profile: BinZkProfile) {
    if commitment.mode() == ZkPcsMode::CosetBaseFold {
        t.absorb_header(LABEL_STATEMENT, LABEL_PCS_MODE_COSET_BASEFOLD);
    }
    t.absorb_header(LABEL_STATEMENT, statement);
    t.absorb_header(LABEL_STATEMENT, &layout.descriptor());
    t.absorb_small(LABEL_STATEMENT, &[profile.id()]);
    commitment.absorb_root(t);
}

pub struct ZkSlabVerifier {
    profile: BinZkProfile,
    layout: Layout,
    /// The unified commitment bound before the first challenge; `finish*` accepts only this.
    commitment: ZkSlabCommitment,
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
            _ => Err(ZkSlabError::PcsModeMismatch),
        }
    }

    pub fn run<C: ZkCoVerifier>(&mut self, c: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), ZkSlabError<C::Error>> {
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
        if self.shapes[self.next] != shape.mask_shape() || self.layout.is_tiled() {
            return Err(ZkSlabError::Masks);
        }
        let base = layouts[0].offsets[0];
        t.absorb_word(LABEL_RUN, self.next as u64);
        let mut rec = Recorder::verifier(base, shape, &proof.products);
        let hidden = c.verify_in(&self.layout, &proof.inner, &mut rec, t).map_err(ZkSlabError::Coprocessor)?;
        let queries = rec.seal_verifier(&proof.cross, &proof.opened, t).ok_or(ZkSlabError::Masks)?;
        let claims = pad_claims(hidden);
        check_claims(&claims, self.layout.bit_vars() + 1)?;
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

    /// Finish verification against a unified [`ZkSlabOpening`], enforcing exact PCS mode parity.
    pub fn finish_slab(
        self,
        opening: &ZkSlabOpening,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabError<core::convert::Infallible>> {
        match (self.commitment, opening) {
            (ZkSlabCommitment::Ligero(_), ZkSlabOpening::Ligero(o)) => self.finish(o, t),
            (ZkSlabCommitment::CosetBaseFold(_), ZkSlabOpening::CosetBaseFold(o)) => {
                self.finish_coset_basefold(o, t)
            }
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

impl<P> hiding_seal::Sealed for HiddenProof<P> {}
/// A coprocessor's proof from [`ZkSlabProver::run_hidden`]: every field element in it is padded.
impl<P> HidingProof for HiddenProof<P> {}

/// Compile-time assertion that `P` is a [`HidingProof`]: `const _: () = assert_hiding::<P>();`.
pub const fn assert_hiding<P: HidingProof + ?Sized>() {}

crate::impl_hiding_proof!(
    ZkOpening,
    ZkCosetBaseFoldOpening,
    ZkSlabOpening,
    crate::slab_circuit::SlabCircuitProof,
    crate::slab_circuit::SlabBatchProof,
    crate::word_ops::WordAndZkProof,
    crate::intmul::IntMulZkProof,
    crate::wiring::WiringZkProof,
    crate::pointer_link_zk::PointerLinkZkProof,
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
                BinZkProfile::Standard128 => LigeroRoot::D50([2u8; BIN_DIGEST_BYTES]),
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
        for huge in [u32::MAX, 1u32 << 28, 1_000_000] {
            let mut bad = b"ZKO2".to_vec();
            bad.push(BinZkProfile::Everyday80.id());
            bad.extend_from_slice(&[0u8; DIGEST32_BYTES + BIN_EXT_BYTES]);
            bad.extend_from_slice(&huge.to_le_bytes());
            assert_eq!(ZkOpening::from_bytes(&bad), None);
        }
    }

    /// One seed, two witnesses: the commit's coins (blinding prefix, masks, the opening's pads
    /// and salts, which the root reflects) and the generator handed on to the coprocessors are
    /// unrelated. One seed, one witness: all of them repeat, so the proof does too.
    #[test]
    fn a_reused_seed_with_another_witness_gives_unrelated_coins() {
        let layout = Layout::new(&[("a", 10), ("b", 9)]).unwrap();
        let shapes = vec![vec![vec![2usize; 4], vec![3usize; 2]]];
        let data_a: Vec<u64> = (0..layout.words() as u64).map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15)).collect();
        let mut data_b = data_a.clone();
        data_b[3] ^= 1;
        for mode in [ZkPcsMode::Ligero, ZkPcsMode::CosetBaseFold] {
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
            let (pc, _, _, _) = commit(&data_a, b"stmT");
            assert_ne!(pa, pc, "{mode:?}: same witness, other statement");
        }
    }
}
